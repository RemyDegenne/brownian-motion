/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.ContinuousPart
public import BrownianMotion.SemimartingaleIntegral.CrossBracket
public import BrownianMotion.SemimartingaleIntegral.MeminHilbert

/-!
# The covariation of stochastic integrals of unbounded integrands

For a semimartingale `X` with values in a Hilbert space and a process `V` integrable for a
decomposition of `X` (`IsDecompositionIntegrable`), the integrals of the truncations
`V 1_{‖V‖ ≤ n}` converge to the integral of `V` for the quadratic variation:
`[∫ B (V 1_{‖V‖ ≤ n}, dX) - ∫ B (V, dX)]_t → 0` in probability. The covariations of the integrals
converge accordingly (`IsSemimartingale.tendstoInMeasure_semimartCovariation_of_tendstoInMeasure`),
which extends the bracket identities of `BrownianMotion.SemimartingaleIntegral.Bracket` and
`BrownianMotion.SemimartingaleIntegral.CrossBracket` from locally bounded integrands to `L(X)` for
real integrands (Mémin's theorem).

## Main statements

* `ProbabilityTheory.HasFiniteVariation.ae_ofReal_semimartQuadVariation_le`: the quadratic variation
  of a process with finite variation is at most the square of its variation.
* `ProbabilityTheory.IsSemimartingale.tendstoInMeasure_semimartQuadVariation_truncation`:
  `[∫ B (V 1_{‖V‖ ≤ n}, dX) - ∫ B (V, dX)]_t → 0` in probability for `V` in the decomposition class;
  the quadratic variations of the integrals of the truncations converge accordingly
  (`IsSemimartingale.tendstoInMeasure_semimartQuadVariation_semimartIntegral_truncation`).
* `ProbabilityTheory.IsSemimartingale.ae_ofReal_semimartQuadVariation_semimartIntegral`: for a real
  `V ∈ L(X)`, `[∫ V dX]_t = ∫_{(⊥, t]} V² d[X]`, in particular `∫_{(⊥, t]} V² d[X] < ∞`.
* `ProbabilityTheory.IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral`:
  for real `V ∈ L(X)` and `W ∈ L(Y)`, `[∫ V dX, ∫ W dY]_t = ∫_{(⊥, t]} V W d[X, Y]`
  (Protter, II.29).
* `IsSemimartingale.ae_semimartCovariation_semimartIntegral_left_of_isSemimartIntegrable`: for a
  real `V ∈ L(X)` and any semimartingale `Y`, `[∫ V dX, Y]_t = ∫_{(⊥, t]} V d[X, Y]`
  (Protter, II.29).
* `IsSemimartingale.ae_semimartCovariation_semimartIntegral_of_isDecompositionIntegrable`: for
  vector integrands `V, V'` in the decomposition class and bilinear maps `B, B'`,
  `[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} ⟨β(V, V'), d[[X]]⟩`.
* `IsSemimartingale.ae_variation_stieltjesMeasureIic_semimartTraceQuadVariation_le`:
  `|d[[X]]| ≤ d[X]`.

## Implementation notes

For a decomposition `X = X_⊥ + N + A` of the definition of the decomposition class and
`Wₙ = V 1_{‖V‖ ≤ n} - V`, the difference of the integrals is `∫ B (Wₙ, dN) + ∫ B (Wₙ, dA)`. The
quadratic variation of the first term vanishes in probability by the Lenglart bound
`IsSemimartingale.measure_le_semimartQuadVariation_le` for the control process of `N` of
`martingaleControl`, with respect to which `V` is integrable; the quadratic variation of the second
term is at most the square of its variation, at most `(‖B‖ ∫ ‖Wₙ‖ d|A|)²`, which vanishes by
dominated convergence.

The right-hand sides of the bracket identities converge by dominated convergence. For real
integrands, `V W` is integrable against `|d[X, Y]|` by the Kunita–Watanabe inequality
`∫ |V W| |d[X, Y]| ≤ (∫ V² d[X])^{1/2} (∫ W² d[Y])^{1/2}`, the deterministic inequality
`lintegral_mul_variation_stieltjesMeasureIic_le` applied with
`IsSemimartingale.ae_semimartCovariation_sub_sq_le`. For vector integrands, the variation of the
Stieltjes measure of `[[X]]` is controlled by `variation_stieltjesMeasureIic_le_of_norm_sub_le` (if
`‖f v - f u‖ ≤ g v - g u` then `|df| ≤ dg`).
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section QuadVariation

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : ι → Ω → H}

/-- **The quadratic variation of a process with finite variation** is at most the square of its
variation: almost surely, `[Y]_t ≤ Var(Y; (⊥, t])²`. -/
theorem HasFiniteVariation.ae_ofReal_semimartQuadVariation_le (hY : IsSemimartingale Y 𝓕 P)
    (hY_fv : HasFiniteVariation Y) (t : ι) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (semimartQuadVariation Y 𝓕 P t ω)
      ≤ eVariationOn (Y · ω) (Iic t) ^ 2 := by
  have hQ := hY.tendstoInMeasure_sum_inner hY t
  rw [semimartCovariation_self] at hQ
  obtain ⟨ns, -, hns⟩ := hQ.exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hω) fun k ↦ ?_
  simp only [Function.comp_apply, real_inner_self_eq_norm_sq]
  rw [← Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), eNorm_sum_norm_sq]
  set D := partitionIic (ns k) t
  calc ∑ d ∈ D, ‖Y d ω - Y (leftStep D d) ω‖ₑ ^ 2
      ≤ ∑ d ∈ D, ‖Y d ω - Y (leftStep D d) ω‖ₑ * ∑ d ∈ D, ‖Y d ω - Y (leftStep D d) ω‖ₑ := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [sq]
        gcongr
        exact Finset.single_le_sum (f := fun d ↦ ‖Y d ω - Y (leftStep D d) ω‖ₑ)
          (fun _ _ ↦ zero_le) hd
    _ = (∑ d ∈ D, ‖Y d ω - Y (leftStep D d) ω‖ₑ) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ eVariationOn (Y · ω) (Iic t) ^ 2 := by
        gcongr
        exact sum_enorm_sub_leftStep_le_eVariationOn (hY_fv.locallyBoundedVariationOn ω)
          (hY_fv.isRightContinuous ω) fun d hd ↦ le_of_mem_partitionIic hd

end QuadVariation

section Monotone

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

/-- **Domination of a Stieltjes measure**: if `g ± f` are nondecreasing for a nondecreasing
right-continuous `g`, then `|df (E)| ≤ dg (E)` for every measurable set `E ⊆ (⊥, t]`, the
measures being stopped at `t`. -/
lemma eNorm_stieltjesMeasureIic_apply_le {f g : ι → ℝ} (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hg : Monotone g) (hg_rc : IsRightContinuous g)
    (hgf : Monotone (g + f)) (hgf' : Monotone (g + -f)) (t : ι) {E : Set ι}
    (hE : MeasurableSet E) :
    ‖stieltjesMeasureIic f t E‖ₑ ≤ (stieltjesMeasureOfMono g).restrict (Iic t) E := by
  have hg_bv : LocallyBoundedVariationOn g univ := (hg.monotoneOn univ).locallyBoundedVariationOn
  have h₁ := stieltjesMeasureIic_eq_toSignedMeasure_of_monotone hgf (hg_rc.add hf_rc) t
  have h₂ := stieltjesMeasureIic_eq_toSignedMeasure_of_monotone hgf' (hg_rc.add hf_rc.neg) t
  have h₃ := stieltjesMeasureIic_eq_toSignedMeasure_of_monotone hg hg_rc t
  rw [stieltjesMeasureIic_add hg_bv hg_rc hf hf_rc] at h₁
  rw [stieltjesMeasureIic_add hg_bv hg_rc hf.neg hf_rc.neg, stieltjesMeasureIic_neg hf hf_rc] at h₂
  have e₁ := congrArg (fun m : VectorMeasure ι ℝ ↦ m E) h₁
  have e₂ := congrArg (fun m : VectorMeasure ι ℝ ↦ m E) h₂
  have e₃ := congrArg (fun m : VectorMeasure ι ℝ ↦ m E) h₃
  simp only [add_apply, neg_apply, Measure.toSignedMeasure_apply_measurable hE,
    measureReal_def] at e₁ e₂ e₃
  have p₁ := ENNReal.toReal_nonneg (a := (stieltjesMeasureOfMono (g + f)).restrict (Iic t) E)
  have p₂ := ENNReal.toReal_nonneg (a := (stieltjesMeasureOfMono (g + -f)).restrict (Iic t) E)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal (measure_ne_top _ E)]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The Stieltjes measure of `φ ∘ f`, for a continuous linear form `φ`, is the image of the
Stieltjes measure of `f`. -/
lemma stieltjesMeasureIic_comp_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ι → E} (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (φ : StrongDual ℝ E) (t : ι) :
    stieltjesMeasureIic (fun s ↦ φ (f s)) t
      = (stieltjesMeasureIic f t).mapRange (φ : E →+ ℝ) (by exact φ.continuous) := by
  have hφf : LocallyBoundedVariationOn (fun s ↦ φ (f s)) univ :=
    φ.lipschitzWith.comp_locallyBoundedVariationOn hf
  have hφf_rc : IsRightContinuous (fun s ↦ φ (f s)) := fun s ↦
    φ.continuous.continuousAt.comp_continuousWithinAt (hf_rc s)
  refine VectorMeasure.ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [VectorMeasure.mapRange_apply, stieltjesMeasureIic_Ioc hφf hφf_rc hab,
      stieltjesMeasureIic_Ioc hf hf_rc hab]
    simp
  · rw [VectorMeasure.mapRange_apply, stieltjesMeasureIic_botSet hφf hφf_rc,
      stieltjesMeasureIic_botSet hf hf_rc, map_zero]

/-- **Domination of the variation of a vector Stieltjes measure**: if
`‖f v - f u‖ ≤ g v - g u` for `u ≤ v`, with `g` nondecreasing and right-continuous, then
`|df| ≤ dg` on `(⊥, t]`. It reduces to the real case through the continuous linear forms. -/
lemma variation_stieltjesMeasureIic_le_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ι → E} {g : ι → ℝ}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) (hg : Monotone g)
    (hg_rc : IsRightContinuous g) (hfg : ∀ u v, u ≤ v → ‖f v - f u‖ ≤ g v - g u) (t : ι) :
    (stieltjesMeasureIic f t).variation ≤ (stieltjesMeasureOfMono g).restrict (Iic t) := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
  have hfin : (stieltjesMeasureOfMono g).restrict (Iic t) E ≠ ∞ := measure_ne_top _ E
  rw [← ENNReal.ofReal_toReal hfin, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (NormedSpace.norm_le_dual_bound ℝ _ ENNReal.toReal_nonneg
    fun φ ↦ ?_)
  have hφf : LocallyBoundedVariationOn (fun s ↦ φ (f s)) univ :=
    φ.lipschitzWith.comp_locallyBoundedVariationOn hf
  have hφf_rc : IsRightContinuous (fun s ↦ φ (f s)) := fun s ↦
    φ.continuous.continuousAt.comp_continuousWithinAt (hf_rc s)
  have hg' : Monotone fun s ↦ ‖φ‖ * g s := hg.const_mul (norm_nonneg _)
  have hg'_rc : IsRightContinuous fun s ↦ ‖φ‖ * g s := fun s ↦
    (continuous_const_mul _).continuousAt.comp_continuousWithinAt (hg_rc s)
  have hφ (u v : ι) (huv : u ≤ v) : |φ (f v) - φ (f u)| ≤ ‖φ‖ * (g v - g u) := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hfg u v huv) (norm_nonneg _))
  have hmono₁ : Monotone ((fun s ↦ ‖φ‖ * g s) + fun s ↦ φ (f s)) := fun u v huv ↦ by
    have := (abs_le.1 (hφ u v huv)).1
    simp only [Pi.add_apply]
    nlinarith
  have hmono₂ : Monotone ((fun s ↦ ‖φ‖ * g s) + -fun s ↦ φ (f s)) := fun u v huv ↦ by
    have := (abs_le.1 (hφ u v huv)).2
    simp only [Pi.add_apply, Pi.neg_apply]
    nlinarith
  have h := eNorm_stieltjesMeasureIic_apply_le hφf hφf_rc hg' hg'_rc hmono₁ hmono₂ t hE
  rw [stieltjesMeasureIic_comp_strongDual hf hf_rc φ t, VectorMeasure.mapRange_apply,
    stieltjesMeasureOfMono_const_mul_of_nonneg hg hg_rc (norm_nonneg _), Measure.restrict_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), toReal_eNorm] at h'
  simpa [mul_comm] using h'

end Monotone

section Truncation

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

/-- **The integrals of the truncations converge for the quadratic variation**: for a process `V`
integrable for a decomposition of `X`, `[∫ B (V 1_{‖V‖ ≤ n}, dX) - ∫ B (V, dX)]_t → 0` in
probability. -/
theorem IsSemimartingale.tendstoInMeasure_semimartQuadVariation_truncation
    (hX : IsSemimartingale X 𝓕 P) (hV : IsDecompositionIntegrable V X 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n : ℕ ↦ semimartQuadVariation
      (((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X)) 𝓕 P t)
      atTop 0 := by
  classical
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  set T : ℕ → ι → Ω → E := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  have hT_pred (n : ℕ) : IsStronglyPredictable 𝓕 (T n) := hV_pred.ite_norm_le n
  have hW_pred (n : ℕ) : IsStronglyPredictable 𝓕 (T n - V) := (hT_pred n).sub hV_pred
  have hT_le (n : ℕ) (s : ι) (ω : Ω) : ‖T n s ω‖ ≤ ‖V s ω‖ := norm_ite_norm_le_self
  have hW_le (n : ℕ) (s : ι) (ω : Ω) : ‖(T n - V) s ω‖ ≤ ‖V s ω‖ := by
    simp only [Pi.sub_apply, hT_def]
    split_ifs <;> simp
  have hW_lim (s : ι) (ω : Ω) : Tendsto (fun n : ℕ ↦ (T n - V) s ω) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V s ω‖⌉₊] with n hn
    simp only [Pi.sub_apply, hT_def, (Nat.le_ceil _).trans (Nat.cast_le.2 hn), ↓reduceIte,
      sub_self]
  -- a null set outside of which `V` is integrable against `N`, and a control process of `N`
  have hVN' := hN.ae_lintegral_predQuadVariation_add_jumpSqSumReal_ne_top hN_cadlag hV_pred hVN
  obtain ⟨S, hS_sub, -, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hVN')
  have h_good (ω : Ω) (hω : ω ∉ S) := not_not.1 fun h ↦ hω (hS_sub h)
  have hC := hN.isControlProcess_ite (B := B) hN_ad hN_cadlag hS0
  set C : ι → Ω → ℝ := fun t ω ↦ if ω ∈ S then 1 else martingaleControl B N P 𝓕 t ω with hC_def
  have hlint_le {U : ι → Ω → E} (hU : ∀ s ω, ‖U s ω‖ ≤ ‖V s ω‖) (ω : Ω) (t : ι)
      {μ : Measure ι} : ∫⁻ s in Ioc ⊥ t, ‖U s ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂μ :=
    lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 (hU s ω)) 2
  have hdom {U : ι → Ω → E} (hU_pred : IsStronglyPredictable 𝓕 U)
      (hU : ∀ s ω, ‖U s ω‖ ≤ ‖V s ω‖) : IsControlIntegrable 𝓕 C U :=
    isControlIntegrable_ite hU_pred fun ω hω t ↦
      ne_top_of_le_ne_top (h_good ω hω t) (hlint_le hU ω t)
  -- the integrals through the decomposition
  have hUA {U : ι → Ω → E} (hU_pred : IsStronglyPredictable 𝓕 U)
      (hU : ∀ s ω, ‖U s ω‖ ≤ ‖V s ω‖) : StieltjesIntegrable U A :=
    hVA.of_norm_le hA hU_pred.isStronglyProgressive 1 fun s ω ↦ by rw [one_mul]; exact hU s ω
  have hint {U : ι → Ω → E} (hU_pred : IsStronglyPredictable 𝓕 U)
      (hU : ∀ s ω, ‖U s ω‖ ≤ ‖V s ω‖) :
      ∀ᵐ ω ∂P, ∀ s, (U ●[B; 𝓕, P] X) s ω
        = stochIntegral B U N 𝓕 P s ω + stieltjesIntegralProcess B U A s ω := by
    have hUN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖U s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞ :=
      hVN.mono fun ω h t ↦ ne_top_of_le_ne_top (h t) (hlint_le hU ω t)
    have hUd : IsDecompositionIntegrable U X 𝓕 P :=
      ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hU_pred, hUN, hUA hU_pred hU⟩
    filter_upwards [(hX.isSemimartIntegrable_of_isDecompositionIntegrable (B := B) hUd).2,
      hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA
        hU_pred hUN (hUA hU_pred hU)] with ω h₁ h₂ s
    rw [h₁ s, h₂ s]
  -- the parts with finite variation
  have hWA (n : ℕ) := hUA (hW_pred n) (hW_le n)
  have hF_fv (n : ℕ) : HasFiniteVariation (stieltjesIntegralProcess B (T n - V) A) :=
    hasFiniteVariation_stieltjesIntegralProcess hA (hWA n)
  have hF (n : ℕ) : IsSemimartingale (stieltjesIntegralProcess B (T n - V) A) 𝓕 P :=
    (hF_fv n).isSemimartingale (stronglyAdapted_stieltjesIntegralProcess hA_ad hA
      (hW_pred n).isStronglyProgressive (hWA n))
  have hD (n : ℕ) : IsSemimartingale ((T n ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X)) 𝓕 P :=
    isSemimartingale_semimartIntegral.sub isSemimartingale_semimartIntegral
  have hS (n : ℕ) := (hD n).sub (hF n)
  have hS_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ s,
      ((T n ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X) - stieltjesIntegralProcess B (T n - V) A) s ω
        = stochIntegral B (T n - V) N 𝓕 P s ω := by
    filter_upwards [hint (hT_pred n) (hT_le n), hint hV_pred fun _ _ ↦ le_rfl,
      _root_.ProbabilityTheory.stochIntegral_sub (fun ω ↦ (hN_cadlag ω).isRightContinuous)
        (fun s ↦ (hN_ad s).mono (𝓕.le s)) hC (hdom (hT_pred n) (hT_le n))
        (hdom hV_pred fun _ _ ↦ le_rfl)] with ω h₁ h₂ h₃ s
    have h₄ := stieltjesIntegral_sub (B := B) (f := (A · ω)) (t := s)
      (hUA (hT_pred n) (hT_le n) ω s) (hVA ω s)
    simp only [Pi.sub_apply, h₁ s, h₂ s, h₃ s, stieltjesIntegralProcess_apply]
    rw [show (fun x ↦ T n x ω - V x ω) = (fun x ↦ T n x ω) - (fun x ↦ V x ω) from rfl, h₄]
    abel
  -- the quadratic variations of the parts with finite variation vanish
  have hVar (ω : Ω) : Tendsto (fun n : ℕ ↦
      eVariationOn (stieltjesIntegralProcess B (T n - V) A · ω) (Iic t)) atTop (𝓝 0) := by
    have h_dct := tendsto_lintegral_of_dominated_convergence
      (μ := ((stieltjesMeasureIic (A · ω) t).variation).restrict (Ioc ⊥ t)) (f := fun _ ↦ 0)
      (F := fun n s ↦ ‖(T n - V) s ω‖ₑ) (fun s ↦ ‖V s ω‖ₑ)
      (fun n ↦ ((hW_pred n).stronglyMeasurable_apply_right ω).eNorm)
      (fun n ↦ ae_of_all _ fun s ↦ eNorm_le_iff_norm_le.2 (hW_le n s ω))
      ((setLIntegral_le_lintegral _ _).trans_lt (hVA ω t).hasFiniteIntegral).ne
      (ae_of_all _ fun s ↦ by
        simpa [Function.comp_def] using (continuous_eNorm.tendsto 0).comp (hW_lim s ω))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ ‖B‖ₑ * ∫⁻ s in Ioc ⊥ t, ‖(T n - V) s ω‖ₑ
        ∂(stieltjesMeasureIic (A · ω) t).variation) ?_ (fun _ ↦ zero_le) fun n ↦ ?_
    · simpa using ENNReal.Tendsto.const_mul h_dct (Or.inr eNorm_ne_top)
    · rw [← Icc_bot]
      exact eVariationOn_stieltjesIntegralProcess_Icc_le hA (hWA n) ω ⊥ t
  have hF_lim : TendstoInMeasure P (fun n : ℕ ↦
      semimartQuadVariation (stieltjesIntegralProcess B (T n - V) A) 𝓕 P t) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (((hF n).stronglyAdapted_semimartQuadVariation
      t).mono (𝓕.le t)).aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.2 fun n ↦ (hF_fv n).ae_ofReal_semimartQuadVariation_le (hF n) t,
      ae_all_iff.2 fun n ↦ (hF n).ae_semimartQuadVariation_nonneg] with ω h₁ h₂
    have h₃ : Tendsto (fun n ↦ ENNReal.ofReal
        (semimartQuadVariation (stieltjesIntegralProcess B (T n - V) A) 𝓕 P t ω)) atTop (𝓝 0) := by
      have h₄ := ENNReal.Tendsto.pow (n := 2) (hVar ω)
      rw [zero_pow two_ne_zero] at h₄
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₄ (fun _ ↦ zero_le) h₁
    have h₅ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₃
    rw [ENNReal.toReal_zero] at h₅
    exact h₅.congr fun n ↦ ENNReal.toReal_ofReal (h₂ n t)
  -- the quadratic variations of the martingale parts vanish, by the Lenglart bound
  set Cn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (C t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖(T n - V) s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (C · ω)) with hCn_def
  have hCn_meas (n : ℕ) : Measurable (Cn n) :=
    ((hC.adapted t).ennreal_ofReal.mul (measurable_lintegral_Ioc_stieltjesMeasureOfMono
      hC.adapted hC.monotone hC.isRightContinuous (hW_pred n).isStronglyProgressive t)).mono
      (𝓕.le t) le_rfl
  have hCn (ω : Ω) : Tendsto (Cn · ω) atTop (𝓝 0) := by
    have h_dct := tendsto_lintegral_of_dominated_convergence
      (μ := (stieltjesMeasureOfMono (C · ω)).restrict (Ioc ⊥ t)) (f := fun _ ↦ 0)
      (F := fun n s ↦ ‖(T n - V) s ω‖ₑ ^ 2) (fun s ↦ ‖V s ω‖ₑ ^ 2)
      (fun n ↦ ((hW_pred n).stronglyMeasurable_apply_right ω).eNorm.pow_const 2)
      (fun n ↦ ae_of_all _ fun s ↦ pow_le_pow_left₀ zero_le
        (eNorm_le_iff_norm_le.2 (hW_le n s ω)) 2)
      ((hdom hV_pred fun _ _ ↦ le_rfl).lintegral_ne_top ω t)
      (ae_of_all _ fun s ↦ by
        simpa [Function.comp_def] using ((ENNReal.continuous_pow 2).tendsto _).comp
          ((continuous_eNorm.tendsto 0).comp (hW_lim s ω)))
    simpa [hCn_def] using ENNReal.Tendsto.const_mul h_dct (Or.inr ENNReal.ofReal_ne_top)
  have hQ (n : ℕ) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :=
    (hS n).measure_le_semimartQuadVariation_le hN_cadlag (fun s ↦ (hN_ad s).mono (𝓕.le s)) hC
      (hdom (hW_pred n) (hW_le n)) (hS_eq n) t hε hε_top η
  have hS_lim : TendstoInMeasure P (fun n : ℕ ↦ semimartQuadVariation
      ((T n ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X) - stieltjesIntegralProcess B (T n - V) A) 𝓕 P t)
      atTop 0 := by
    rw [tendstoInMeasure_iff_eNorm]
    intro ε hε hε_top
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    have hx := tendsto_of_forall_le_mul_add_measure (μ := P)
      (x := fun n ↦ P {ω | ε / 2 + ε / 2 ≤ ENNReal.ofReal (semimartQuadVariation
        ((T n ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X) - stieltjesIntegralProcess B (T n - V) A)
          𝓕 P t ω)})
      (ENNReal.div_ne_top (measure_ne_top P univ) hε2) (C := Cn)
      (fun n η ↦ (hQ n hε2 (ENNReal.div_ne_top hε_top two_ne_zero) η).trans_eq
        (by rw [mul_div_assoc, mul_comm η])) hCn_meas (ae_of_all _ hCn)
    rw [ENNReal.add_halves] at hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ ↦ zero_le)
      fun n ↦ measure_mono_ae ?_
    filter_upwards [(hS n).ae_semimartQuadVariation_nonneg] with ω hω h
    simp only [Pi.zero_apply, sub_zero] at h ⊢
    rwa [Real.eNorm_of_nonneg (hω t)] at h
  -- conclusion
  have hφ : Continuous fun p : ℝ × ℝ ↦ 2 * p.1 + 2 * p.2 :=
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  have he := hS_lim.comp₂ hF_lim
    (fun n ↦ (((hS n).stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable)
    (fun n ↦ (((hF n).stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable)
    (h := fun x y ↦ 2 * x + 2 * y) hφ
  refine tendstoInMeasure_zero_of_abs_le (he.congr_right (ae_of_all _ fun ω ↦ by simp))
    fun n ↦ ?_
  filter_upwards [(hS n).ae_semimartQuadVariation_add_le (hF n) t,
    (hD n).ae_semimartQuadVariation_nonneg] with ω h₁ h₂
  rw [sub_add_cancel] at h₁
  rw [abs_of_nonneg (h₂ t)]
  exact h₁

/-- **The quadratic variations of the integrals of the truncations converge**: for a process `V`
integrable for a decomposition of `X`, `[∫ B (V 1_{‖V‖ ≤ n}, dX)]_t → [∫ B (V, dX)]_t` in
probability. -/
theorem IsSemimartingale.tendstoInMeasure_semimartQuadVariation_semimartIntegral_truncation
    (hX : IsSemimartingale X 𝓕 P) (hV : IsDecompositionIntegrable V X 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n : ℕ ↦ semimartQuadVariation
      ((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X) 𝓕 P t) atTop
      (semimartQuadVariation (V ●[B; 𝓕, P] X) 𝓕 P t) := by
  have hIs (U : ι → Ω → E) : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have h := hX.tendstoInMeasure_semimartQuadVariation_truncation (B := B) hV t
  simpa only [semimartCovariation_self] using
    (hIs V).tendstoInMeasure_semimartCovariation_of_tendstoInMeasure (fun n ↦ hIs _) (hIs V)
      (fun n ↦ hIs _) h h

end Truncation

section Real

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

/-- **The quadratic variation of the integral of a real process `V ∈ L(X)`**:
`[∫ V dX]_t = ∫_{(⊥, t]} V² d[X]` almost surely. In particular `∫_{(⊥, t]} V² d[X] < ∞` almost
surely. The identity holds for the bounded truncations of `V`, whose integrals converge for the
quadratic variation; the right-hand sides converge by the monotone convergence theorem. -/
theorem IsSemimartingale.ae_ofReal_semimartQuadVariation_semimartIntegral
    (hX : IsSemimartingale X 𝓕 P) {V : ι → Ω → ℝ}
    (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (semimartQuadVariation (V ●[𝓕, P] X) 𝓕 P t ω)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (V s ω ^ 2)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)) := by
  have hVd := hX.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hV
  have hV_pred := hV.isStronglyPredictable
  set T : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  have hT_pred (n : ℕ) : IsStronglyPredictable 𝓕 (T n) := hV_pred.ite_norm_le n
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  obtain ⟨ns, hns_mono, hns⟩ :=
    (hX.tendstoInMeasure_semimartQuadVariation_semimartIntegral_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hVd t).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun n ↦
      hX.ae_semimartCovariation_semimartIntegral_semimartIntegral_of_bddAbove hX (hT_pred n)
        (hT_bdd n) (hT_pred n) (hT_bdd n),
    hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation]
    with ω h₁ h₂ hmono hcadlag
  set μ := stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω) with hμ_def
  have hfin : IsFiniteMeasure (μ.restrict (Ioc ⊥ t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  -- the identity for the truncations
  have h_eq (n : ℕ) : ENNReal.ofReal (semimartQuadVariation (T n ●[𝓕, P] X) 𝓕 P t ω)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (T n s ω ^ 2) ∂μ := by
    rw [← semimartCovariation_self, h₂ n t, semimartCovariation_self,
      stieltjesIntegral_mul_eq_setIntegral_of_monotone hmono hcadlag.isRightContinuous]
    simp_rw [← sq]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun s ↦ sq_nonneg _)
    refine Integrable.of_bound
      ((((hT_pred n).stronglyMeasurable_apply_right ω).pow 2).aestronglyMeasurable) ((n : ℝ) ^ 2)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ite_norm_le_le n.cast_nonneg) 2
  -- monotone convergence
  have h_mono : Tendsto (fun n ↦ ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (T n s ω ^ 2) ∂μ) atTop
      (𝓝 (∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (V s ω ^ 2) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) (ae_of_all _ fun s ↦ ?_)
      (ae_of_all _ fun s ↦ ?_)
    · exact ((((hT_pred n).stronglyMeasurable_apply_right ω).measurable.pow_const
        2).ennreal_ofReal).aemeasurable
    · intro n m hnm
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hT_def]
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd (h₁.trans (Nat.cast_le.2 hnm)) h₂
      · rw [zero_pow two_ne_zero]
        exact sq_nonneg _
      · exact le_rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖V s ω‖⌉₊] with n hn
      simp only [hT_def, (Nat.le_ceil _).trans (Nat.cast_le.2 hn), ↓reduceIte]
  refine tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto _).comp h₁) ?_
  exact (h_mono.comp hns_mono.tendsto_atTop).congr fun k ↦ (h_eq (ns k)).symm

/-- **The covariation of the integrals of two real processes against two semimartingales**
(Protter, II.29): for `V ∈ L(X)` and `W ∈ L(Y)`, almost surely, `V W` is integrable against
`|d[X, Y]|` on `(⊥, t]` and `[∫ V dX, ∫ W dY]_t = ∫_{(⊥, t]} V W d[X, Y]`. The integrability
follows from the Kunita–Watanabe inequality
`∫ |V W| |d[X, Y]| ≤ (∫ V² d[X])^{1/2} (∫ W² d[Y])^{1/2}`. The identity holds for the bounded
truncations
(`IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral_of_bddAbove`), whose
integrals converge for the covariation; it passes to the limit by dominated convergence. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P)
    {V W : ι → Ω → ℝ} (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P)
    (hW : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W Y 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, (stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).Integrable
        (fun s ↦ V s ω * W s ω) ∧
      semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] Y) 𝓕 P t ω
        = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ V s ω * W s ω)
            (semimartCovariation X Y 𝓕 P · ω) t := by
  have hV_pred := hV.isStronglyPredictable
  have hW_pred := hW.isStronglyPredictable
  have hIs (U : ι → Ω → ℝ) (Z : ι → Ω → F) : IsSemimartingale (U ●[𝓕, P] Z) 𝓕 P :=
    isSemimartingale_semimartIntegral
  set T : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖W s ω‖ ≤ n then W s ω else 0 with hS_def
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  have hS_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖S n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  -- the covariations of the integrals of the truncations converge
  obtain ⟨ns, hns_mono, hns⟩ := ((hIs V X).tendstoInMeasure_semimartCovariation_of_tendstoInMeasure
    (fun n ↦ hIs (T n) X) (hIs W Y) (fun n ↦ hIs (S n) Y)
    (hX.tendstoInMeasure_semimartQuadVariation_truncation
      (hX.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hV) t)
    (hY.tendstoInMeasure_semimartQuadVariation_truncation
      (hY.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hW) t)).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun n : ℕ ↦
      hX.ae_semimartCovariation_semimartIntegral_semimartIntegral_of_bddAbove hY
        (hV_pred.ite_norm_le n) (hT_bdd n) (hW_pred.ite_norm_le n) (hS_bdd n),
    hX.ae_ofReal_semimartQuadVariation_semimartIntegral hV t,
    hY.ae_ofReal_semimartQuadVariation_semimartIntegral hW t,
    hX.ae_semimartCovariation_sub_sq_le hY, hX.ae_locallyBoundedVariationOn_semimartCovariation hY,
    hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation,
    hY.ae_monotone_semimartQuadVariation, hY.ae_isCadlag_semimartQuadVariation]
    with ω h_lim h_eq hV2 hW2 hKW ⟨hrc, hbv⟩ hmX hcX hmY hcY
  have hVm : StronglyMeasurable (V · ω) := hV_pred.stronglyMeasurable_apply_right ω
  have hWm : StronglyMeasurable (W · ω) := hW_pred.stronglyMeasurable_apply_right ω
  -- the integrability of `V W` against `|d[X, Y]|`, by the Kunita–Watanabe inequality
  have hfin {U A : ι → ℝ} {c : ℝ} (hU : ENNReal.ofReal c
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (U s ^ 2) ∂(stieltjesMeasureOfMono A)) :
      (∫⁻ s in Iic t, ‖U s‖ₑ ^ 2 ∂(stieltjesMeasureOfMono A)) ^ (1 / 2 : ℝ) < ∞ := by
    refine (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_of_lt ?_)).lt_top
    simp_rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [setLIntegral_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t), ← hU]
    exact ENNReal.ofReal_lt_top
  have hKW' := lintegral_mul_variation_stieltjesMeasureIic_le
    (f := ⟨_, hmX, fun s ↦ continuousWithinAt_Ioi_iff_Ici.1 (hcX.isRightContinuous s)⟩)
    (h := ⟨_, hmY, fun s ↦ continuousWithinAt_Ioi_iff_Ici.1 (hcY.isRightContinuous s)⟩)
    hbv hrc hKW t hVm.measurable.eNorm hWm.measurable.eNorm
  rw [← stieltjesMeasureOfMono_eq hmX hcX.isRightContinuous,
    ← stieltjesMeasureOfMono_eq hmY hcY.isRightContinuous] at hKW'
  have hint : (stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).Integrable
      (fun s ↦ V s ω * W s ω) :=
    ⟨(hVm.mul hWm).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, eNorm_mul] using
        hKW'.trans_lt (ENNReal.mul_lt_top (hfin hV2) (hfin hW2))⟩
  refine ⟨hint, tendsto_nhds_unique h_lim ?_⟩
  -- dominated convergence for the truncations
  have h_dct := tendsto_stieltjesIntegral_of_dominated_convergence
    (B := ContinuousLinearMap.mul ℝ ℝ) hbv hrc (V := fun n s ↦ T n s ω * S n s ω)
    (v := fun s ↦ V s ω * W s ω) (fun s ↦ ‖V s ω * W s ω‖)
    (fun n ↦ (((hV_pred.ite_norm_le n).stronglyMeasurable_apply_right ω).mul
      ((hW_pred.ite_norm_le n).stronglyMeasurable_apply_right ω)).aestronglyMeasurable)
    hint.norm (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
  · exact (h_dct.comp hns_mono.tendsto_atTop).congr fun k ↦ (h_eq (ns k) t).symm
  · rw [norm_mul, norm_mul]
    exact mul_le_mul norm_ite_norm_le_self norm_ite_norm_le_self (norm_nonneg _) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈max ‖V s ω‖ ‖W s ω‖⌉₊] with n hn
    have h₁ : ‖V s ω‖ ≤ n := (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    have h₂ : ‖W s ω‖ ≤ n := (le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    simp only [hT_def, hS_def, h₁, h₂, ↓reduceIte]

/-- **The covariation of an integral with a semimartingale** (Protter, II.29), for a real process
`V ∈ L(X)` and any semimartingale `Y`: almost surely, `V` is integrable against `|d[X, Y]|` on
`(⊥, t]` and `[∫ V dX, Y]_t = ∫_{(⊥, t]} V d[X, Y]`. It is the case `W = 1` of
`IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral`, since
`1 ● Y = Y - Y_⊥` has the same covariations as `Y`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_left_of_isSemimartIntegrable
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P)
    {V : ι → Ω → ℝ} (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P)
    (t : ι) :
    ∀ᵐ ω ∂P, (stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).Integrable (V · ω) ∧
      semimartCovariation (V ●[𝓕, P] X) Y 𝓕 P t ω
        = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (V · ω)
            (semimartCovariation X Y 𝓕 P · ω) t := by
  have hI : IsSemimartingale (V ●[𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  have h₁ := hY.isSemimartIntegrable_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (isStronglyPredictable_const 𝓕 (1 : ℝ)) fun ω t ↦ ⟨1, by simp [upperBounds]⟩
  have h_incr : ∀ᵐ ω ∂P, ∀ t, ((fun _ _ ↦ (1 : ℝ)) ●[𝓕, P] Y) t ω
      - ((fun _ _ ↦ (1 : ℝ)) ●[𝓕, P] Y) ⊥ ω = Y t ω - Y ⊥ ω := by
    filter_upwards [hY.ae_semimartIntegral_lsmul_one] with ω h t
    rw [h, h, sub_self, sub_zero]
  filter_upwards [hX.ae_semimartCovariation_semimartIntegral_semimartIntegral hY hV h₁ t,
    hY.semimartCovariation_ae_eq_of_ae_sub_bot_eq isSemimartingale_semimartIntegral hI h_incr t]
    with ω h h'
  simp only [mul_one] at h
  rwa [semimartCovariation_comm (X := V ●[𝓕, P] X), ← h',
    semimartCovariation_comm (Y := V ●[𝓕, P] X)]

end Real

section DecompositionBracket

variable {ι Ω E E' F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {B' : E' →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

omit [NormedSpace ℝ E] [CompleteSpace G] in
/-- The norm of a process in the decomposition class is in the decomposition class. -/
lemma IsDecompositionIntegrable.norm {V : ι → Ω → E} (hV : IsDecompositionIntegrable V X 𝓕 P) :
    IsDecompositionIntegrable (fun t ω ↦ ‖V t ω‖) X 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  refine ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred.norm, ?_, ?_⟩
  · simpa only [eNorm_norm] using hVN
  · exact hVA.of_norm_le hA (show IsStronglyPredictable 𝓕 (fun t ω ↦ ‖V t ω‖) from
      hV_pred.norm).isStronglyProgressive 1 fun s ω ↦ by simp

omit [CompleteSpace G] in
/-- **The variation of the tensor quadratic variation is dominated by the quadratic variation**:
almost surely, `|d[[X]]| ≤ d[X]` on `(⊥, t]`. -/
theorem IsSemimartingale.ae_variation_stieltjesMeasureIic_semimartTraceQuadVariation_le
    (hX : IsSemimartingale X 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, (stieltjesMeasureIic (semimartTraceQuadVariation X 𝓕 P · ω) t).variation
      ≤ (stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)).restrict (Iic t) := by
  filter_upwards [hX.ae_tendsto_semimartTraceQuadVariation,
    hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation,
    hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation]
    with ω h ⟨hrc, hbv⟩ hmono hcadlag
  exact variation_stieltjesMeasureIic_le_of_norm_sub_le hbv hrc hmono hcadlag.isRightContinuous
    (fun u v huv ↦ h.2.1 u v huv) t

-- TODO: unused
/-- **The covariation of two integrals, for integrands in the decomposition class**: for processes
`V` and `V'` integrable for a decomposition of `X`,
`[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} ⟨β(V, V'), d[[X]]⟩` almost surely, where `β(v, v')`
is the bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫`. The identity holds for the truncations, whose
integrals converge for the covariation; the right-hand sides converge by dominated convergence,
since `|d[[X]]| ≤ d[X]` and `‖V‖² + ‖V'‖²` is integrable against `d[X]`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_of_isDecompositionIntegrable
    (hX : IsSemimartingale X 𝓕 P) {V : ι → Ω → E} (hV : IsDecompositionIntegrable V X 𝓕 P)
    {V' : ι → Ω → E'} (hV' : IsDecompositionIntegrable V' X 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω)) (B' (V' s ω))))
          (semimartTraceQuadVariation X 𝓕 P · ω) t := by
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : E × E' → BilinFormSpace F, Φ = fun p ↦ BilinFormSpace.of F
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := ⟨_, rfl⟩
  have hΦ : Continuous Φ := by
    rw [hΦ_def]
    exact continuous_bilinFormSpace₂_of_bilinearComp
  have hΦ_le (v : E) (v' : E') : ‖Φ (v, v')‖ ≤ ‖B‖ * ‖v‖ * (‖B'‖ * ‖v'‖) := by
    rw [hΦ_def]
    exact norm_bilinFormSpace₂_of_bilinearComp_le le_rfl le_rfl
  have hV_pred := hV.isStronglyPredictable
  have hV'_pred := hV'.isStronglyPredictable
  have hIs (U : ι → Ω → E) : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hIs' (U : ι → Ω → E') : IsSemimartingale (U ●[B'; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  set T : ℕ → ι → Ω → E := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  set T' : ℕ → ι → Ω → E' := fun n s ω ↦ if ‖V' s ω‖ ≤ n then V' s ω else 0 with hT'_def
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  have hT'_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T' n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  -- the covariations of the integrals of the truncations converge
  obtain ⟨ns, hns_mono, hns⟩ := ((hIs V).tendstoInMeasure_semimartCovariation_of_tendstoInMeasure
    (fun n ↦ hIs (T n)) (hIs' V') (fun n ↦ hIs' (T' n))
    (hX.tendstoInMeasure_semimartQuadVariation_truncation hV t)
    (hX.tendstoInMeasure_semimartQuadVariation_truncation hV' t)).exists_seq_tendsto_ae
  -- the identity for the truncations
  have h_eq (n : ℕ) : ∀ᵐ ω ∂P, semimartCovariation (T n ●[B; 𝓕, P] X) (T' n ●[B'; 𝓕, P] X) 𝓕 P
      t ω = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Φ (T n s ω, T' n s ω))
        (semimartTraceQuadVariation X 𝓕 P · ω) t := by
    have h := hX.ae_semimartCovariation_semimartIntegral (B := B) (B' := B')
      (hV_pred.ite_norm_le n) (hT_bdd n) (hV'_pred.ite_norm_le n) (hT'_bdd n) t
    subst hΦ_def
    exact h
  -- the squares of the norms are integrable against `d[X]`
  have hVn := hX.ae_ofReal_semimartQuadVariation_semimartIntegral
    (hX.isSemimartIntegrable_of_isDecompositionIntegrable (B := ContinuousLinearMap.lsmul ℝ ℝ)
      hV.norm).1 t
  have hV'n := hX.ae_ofReal_semimartQuadVariation_semimartIntegral
    (hX.isSemimartIntegrable_of_isDecompositionIntegrable (B := ContinuousLinearMap.lsmul ℝ ℝ)
      hV'.norm).1 t
  have key : ∀ᵐ ω ∂P, semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Φ (V s ω, V' s ω))
        (semimartTraceQuadVariation X 𝓕 P · ω) t := by
    filter_upwards [hns, ae_all_iff.2 h_eq, hVn, hV'n,
      hX.ae_variation_stieltjesMeasureIic_semimartTraceQuadVariation_le t,
      hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
      with ω h_lim h_eq hV2 hV'2 hdom ⟨hrc, hbv⟩
    set μ := (stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)).restrict (Iic t)
      with hμ_def
    have hVm : StronglyMeasurable (V · ω) := hV_pred.stronglyMeasurable_apply_right ω
    have hV'm : StronglyMeasurable (V' · ω) := hV'_pred.stronglyMeasurable_apply_right ω
    have hsq {U : ι → ℝ} (hU : StronglyMeasurable U)
        (hU2 : ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (U s ^ 2)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)) ≠ ∞) :
        Integrable (fun s ↦ U s ^ 2) μ := by
      refine ⟨(hU.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ sq_nonneg _), hμ_def,
        setLIntegral_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t)]
      exact hU2.lt_top
    have hb : Integrable (fun s ↦ ‖B‖ * ‖B'‖ * (‖V s ω‖ ^ 2 + ‖V' s ω‖ ^ 2))
        (stieltjesMeasureIic (semimartTraceQuadVariation X 𝓕 P · ω) t).variation := by
      refine Integrable.mono_measure ?_ hdom
      refine ((hsq hVm.norm ?_).add (hsq hV'm.norm ?_)).const_mul _
      · rw [← hV2]
        exact ENNReal.ofReal_ne_top
      · rw [← hV'2]
        exact ENNReal.ofReal_ne_top
    have h_dct := tendsto_stieltjesIntegral_of_dominated_convergence
      (B := ContinuousLinearMap.apply ℝ ℝ) hbv hrc (V := fun n s ↦ Φ (T n s ω, T' n s ω))
      (v := fun s ↦ Φ (V s ω, V' s ω)) _
      (fun n ↦ (hΦ.comp_stronglyMeasurable
        (((hV_pred.ite_norm_le n).stronglyMeasurable_apply_right ω).prodMk
          ((hV'_pred.ite_norm_le n).stronglyMeasurable_apply_right ω))).aestronglyMeasurable)
      hb (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
    · exact tendsto_nhds_unique h_lim ((h_dct.comp hns_mono.tendsto_atTop).congr
        fun k ↦ (h_eq (ns k)).symm)
    · refine (hΦ_le _ _).trans ?_
      have h₁ : ‖T n s ω‖ ≤ ‖V s ω‖ := norm_ite_norm_le_self
      have h₂ : ‖T' n s ω‖ ≤ ‖V' s ω‖ := norm_ite_norm_le_self
      have h₃ : ‖V s ω‖ * ‖V' s ω‖ ≤ ‖V s ω‖ ^ 2 + ‖V' s ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖V s ω‖ - ‖V' s ω‖), norm_nonneg (V s ω), norm_nonneg (V' s ω)]
      calc ‖B‖ * ‖T n s ω‖ * (‖B'‖ * ‖T' n s ω‖)
          ≤ ‖B‖ * ‖V s ω‖ * (‖B'‖ * ‖V' s ω‖) := by gcongr
        _ = ‖B‖ * ‖B'‖ * (‖V s ω‖ * ‖V' s ω‖) := by ring
        _ ≤ ‖B‖ * ‖B'‖ * (‖V s ω‖ ^ 2 + ‖V' s ω‖ ^ 2) := by gcongr
    · refine (hΦ.tendsto _).comp (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ⌈max ‖V s ω‖ ‖V' s ω‖⌉₊] with n hn
      have h₁ : ‖V s ω‖ ≤ n := (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
      have h₂ : ‖V' s ω‖ ≤ n :=
        (le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
      simp only [hT_def, hT'_def, h₁, h₂, ↓reduceIte]
  subst hΦ_def
  exact key

end DecompositionBracket

end ProbabilityTheory
