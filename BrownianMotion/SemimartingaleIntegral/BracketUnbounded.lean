/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.ContinuousPart
public import BrownianMotion.SemimartingaleIntegral.Bracket
public import BrownianMotion.SemimartingaleIntegral.MeminHilbert

/-!
# The covariation of stochastic integrals of unbounded integrands

For a semimartingale `X` with values in a Hilbert space and a process `V` integrable for a
decomposition of `X` (`IsDecompositionIntegrable`), the integrals of the truncations
`V 1_{‖V‖ ≤ n}` converge to the integral of `V` for the quadratic variation:
`[∫ B (V 1_{‖V‖ ≤ n}, dX) - ∫ B (V, dX)]_t → 0` in probability. The covariation of the integrals
with any semimartingale converges accordingly, which extends the bracket identities of
`BrownianMotion.SemimartingaleIntegral.Bracket` from locally bounded integrands to `L(X)` for real
integrands (Mémin's theorem).

## Main statements

* `ProbabilityTheory.IsSemimartingale.ae_abs_semimartCovariation_le`: the Kunita–Watanabe
  inequality `|[Y, Z]_t| ≤ √[Y]_t √[Z]_t`.
* `ProbabilityTheory.IsSemimartingale.ae_semimartQuadVariation_add_le`:
  `[Y + Z]_t ≤ 2 [Y]_t + 2 [Z]_t`.
* `ProbabilityTheory.HasFiniteVariation.ae_ofReal_semimartQuadVariation_le`: the quadratic variation
  of a process with finite variation is at most the square of its variation.
* `ProbabilityTheory.IsSemimartingale.tendstoInMeasure_semimartQuadVariation_truncation`:
  `[∫ B (V 1_{‖V‖ ≤ n}, dX) - ∫ B (V, dX)]_t → 0` in probability for `V` in the decomposition class;
  the covariations with any semimartingale and the quadratic variations of the integrals of the
  truncations converge accordingly
  (`IsSemimartingale.tendstoInMeasure_semimartCovariation_truncation`,
  `IsSemimartingale.tendstoInMeasure_semimartQuadVariation_semimartIntegral_truncation`).
* `ProbabilityTheory.IsSemimartingale.ae_ofReal_semimartQuadVariation_semimartIntegral`: for a real
  `V ∈ L(X)`, `[∫ V dX]_t = ∫_{(⊥, t]} V² d[X]`, in particular `∫_{(⊥, t]} V² d[X] < ∞`.
* `IsSemimartingale.ae_semimartCovariation_semimartIntegral_of_isSemimartIntegrable`: for real
  `V, W ∈ L(X)`, `[∫ V dX, ∫ W dX]_t = ∫_{(⊥, t]} V W d[X]`.
* `IsSemimartingale.ae_semimartCovariation_semimartIntegral_left_of_isSemimartIntegrable`: for a
  real `V ∈ L(X)` and any semimartingale `Y`, `[∫ V dX, Y]_t = ∫_{(⊥, t]} V d[X, Y]`
  (Protter, II.29).
* `IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral`: for real `V ∈ L(X)`
  and `W ∈ L(Y)`, `[∫ V dX, ∫ W dY]_t = ∫_{(⊥, t]} V W d[X, Y]`.
* `IsSemimartingale.ae_semimartCovariation_semimartIntegral_of_isDecompositionIntegrable`: for
  vector integrands `V, V'` in the decomposition class and bilinear maps `B, B'`,
  `[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} ⟨β(V, V'), d[[X]]⟩`.
* `IsSemimartingale.ae_variation_stieltjesMeasureIic_semimartCovariation_le`: the Kunita–Watanabe
  inequality for measures, `|d[Y, Z]| ≤ 2^j d[Y] + 2^{-j} d[Z]` for every `j ∈ ℤ`; and
  `IsSemimartingale.ae_variation_stieltjesMeasureIic_semimartTraceQuadVariation_le`:
  `|d[[X]]| ≤ d[X]`.
* `lintegral_ofReal_abs_mul_le_of_forall_zpow`: a dyadic Cauchy–Schwarz bound, if
  `μ ≤ 2^j ν₁ + 2^{-j} ν₂` for every `j ∈ ℤ` then `∫ |v w| dμ ≤ 4 ∫ v² dν₁ + 4 ∫ w² dν₂`; with the
  Kunita–Watanabe inequality for measures, it bounds `∫ |V W| |d[X, Y]|`.

## Implementation notes

For a decomposition `X = X_⊥ + N + A` of the definition of the decomposition class and
`Wₙ = V 1_{‖V‖ ≤ n} - V`, the difference of the integrals is `∫ B (Wₙ, dN) + ∫ B (Wₙ, dA)`. The
quadratic variation of the first term vanishes in probability by the Lenglart bound
`IsSemimartingale.measure_le_semimartQuadVariation_le` for the control process of `N` of
`martingaleControl`, with respect to which `V` is integrable; the quadratic variation of the second
term is at most the square of its variation, at most `(‖B‖ ∫ ‖Wₙ‖ d|A|)²`, which vanishes by
dominated convergence.

The right-hand sides of the bracket identities converge by dominated convergence, with bounds
integrable against the variations of the Stieltjes measures of `[X, Y]` and `[[X]]`. These
variations are controlled by the domination lemmas `variation_stieltjesMeasureIic_le_of_monotone`
(if `g ± f` are nondecreasing then `|df| ≤ dg`) and
`variation_stieltjesMeasureIic_le_of_norm_sub_le` (its vector form, through the continuous linear
forms), and by a dyadic decomposition of the integrand
(`lintegral_ofReal_abs_mul_le_of_forall_zpow`).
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
  {Y Z : ι → Ω → H}

/-- **Kunita–Watanabe inequality**: almost surely, `|[Y, Z]_t| ≤ √[Y]_t √[Z]_t`. -/
theorem IsSemimartingale.ae_abs_semimartCovariation_le (hY : IsSemimartingale Y 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, |semimartCovariation Y Z 𝓕 P t ω|
      ≤ √(semimartQuadVariation Y 𝓕 P t ω) * √(semimartQuadVariation Z 𝓕 P t ω) := by
  have hm {Y' Z' : ι → Ω → H} (hY' : IsSemimartingale Y' 𝓕 P) (hZ' : IsSemimartingale Z' 𝓕 P)
      (n : ℕ) := aestronglyMeasurable_sum_inner_sub (P := P) (partitionIic n t)
    hY'.stronglyMeasurable hZ'.stronglyMeasurable
  have hQ := hY.tendstoInMeasure_sum_inner hY t
  have hR := hZ.tendstoInMeasure_sum_inner hZ t
  rw [semimartCovariation_self] at hQ hR
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have hQR := hQ.comp₂ hR (hm hY hY) (hm hZ hZ) (h := fun x y ↦ √x * √y) hφ
  have hS := hY.tendstoInMeasure_sum_inner hZ t
  have hSabs := hS.comp₂ hS (hm hY hZ) (hm hY hZ) (h := fun x _ ↦ |x|)
    (continuous_abs.comp continuous_fst)
  refine hSabs.ae_le_of_eventually_le hQR
    (fun n ↦ continuous_abs.comp_aestronglyMeasurable (hm hY hZ n))
    (fun n ↦ hφ.comp_aestronglyMeasurable ((hm hY hY n).prodMk (hm hZ hZ n)))
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
  have h := abs_sum_inner_sub_sum_inner_le (partitionIic n t)
    (a := fun d ↦ Y d ω - Y (leftStep (partitionIic n t) d) ω) (a' := fun _ ↦ 0)
    (c := fun d ↦ Z d ω - Z (leftStep (partitionIic n t) d) ω)
    (x := fun d ↦ Y d ω - Y (leftStep (partitionIic n t) d) ω) fun d _ ↦ (sub_zero _).symm
  simpa only [inner_zero_left, Finset.sum_const_zero, sub_zero] using h

/-- Almost surely, `[Y + Z]_t ≤ 2 [Y]_t + 2 [Z]_t`. -/
theorem IsSemimartingale.ae_semimartQuadVariation_add_le (hY : IsSemimartingale Y 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, semimartQuadVariation (Y + Z) 𝓕 P t ω
      ≤ 2 * semimartQuadVariation Y 𝓕 P t ω + 2 * semimartQuadVariation Z 𝓕 P t ω := by
  have hm {Y' Z' : ι → Ω → H} (hY' : IsSemimartingale Y' 𝓕 P) (hZ' : IsSemimartingale Z' 𝓕 P)
      (n : ℕ) := aestronglyMeasurable_sum_inner_sub (P := P) (partitionIic n t)
    hY'.stronglyMeasurable hZ'.stronglyMeasurable
  have hYZ := hY.add hZ
  have hQ := hYZ.tendstoInMeasure_sum_inner hYZ t
  have hQY := hY.tendstoInMeasure_sum_inner hY t
  have hQZ := hZ.tendstoInMeasure_sum_inner hZ t
  rw [semimartCovariation_self] at hQ hQY hQZ
  have hφ : Continuous fun p : ℝ × ℝ ↦ 2 * p.1 + 2 * p.2 :=
    (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  have hR := hQY.comp₂ hQZ (hm hY hY) (hm hZ hZ) (h := fun x y ↦ 2 * x + 2 * y) hφ
  refine hQ.ae_le_of_eventually_le hR (hm hYZ hYZ)
    (fun n ↦ hφ.comp_aestronglyMeasurable ((hm hY hY n).prodMk (hm hZ hZ n)))
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, real_inner_self_eq_norm_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [add_sub_add_comm]
  exact norm_add_sq_le _ _

/-- **The covariation is bilinear for scalar multiples**: almost surely,
`[a Y, b Z]_t = a b [Y, Z]_t` for all `t`. -/
theorem IsSemimartingale.ae_semimartCovariation_smul (hY : IsSemimartingale Y 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (a b : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, semimartCovariation (a • Y) (b • Z) 𝓕 P t ω
      = a * b * semimartCovariation Y Z 𝓕 P t ω := by
  have hY' := hY.const_smul a
  have hZ' := hZ.const_smul b
  refine indistinguishable_of_modification' ?_ ?_ fun t ↦ ?_
  · filter_upwards [hY'.ae_locallyBoundedVariationOn_semimartCovariation hZ'] with ω h using h.1
  · filter_upwards [hY.ae_locallyBoundedVariationOn_semimartCovariation hZ] with ω h
    exact fun s ↦ (continuous_const_mul (a * b)).continuousAt.comp_continuousWithinAt (h.1 s)
  · have h := (hY.tendstoInMeasure_sum_inner hZ t).comp₂ (hY.tendstoInMeasure_sum_inner hZ t)
      (fun n ↦ aestronglyMeasurable_sum_inner_sub (P := P) (partitionIic n t)
        hY.stronglyMeasurable hZ.stronglyMeasurable)
      (fun n ↦ aestronglyMeasurable_sum_inner_sub (P := P) (partitionIic n t)
        hY.stronglyMeasurable hZ.stronglyMeasurable)
      (h := fun x _ ↦ a * b * x) (continuous_const.mul continuous_fst)
    refine tendstoInMeasure_ae_unique (hY'.tendstoInMeasure_sum_inner hZ' t)
      (h.congr_left fun n ↦ ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_left, real_inner_smul_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring

/-- **The quadratic form of the brackets is nondecreasing**: almost surely,
`t ↦ a² [Y]_t + 2 a b [Y, Z]_t + b² [Z]_t` is nondecreasing, being `[a Y + b Z]`. -/
theorem IsSemimartingale.ae_monotone_quadVariation_add (hY : IsSemimartingale Y 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (a b : ℝ) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ a ^ 2 * semimartQuadVariation Y 𝓕 P t ω
      + 2 * (a * b) * semimartCovariation Y Z 𝓕 P t ω
      + b ^ 2 * semimartQuadVariation Z 𝓕 P t ω := by
  have hY' := hY.const_smul a
  have hZ' := hZ.const_smul b
  filter_upwards [(hY'.add hZ').ae_monotone_semimartQuadVariation,
    hY'.ae_semimartQuadVariation_add hZ',
    hY.ae_semimartCovariation_smul hY a a, hY.ae_semimartCovariation_smul hZ a b,
    hZ.ae_semimartCovariation_smul hZ b b] with ω hmono hadd h₁ h₂ h₃
  have h_eq (t : ι) : semimartQuadVariation (a • Y + b • Z) 𝓕 P t ω
      = a ^ 2 * semimartQuadVariation Y 𝓕 P t ω + 2 * (a * b) * semimartCovariation Y Z 𝓕 P t ω
        + b ^ 2 * semimartQuadVariation Z 𝓕 P t ω := by
    rw [hadd t, ← semimartCovariation_self (X := a • Y), ← semimartCovariation_self (X := b • Z),
      h₁ t, h₂ t, h₃ t, semimartCovariation_self, semimartCovariation_self]
    ring
  intro s u hsu
  have := hmono hsu
  simp only [h_eq] at this
  exact this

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

instance (g : ι → ℝ) (t : ι) :
    IsFiniteMeasure ((stieltjesMeasureOfMono g).restrict (Iic t)) :=
  isFiniteMeasure_restrict.2 (by rw [← Icc_bot]; exact measure_Icc_lt_top.ne)

/-- For an increasing right-continuous function `g`, the Stieltjes measure of `g` on `Iic t` is the
restriction to `Iic t` of the (positive) Stieltjes measure of `g`. -/
lemma stieltjesMeasureIic_eq_toSignedMeasure_of_monotone {g : ι → ℝ} (hg : Monotone g)
    (hg_rc : IsRightContinuous g) (t : ι) :
    stieltjesMeasureIic g t = ((stieltjesMeasureOfMono g).restrict (Iic t)).toSignedMeasure := by
  have hg_bv : LocallyBoundedVariationOn g univ := (hg.monotoneOn univ).locallyBoundedVariationOn
  refine VectorMeasure.ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [stieltjesMeasureIic_Ioc hg_bv hg_rc hab,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic, stieltjesMeasureOfMono_Ioc hg hg_rc]
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat, ENNReal.toReal_ofReal (sub_nonneg.2 (hg (le_min hab hat)))]
    · rw [min_eq_right hta, min_eq_right (hta.trans hab), sub_self,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (hg hta)), ENNReal.toReal_zero]
  · rw [stieltjesMeasureIic_botSet hg_bv hg_rc,
      Measure.toSignedMeasure_apply_measurable measurableSet_botSet, measureReal_def,
      Measure.restrict_apply measurableSet_botSet,
      measure_mono_null inter_subset_left stieltjesMeasureOfMono_botSet, ENNReal.toReal_zero]

/-- For an increasing right-continuous function `g`, the Stieltjes integral against `g` is the
integral against the (positive) Stieltjes measure of `g`. -/
lemma stieltjesIntegral_mul_eq_setIntegral_of_monotone {g : ι → ℝ} (hg : Monotone g)
    (hg_rc : IsRightContinuous g) (v : ι → ℝ) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) v g t
      = ∫ s in Ioc ⊥ t, v s ∂(stieltjesMeasureOfMono g) := by
  have hB : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  rw [hB, stieltjesIntegral, stieltjesMeasureIic_eq_toSignedMeasure_of_monotone hg hg_rc,
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Iic, min_self]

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

/-- **Domination of the variation of a Stieltjes measure**: if `g ± f` are nondecreasing for a
nondecreasing right-continuous `g`, then `|df| ≤ dg` on `(⊥, t]`. -/
lemma variation_stieltjesMeasureIic_le_of_monotone {f g : ι → ℝ}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) (hg : Monotone g)
    (hg_rc : IsRightContinuous g) (hgf : Monotone (g + f)) (hgf' : Monotone (g + -f)) (t : ι) :
    (stieltjesMeasureIic f t).variation ≤ (stieltjesMeasureOfMono g).restrict (Iic t) :=
  VectorMeasure.variation_le_of_forall_eNorm_le fun _ hE ↦
    eNorm_stieltjesMeasureIic_apply_le hf hf_rc hg hg_rc hgf hgf' t hE

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] in
/-- The dyadic shells `{2^{j-1} < |v| ≤ 2^j}`, `j ∈ ℤ`, are pairwise disjoint. -/
lemma pairwise_disjoint_dyadicShell {α : Type*} (v : α → ℝ) :
    Pairwise (Disjoint on fun j : ℤ ↦ {a | (2 : ℝ) ^ (j - 1) < |v a| ∧ |v a| ≤ 2 ^ j}) := by
  intro i j hij
  refine Set.disjoint_left.2 fun a ha hb ↦ hij ?_
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have : (2 : ℝ) ^ i ≤ 2 ^ (j - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd (ha.2.trans this) (not_le.2 hb.1)
  · exact heq
  · have : (2 : ℝ) ^ j ≤ 2 ^ (i - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd (hb.2.trans this) (not_le.2 ha.1)

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] in
/-- The dyadic shells `{2^{j-1} < |v| ≤ 2^j}`, `j ∈ ℤ`, cover `{v ≠ 0}`. -/
lemma exists_mem_dyadicShell {α : Type*} {v : α → ℝ} {a : α} (ha : v a ≠ 0) :
    ∃ j : ℤ, (2 : ℝ) ^ (j - 1) < |v a| ∧ |v a| ≤ 2 ^ j := by
  obtain ⟨n, hn⟩ := exists_mem_Ioc_zpow (abs_pos.2 ha) (one_lt_two : (1 : ℝ) < 2)
  exact ⟨n + 1, by simpa only [add_sub_cancel_right, mem_Ioc] using hn⟩

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] in
/-- **A dyadic Cauchy–Schwarz bound**: if `μ ≤ 2^j ν₁ + 2^{-j} ν₂` on measurable sets for every
`j ∈ ℤ`, then `∫ |v w| dμ ≤ 4 ∫ v² dν₁ + 4 ∫ w² dν₂`. On the set where `2^{j-1} < |v| ≤ 2^j` and
`2^{k-1} < |w| ≤ 2^k`, the bound is used with `j - k`. -/
lemma lintegral_ofReal_abs_mul_le_of_forall_zpow {α : Type*} {mα : MeasurableSpace α}
    {μ ν₁ ν₂ : Measure α} {v w : α → ℝ} (hv : Measurable v) (hw : Measurable w)
    (h : ∀ j : ℤ, ∀ E, MeasurableSet E →
      μ E ≤ ENNReal.ofReal (2 ^ j) * ν₁ E + ENNReal.ofReal (2 ^ (-j)) * ν₂ E) :
    ∫⁻ a, ENNReal.ofReal |v a * w a| ∂μ
      ≤ 4 * ∫⁻ a, ENNReal.ofReal (v a ^ 2) ∂ν₁ + 4 * ∫⁻ a, ENNReal.ofReal (w a ^ 2) ∂ν₂ := by
  set D : (α → ℝ) → ℤ → Set α := fun u j ↦ {a | (2 : ℝ) ^ (j - 1) < |u a| ∧ |u a| ≤ 2 ^ j}
    with hD_def
  set S : ℤ × ℤ → Set α := fun p ↦ D v p.1 ∩ D w p.2 with hS_def
  have hD_meas {u : α → ℝ} (hu : Measurable u) (j : ℤ) : MeasurableSet (D u j) :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hu)).inter
      (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)
  have hS_meas (p : ℤ × ℤ) : MeasurableSet (S p) := (hD_meas hv p.1).inter (hD_meas hw p.2)
  have hS_disj : Pairwise (Disjoint on S) := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
      exact ((pairwise_disjoint_dyadicShell w h2).mono inter_subset_right inter_subset_right)
    · exact ((pairwise_disjoint_dyadicShell v h1).mono inter_subset_left inter_subset_left)
  have hv2 : Measurable fun a ↦ 4 * ENNReal.ofReal (v a ^ 2) :=
    measurable_const.mul (hv.pow_const 2).ennreal_ofReal
  have hw2 : Measurable fun a ↦ 4 * ENNReal.ofReal (w a ^ 2) :=
    measurable_const.mul (hw.pow_const 2).ennreal_ofReal
  have h_sq {u : α → ℝ} {j : ℤ} {a : α} (ha : a ∈ D u j) :
      ENNReal.ofReal (2 ^ j * 2 ^ j) ≤ 4 * ENNReal.ofReal (u a ^ 2) := by
    have h2 : (2 : ℝ) ^ j = 2 ^ (j - 1) * 2 := by rw [← zpow_add_one₀ two_ne_zero, sub_add_cancel]
    have hpos : (0 : ℝ) < 2 ^ (j - 1) := zpow_pos two_pos _
    have h1 : (2 : ℝ) ^ (j - 1) < |u a| := ha.1
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h2, ← sq_abs (u a)]
    nlinarith
  have h_term (p : ℤ × ℤ) : ∫⁻ a in S p, ENNReal.ofReal |v a * w a| ∂μ
      ≤ ∫⁻ a in S p, 4 * ENNReal.ofReal (v a ^ 2) ∂ν₁
        + ∫⁻ a in S p, 4 * ENNReal.ofReal (w a ^ 2) ∂ν₂ := by
    obtain ⟨j, k⟩ := p
    have hj : (0 : ℝ) < 2 ^ j := zpow_pos two_pos _
    have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
    have e₁ : (2 : ℝ) ^ j * 2 ^ k * 2 ^ (j - k) = 2 ^ j * 2 ^ j := by
      rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_sub_cancel]
    have e₂ : (2 : ℝ) ^ j * 2 ^ k * 2 ^ (-(j - k)) = 2 ^ k * 2 ^ k := by
      rw [mul_comm ((2 : ℝ) ^ j), mul_assoc, ← zpow_add₀ two_ne_zero,
        show j + -(j - k) = k by ring]
    calc ∫⁻ a in S (j, k), ENNReal.ofReal |v a * w a| ∂μ
        ≤ ∫⁻ _ in S (j, k), ENNReal.ofReal (2 ^ j * 2 ^ k) ∂μ := by
          refine setLIntegral_mono measurable_const fun a ha ↦ ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul]
          exact mul_le_mul ha.1.2 ha.2.2 (abs_nonneg _) hj.le
      _ = ENNReal.ofReal (2 ^ j * 2 ^ k) * μ (S (j, k)) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 ^ j * 2 ^ k) * (ENNReal.ofReal (2 ^ (j - k)) * ν₁ (S (j, k))
          + ENNReal.ofReal (2 ^ (-(j - k))) * ν₂ (S (j, k))) := by
          gcongr
          exact h (j - k) _ (hS_meas _)
      _ = ENNReal.ofReal (2 ^ j * 2 ^ j) * ν₁ (S (j, k))
          + ENNReal.ofReal (2 ^ k * 2 ^ k) * ν₂ (S (j, k)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), e₁, e₂]
      _ ≤ ∫⁻ a in S (j, k), 4 * ENNReal.ofReal (v a ^ 2) ∂ν₁
          + ∫⁻ a in S (j, k), 4 * ENNReal.ofReal (w a ^ 2) ∂ν₂ := by
          refine add_le_add ?_ ?_
          · rw [← setLIntegral_const]
            exact setLIntegral_mono hv2 fun a ha ↦ h_sq ha.1
          · rw [← setLIntegral_const]
            exact setLIntegral_mono hw2 fun a ha ↦ h_sq ha.2
  calc ∫⁻ a, ENNReal.ofReal |v a * w a| ∂μ
      = ∫⁻ a in ⋃ p, S p, ENNReal.ofReal |v a * w a| ∂μ := by
        rw [← lintegral_indicator (MeasurableSet.iUnion hS_meas)]
        refine lintegral_congr fun a ↦ ?_
        by_cases ha : v a * w a = 0
        · classical
          rw [indicator_apply]
          split_ifs <;> simp [ha]
        · obtain ⟨j, hj⟩ := exists_mem_dyadicShell (left_ne_zero_of_mul ha)
          obtain ⟨k, hk⟩ := exists_mem_dyadicShell (right_ne_zero_of_mul ha)
          rw [indicator_of_mem (show a ∈ ⋃ p, S p from mem_iUnion.2 ⟨(j, k), hj, hk⟩)]
    _ = ∑' p, ∫⁻ a in S p, ENNReal.ofReal |v a * w a| ∂μ := lintegral_iUnion hS_meas hS_disj _
    _ ≤ ∑' p, (∫⁻ a in S p, 4 * ENNReal.ofReal (v a ^ 2) ∂ν₁
          + ∫⁻ a in S p, 4 * ENNReal.ofReal (w a ^ 2) ∂ν₂) := tsum_le_tsum h_term
    _ = ∫⁻ a in ⋃ p, S p, 4 * ENNReal.ofReal (v a ^ 2) ∂ν₁
          + ∫⁻ a in ⋃ p, S p, 4 * ENNReal.ofReal (w a ^ 2) ∂ν₂ := by
        rw [tsum_add, lintegral_iUnion hS_meas hS_disj, lintegral_iUnion hS_meas hS_disj]
    _ ≤ 4 * ∫⁻ a, ENNReal.ofReal (v a ^ 2) ∂ν₁ + 4 * ∫⁻ a, ENNReal.ofReal (w a ^ 2) ∂ν₂ := by
        refine add_le_add ?_ ?_
        · rw [← lintegral_const_mul _ (hv.pow_const 2).ennreal_ofReal]
          exact setLIntegral_le_lintegral _ _
        · rw [← lintegral_const_mul _ (hw.pow_const 2).ennreal_ofReal]
          exact setLIntegral_le_lintegral _ _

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

section KunitaWatanabe

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y Z : ι → Ω → H}

/-- **Kunita–Watanabe inequality for measures**: almost surely, for every `j ∈ ℤ`,
`|d[Y, Z]| ≤ 2^j d[Y] + 2^{-j} d[Z]` on `(⊥, t]`. The processes `2^{j/2} Y ± 2^{-j/2} Z` have
nondecreasing quadratic variations `2^j [Y] ± 2 [Y, Z] + 2^{-j} [Z]`. -/
theorem IsSemimartingale.ae_variation_stieltjesMeasureIic_semimartCovariation_le
    (hY : IsSemimartingale Y 𝓕 P) (hZ : IsSemimartingale Z 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, ∀ j : ℤ, ∀ E, MeasurableSet E →
      (stieltjesMeasureIic (semimartCovariation Y Z 𝓕 P · ω) t).variation E
        ≤ ENNReal.ofReal (2 ^ j)
            * (stieltjesMeasureOfMono (semimartQuadVariation Y 𝓕 P · ω)).restrict (Iic t) E
          + ENNReal.ofReal (2 ^ (-j))
            * (stieltjesMeasureOfMono (semimartQuadVariation Z 𝓕 P · ω)).restrict (Iic t) E := by
  filter_upwards [ae_all_iff.2 fun j : ℤ ↦
      hY.ae_monotone_quadVariation_add hZ (√((2 : ℝ) ^ j)) (1 / √((2 : ℝ) ^ j)),
    ae_all_iff.2 fun j : ℤ ↦
      hY.ae_monotone_quadVariation_add hZ (√((2 : ℝ) ^ j)) (-(1 / √((2 : ℝ) ^ j))),
    hY.ae_monotone_semimartQuadVariation, hZ.ae_monotone_semimartQuadVariation,
    hY.ae_isCadlag_semimartQuadVariation, hZ.ae_isCadlag_semimartQuadVariation,
    hY.ae_locallyBoundedVariationOn_semimartCovariation hZ]
    with ω hp hm hmY hmZ hcY hcZ ⟨hrc, hbv⟩ j E hE
  set x : ℝ := 2 ^ j with hx_def
  have hx : 0 < x := zpow_pos two_pos _
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx.le
  have hb : (1 / √x) ^ 2 = x⁻¹ := by rw [div_pow, hsq, one_pow, one_div]
  have hb' : (-(1 / √x)) ^ 2 = x⁻¹ := by rw [neg_sq, hb]
  have hab : √x * (1 / √x) = 1 := mul_one_div_cancel (Real.sqrt_ne_zero'.2 hx)
  have hab' : √x * -(1 / √x) = -1 := by rw [mul_neg, hab]
  set qY := (semimartQuadVariation Y 𝓕 P · ω) with hqY
  set qZ := (semimartQuadVariation Z 𝓕 P · ω) with hqZ
  set c := (semimartCovariation Y Z 𝓕 P · ω) with hc
  set g : ι → ℝ := fun s ↦ x / 2 * qY s + x⁻¹ / 2 * qZ s with hg_def
  have hg_mono : Monotone g := ((hmY.const_mul (by positivity)).add (hmZ.const_mul (by positivity)))
  have hg_rc : IsRightContinuous g := fun s ↦
    (((continuous_const_mul _).continuousAt.comp_continuousWithinAt (hcY.isRightContinuous s)).add
      ((continuous_const_mul _).continuousAt.comp_continuousWithinAt (hcZ.isRightContinuous s)))
  have hgc : g + c = fun s ↦ 1 / 2 * ((√x) ^ 2 * qY s + 2 * (√x * (1 / √x)) * c s
      + (1 / √x) ^ 2 * qZ s) := by
    ext s
    simp only [Pi.add_apply, hg_def, hsq, hb, hab]
    ring
  have hgc' : g + -c = fun s ↦ 1 / 2 * ((√x) ^ 2 * qY s + 2 * (√x * -(1 / √x)) * c s
      + (-(1 / √x)) ^ 2 * qZ s) := by
    ext s
    simp only [Pi.add_apply, Pi.neg_apply, hg_def, hsq, hb', hab']
    ring
  have hdom := variation_stieltjesMeasureIic_le_of_monotone hbv hrc hg_mono hg_rc
    (by rw [hgc]; exact (hp j).const_mul (by norm_num))
    (by rw [hgc']; exact (hm j).const_mul (by norm_num)) t
  have hμg : stieltjesMeasureOfMono g = ENNReal.ofReal (x / 2) • stieltjesMeasureOfMono qY
      + ENNReal.ofReal (x⁻¹ / 2) • stieltjesMeasureOfMono qZ := by
    rw [hg_def, stieltjesMeasureOfMono_add (hmY.const_mul (by positivity))
        (fun s ↦ (continuous_const_mul _).continuousAt.comp_continuousWithinAt
          (hcY.isRightContinuous s)) (hmZ.const_mul (by positivity))
        (fun s ↦ (continuous_const_mul _).continuousAt.comp_continuousWithinAt
          (hcZ.isRightContinuous s)),
      stieltjesMeasureOfMono_const_mul_of_nonneg hmY hcY.isRightContinuous (by positivity),
      stieltjesMeasureOfMono_const_mul_of_nonneg hmZ hcZ.isRightContinuous (by positivity)]
  refine (hdom E).trans ?_
  rw [hμg, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, zpow_neg, ← hx_def]
  gcongr <;> exact half_le_self (by positivity)

end KunitaWatanabe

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

/-- **The covariations of the integrals of the truncations converge**: for a process `V`
integrable for a decomposition of `X` and a semimartingale `J`,
`[∫ B (V 1_{‖V‖ ≤ n}, dX), J]_t → [∫ B (V, dX), J]_t` in probability. -/
theorem IsSemimartingale.tendstoInMeasure_semimartCovariation_truncation
    (hX : IsSemimartingale X 𝓕 P) (hV : IsDecompositionIntegrable V X 𝓕 P) {J : ι → Ω → G}
    (hJ : IsSemimartingale J 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n : ℕ ↦ semimartCovariation
      ((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X) J 𝓕 P t) atTop
      (semimartCovariation (V ●[B; 𝓕, P] X) J 𝓕 P t) := by
  have hIs (U : ι → Ω → E) : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hQ := hX.tendstoInMeasure_semimartQuadVariation_truncation (B := B) hV t
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have hQm (n : ℕ) : AEStronglyMeasurable (semimartQuadVariation
      (((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X)) 𝓕 P t) P :=
    ((((hIs _).sub (hIs _)).stronglyAdapted_semimartQuadVariation t).mono
      (𝓕.le t)).aestronglyMeasurable
  have hJm : AEStronglyMeasurable (semimartQuadVariation J 𝓕 P t) P :=
    ((hJ.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  have hQJ := hQ.comp₂ (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hJm)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)) hQm (fun _ ↦ hJm) (h := fun x y ↦ √x * √y) hφ
  refine tendstoInMeasure_iff_tendstoInMeasure_sub.2 (tendstoInMeasure_zero_of_abs_le
    (hQJ.congr_right (ae_of_all _ fun ω ↦ by simp)) fun n ↦ ?_)
  exact (hIs _).ae_abs_semimartCovariation_sub_le (hIs _) hJ t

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
  have hQ := hX.tendstoInMeasure_semimartQuadVariation_truncation (B := B) hV t
  have hφ : Continuous fun p : ℝ × ℝ ↦ p.1 + 2 * (√p.1 * √p.2) := by fun_prop
  have hQm (n : ℕ) : AEStronglyMeasurable (semimartQuadVariation
      (((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X)) 𝓕 P t) P :=
    ((((hIs _).sub (hIs _)).stronglyAdapted_semimartQuadVariation t).mono
      (𝓕.le t)).aestronglyMeasurable
  have hVm : AEStronglyMeasurable (semimartQuadVariation (V ●[B; 𝓕, P] X) 𝓕 P t) P :=
    (((hIs V).stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  have he := hQ.comp₂ (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hVm)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)) hQm (fun _ ↦ hVm)
    (h := fun x y ↦ x + 2 * (√x * √y)) hφ
  refine tendstoInMeasure_iff_tendstoInMeasure_sub.2 (tendstoInMeasure_zero_of_abs_le
    (he.congr_right (ae_of_all _ fun ω ↦ by simp)) fun n ↦ ?_)
  have hD := (hIs ((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0))).sub (hIs V)
  filter_upwards [hD.ae_semimartQuadVariation_add (hIs V),
    hD.ae_abs_semimartCovariation_le (hIs V) t,
    hD.ae_semimartQuadVariation_nonneg] with ω h₁ h₂ h₃
  rw [sub_add_cancel] at h₁
  rw [h₁ t, add_sub_cancel_right]
  calc |semimartQuadVariation (((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X)
          - (V ●[B; 𝓕, P] X)) 𝓕 P t ω + 2 * semimartCovariation
          (((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X))
          (V ●[B; 𝓕, P] X) 𝓕 P t ω|
      ≤ |semimartQuadVariation (((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X)
          - (V ●[B; 𝓕, P] X)) 𝓕 P t ω| + |2 * semimartCovariation
          (((fun s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0) ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X))
          (V ●[B; 𝓕, P] X) 𝓕 P t ω| := abs_add_le _ _
    _ ≤ _ := by
        rw [abs_of_nonneg (h₃ t), abs_mul, abs_two]
        gcongr

end Truncation

section Real

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

/-- **The covariation of the integrals of two locally bounded real processes**:
`[∫ U dX, ∫ U' dX] = ∫ U U' d[X]`, up to indistinguishability. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_of_bddAbove
    (hX : IsSemimartingale X 𝓕 P) {U U' : ι → Ω → ℝ} (hU : IsStronglyPredictable 𝓕 U)
    (hU_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t)) (hU' : IsStronglyPredictable 𝓕 U')
    (hU'_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖U' s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, semimartCovariation (U ●[𝓕, P] X) (U' ●[𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ U s ω * U' s ω)
          (semimartQuadVariation X 𝓕 P · ω) t := by
  have hI' : IsSemimartingale (U' ●[𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  filter_upwards [hX.semimartCovariation_semimartIntegral_left_indistinguishable hI' hU hU_bdd,
    hX.semimartCovariation_semimartIntegral_left_indistinguishable hX hU' hU'_bdd,
    hX.ae_locallyBoundedVariationOn_semimartCovariation hX] with ω h₁ h₂ ⟨hrc, hbv⟩ t
  rw [h₁ t]
  have h_path : (semimartCovariation X (U' ●[𝓕, P] X) 𝓕 P · ω) = fun s ↦ stieltjesIntegral
      (ContinuousLinearMap.mul ℝ ℝ) (U' · ω) (semimartCovariation X X 𝓕 P · ω) s := by
    ext s
    rw [semimartCovariation_comm]
    exact h₂ s
  have hUm : StronglyMeasurable (U · ω) := hU.stronglyMeasurable_apply_right ω
  have hU'm : StronglyMeasurable (U' · ω) := hU'.stronglyMeasurable_apply_right ω
  have hv (s : ι) : (stieltjesMeasureIic (semimartCovariation X X 𝓕 P · ω) s).Integrable
      (U' · ω) := by
    obtain ⟨K, hK⟩ := hU'_bdd ω s
    exact integrable_stieltjesMeasureIic_of_norm_le hbv hrc hU'm fun x hx ↦ hK ⟨x, hx.2, rfl⟩
  have hwv : Integrable (fun x ↦ ‖U x ω‖ * ‖U' x ω‖)
      (stieltjesMeasureIic (semimartCovariation X X 𝓕 P · ω) t).variation := by
    obtain ⟨K, hK⟩ := hU_bdd ω t
    obtain ⟨K', hK'⟩ := hU'_bdd ω t
    exact integrable_stieltjesMeasureIic_of_norm_le hbv hrc (hUm.norm.mul hU'm.norm)
      (K := K * K') fun x hx ↦ by
        have h := hK ⟨x, hx.2, rfl⟩
        have h' := hK' ⟨x, hx.2, rfl⟩
        rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_norm]
        exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)
  rw [h_path, stieltjesIntegral_assoc (B₃ := ContinuousLinearMap.mul ℝ ℝ)
    (B₄ := ContinuousLinearMap.mul ℝ ℝ) (fun x y z ↦ by simp [mul_assoc]) hbv hrc hv
    hUm.aestronglyMeasurable hwv, semimartCovariation_self]
  simp only [ContinuousLinearMap.mul_apply']


/-- **The quadratic variation of the integral of a locally bounded real process**:
`[∫ U dX] = ∫ U² d[X]`, up to indistinguishability. -/
theorem IsSemimartingale.ae_semimartQuadVariation_semimartIntegral_of_bddAbove
    (hX : IsSemimartingale X 𝓕 P) {U : ι → Ω → ℝ} (hU : IsStronglyPredictable 𝓕 U)
    (hU_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, semimartQuadVariation (U ●[𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ U s ω ^ 2)
          (semimartQuadVariation X 𝓕 P · ω) t := by
  filter_upwards [hX.ae_semimartCovariation_semimartIntegral_of_bddAbove hU hU_bdd hU hU_bdd]
    with ω h t
  rw [← semimartCovariation_self, h t]
  simp only [sq]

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
      hX.ae_semimartQuadVariation_semimartIntegral_of_bddAbove (hT_pred n) (hT_bdd n),
    hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation]
    with ω h₁ h₂ hmono hcadlag
  set μ := stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω) with hμ_def
  have hfin : IsFiniteMeasure (μ.restrict (Ioc ⊥ t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  -- the identity for the truncations
  have h_eq (n : ℕ) : ENNReal.ofReal (semimartQuadVariation (T n ●[𝓕, P] X) 𝓕 P t ω)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (T n s ω ^ 2) ∂μ := by
    rw [h₂ n t, stieltjesIntegral_mul_eq_setIntegral_of_monotone hmono hcadlag.isRightContinuous]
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

/-- **The covariation of the integrals of two real processes `V, W ∈ L(X)`**: almost surely,
`∫_{(⊥, t]} |V W| d[X] < ∞` and `[∫ V dX, ∫ W dX]_t = ∫_{(⊥, t]} V W d[X]`. The identity holds for
the bounded truncations, whose integrals converge for the covariation; the right-hand sides
converge by dominated convergence, with the bound `|V W| ≤ V² + W²`, integrable by
`IsSemimartingale.ae_ofReal_semimartQuadVariation_semimartIntegral`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_of_isSemimartIntegrable
    (hX : IsSemimartingale X 𝓕 P) {V W : ι → Ω → ℝ}
    (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P)
    (hW : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, Integrable (fun s ↦ V s ω * W s ω)
        ((stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)).restrict (Ioc ⊥ t)) ∧
      semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] X) 𝓕 P t ω
        = ∫ s in Ioc ⊥ t, V s ω * W s ω
            ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)) := by
  have hVd := hX.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hV
  have hWd := hX.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hW
  have hV_pred := hV.isStronglyPredictable
  have hW_pred := hW.isStronglyPredictable
  have hIs (U : ι → Ω → ℝ) : IsSemimartingale (U ●[𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hQm (Y : ι → Ω → F) (hY : IsSemimartingale Y 𝓕 P) :
      AEStronglyMeasurable (semimartQuadVariation Y 𝓕 P t) P :=
    ((hY.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  set T : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖W s ω‖ ≤ n then W s ω else 0 with hS_def
  -- the covariations of the integrals of the truncations converge
  have hD := hX.tendstoInMeasure_semimartQuadVariation_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hVd t
  have hE := hX.tendstoInMeasure_semimartQuadVariation_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hWd t
  have hQ := hX.tendstoInMeasure_semimartQuadVariation_semimartIntegral_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hWd t
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have h₁ := hD.comp₂ hQ (fun n ↦ hQm _ ((hIs _).sub (hIs _))) (fun n ↦ hQm _ (hIs _))
    (h := fun x y ↦ √x * √y) hφ
  have h₂ := hE.comp₂ (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hQm _ (hIs V))
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)) (fun n ↦ hQm _ ((hIs _).sub (hIs _)))
    (fun _ ↦ hQm _ (hIs V)) (h := fun x y ↦ √x * √y) hφ
  have hm₁ (n : ℕ) : AEStronglyMeasurable (fun ω ↦ √(semimartQuadVariation
      ((T n ●[𝓕, P] X) - (V ●[𝓕, P] X)) 𝓕 P t ω) * √(semimartQuadVariation
      (S n ●[𝓕, P] X) 𝓕 P t ω)) P :=
    hφ.comp_aestronglyMeasurable ((hQm _ ((hIs _).sub (hIs _))).prodMk (hQm _ (hIs _)))
  have hm₂ (n : ℕ) : AEStronglyMeasurable (fun ω ↦ √(semimartQuadVariation
      ((S n ●[𝓕, P] X) - (W ●[𝓕, P] X)) 𝓕 P t ω) * √(semimartQuadVariation
      (V ●[𝓕, P] X) 𝓕 P t ω)) P :=
    hφ.comp_aestronglyMeasurable ((hQm _ ((hIs _).sub (hIs _))).prodMk (hQm _ (hIs _)))
  have hC : TendstoInMeasure P (fun n : ℕ ↦ semimartCovariation (T n ●[𝓕, P] X)
      (S n ●[𝓕, P] X) 𝓕 P t) atTop
      (semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] X) 𝓕 P t) := by
    refine tendstoInMeasure_iff_tendstoInMeasure_sub.2 (tendstoInMeasure_zero_of_abs_le
      ((h₁.add' h₂ hm₁ hm₂).congr_right (ae_of_all _ fun ω ↦ by simp)) fun n ↦ ?_)
    filter_upwards [(hIs (T n)).ae_abs_semimartCovariation_sub_le (hIs V) (hIs (S n)) t,
      (hIs (S n)).ae_abs_semimartCovariation_sub_le (hIs W) (hIs V) t] with ω e₁ e₂
    rw [semimartCovariation_comm (X := S n ●[𝓕, P] X),
      semimartCovariation_comm (X := W ●[𝓕, P] X)] at e₂
    calc |semimartCovariation (T n ●[𝓕, P] X) (S n ●[𝓕, P] X) 𝓕 P t ω
          - semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] X) 𝓕 P t ω|
        = |(semimartCovariation (T n ●[𝓕, P] X) (S n ●[𝓕, P] X) 𝓕 P t ω
            - semimartCovariation (V ●[𝓕, P] X) (S n ●[𝓕, P] X) 𝓕 P t ω)
          + (semimartCovariation (V ●[𝓕, P] X) (S n ●[𝓕, P] X) 𝓕 P t ω
            - semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] X) 𝓕 P t ω)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add e₁ e₂)
  obtain ⟨ns, hns_mono, hns⟩ := hC.exists_seq_tendsto_ae
  -- the squares of `V` and `W` are integrable against `d[X]`
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  have hS_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖S n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  filter_upwards [hns, ae_all_iff.2 fun n : ℕ ↦
      hX.ae_semimartCovariation_semimartIntegral_of_bddAbove (hV_pred.ite_norm_le n) (hT_bdd n)
        (hW_pred.ite_norm_le n) (hS_bdd n),
    hX.ae_ofReal_semimartQuadVariation_semimartIntegral hV t,
    hX.ae_ofReal_semimartQuadVariation_semimartIntegral hW t,
    hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation]
    with ω h_lim h_eq hV2 hW2 hmono hcadlag
  set μ := (stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)).restrict (Ioc ⊥ t)
    with hμ_def
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hVm : StronglyMeasurable (V · ω) := hV_pred.stronglyMeasurable_apply_right ω
  have hWm : StronglyMeasurable (W · ω) := hW_pred.stronglyMeasurable_apply_right ω
  have hbound : Integrable (fun s ↦ V s ω ^ 2 + W s ω ^ 2) μ := by
    refine ⟨((hVm.pow 2).add (hWm.pow 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ by positivity)]
    calc ∫⁻ s, ENNReal.ofReal (V s ω ^ 2 + W s ω ^ 2) ∂μ
        ≤ ∫⁻ s, (ENNReal.ofReal (V s ω ^ 2) + ENNReal.ofReal (W s ω ^ 2)) ∂μ :=
          lintegral_mono fun s ↦ ENNReal.ofReal_add_le
      _ = ∫⁻ s, ENNReal.ofReal (V s ω ^ 2) ∂μ + ∫⁻ s, ENNReal.ofReal (W s ω ^ 2) ∂μ :=
          lintegral_add_left ((hVm.pow 2).measurable.ennreal_ofReal) _
      _ < ∞ := by
          rw [hμ_def, ← hV2, ← hW2]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have h_le (s : ι) : ‖V s ω * W s ω‖ ≤ V s ω ^ 2 + W s ω ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|V s ω| - |W s ω|), sq_abs (V s ω), sq_abs (W s ω), abs_nonneg (V s ω),
      abs_nonneg (W s ω)]
  have hint : Integrable (fun s ↦ V s ω * W s ω) μ :=
    hbound.mono' (hVm.mul hWm).aestronglyMeasurable (ae_of_all _ h_le)
  refine ⟨hint, tendsto_nhds_unique h_lim ?_⟩
  -- dominated convergence for the truncations
  have h_dct : Tendsto (fun n ↦ ∫ s, T n s ω * S n s ω ∂μ) atTop
      (𝓝 (∫ s, V s ω * W s ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun s ↦ V s ω ^ 2 + W s ω ^ 2)
      (fun n ↦ (((hV_pred.ite_norm_le n).stronglyMeasurable_apply_right ω).mul
        ((hW_pred.ite_norm_le n).stronglyMeasurable_apply_right ω)).aestronglyMeasurable)
      hbound (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
    · refine le_trans ?_ (h_le s)
      rw [norm_mul, norm_mul]
      exact mul_le_mul norm_ite_norm_le_self norm_ite_norm_le_self (norm_nonneg _)
        (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈max ‖V s ω‖ ‖W s ω‖⌉₊] with n hn
      have h₁ : ‖V s ω‖ ≤ n := (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
      have h₂ : ‖W s ω‖ ≤ n := (le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
      simp only [hT_def, hS_def, h₁, h₂, ↓reduceIte]
  refine (h_dct.comp hns_mono.tendsto_atTop).congr fun k ↦ ?_
  simp only [Function.comp_apply]
  rw [h_eq (ns k) t, stieltjesIntegral_mul_eq_setIntegral_of_monotone hmono
    hcadlag.isRightContinuous]

/-- **The covariation of an integral with a semimartingale** (Protter, II.29), for a real process
`V ∈ L(X)` and any semimartingale `Y`: almost surely, `V` is integrable against `|d[X, Y]|` on
`(⊥, t]` and `[∫ V dX, Y]_t = ∫_{(⊥, t]} V d[X, Y]`. The integrability follows from the
Kunita–Watanabe inequality for measures and `∫ V² d[X] < ∞`; the identity holds for the bounded
truncations of `V`, and passes to the limit by dominated convergence. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_left_of_isSemimartIntegrable
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P)
    {V : ι → Ω → ℝ} (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P)
    (t : ι) :
    ∀ᵐ ω ∂P, (stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).Integrable (V · ω) ∧
      semimartCovariation (V ●[𝓕, P] X) Y 𝓕 P t ω
        = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (V · ω)
            (semimartCovariation X Y 𝓕 P · ω) t := by
  have hVd := hX.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hV
  have hV_pred := hV.isStronglyPredictable
  set T : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  obtain ⟨ns, hns_mono, hns⟩ := (hX.tendstoInMeasure_semimartCovariation_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hVd hY t).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun n : ℕ ↦
      hX.semimartCovariation_semimartIntegral_left_indistinguishable hY (hV_pred.ite_norm_le n)
        (hT_bdd n),
    hX.ae_ofReal_semimartQuadVariation_semimartIntegral hV t,
    hX.ae_variation_stieltjesMeasureIic_semimartCovariation_le hY t,
    hX.ae_locallyBoundedVariationOn_semimartCovariation hY] with ω h_lim h_eq hV2 hKW ⟨hrc, hbv⟩
  have hVm : StronglyMeasurable (V · ω) := hV_pred.stronglyMeasurable_apply_right ω
  -- the integrability of `V` against `|d[X, Y]|`
  have hfin : ∫⁻ s, ENNReal.ofReal |V s ω|
      ∂(stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).variation < ∞ := by
    have h := lintegral_ofReal_abs_mul_le_of_forall_zpow hVm.measurable measurable_const hKW
      (w := fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul] at h
    refine h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top ?_,
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top _ _)⟩)
    rw [setLIntegral_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t), ← hV2]
    exact ENNReal.ofReal_lt_top
  have hint : (stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).Integrable (V · ω) :=
    ⟨hVm.aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfin⟩
  refine ⟨hint, tendsto_nhds_unique h_lim ?_⟩
  -- dominated convergence for the truncations
  have h_dct := tendsto_stieltjesIntegral_of_dominated_convergence
    (B := ContinuousLinearMap.mul ℝ ℝ) hbv hrc (V := fun n s ↦ T n s ω) (v := (V · ω))
    (fun s ↦ ‖V s ω‖)
    (fun n ↦ ((hV_pred.ite_norm_le n).stronglyMeasurable_apply_right ω).aestronglyMeasurable)
    hint.norm (fun n ↦ ae_of_all _ fun s ↦ norm_ite_norm_le_self) (ae_of_all _ fun s ↦ ?_)
  · exact (h_dct.comp hns_mono.tendsto_atTop).congr fun k ↦ (h_eq (ns k) t).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V s ω‖⌉₊] with n hn
    simp only [hT_def, (Nat.le_ceil _).trans (Nat.cast_le.2 hn), ↓reduceIte]

/-- **The covariation of the integrals of two real processes against two semimartingales**
(Protter, II.29): for `V ∈ L(X)` and `W ∈ L(Y)`, almost surely, `V W` is integrable against
`|d[X, Y]|` on `(⊥, t]` and `[∫ V dX, ∫ W dY]_t = ∫_{(⊥, t]} V W d[X, Y]`. The integrability
follows from the Kunita–Watanabe inequality for measures and the dyadic Cauchy–Schwarz bound
`lintegral_ofReal_abs_mul_le_of_forall_zpow`. The identity holds for the bounded truncations, by
`IsSemimartingale.semimartCovariation_semimartIntegral_left_indistinguishable` applied twice and
the associativity of the Stieltjes integral; it passes to the limit by dominated convergence. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P)
    {V W : ι → Ω → ℝ} (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P)
    (hW : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W Y 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, (stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).Integrable
        (fun s ↦ V s ω * W s ω) ∧
      semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] Y) 𝓕 P t ω
        = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ V s ω * W s ω)
            (semimartCovariation X Y 𝓕 P · ω) t := by
  have hVd := hX.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hV
  have hWd := hY.isSemimartIntegrable_iff_isDecompositionIntegrable.1 hW
  have hV_pred := hV.isStronglyPredictable
  have hW_pred := hW.isStronglyPredictable
  have hIs (U : ι → Ω → ℝ) (Z : ι → Ω → F) : IsSemimartingale (U ●[𝓕, P] Z) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hQm (Z : ι → Ω → F) (hZ : IsSemimartingale Z 𝓕 P) :
      AEStronglyMeasurable (semimartQuadVariation Z 𝓕 P t) P :=
    ((hZ.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  set T : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n s ω ↦ if ‖W s ω‖ ≤ n then W s ω else 0 with hS_def
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  have hS_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖S n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  -- the covariations of the integrals of the truncations converge
  have hD := hX.tendstoInMeasure_semimartQuadVariation_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hVd t
  have hE := hY.tendstoInMeasure_semimartQuadVariation_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hWd t
  have hQ := hY.tendstoInMeasure_semimartQuadVariation_semimartIntegral_truncation
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hWd t
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have h₁ := hD.comp₂ hQ (fun n ↦ hQm _ ((hIs _ X).sub (hIs _ X))) (fun n ↦ hQm _ (hIs _ Y))
    (h := fun x y ↦ √x * √y) hφ
  have h₂ := hE.comp₂ (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hQm _ (hIs V X))
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)) (fun n ↦ hQm _ ((hIs _ Y).sub (hIs _ Y)))
    (fun _ ↦ hQm _ (hIs V X)) (h := fun x y ↦ √x * √y) hφ
  have hm₁ (n : ℕ) : AEStronglyMeasurable (fun ω ↦ √(semimartQuadVariation
      ((T n ●[𝓕, P] X) - (V ●[𝓕, P] X)) 𝓕 P t ω) * √(semimartQuadVariation
      (S n ●[𝓕, P] Y) 𝓕 P t ω)) P :=
    hφ.comp_aestronglyMeasurable ((hQm _ ((hIs _ X).sub (hIs _ X))).prodMk (hQm _ (hIs _ Y)))
  have hm₂ (n : ℕ) : AEStronglyMeasurable (fun ω ↦ √(semimartQuadVariation
      ((S n ●[𝓕, P] Y) - (W ●[𝓕, P] Y)) 𝓕 P t ω) * √(semimartQuadVariation
      (V ●[𝓕, P] X) 𝓕 P t ω)) P :=
    hφ.comp_aestronglyMeasurable ((hQm _ ((hIs _ Y).sub (hIs _ Y))).prodMk (hQm _ (hIs _ X)))
  have hC : TendstoInMeasure P (fun n : ℕ ↦ semimartCovariation (T n ●[𝓕, P] X)
      (S n ●[𝓕, P] Y) 𝓕 P t) atTop
      (semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] Y) 𝓕 P t) := by
    refine tendstoInMeasure_iff_tendstoInMeasure_sub.2 (tendstoInMeasure_zero_of_abs_le
      ((h₁.add' h₂ hm₁ hm₂).congr_right (ae_of_all _ fun ω ↦ by simp)) fun n ↦ ?_)
    filter_upwards [(hIs (T n) X).ae_abs_semimartCovariation_sub_le (hIs V X) (hIs (S n) Y) t,
      (hIs (S n) Y).ae_abs_semimartCovariation_sub_le (hIs W Y) (hIs V X) t] with ω e₁ e₂
    rw [semimartCovariation_comm (X := S n ●[𝓕, P] Y),
      semimartCovariation_comm (X := W ●[𝓕, P] Y)] at e₂
    calc |semimartCovariation (T n ●[𝓕, P] X) (S n ●[𝓕, P] Y) 𝓕 P t ω
          - semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] Y) 𝓕 P t ω|
        = |(semimartCovariation (T n ●[𝓕, P] X) (S n ●[𝓕, P] Y) 𝓕 P t ω
            - semimartCovariation (V ●[𝓕, P] X) (S n ●[𝓕, P] Y) 𝓕 P t ω)
          + (semimartCovariation (V ●[𝓕, P] X) (S n ●[𝓕, P] Y) 𝓕 P t ω
            - semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] Y) 𝓕 P t ω)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add e₁ e₂)
  obtain ⟨ns, hns_mono, hns⟩ := hC.exists_seq_tendsto_ae
  -- the identity for the truncations
  have h_bdd (n : ℕ) : ∀ᵐ ω ∂P, semimartCovariation (T n ●[𝓕, P] X) (S n ●[𝓕, P] Y) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ T n s ω * S n s ω)
          (semimartCovariation X Y 𝓕 P · ω) t := by
    filter_upwards [hX.semimartCovariation_semimartIntegral_left_indistinguishable (hIs (S n) Y)
        (hV_pred.ite_norm_le n) (hT_bdd n),
      hY.semimartCovariation_semimartIntegral_left_indistinguishable hX
        (hW_pred.ite_norm_le n) (hS_bdd n),
      hX.ae_locallyBoundedVariationOn_semimartCovariation hY] with ω e₁ e₂ ⟨hrc, hbv⟩
    have hTm : StronglyMeasurable (T n · ω) :=
      (hV_pred.ite_norm_le n).stronglyMeasurable_apply_right ω
    have hSm : StronglyMeasurable (S n · ω) :=
      (hW_pred.ite_norm_le n).stronglyMeasurable_apply_right ω
    have h_fun : (semimartCovariation X (S n ●[𝓕, P] Y) 𝓕 P · ω)
        = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (S n · ω)
          (semimartCovariation X Y 𝓕 P · ω) := by
      ext s
      rw [semimartCovariation_comm (X := X), e₂ s, semimartCovariation_comm (X := Y)]
    have h_assoc := stieltjesIntegral_assoc (B₁ := ContinuousLinearMap.mul ℝ ℝ)
      (B₂ := ContinuousLinearMap.mul ℝ ℝ) (B₃ := ContinuousLinearMap.mul ℝ ℝ)
      (B₄ := ContinuousLinearMap.mul ℝ ℝ) (fun x y z ↦ by simp [mul_assoc]) hbv hrc
      (fun u ↦ integrable_stieltjesMeasureIic_of_norm_le hbv hrc hSm
        fun s _ ↦ norm_ite_norm_le_le n.cast_nonneg) hTm.aestronglyMeasurable
      (Integrable.of_bound (hTm.norm.mul hSm.norm).aestronglyMeasurable ((n : ℝ) * n)
        (ae_of_all _ fun s ↦ ?_)) (t := t)
    · rw [e₁ t, h_fun]
      simpa only [ContinuousLinearMap.mul_apply'] using h_assoc
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (norm_ite_norm_le_le n.cast_nonneg) (norm_ite_norm_le_le n.cast_nonneg)
        (norm_nonneg _) n.cast_nonneg
  -- the integrability of `V W` against `|d[X, Y]|`
  filter_upwards [hns, ae_all_iff.2 fun n : ℕ ↦ h_bdd n,
    hX.ae_ofReal_semimartQuadVariation_semimartIntegral hV t,
    hY.ae_ofReal_semimartQuadVariation_semimartIntegral hW t,
    hX.ae_variation_stieltjesMeasureIic_semimartCovariation_le hY t,
    hX.ae_locallyBoundedVariationOn_semimartCovariation hY]
    with ω h_lim h_eq hV2 hW2 hKW ⟨hrc, hbv⟩
  have hVm : StronglyMeasurable (V · ω) := hV_pred.stronglyMeasurable_apply_right ω
  have hWm : StronglyMeasurable (W · ω) := hW_pred.stronglyMeasurable_apply_right ω
  have hfin : ∫⁻ s, ENNReal.ofReal |V s ω * W s ω|
      ∂(stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).variation < ∞ := by
    refine (lintegral_ofReal_abs_mul_le_of_forall_zpow hVm.measurable hWm.measurable
      hKW).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top ?_,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top ?_⟩)
    · rw [setLIntegral_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t), ← hV2]
      exact ENNReal.ofReal_lt_top
    · rw [setLIntegral_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t), ← hW2]
      exact ENNReal.ofReal_lt_top
  have hint : (stieltjesMeasureIic (semimartCovariation X Y 𝓕 P · ω) t).Integrable
      (fun s ↦ V s ω * W s ω) :=
    ⟨(hVm.mul hWm).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfin⟩
  refine ⟨hint, tendsto_nhds_unique h_lim ?_⟩
  -- dominated convergence for the truncations
  have h_dct := tendsto_stieltjesIntegral_of_dominated_convergence
    (B := ContinuousLinearMap.mul ℝ ℝ) hbv hrc (V := fun n s ↦ T n s ω * S n s ω)
    (v := fun s ↦ V s ω * W s ω) (fun s ↦ ‖V s ω * W s ω‖)
    (fun n ↦ (((hV_pred.ite_norm_le n).stronglyMeasurable_apply_right ω).mul
      ((hW_pred.ite_norm_le n).stronglyMeasurable_apply_right ω)).aestronglyMeasurable)
    hint.norm (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
  · exact (h_dct.comp hns_mono.tendsto_atTop).congr fun k ↦ (h_eq (ns k)).symm
  · rw [norm_mul, norm_mul]
    exact mul_le_mul norm_ite_norm_le_self norm_ite_norm_le_self (norm_nonneg _) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈max ‖V s ω‖ ‖W s ω‖⌉₊] with n hn
    have h₁ : ‖V s ω‖ ≤ n := (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    have h₂ : ‖W s ω‖ ≤ n := (le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    simp only [hT_def, hS_def, h₁, h₂, ↓reduceIte]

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
    exact continuous_bilinearComp_innerSL
  have hΦ_le (v : E) (v' : E') : ‖Φ (v, v')‖ ≤ ‖B‖ * ‖v‖ * (‖B'‖ * ‖v'‖) := by
    rw [hΦ_def]
    exact norm_bilinFormSpace_of_bilinearComp_le v v'
  have hV_pred := hV.isStronglyPredictable
  have hV'_pred := hV'.isStronglyPredictable
  have hIs (U : ι → Ω → E) : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hIs' (U : ι → Ω → E') : IsSemimartingale (U ●[B'; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hQm (Y : ι → Ω → G) (hY : IsSemimartingale Y 𝓕 P) :
      AEStronglyMeasurable (semimartQuadVariation Y 𝓕 P t) P :=
    ((hY.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  set T : ℕ → ι → Ω → E := fun n s ω ↦ if ‖V s ω‖ ≤ n then V s ω else 0 with hT_def
  set T' : ℕ → ι → Ω → E' := fun n s ω ↦ if ‖V' s ω‖ ≤ n then V' s ω else 0 with hT'_def
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  have hT'_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T' n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le n.cast_nonneg⟩
  -- the covariations of the integrals of the truncations converge
  have hD := hX.tendstoInMeasure_semimartQuadVariation_truncation (B := B) hV t
  have hE := hX.tendstoInMeasure_semimartQuadVariation_truncation (B := B') hV' t
  have hQ := hX.tendstoInMeasure_semimartQuadVariation_semimartIntegral_truncation (B := B') hV' t
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have h₁ := hD.comp₂ hQ (fun n ↦ hQm _ ((hIs _).sub (hIs _))) (fun n ↦ hQm _ (hIs' _))
    (h := fun x y ↦ √x * √y) hφ
  have h₂ := hE.comp₂ (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hQm _ (hIs V))
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)) (fun n ↦ hQm _ ((hIs' _).sub (hIs' _)))
    (fun _ ↦ hQm _ (hIs V)) (h := fun x y ↦ √x * √y) hφ
  have hm₁ (n : ℕ) : AEStronglyMeasurable (fun ω ↦ √(semimartQuadVariation
      ((T n ●[B; 𝓕, P] X) - (V ●[B; 𝓕, P] X)) 𝓕 P t ω) * √(semimartQuadVariation
      (T' n ●[B'; 𝓕, P] X) 𝓕 P t ω)) P :=
    hφ.comp_aestronglyMeasurable ((hQm _ ((hIs _).sub (hIs _))).prodMk (hQm _ (hIs' _)))
  have hm₂ (n : ℕ) : AEStronglyMeasurable (fun ω ↦ √(semimartQuadVariation
      ((T' n ●[B'; 𝓕, P] X) - (V' ●[B'; 𝓕, P] X)) 𝓕 P t ω) * √(semimartQuadVariation
      (V ●[B; 𝓕, P] X) 𝓕 P t ω)) P :=
    hφ.comp_aestronglyMeasurable ((hQm _ ((hIs' _).sub (hIs' _))).prodMk (hQm _ (hIs _)))
  have hC : TendstoInMeasure P (fun n : ℕ ↦ semimartCovariation (T n ●[B; 𝓕, P] X)
      (T' n ●[B'; 𝓕, P] X) 𝓕 P t) atTop
      (semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t) := by
    refine tendstoInMeasure_iff_tendstoInMeasure_sub.2 (tendstoInMeasure_zero_of_abs_le
      ((h₁.add' h₂ hm₁ hm₂).congr_right (ae_of_all _ fun ω ↦ by simp)) fun n ↦ ?_)
    filter_upwards [(hIs (T n)).ae_abs_semimartCovariation_sub_le (hIs V) (hIs' (T' n)) t,
      (hIs' (T' n)).ae_abs_semimartCovariation_sub_le (hIs' V') (hIs V) t] with ω e₁ e₂
    rw [semimartCovariation_comm (X := T' n ●[B'; 𝓕, P] X),
      semimartCovariation_comm (X := V' ●[B'; 𝓕, P] X)] at e₂
    calc |semimartCovariation (T n ●[B; 𝓕, P] X) (T' n ●[B'; 𝓕, P] X) 𝓕 P t ω
          - semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω|
        = |(semimartCovariation (T n ●[B; 𝓕, P] X) (T' n ●[B'; 𝓕, P] X) 𝓕 P t ω
            - semimartCovariation (V ●[B; 𝓕, P] X) (T' n ●[B'; 𝓕, P] X) 𝓕 P t ω)
          + (semimartCovariation (V ●[B; 𝓕, P] X) (T' n ●[B'; 𝓕, P] X) 𝓕 P t ω
            - semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add e₁ e₂)
  obtain ⟨ns, hns_mono, hns⟩ := hC.exists_seq_tendsto_ae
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
