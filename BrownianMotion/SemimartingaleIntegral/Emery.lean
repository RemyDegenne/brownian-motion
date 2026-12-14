/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.Real
public import BrownianMotion.SemimartingaleIntegral.MaximalClass

/-! # The Émery topology

The processes `Y n` converge to `Y'` in the *Émery topology*, or topology of semimartingales
(Émery 1979), if `Y n ⊥ → Y' ⊥` in probability and the stochastic integrals `∫ K d(Y n - Y')`
converge to `0` uniformly on compacts in probability, uniformly in the predictable real processes
`K` with `|K| ≤ 1`.

## Main definitions

* `ProbabilityTheory.TendstoEmery 𝓕 P Y Y'`: convergence in the Émery topology.
* `ProbabilityTheory.CauchyEmery 𝓕 P Y`: Cauchy sequences in the Émery topology.

## Main statements

* `ProbabilityTheory.IsSquareIntegrable.lintegral_iSup_stochIntegral_sq_le`: for a
  square-integrable martingale `Z` and `|K| ≤ 1`, `E (sup_t ‖(∫ K dZ)_t‖)² ≤ 4 sup_t E ‖Z_t‖²`.
* `ProbabilityTheory.IsSemimartingale.tendstoEmery_decompositionIntegral`: **dominated convergence
  in the Émery topology** for the decomposition integral: if `‖V' n‖ ≤ ‖U‖` with `U` integrable for
  a decomposition of `X` and `V' n → V` pointwise, then `∫ B (V' n, dX) → ∫ B (V, dX)` in the Émery
  topology.
* `ProbabilityTheory.TendstoEmery.tendstoUcp`: for semimartingales, convergence in the Émery
  topology implies convergence uniformly on compacts in probability.
* `ProbabilityTheory.TendstoEmery.cauchyEmery`: a sequence of semimartingales converging in the
  Émery topology is a Cauchy sequence.
* `ProbabilityTheory.IsSemimartingale.cauchyEmery_of_isDecompositionIntegrable`: the integrals of
  the truncations of a process integrable for a decomposition form a Cauchy sequence.
* `ProbabilityTheory.CauchyEmery.tendsto_measure_iSup_sub` and
  `ProbabilityTheory.exists_subseq_ae_uniformCauchySeqOn`: a Cauchy sequence in the Émery topology
  is Cauchy for the convergence uniformly on compacts in probability, up to the initial values, and
  has a subsequence which is almost surely uniformly Cauchy on compacts.
* `ProbabilityTheory.IsSemimartingale.exists_measure_le_iSup_stochIntegral_le` and
  `ProbabilityTheory.CauchyEmery.exists_measure_le_iSup_stochIntegral_le`: the integrals of the
  predictable processes bounded by `1` against a semimartingale, or along a Cauchy sequence, are
  bounded in probability.

## Implementation notes

In the dominated convergence theorem, `∫ K d(∫ B (V' n - V, dX))` splits into an integral against a
locally square-integrable martingale and a Stieltjes integral. The second is bounded by the
variation of `∫ B (V' n - V, dA)`. The first is controlled in `L²` on the stochastic intervals of
`IsLocallySquareIntegrable.exists_isLocalizingSequence_lintegral_lt_top`, which do not depend on `n`
or `K`. No associativity of the integral is needed.

## References

* M. Émery, *Une topologie sur l'espace des semimartingales*, Séminaire de Probabilités XIII, 1979.
* P. Protter, *Stochastic Integration and Differential Equations*, chapter IV.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Definition

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {mΩ : MeasurableSpace Ω}

/-- The processes `Y n` converge to `Y'` in the **Émery topology**, or topology of semimartingales:
`Y n ⊥ → Y' ⊥` in probability and, for every `T` and `ε > 0`,
`sup_K P(sup_{t ≤ T} ‖(∫ K d(Y n - Y'))_t‖ ≥ ε) → 0`, the supremum running over the predictable
real processes `K` with `|K| ≤ 1`. -/
def TendstoEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G) (Y' : ι → Ω → G) :
    Prop :=
  TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Y' ⊥) ∧
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun n ↦ ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ})
      atTop (𝓝 0)

/-- The processes `Y n` form a **Cauchy sequence in the Émery topology**: `Y n ⊥` is Cauchy in
probability and, for every `T` and `ε > 0`, `sup_K P(sup_{t ≤ T} ‖(∫ K d(Y n - Y m))_t‖ ≥ ε) → 0`
as `n, m → ∞`, the supremum running over the predictable real processes `K` with `|K| ≤ 1`.

Contrary to `TendstoEmery`, the definition only involves integrals against the processes
`Y n - Y m`: for semimartingales `Y n`, all of them are meaningful. -/
def CauchyEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G) : Prop :=
  (∀ ε : ℝ≥0∞, 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)}) atTop (𝓝 0)) ∧
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦ ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K)
      (_ : ∀ t ω, |K t ω| ≤ 1), P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω‖ₑ}) atTop (𝓝 0)

-- TODO: unused
/-- A subsequence (or any reindexing tending to infinity) of a Cauchy sequence in the Émery
topology is Cauchy. -/
lemma CauchyEmery.comp {𝓕 : Filtration ι mΩ} {P : Measure Ω} {Y : ℕ → ι → Ω → G}
    (h : CauchyEmery 𝓕 P Y) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    CauchyEmery 𝓕 P fun n ↦ Y (g n) := by
  have hgg : Tendsto (fun p : ℕ × ℕ ↦ (g p.1, g p.2)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hg.prodMap hg
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · have h₁ := (h.1 ε hε).comp hgg
    simp only [Function.comp_def] at h₁
    exact h₁
  · have h₂ := (h.2 T ε hε).comp hgg
    simp only [Function.comp_def] at h₂
    exact h₂

end Definition

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X N A : ι → Ω → F} {V : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Along a localizing sequence `τ`, `P(τ n ≤ T) → 0`. -/
lemma IsLocalizingSequence.tendsto_measure_le {τ : ℕ → Ω → WithTop ι}
    (hτ : IsLocalizingSequence 𝓕 τ P) (T : ι) :
    Tendsto (fun n ↦ P {ω | τ n ω ≤ T}) atTop (𝓝 0) := by
  have h_meas (n : ℕ) : MeasurableSet {ω | τ n ω ≤ T} :=
    𝓕.le T _ ((hτ.isStoppingTime n) T)
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ ↦ 1)
    (F := fun n ↦ {ω | τ n ω ≤ T}.indicator 1) (f := 0)
    (fun n ↦ measurable_one.indicator (h_meas n))
    (fun n ↦ ae_of_all _ fun ω ↦ by
      by_cases hω : ω ∈ {ω | τ n ω ≤ T} <;> simp [hω])
    (by simp)
    (by
      filter_upwards [hτ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually_const_lt (WithTop.coe_lt_top T)] with n hn
      simp [indicator_of_notMem (show ω ∉ {ω | τ n ω ≤ T} from not_le.2 hn)])
  simpa [lintegral_indicator_one (h_meas _)] using h

/-- The Doléans measure of the predictable quadratic variation of a square-integrable martingale
`Z` has total mass at most `sup_t E ‖Z_t‖²`. -/
lemma IsSquareIntegrable.predQuadVariationMeasure_univ_le {Z : ι → Ω → G}
    (hZ : IsSquareIntegrable Z 𝓕 P) :
    predQuadVariationMeasure Z P 𝓕 univ ≤ ⨆ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P := by
  have h_fin := hZ.iSup_lintegral_sq_lt_top
  simp_rw [ENNReal.rpow_two] at h_fin
  refine (doleansMeasureOfMono_univ_le (adapted_predQuadVariation Z P 𝓕)
    (isRightContinuous_predQuadVariation Z P 𝓕) monotone_predQuadVariation
    hZ.integrable_predQuadVariation
    (C := (⨆ s, ∫⁻ ω, ‖Z s ω‖ₑ ^ 2 ∂P).toReal) fun t ↦ ?_).trans
    (ENNReal.ofReal_toReal h_fin.ne).le
  have h := (hZ.integral_predQuadVariation_le t).trans (hZ.integral_sq_norm_le t)
  simp_rw [ENNReal.rpow_two] at h
  simpa [predQuadVariation_bot_apply] using h

/-- For a square-integrable martingale `Z` and a predictable process `K` with `|K| ≤ 1`,
`E (sup_t ‖(∫ K dZ)_t‖)² ≤ 4 sup_t E ‖Z_t‖²`. -/
lemma IsSquareIntegrable.lintegral_iSup_stochIntegral_sq_le {Z : ι → Ω → G}
    (hZ : IsSquareIntegrable Z 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hK1 : ∀ t ω, |K t ω| ≤ 1) :
    ∫⁻ ω, (⨆ t, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ⨆ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P := by
  have := hZ.isFiniteMeasure_predQuadVariationMeasure
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact hK1 t ω
  have hK_mem : MemLp (uncurry K) 2 (predQuadVariationMeasure Z P 𝓕) :=
    MemLp.of_bound (hK.mono 𝓕.predictable_le_prod).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ hK_le p.1 p.2)
  have hK_norm : ‖hK.toL2Predictable hK_mem‖ₑ ^ 2 ≤ predQuadVariationMeasure Z P 𝓕 univ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hK.coeFn_toL2Predictable hK_mem),
      eLpNorm_trim 𝓕.predictable_le_prod hK,
      eLpNorm_two_sq (hK.mono 𝓕.predictable_le_prod).aestronglyMeasurable,
      ← setLIntegral_univ, ← one_mul (predQuadVariationMeasure Z P 𝓕 univ),
      ← setLIntegral_const]
    refine lintegral_mono fun p ↦ ?_
    rw [← one_pow (M := ℝ≥0∞) 2]
    refine pow_le_pow_left₀ zero_le ?_ 2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hK_le p.1 p.2)
  have h_agree := hZ.ae_stochIntegral_eq_stochasticIntegralL2
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) hK hK_le hK_mem
  have hL_le : ‖stochasticIntegralL2 (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hZ
      (hK.toL2Predictable hK_mem)‖ₑ ≤ ‖hK.toL2Predictable hK_mem‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (((stochasticIntegralL2
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hZ).le_opNorm _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_stochasticIntegralL2_le hZ).trans
      ContinuousLinearMap.opNorm_lsmul_le)
  generalize stochasticIntegralL2 (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hZ
    (hK.toL2Predictable hK_mem) = L at h_agree hL_le
  calc ∫⁻ ω, (⨆ t, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ) ^ 2 ∂P
      = ∫⁻ ω, (⨆ t, ‖(L : ι → Ω → G) t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h_agree] with ω hω
        simp_rw [hω]
    _ ≤ 4 * ‖L‖ₑ ^ 2 := L.lintegral_iSup_sq_le
    _ ≤ 4 * ⨆ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P := by
        gcongr
        calc ‖L‖ₑ ^ 2 ≤ ‖hK.toL2Predictable hK_mem‖ₑ ^ 2 := by gcongr
          _ ≤ _ := hK_norm.trans hZ.predQuadVariationMeasure_univ_le

/-- For a process `S` with finite variation and a real process `K` with `|K| ≤ 1`, the Stieltjes
integral `∫_{(⊥, t]} K dS` is bounded by the variation of `S` on `[⊥, t]`. -/
lemma enorm_stieltjesIntegralProcess_lsmul_le {S : ι → Ω → G} (hS : HasFiniteVariation S)
    {K : ι → Ω → ℝ} (hK1 : ∀ t ω, |K t ω| ≤ 1) (t : ι) (ω : Ω) :
    ‖stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K S t ω‖ₑ
      ≤ ENNReal.ofReal (variationProcess S ⊥ t ω) := by
  rw [stieltjesIntegralProcess_apply, ← hS.variation_stieltjesMeasureIic_univ ω t]
  refine eNorm_stieltjesIntegral_le.trans ?_
  calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ
        * ∫⁻ x in Ioc ⊥ t, ‖K x ω‖ₑ ∂(stieltjesMeasureIic (S · ω) t).variation
      ≤ 1 * ∫⁻ x in Ioc ⊥ t, 1 ∂(stieltjesMeasureIic (S · ω) t).variation := by
        gcongr with x
        · rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
        · rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_one.2 (hK1 x ω)
    _ ≤ (stieltjesMeasureIic (S · ω) t).variation univ := by
        rw [one_mul, setLIntegral_const, one_mul]
        exact measure_mono (subset_univ _)

/-- For a process `S` with finite variation and real processes `W` and `V` with `|W| ≤ |V|`, the
Stieltjes integral `∫_{(⊥, t]} W dS` is bounded by `∫_{(⊥, T]} |V| d|S|` for `t ≤ T`. -/
lemma enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral {S : ι → Ω → G}
    (hS : HasFiniteVariation S) {W V : ι → Ω → ℝ} (hWV : ∀ t ω, |W t ω| ≤ |V t ω|) {t T : ι}
    (htT : t ≤ T) (ω : Ω) :
    ‖stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) W S t ω‖ₑ
      ≤ ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess S ⊥ · ω)) := by
  rw [stieltjesIntegralProcess_apply]
  refine eNorm_stieltjesIntegral_le.trans ?_
  rw [hS.variation_stieltjesMeasureIic_eq ω t, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Iic, min_self]
  calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ
        * ∫⁻ x in Ioc ⊥ t, ‖W x ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess S ⊥ · ω))
      ≤ 1 * ∫⁻ x in Ioc ⊥ T, ‖V x ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess S ⊥ · ω)) := by
        refine mul_le_mul' ?_ ((lintegral_mono fun x ↦ ?_).trans
          (lintegral_mono_set (Ioc_subset_Ioc_right htT)))
        · rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
        · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hWV x ω)
    _ = _ := one_mul _

/-- The variation of `∫ B (W, dA)` on `[⊥, t]` is at most `‖B‖ ∫_{(⊥, T]} ‖W‖ d|A|` for `t ≤ T`. -/
lemma ofReal_variationProcess_stieltjesIntegralProcess_le (hA : HasFiniteVariation A)
    {W : ι → Ω → E} (hWA : StieltjesIntegrable W A) {t T : ι} (htT : t ≤ T) (ω : Ω) :
    ENNReal.ofReal (variationProcess (stieltjesIntegralProcess B W A) ⊥ t ω)
      ≤ ‖B‖ₑ * ∫⁻ x in Ioc ⊥ T, ‖W x ω‖ₑ ∂(stieltjesMeasureIic (A · ω) T).variation := by
  have hS := hasFiniteVariation_stieltjesIntegralProcess (B := B) hA hWA
  rw [← hS.variation_stieltjesMeasureIic_univ ω t,
    variation_stieltjesMeasureIic_univ (hS.locallyBoundedVariationOn ω) (hS.isRightContinuous ω)]
  have h_eq : (stieltjesIntegralProcess B W A · ω) = stieltjesIntegral B (W · ω) (A · ω) :=
    funext fun s ↦ stieltjesIntegralProcess_apply s ω
  rw [h_eq, ← Icc_bot]
  exact (eVariationOn.mono _ (Icc_subset_Icc_right htT)).trans
    (eVariationOn_stieltjesIntegral_Icc_le (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)
      (hWA ω T) le_rfl)

/-- For a square-integrable martingale `M`, an `M`-integrable predictable process `W` with
`∫ ‖W‖² dμ_M < ∞`, a process `Z` indistinguishable from `∫ B (W, dM)` and `|K| ≤ 1`:
`E (sup_t ‖(∫ K dZ)_t‖)² ≤ 4 ‖B‖² ∫ ‖W‖² dμ_M`. -/
lemma IsSquareIntegrable.lintegral_iSup_stochIntegral_stochIntegral_sq_le {M : ι → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W)
    (hW_fin : ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) < ∞)
    (hWM : IsStochIntegrable B W M 𝓕 P) {Z : ι → Ω → G}
    (hZ_rc : ∀ ω, IsRightContinuous (Z · ω)) (hZ_meas : ∀ t, StronglyMeasurable (Z t))
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral B W M 𝓕 P t ω) {K : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) (hK1 : ∀ t ω, |K t ω| ≤ 1) :
    ∫⁻ ω, (⨆ t, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ‖B‖ₑ ^ 2 * ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
  have hW_mem := hW.memLp_two_of_lintegral_lt_top hW_fin
  have h_agree := hM.ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable hW hW_mem hWM
  have hX : ‖hW.toL2Predictable hW_mem‖ₑ ^ 2
      = ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hW.coeFn_toL2Predictable hW_mem),
      eLpNorm_trim 𝓕.predictable_le_prod hW,
      eLpNorm_two_sq (hW.mono 𝓕.predictable_le_prod).aestronglyMeasurable]
    rfl
  have hL_le : ‖stochasticIntegralL2 B hM (hW.toL2Predictable hW_mem)‖ₑ
      ≤ ‖B‖ₑ * ‖hW.toL2Predictable hW_mem‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (((stochasticIntegralL2 B hM).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_stochasticIntegralL2_le hM) (norm_nonneg _)))
  generalize stochasticIntegralL2 B hM (hW.toL2Predictable hW_mem) = L at h_agree hL_le
  have hL := L.isSquareIntegrable_coe
  have hLs : IsSemimartingale (L : ι → Ω → G) 𝓕 P := hL.martingale.isSemimartingale hL.cadlag
  have hKL : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) K (L : ι → Ω → G) 𝓕 P :=
    hLs.isStochIntegrable_of_bddAbove hK fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ by
      rw [← hs]
      exact (Real.norm_eq_abs _).trans_le (hK1 s ω)⟩
  have h_congr := stochIntegral_congr hLs.isRightContinuous hLs.stronglyMeasurable hZ_rc hZ_meas
    hKL (by
      filter_upwards [hZ_eq, h_agree] with ω h1 h2 t
      rw [h1 t, h1 ⊥, h2 t, h2 ⊥])
  calc ∫⁻ ω, (⨆ t, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ) ^ 2 ∂P
      = ∫⁻ ω, (⨆ t, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (L : ι → Ω → G) 𝓕 P t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h_congr] with ω hω
        simp_rw [hω]
    _ ≤ 4 * ⨆ t, ∫⁻ ω, ‖(L : ι → Ω → G) t ω‖ₑ ^ 2 ∂P :=
        hL.lintegral_iSup_stochIntegral_sq_le hK hK1
    _ = 4 * ‖L‖ₑ ^ 2 := by
        rw [SquareIntegrable.enorm_eq_iSup, ENNReal.iSup_pow]
        congr 1
        refine iSup_congr fun t ↦ (eLpNorm_two_sq ?_).symm
        exact ((hL.martingale.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
    _ ≤ 4 * (‖B‖ₑ * ‖hW.toL2Predictable hW_mem‖ₑ) ^ 2 := by gcongr
    _ = 4 * ‖B‖ₑ ^ 2 * ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
        rw [mul_pow, hX, mul_assoc]


/-- The supremum of the norm of the stochastic integral of a bounded predictable process against a
semimartingale is almost everywhere measurable. -/
lemma IsSemimartingale.aemeasurable_iSup_enorm_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    AEMeasurable (fun ω ↦ ⨆ t, ‖stochIntegral B V X 𝓕 P t ω‖ₑ) P := by
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral (B := B) hV h_le
  refine (measurable_iSup_enorm P hY.stronglyAdapted hY.isRightContinuous).aemeasurable.congr ?_
  filter_upwards [hY_eq] with ω hω
  simp_rw [hω]

/-- The bound behind `IsSemimartingale.tendstoEmery_decompositionIntegral`. Let `D` be a
semimartingale whose increments are those of `Z + ∫ B (W, dA)`, for a semimartingale `Z`
indistinguishable from `∫ B (W, dN)`, and let `τ` be a stopping time such that `1_{τ > ⊥} N^τ` is
square integrable. For `|K| ≤ 1` and `η + η ≤ ε`, `P(sup_{t ≤ T} ‖(∫ K dD)_t‖ ≥ ε)` is at most
`P(τ ≤ T) + 4 ‖B‖² ‖W‖²_{L²(N^τ)} / η² + P(|∫ B (W, dA)|_T ≥ η)`. -/
lemma IsSemimartingale.measure_le_iSup_stochIntegral_le {D Z : ι → Ω → G}
    (hD : IsSemimartingale D 𝓕 P) (hZ : IsSemimartingale Z 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hA_ad : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W) (hWN : IsStochIntegrable B W N 𝓕 P)
    (hWA : StieltjesIntegrable W A) (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral B W N 𝓕 P t ω)
    (hD_eq : ∀ᵐ ω ∂P, ∀ t, D t ω - D ⊥ ω = Z t ω + stieltjesIntegralProcess B W A t ω)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hNτ : IsSquareIntegrable (MeasureTheory.stopIndicator τ N) 𝓕 P)
    (hW_fin : ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2
      ∂(predQuadVariationMeasure (MeasureTheory.stopIndicator τ N) P 𝓕) < ∞)
    {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K) (hK1 : ∀ t ω, |K t ω| ≤ 1) (T : ι)
    {ε η : ℝ≥0∞} (hη : η ≠ 0) (hη_top : η ≠ ∞) (hεη : η + η ≤ ε) :
    P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K D 𝓕 P t ω‖ₑ}
      ≤ P {ω | τ ω ≤ T}
        + 4 * ‖B‖ₑ ^ 2 * (∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2
          ∂(predQuadVariationMeasure (MeasureTheory.stopIndicator τ N) P 𝓕)) / η ^ 2
        + P {ω | η ≤ ENNReal.ofReal
          (variationProcess (stieltjesIntegralProcess B W A) ⊥ T ω)} := by
  set S := stieltjesIntegralProcess B W A with hS_def
  have hS_fv : HasFiniteVariation S := hasFiniteVariation_stieltjesIntegralProcess hA hWA
  have hS_ad : StronglyAdapted 𝓕 S :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_ad hA hW hWA
  have hSs : IsSemimartingale S 𝓕 P := hS_fv.isSemimartingale hS_ad
  have hN_rc (ω : Ω) : IsRightContinuous (N · ω) := (hN_cadlag ω).isRightContinuous
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  have hZS : IsSemimartingale (Z + S) 𝓕 P := hZ.add hSs
  -- `∫ K dD = ∫ K dZ + ∫ K dS`
  have h_congr := stochIntegral_congr hZS.isRightContinuous hZS.stronglyMeasurable
    hD.isRightContinuous hD.stronglyMeasurable
    (hZS.isStochIntegrable_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_bdd) (by
      filter_upwards [hD_eq] with ω hω t
      have h_bot := hω ⊥
      simp only [sub_self, hS_def, stieltjesIntegralProcess_bot, Pi.zero_apply,
        add_zero] at h_bot
      simp only [Pi.add_apply, hω t, ← h_bot, hS_def, stieltjesIntegralProcess_bot,
        Pi.zero_apply, add_zero, sub_zero])
  have h_add := hZ.stochIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ) hSs hK hK_bdd
  have h_FV := hS_fv.stochIntegral_ae_eq_stieltjesIntegralProcess
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (P := P) hS_ad hK fun ω t ↦ by
      refine ne_top_of_le_ne_top (measure_Ioc_lt_top (a := ⊥) (b := t) (μ :=
        stieltjesMeasureOfMono (variationProcess S ⊥ · ω))).ne ?_
      rw [← setLIntegral_one]
      refine lintegral_mono fun s ↦ ?_
      rw [← one_pow (M := ℝ≥0∞) 2]
      refine pow_le_pow_left₀ zero_le ?_ 2
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (hK_le s ω)
  -- stopping the martingale part at `τ`
  have h_stop := ProbabilityTheory.stochIntegral_stopIndicator hZ.isRightContinuous
    hZ.stronglyAdapted
    (hZ.isStochIntegrable_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_bdd) hτ
  set Iτ := stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (MeasureTheory.stopIndicator τ Z) 𝓕 P
   
  have h_sub : ∀ᵐ ω ∂P, ω ∈ {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K D 𝓕 P t ω‖ₑ} →
      ω ∈ ({ω | τ ω ≤ T} ∪ {ω | η ≤ ⨆ t, ‖Iτ t ω‖ₑ})
        ∪ {ω | η ≤ ENNReal.ofReal (variationProcess S ⊥ T ω)} := by
    filter_upwards [h_congr, h_add, h_FV, h_stop] with ω h1 h2 h3 h4 hω
    by_contra h_not
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hω
    obtain ⟨⟨hτT, hIτ⟩, hvar⟩ := h_not
    refine absurd hω (not_le.2 ?_)
    calc ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K D 𝓕 P t ω‖ₑ
        ≤ (⨆ t, ‖Iτ t ω‖ₑ) + ENNReal.ofReal (variationProcess S ⊥ T ω) := by
          refine iSup₂_le fun t ht ↦ ?_
          rw [h1 t, h2 t, h3 t]
          refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
          · have h_eq : stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω = Iτ t ω := by
              rw [h4 t, MeasureTheory.stopIndicator_apply_of_lt
                ((WithTop.coe_le_coe.2 ht).trans_lt hτT)]
            rw [h_eq]
            exact le_iSup (fun t ↦ ‖Iτ t ω‖ₑ) t
          · exact (enorm_stieltjesIntegralProcess_lsmul_le hS_fv hK1 t ω).trans
              (ENNReal.ofReal_le_ofReal (hS_fv.monotone_variationProcess ω ht))
      _ < η + η := ENNReal.add_lt_add hIτ hvar
      _ ≤ ε := hεη
  -- the martingale part, by Markov's inequality and the isometry
  obtain ⟨C, hC, hW_int⟩ := hWN
  have hZτ_eq : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stopIndicator τ Z t ω
      = stochIntegral B W (MeasureTheory.stopIndicator τ N) 𝓕 P t ω := by
    filter_upwards [hZ_eq,
      ProbabilityTheory.stochIntegral_stopIndicator hN_rc hN_ad ⟨C, hC, hW_int⟩ hτ]
      with ω h1 h2 t
    rw [h2 t]
    exact stopIndicator_apply_congr rfl fun s _ ↦ h1 s
  have h_L2 := hNτ.lintegral_iSup_stochIntegral_stochIntegral_sq_le hW hW_fin
    ⟨C, hC.stopIndicator τ, hW_int⟩ (hZ.stopIndicator hτ).isRightContinuous
    (hZ.stopIndicator hτ).stronglyMeasurable hZτ_eq hK hK1
  have h_meas : AEMeasurable (fun ω ↦ (⨆ t, ‖Iτ t ω‖ₑ) ^ 2) P :=
    (hZ.stopIndicator hτ).aemeasurable_iSup_enorm_stochIntegral hK hK_le |>.pow_const 2
  have h_markov : P {ω | η ≤ ⨆ t, ‖Iτ t ω‖ₑ}
      ≤ 4 * ‖B‖ₑ ^ 2 * (∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2
        ∂(predQuadVariationMeasure (MeasureTheory.stopIndicator τ N) P 𝓕)) / η ^ 2 := by
    calc P {ω | η ≤ ⨆ t, ‖Iτ t ω‖ₑ}
        ≤ P {ω | η ^ 2 ≤ (⨆ t, ‖Iτ t ω‖ₑ) ^ 2} :=
          measure_mono fun ω (hω : η ≤ _) ↦ pow_le_pow_left₀ zero_le hω 2
      _ ≤ (∫⁻ ω, (⨆ t, ‖Iτ t ω‖ₑ) ^ 2 ∂P) / η ^ 2 :=
          meas_ge_le_lintegral_div h_meas (pow_ne_zero 2 hη) (ENNReal.pow_ne_top hη_top)
      _ ≤ _ := by gcongr
  calc P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K D 𝓕 P t ω‖ₑ}
      ≤ P (({ω | τ ω ≤ T} ∪ {ω | η ≤ ⨆ t, ‖Iτ t ω‖ₑ})
        ∪ {ω | η ≤ ENNReal.ofReal (variationProcess S ⊥ T ω)}) := measure_mono_ae h_sub
    _ ≤ P {ω | τ ω ≤ T} + P {ω | η ≤ ⨆ t, ‖Iτ t ω‖ₑ}
        + P {ω | η ≤ ENNReal.ofReal (variationProcess S ⊥ T ω)} :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by gcongr

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Let `W n` be predictable processes with `‖W n‖ ≤ c ‖V‖`, for a process `V` integrable against
`dA`, converging pointwise to `0`. Then the variations of `∫ B (W n, dA)` on `[⊥, T]` converge to
`0` in probability. -/
lemma tendsto_measure_le_ofReal_variationProcess_stieltjesIntegralProcess
    (hA : HasFiniteVariation A) (hVA : StieltjesIntegrable V A) {W : ℕ → ι → Ω → E}
    (hW : ∀ n, IsStronglyPredictable 𝓕 (W n)) {c : ℝ} (hW_le : ∀ n t ω, ‖W n t ω‖ ≤ c * ‖V t ω‖)
    (hW_lim : ∀ t ω, Tendsto (fun n ↦ W n t ω) atTop (𝓝 0))
    (hS_ad : ∀ n, StronglyAdapted 𝓕 (stieltjesIntegralProcess B (W n) A)) (T : ι) {η : ℝ≥0∞}
    (hη : η ≠ 0) :
    Tendsto (fun n ↦ P {ω | η ≤ ENNReal.ofReal
      (variationProcess (stieltjesIntegralProcess B (W n) A) ⊥ T ω)}) atTop (𝓝 0) := by
  have hWA (n : ℕ) : StieltjesIntegrable (W n) A := fun ω t ↦
    ((show Integrable (V · ω) (stieltjesMeasureIic (A · ω) t).variation from
      hVA ω t).norm.const_mul c).mono'
      ((hW n).isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω t)
      (ae_of_all _ fun x ↦ hW_le n x ω)
  have hS_fv (n : ℕ) := hasFiniteVariation_stieltjesIntegralProcess (B := B) hA (hWA n)
  have h_meas (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ variationProcess (stieltjesIntegralProcess B (W n) A) ⊥ T ω) P :=
    (((hS_ad n).measurable_variationProcess_of_continuousWithinAt_Ioi
      (fun ω ↦ (hS_fv n).isRightContinuous ω) bot_le).mono (𝓕.le T) le_rfl).aestronglyMeasurable
  have h_lim (ω : Ω) :
      Tendsto (fun n ↦ variationProcess (stieltjesIntegralProcess B (W n) A) ⊥ T ω) atTop
        (𝓝 0) := by
    have hV_int : Integrable (V · ω) (stieltjesMeasureIic (A · ω) T).variation := hVA ω T
    have h_dct : Tendsto (fun n ↦ ∫⁻ x in Ioc ⊥ T, ‖W n x ω‖ₑ
        ∂(stieltjesMeasureIic (A · ω) T).variation) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence' (fun x ↦ ENNReal.ofReal c * ‖V x ω‖ₑ)
        (F := fun n x ↦ ‖W n x ω‖ₑ) (f := 0)
        (μ := ((stieltjesMeasureIic (A · ω) T).variation).restrict (Ioc ⊥ T))
        (fun n ↦ ((hW n).isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω
          T).restrict.eNorm)
        (fun n ↦ ae_of_all _ fun x ↦ by
          change ‖W n x ω‖ₑ ≤ ENNReal.ofReal c * ‖V x ω‖ₑ
          rw [← ofReal_norm, ← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal (hW_le n x ω)).trans_eq
            (ENNReal.ofReal_mul' (norm_nonneg _)))
        (by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ne_top_of_le_ne_top hV_int.2.ne (setLIntegral_le_lintegral _ _)))
        (ae_of_all _ fun x ↦ by simpa using (hW_lim x ω).eNorm)
      simpa using h
    have h_up : Tendsto (fun n ↦ ‖B‖ₑ * ∫⁻ x in Ioc ⊥ T, ‖W n x ω‖ₑ
        ∂(stieltjesMeasureIic (A · ω) T).variation) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) h_dct (Or.inr (by simp))
      rwa [mul_zero] at h
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal
        (variationProcess (stieltjesIntegralProcess B (W n) A) ⊥ T ω)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_up (fun n ↦ zero_le)
        fun n ↦ ofReal_variationProcess_stieltjesIntegralProcess_le hA (hWA n) le_rfl ω
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa [Function.comp_def, ENNReal.toReal_ofReal (variationProcess_nonneg _ bot_le _)]
      using h
  have h := tendstoInMeasure_of_tendsto_ae (g := fun _ ↦ (0 : ℝ)) h_meas (ae_of_all _ h_lim)
    η (pos_iff_ne_zero.2 hη)
  refine h.congr fun n ↦ ?_
  congr 1
  ext ω
  simp [edist_dist, abs_of_nonneg (variationProcess_nonneg _ bot_le _)]

/-- **Dominated convergence theorem in the Émery topology**: let `U` be integrable for a
decomposition of `X` and let `V' n` be predictable processes with `‖V' n‖ ≤ ‖U‖` converging
pointwise to `V`. If `Y' n` and `Y` are semimartingales indistinguishable from `∫ B (V' n, dX)` and
`∫ B (V, dX)`, then `Y' n → Y` in the Émery topology.

For `|K| ≤ 1`, `∫ K d(Y' n - Y)` is the sum of `∫ K dZ n`, for a locally square-integrable
martingale `Z n` indistinguishable from `∫ B (V' n - V, dN)`, and of the Stieltjes integral
`∫ K dS n` for `S n = ∫ B (V' n - V, dA)`, where `X = X_⊥ + N + A` is a decomposition for `U`. The
second one is bounded by the variation of `S n`, at most `‖B‖ ∫ ‖V' n - V‖ d|A|`. On the stochastic
intervals of `IsLocallySquareIntegrable.exists_isLocalizingSequence_lintegral_lt_top`, which do not
depend on `n`, the first one is bounded in `L²` by `2 ‖B‖ ‖V' n - V‖_{L²(N)}`. -/
theorem IsSemimartingale.tendstoEmery_decompositionIntegral (hX : IsSemimartingale X 𝓕 P)
    {U : ι → Ω → E} (hU : IsDecompositionIntegrable U X 𝓕 P) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ ‖U t ω‖)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω)))
    {Y' : ℕ → ι → Ω → G} {Y : ι → Ω → G} (hY' : ∀ n, IsSemimartingale (Y' n) 𝓕 P)
    (hY'_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y' n t ω = ((V' n) ●ᵈ[B; 𝓕, P] X) t ω)
    (hY : IsSemimartingale Y 𝓕 P)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = (V ●ᵈ[B; 𝓕, P] X) t ω) :
    TendstoEmery 𝓕 P Y' Y := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hU_pred, hUN, hUA⟩ := hU
  have hV_pred : IsStronglyPredictable 𝓕 V :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ hV' n) (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
  have h_le_lim (t : ι) (ω : Ω) : ‖V t ω‖ ≤ ‖U t ω‖ :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp (h_lim t ω)) fun n ↦ h_le n t ω
  have hVN := ae_lintegral_ne_top_of_norm_le hUN h_le_lim
  -- the differences `W n = V' n - V`
  set W : ℕ → ι → Ω → E := fun n t ω ↦ V' n t ω - V t ω
  have hW (n : ℕ) : IsStronglyPredictable 𝓕 (W n) := (hV' n).sub hV_pred
  have hW_le (n : ℕ) (t : ι) (ω : Ω) : ‖W n t ω‖ ≤ ‖(2 : ℝ) • U t ω‖ := by
    rw [norm_smul, Real.norm_two, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h_le n t ω) (h_le_lim t ω))
  have hW_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ W n t ω) atTop (𝓝 0) := by
    simpa using (h_lim t ω).sub_const (V t ω)
  have h2UN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖(2 : ℝ) • U s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞ := by
    filter_upwards [hUN] with ω hω t
    simp_rw [eNorm_smul, mul_pow]
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) (hω t)
  have hV'N (n : ℕ) := ae_lintegral_ne_top_of_norm_le hUN (h_le n)
  have hWN (n : ℕ) := ae_lintegral_ne_top_of_norm_le h2UN (hW_le n)
  -- integrability against `dA`, by domination
  have h_int {U' : ι → Ω → E} (hU' : IsStronglyPredictable 𝓕 U') {c : ℝ}
      (hUV : ∀ t ω, ‖U' t ω‖ ≤ c * ‖U t ω‖) : StieltjesIntegrable U' A := fun ω t ↦
    ((show Integrable (U · ω) (stieltjesMeasureIic (A · ω) t).variation from
      hUA ω t).norm.const_mul c).mono'
      (hU'.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω t)
      (ae_of_all _ fun x ↦ hUV x ω)
  have hV'A (n : ℕ) := h_int (hV' n) (c := 1) (by simpa using h_le n)
  have hVA := h_int hV_pred (c := 1) (by simpa using h_le_lim)
  have hWA (n : ℕ) := h_int (hW n) (c := 2) fun t ω ↦ by
    have := hW_le n t ω
    rwa [norm_smul, Real.norm_two] at this
  -- the martingale parts `Z n` and the finite variation parts `S n`
  have hZ (n : ℕ) := hN.exists_isLocallySquareIntegrable_stochIntegral_of_ae (B := B) hN_ad
    hN_cadlag (hW n) (hWN n)
  choose Z hZ_loc hZ_ad hZ_cadlag hZ_bot hZ_eq using hZ
  set S : ℕ → ι → Ω → G := fun n ↦ stieltjesIntegralProcess B (W n) A with hS_def
  have hS_fv (n : ℕ) : HasFiniteVariation (S n) :=
    hasFiniteVariation_stieltjesIntegralProcess hA (hWA n)
  have hS_ad (n : ℕ) : StronglyAdapted 𝓕 (S n) :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_ad hA (hW n) (hWA n)
  have hZs (n : ℕ) : IsSemimartingale (Z n) 𝓕 P :=
    IsLocalMartingale.isSemimartingale ((hZ_loc n).mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩)
      (hZ_ad n) (hZ_cadlag n)
  -- `Y' n - Y = Z n + S n` up to indistinguishability
  have hY'_dec (n : ℕ) := hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag
    hA_ad hA hXNA (hV' n) (hV'N n) (hV'A n)
  have hY_dec := hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA
      hXNA
    hV_pred hVN hVA
  have h_diff (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y' n t ω - Y t ω = Z n t ω + S n t ω := by
    filter_upwards [hY'_eq n, hY_eq, hY'_dec n, hY_dec, hZ_eq n,
      hN.stochIntegral_add_of_ae (B := B) hN_ad hN_cadlag (hW n) (hWN n) hV_pred hVN]
      with ω h1 h2 h3 h4 h5 h6 t
    have hV'_eq : V' n = W n + V := by
      ext t ω
      simp [W]
    rw [h1 t, h2 t, h3 t, h4 t, h5 t, hV'_eq, h6 t, stieltjesIntegralProcess_add_left (hWA n) hVA]
    simp only [Pi.add_apply, S]
    abel
  -- the values at `⊥`
  have h_bot (n : ℕ) : ∀ᵐ ω ∂P, Y' n ⊥ ω = Y ⊥ ω := by
    filter_upwards [hY'_eq n, hY_eq, hY'_dec n, hY_dec] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp
  refine ⟨fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
    filter_upwards [h_bot n] with ω hω
    simp [hω, hε.ne']
  -- the localizing sequence, which does not depend on `n`
  obtain ⟨τ, hτ, hτN⟩ := hN.exists_isLocalizingSequence_lintegral_lt_top hN_cadlag hU_pred hUN
  set ε₁ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  have hε₁_top : ε₁ ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  set η := ε₁ / 2
  have hη : η ≠ 0 := (ENNReal.half_pos hε₁.ne').ne'
  have hη_top : η ≠ ∞ := ENNReal.div_ne_top hε₁_top two_ne_zero
  have hηε : η + η ≤ ε := (ENNReal.add_halves ε₁).trans_le (min_le_left _ _)
  -- the domination of `‖W n‖²` in `L²(N^{τ k})`
  have hW_sq (n : ℕ) (p : ι × Ω) : ‖W n p.1 p.2‖ₑ ^ 2 ≤ 4 * ‖U p.1 p.2‖ₑ ^ 2 := by
    calc ‖W n p.1 p.2‖ₑ ^ 2 ≤ ‖(2 : ℝ) • U p.1 p.2‖ₑ ^ 2 :=
          pow_le_pow_left₀ zero_le (eNorm_le_iff_norm_le.2 (hW_le n p.1 p.2)) 2
      _ = 4 * ‖U p.1 p.2‖ₑ ^ 2 := by
          rw [eNorm_smul, mul_pow, ← ofReal_norm, Real.norm_two, ENNReal.ofReal_ofNat]
          norm_num
  have h4V (k : ℕ) : ∫⁻ p, 4 * ‖U p.1 p.2‖ₑ ^ 2
      ∂(predQuadVariationMeasure (MeasureTheory.stopIndicator (τ k) N) P 𝓕) < ∞ := by
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp) (hτN k).2
  have hW_fin (n k : ℕ) : ∫⁻ p, ‖W n p.1 p.2‖ₑ ^ 2
      ∂(predQuadVariationMeasure (MeasureTheory.stopIndicator (τ k) N) P 𝓕) < ∞ :=
    (lintegral_mono (hW_sq n)).trans_lt (h4V k)
  -- the bound for each `n`, `k` and `K`
  have h_bound (n k : ℕ) (K : ι → Ω → ℝ) (hK : IsStronglyPredictable 𝓕 K)
      (hK1 : ∀ t ω, |K t ω| ≤ 1) :=
    ((hY' n).sub hY).measure_le_iSup_stochIntegral_le (hZs n) hN_ad hN_cadlag hA_ad hA (hW n)
      (hN.isStochIntegrable_of_ae hN_ad hN_cadlag (hW n) (hWN n)) (hWA n) (hZ_eq n)
      (by
        filter_upwards [h_diff n] with ω hω t
        have h_bot := hω ⊥
        simp only [hZ_bot n, Pi.zero_apply, zero_add, hS_def, stieltjesIntegralProcess_bot]
          at h_bot
        simp only [Pi.sub_apply]
        rw [h_bot, sub_zero, hω t])
      (hτ.isStoppingTime k) (hτN k).1 (hW_fin n k) hK hK1 T hη hη_top hηε
  -- the three terms of the bound tend to `0`
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by simp)
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.1 (hτ.tendsto_measure_le T) (δ / 3) hδ3
  have h_dct : Tendsto (fun n ↦ ∫⁻ p, ‖W n p.1 p.2‖ₑ ^ 2
      ∂(predQuadVariationMeasure (MeasureTheory.stopIndicator (τ k) N) P 𝓕)) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence
      (fun p : ι × Ω ↦ 4 * ‖U p.1 p.2‖ₑ ^ 2) (F := fun n (p : ι × Ω) ↦ ‖W n p.1 p.2‖ₑ ^ 2)
      (f := 0) (fun n ↦ ((hW n).mono 𝓕.predictable_le_prod).eNorm.pow_const 2)
      (fun n ↦ ae_of_all _ (hW_sq n)) (h4V k).ne
      (ae_of_all _ fun p ↦ by simpa using ENNReal.Tendsto.pow (n := 2) (hW_lim p.1 p.2).eNorm)
    simpa using h
  have h_mart : Tendsto (fun n ↦ 4 * ‖B‖ₑ ^ 2 * (∫⁻ p, ‖W n p.1 p.2‖ₑ ^ 2
      ∂(predQuadVariationMeasure (MeasureTheory.stopIndicator (τ k) N) P 𝓕)) / η ^ 2)
      atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.const_mul (a := 4 * ‖B‖ₑ ^ 2) h_dct
      (Or.inr (ENNReal.mul_ne_top (by simp) (by simp)))
    rw [mul_zero] at h₁
    have h₂ := ENNReal.Tendsto.div_const (b := η ^ 2) h₁ (Or.inr (pow_ne_zero 2 hη))
    rwa [ENNReal.zero_div] at h₂
  have h_fv := tendsto_measure_le_ofReal_variationProcess_stieltjesIntegralProcess (B := B) (P := P)
    hA hUA hW (c := 2) (fun n t ω ↦ by
      have := hW_le n t ω
      rwa [norm_smul, Real.norm_two] at this) hW_lim hS_ad T hη
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.1 h_mart (δ / 3) hδ3
  obtain ⟨N₂, hN₂⟩ := ENNReal.tendsto_atTop_zero.1 h_fv (δ / 3) hδ3
  refine ⟨max N₁ N₂, fun n hn ↦ iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hK1 ↦ ?_⟩
  calc _ ≤ _ := h_bound n k K hK hK1
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add (hk k le_rfl)
        (hN₁ n (le_of_max_le_left hn))) (hN₂ n (le_of_max_le_right hn))
    _ = δ := ENNReal.add_thirds δ

/-- **Convergence in the Émery topology implies convergence in ucp**, for semimartingales: the
integral of `K = 1_{(⊥, ∞)}` against `Y n - Y'` is `Y n - Y' - (Y n ⊥ - Y' ⊥)`. -/
lemma TendstoEmery.tendstoUcp {Y : ℕ → ι → Ω → G} {Y' : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Y') (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY' : IsSemimartingale Y' 𝓕 P) :
    TendstoUcp P Y Y' := by
  intro T ε hε
  set K : ι → Ω → ℝ := fun (s : ι) _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hK_def
  have hK : IsStronglyPredictable 𝓕 K :=
    StronglyMeasurable.ite (isStoppingTime_const' 𝓕 ⊥).measurableSet_predictable_setOf_le
      stronglyMeasurable_const stronglyMeasurable_const
  have hK1 (t : ι) (ω : Ω) : |K t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- the bound for each `n`
  have h_le (n : ℕ) : P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Y' t ω‖ₑ}
      ≤ P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ}
        + P {ω | ε / 2 ≤ edist (Y n ⊥ ω) (Y' ⊥ ω)} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [((hY n).sub hY').ae_stochIntegral_const (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (1 : ℝ)] with ω hω hεω
    by_contra h_not
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hεω
    refine (lt_of_le_of_lt (iSup₂_le fun t _ ↦ ?_) (ENNReal.add_lt_add h_not.1 h_not.2)).not_ge
      (hεω.trans_eq' (ENNReal.add_halves ε).symm)
    have h_eq := hω t
    simp only [ContinuousLinearMap.lsmul_apply, one_smul, Pi.sub_apply] at h_eq
    calc ‖Y n t ω - Y' t ω‖ₑ
        = ‖(Y n t ω - Y' t ω - (Y n ⊥ ω - Y' ⊥ ω)) + (Y n ⊥ ω - Y' ⊥ ω)‖ₑ := by
          rw [sub_add_cancel]
      _ ≤ ‖Y n t ω - Y' t ω - (Y n ⊥ ω - Y' ⊥ ω)‖ₑ + ‖Y n ⊥ ω - Y' ⊥ ω‖ₑ := eNorm_add_le _ _
      _ ≤ _ := by
          rw [← h_eq, eDist_eq_eNorm_sub]
          gcongr
          exact le_iSup₂ (f := fun (s : ι) (_ : s ≤ T) ↦ ‖stochIntegral
            (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P s ω‖ₑ) t ‹_›
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) h_le
  have h₁ : Tendsto (fun n ↦ P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T (ε / 2) hε2)
      (fun _ ↦ zero_le) fun n ↦ ?_
    exact le_iSup₂ (f := fun K' (_ : IsStronglyPredictable 𝓕 K') ↦ ⨆ (_ : ∀ t ω, |K' t ω| ≤ 1),
    P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K'
      (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ}) K hK |>.trans' (le_iSup_of_le hK1 le_rfl)
  simpa using h₁.add (h.1 (ε / 2) hε2)

/-- A sequence of semimartingales converging in the Émery topology to a semimartingale is a Cauchy
sequence in the Émery topology. -/
lemma TendstoEmery.cauchyEmery {Y : ℕ → ι → Ω → G} {Y' : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Y') (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY' : IsSemimartingale Y' 𝓕 P) :
    CauchyEmery 𝓕 P Y := by
  have h_prod {g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun p : ℕ × ℕ ↦ g p.1 + g p.2) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa using (hg.comp tendsto_fst).add (hg.comp tendsto_snd)
  have h_half {a b ε : ℝ≥0∞} (h : ε ≤ a + b) : ε / 2 ≤ a ∨ ε / 2 ≤ b := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have := h.trans_lt (ENNReal.add_lt_add hcon.1 hcon.2)
    rw [ENNReal.add_halves] at this
    exact lt_irrefl ε this
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h_prod (h.1 (ε / 2) (ENNReal.half_pos hε.ne'))) (fun _ ↦ zero_le) fun p ↦ ?_
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    exact h_half ((show ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω) from hω).trans
      (edist_triangle_right _ _ _))
  have hD (n : ℕ) : IsSemimartingale (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P := (hY n).sub hY'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h_prod (h.2 T (ε / 2) (ENNReal.half_pos hε.ne'))) (fun _ ↦ zero_le) fun p ↦ ?_
  refine iSup₂_le fun K hK ↦ iSup_le fun hK1 ↦ ?_
  -- `∫ K d(Y n - Y m) = ∫ K d(Y n - Y') - ∫ K d(Y m - Y')`
  obtain ⟨C₁, hC₁⟩ := (hD p.1).exists_isControlProcess
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  obtain ⟨C₂, hC₂⟩ := (hD p.2).exists_isControlProcess
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  have h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) := fun ω t ↦
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK1 s ω)⟩
  have h_sub := (ProbabilityTheory.stochIntegral_sub_right (hD p.1).isRightContinuous
    (hD p.1).stronglyMeasurable (hD p.2).isRightContinuous (hD p.2).stronglyMeasurable hC₁ hC₂
    (.of_bddAbove hK h_bdd) (.of_bddAbove hK h_bdd)).2
  have h_eq : (fun t ω ↦ Y p.1 t ω - Y' t ω) - (fun t ω ↦ Y p.2 t ω - Y' t ω)
      = fun t ω ↦ Y p.1 t ω - Y p.2 t ω := by
    ext t ω
    simp
  rw [h_eq] at h_sub
  set S₁ := {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
    (fun t ω ↦ Y p.1 t ω - Y' t ω) 𝓕 P t ω‖ₑ}
  set S₂ := {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
    (fun t ω ↦ Y p.2 t ω - Y' t ω) 𝓕 P t ω‖ₑ}
  refine (measure_mono_ae (t := S₁ ∪ S₂) ?_).trans
    ((measure_union_le S₁ S₂).trans (add_le_add ?_ ?_))
  · filter_upwards [h_sub] with ω hω h_mem
    refine h_half ((show ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      K (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω‖ₑ from h_mem).trans
      (iSup₂_le fun t ht ↦ ?_))
    rw [hω t]
    exact eNorm_sub_le.trans (add_le_add
      (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ Y p.1 t ω - Y' t ω) 𝓕 P t ω‖ₑ) t ht)
      (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ Y p.2 t ω - Y' t ω) 𝓕 P t ω‖ₑ) t ht))
  · apply le_iSup₂_of_le K hK
    apply le_iSup_of_le hK1
    exact le_rfl
  · apply le_iSup₂_of_le K hK
    apply le_iSup_of_le hK1
    exact le_rfl

-- TODO: unused
/-- **The integrals of the truncations of an integrable process form a Cauchy sequence in the Émery
topology**, for a semimartingale with values in a Hilbert space: they converge to `∫ V dX`
(`IsSemimartingale.tendstoEmery_decompositionIntegral`). -/
theorem IsSemimartingale.cauchyEmery_of_isDecompositionIntegrable (hX : IsSemimartingale X 𝓕 P)
    {V : ι → Ω → ℝ} (hVX : IsDecompositionIntegrable V X 𝓕 P) {Y : ℕ → ι → Ω → F}
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    CauchyEmery 𝓕 P Y := by
  have hV := hVX.isStronglyPredictable
  obtain ⟨Z, hZ, hZ_eq⟩ := hX.exists_isSemimartingale_decompositionIntegral
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) hVX
  refine (hX.tendstoEmery_decompositionIntegral hVX
    (V' := fun n t ω ↦ if |V t ω| ≤ n then V t ω else 0) (fun n ↦ hV.ite_abs_le n)
    (fun n t ω ↦ ?_) (fun t ω ↦ ?_) hY (fun n ↦ ?_) hZ hZ_eq).cauchyEmery hY hZ
  · split_ifs <;> simp
  · obtain ⟨N, hN⟩ := exists_nat_ge |V t ω|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [hN.trans (Nat.cast_le.2 hn)]
  · filter_upwards [hY_eq n, hX.decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (hV.ite_abs_le n)
      fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ Real.norm_ite_abs_le_le n.cast_nonneg⟩] with ω h1 h2 t
    rw [h1 t, h2 t]

/-! ### Boundedness and Cauchy sequences in ucp -/

/-- **Boundedness of the integrals against a semimartingale**: for every `T` and `δ > 0` there is
`a < ∞` such that `P(sup_{t ≤ T} ‖(∫ K dZ)_t‖ ≥ a) ≤ δ` for every predictable real process `K`
with `|K| ≤ 1`. This follows from the inequality of Lenglart type
`ProbabilityTheory.measure_le_iSup_stochIntegral_le` for a control process of `Z`. -/
lemma IsSemimartingale.exists_measure_le_iSup_stochIntegral_le {Z : ι → Ω → G}
    (hZ : IsSemimartingale Z 𝓕 P) (T : ι) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K → (∀ t ω, |K t ω| ≤ 1) →
      P {ω | a ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ} ≤ δ := by
  obtain ⟨C, hC⟩ := hZ.exists_isControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- the control at time `T` is finite, so `P(n ≤ C_T²) → 0`
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (C T ω) ^ 2
  have hf_meas : Measurable f :=
    (((hC.adapted T).mono (𝓕.le T) le_rfl).ennreal_ofReal).pow_const 2
  have h_lim : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ≥0∞) ≤ f ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ ↦ {ω | (n : ℝ≥0∞) ≤ f ω})
      (fun n ↦ (measurableSet_le measurable_const hf_meas).nullMeasurableSet)
      (fun n m hnm ω (hω : (m : ℝ≥0∞) ≤ f ω) ↦ (Nat.cast_le.2 hnm).trans hω)
      ⟨0, measure_ne_top _ _⟩
    have h_empty : (⋂ n : ℕ, {ω | (n : ℝ≥0∞) ≤ f ω}) = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top :
        f ω ≠ ∞)
      exact absurd (mem_iInter.1 hω n) (not_le.2 hn)
    rw [h_empty, measure_empty] at h
    exact h
  obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_atTop_zero.1 h_lim) (δ / 2) hδ2
  -- the first term of the inequality of Lenglart type
  obtain ⟨m₀, hm₀⟩ := (ENNReal.tendsto_atTop_zero.1 (ENNReal.tendsto_div_natCast_sq_nhds_zero
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n₀) (measure_ne_top P univ)))) (δ / 2) hδ2
  refine ⟨(max m₀ 1 : ℕ), ENNReal.natCast_ne_top _, fun K hK hK1 ↦ ?_⟩
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have h_pos : ((max m₀ 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  refine (ProbabilityTheory.measure_le_iSup_stochIntegral_le hZ.isRightContinuous
    hZ.stronglyMeasurable hC (IsControlIntegrable.of_bound hK hK_le) T h_pos
    (ENNReal.natCast_ne_top _) n₀).trans ?_
  calc (n₀ : ℝ≥0∞) * P univ / ((max m₀ 1 : ℕ) : ℝ≥0∞) ^ 2
        + P {ω | (n₀ : ℝ≥0∞) ≤ ENNReal.ofReal (C T ω) *
          ∫⁻ s in Ioc ⊥ T, ‖K s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (C · ω))}
      ≤ δ / 2 + δ / 2 := by
        refine add_le_add (hm₀ _ (le_max_left _ _)) ?_
        · refine (measure_mono fun ω hω ↦ ?_).trans (hn₀ n₀ le_rfl)
          refine (show (n₀ : ℝ≥0∞) ≤ _ from hω).trans ?_
          change _ ≤ ENNReal.ofReal (C T ω) ^ 2
          rw [sq]
          gcongr
          calc ∫⁻ s in Ioc ⊥ T, ‖K s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (C · ω))
              ≤ ∫⁻ s in Ioc ⊥ T, 1 ∂(stieltjesMeasureOfMono (C · ω)) := by
                refine lintegral_mono fun s ↦ ?_
                rw [← one_pow (M := ℝ≥0∞) 2]
                refine pow_le_pow_left₀ zero_le ?_ 2
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_one.2 (hK_le s ω)
            _ ≤ ENNReal.ofReal (C T ω) := by
                rw [setLIntegral_const, one_mul,
                  stieltjesMeasureOfMono_Ioc (hC.monotone ω) (hC.isRightContinuous ω)]
                exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hC.nonneg ⊥ ω))
    _ = δ := ENNReal.add_halves δ

-- TODO: unused
/-- **Boundedness along a Cauchy sequence in the Émery topology**: if the semimartingales `Y n`
form a Cauchy sequence in the Émery topology, then for every `T` and `δ > 0` there is `a < ∞` such
that `P(sup_{t ≤ T} ‖(∫ K dY n)_t‖ ≥ a) ≤ δ` for every `n` and every predictable real process `K`
with `|K| ≤ 1`. -/
lemma CauchyEmery.exists_measure_le_iSup_stochIntegral_le {Y : ℕ → ι → Ω → G}
    (h : CauchyEmery 𝓕 P Y) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (T : ι) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ n, ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K →
      (∀ t ω, |K t ω| ≤ 1) → P {ω | a ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ} ≤ δ := by
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- a rank after which the integrals against the differences are small
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.2 T 1 one_pos).eventually (ge_mem_nhds hδ2))
  set N₀ := max N.1 N.2
  -- bounds for each process
  choose a ha_top ha using fun n ↦ (hY n).exists_measure_le_iSup_stochIntegral_le T hδ2
  set A := (Finset.range (N₀ + 1)).sup a
  have hA_top : A ≠ ∞ :=
    ((Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).2
      fun n _ ↦ (ha_top n).lt_top).ne
  refine ⟨A + 1, ENNReal.add_ne_top.2 ⟨hA_top, ENNReal.one_ne_top⟩, fun n K hK hK1 ↦ ?_⟩
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  have ha_le {m : ℕ} (hm : m ≤ N₀) : a m ≤ A := Finset.le_sup (Finset.mem_range.2 (by omega))
  by_cases hn : n ≤ N₀
  · refine (measure_mono ?_).trans ((ha n K hK hK1).trans ENNReal.half_le_self)
    intro ω hω
    exact ((ha_le hn).trans le_self_add).trans hω
  rw [not_le] at hn
  -- the integral against `Y n` is the sum of the integrals against `Y n - Y N₀` and `Y N₀`
  have h_diff : P {ω | 1 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
      (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ} ≤ δ / 2 := by
    have := hN (n, N₀) ⟨(le_max_left _ _).trans hn.le, le_max_right _ _⟩
    simp only at this
    refine le_trans ?_ this
    apply le_iSup₂_of_le K hK
    apply le_iSup_of_le hK1
    exact le_rfl
  have hD : IsSemimartingale (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P := (hY n).sub (hY N₀)
  have h_add := hD.stochIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ) (hY N₀) hK hK_bdd
  have h_eq : (fun t ω ↦ Y n t ω - Y N₀ t ω) + Y N₀ = Y n := by
    ext t ω
    simp
  rw [h_eq] at h_add
  have h_sub : ∀ᵐ ω ∂P, ω ∈ {ω | A + 1 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ} →
      ω ∈ {ω | 1 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ}
        ∪ {ω | a N₀ ≤ ⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ} := by
    filter_upwards [h_add] with ω hω hmem
    by_contra h_not
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hmem
    refine absurd hmem (not_le.2 ?_)
    calc ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ
        ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
            (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ)
          + ⨆ (t : ι) (_ : t ≤ T),
            ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ := by
          refine iSup₂_le fun t ht ↦ ?_
          rw [hω t]
          exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂ (f := fun t (_ : t ≤ T) ↦
            ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
              (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ) t ht)
            (le_iSup₂ (f := fun t (_ : t ≤ T) ↦
              ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ) t ht))
      _ < 1 + a N₀ := ENNReal.add_lt_add h_not.1 h_not.2
      _ ≤ A + 1 := by
          rw [add_comm]
          exact add_le_add_left (ha_le (le_refl _)) _
  calc P {ω | A + 1 ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ}
      ≤ δ / 2 + δ / 2 := (measure_mono_ae h_sub).trans ((measure_union_le _ _).trans
        (add_le_add h_diff (ha N₀ K hK hK1)))
    _ = δ := ENNReal.add_halves δ

/-- Along a Cauchy sequence of semimartingales in the Émery topology, the increments
`Y n - Y n ⊥` form a Cauchy sequence for the convergence uniformly on compacts in probability. -/
lemma CauchyEmery.tendsto_measure_iSup_sub {Y : ℕ → ι → Ω → G} (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖(Y p.1 t ω - Y p.1 ⊥ ω) - (Y p.2 t ω - Y p.2 ⊥ ω)‖ₑ}) atTop (𝓝 0) := by
  set K₁ : ι → Ω → ℝ := fun s _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hK₁_def
  have h_eq : uncurry K₁ = (({⊥} : Set ι) ×ˢ (univ : Set Ω))ᶜ.indicator 1 := by
    ext ⟨s, ω⟩
    by_cases hs : s = ⊥ <;> simp [hK₁_def, hs]
  have hK₁ : IsStronglyPredictable 𝓕 K₁ := by
    rw [IsStronglyPredictable, h_eq]
    exact stronglyMeasurable_one.indicator
      (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).compl
  have hK₁1 (t : ι) (ω : Ω) : |K₁ t ω| ≤ 1 := by
    simp only [hK₁_def]
    split_ifs <;> simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T ε hε)
    (fun _ ↦ zero_le) fun p ↦ ?_
  refine (measure_mono_ae ?_).trans (le_iSup₂_of_le K₁ hK₁ (le_iSup_of_le hK₁1 le_rfl))
  filter_upwards [((hY p.1).sub (hY p.2)).ae_stochIntegral_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (1 : ℝ)] with ω hω hmem
  refine (show ε ≤ _ from hmem).trans (le_of_eq (iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_))
  have hω' : stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K₁
      (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω
      = ContinuousLinearMap.lsmul ℝ ℝ (1 : ℝ) ((Y p.1 - Y p.2) t ω - (Y p.1 - Y p.2) ⊥ ω) :=
    hω t
  rw [hω']
  simp only [Pi.sub_apply, ContinuousLinearMap.lsmul_apply, one_smul]
  congr 1
  abel

omit [MeasurableSpace ι] [BorelSpace ι] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- A sequence of processes which is Cauchy for the convergence uniformly on compacts in
probability has a subsequence which is almost surely uniformly Cauchy on every `Iic T`. -/
lemma exists_subseq_ae_uniformCauchySeqOn {Z : ℕ → ι → Ω → G}
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Z p.1 t ω - Z p.2 t ω‖ₑ}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun k t ↦ Z (φ k) t ω) atTop (Iic T) := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set e : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 / 2) ^ k) with he_def
  have he_pos (k : ℕ) : 0 < e k := ENNReal.ofReal_pos.2 (by positivity)
  -- ranks after which the processes are close on `Iic (u k)` with high probability
  have hN (k : ℕ) : ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      P {ω | e k ≤ ⨆ (t : ι) (_ : t ≤ u k), ‖Z n t ω - Z m t ω‖ₑ} ≤ e k := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((h (u k) (e k) (he_pos k)).eventually (ge_mem_nhds (he_pos k)))
    exact ⟨max N.1 N.2, fun n m hn hm ↦
      hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩⟩
  choose N hN using hN
  set φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun k φk ↦ max (N (k + 1)) (φk + 1)) k
  have hφ_succ (k : ℕ) : φ (k + 1) = max (N (k + 1)) (φ k + 1) := rfl
  have hφ_ge (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hφ_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  -- Borel-Cantelli
  set E : ℕ → Set Ω :=
    fun k ↦ {ω | e k ≤ ⨆ (t : ι) (_ : t ≤ u k), ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ}
  have hE (k : ℕ) : P (E k) ≤ e k :=
    hN k _ _ ((hφ_ge k).trans (hφ_mono.monotone (Nat.le_succ k))) (hφ_ge k)
  have h_sum : ∑' k, P (E k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
    rw [he_def, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero h_sum)]
    with ω hω T
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hω.and (hu.eventually_ge_atTop T))
  -- the increments are small after `k₀`
  have h_step (k : ℕ) (hk : k₀ ≤ k) (t : ι) (ht : t ≤ T) :
      dist (Z (φ k) t ω) (Z (φ (k + 1)) t ω) < (1 / 2) ^ k := by
    obtain ⟨hk_E, hk_T⟩ := hk₀ k hk
    have h_lt : ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ < e k :=
      lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ u k) ↦
        ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ) t (ht.trans hk_T)) (not_le.1 hk_E)
    rw [dist_comm, ← edist_lt_ofReal, eDist_eq_eNorm_sub]
    exact h_lt
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have h_bound {m n : ℕ} (hmn : m ≤ n) (hm : max k₀ n₀ ≤ m) (t : ι) (ht : t ≤ T) :
      dist (Z (φ m) t ω) (Z (φ n) t ω) < ε := by
    calc dist (Z (φ m) t ω) (Z (φ n) t ω)
        ≤ ∑ i ∈ Finset.Ico m n, dist (Z (φ i) t ω) (Z (φ (i + 1)) t ω) :=
          dist_le_Ico_sum_dist (fun k ↦ Z (φ k) t ω) hmn
      _ ≤ ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i hi ↦
          (h_step i ((le_max_left _ _).trans (hm.trans (Finset.mem_Ico.1 hi).1)) t ht).le
      _ ≤ 2 * (1 / 2) ^ m := sum_Ico_geometric_two_le m n
      _ ≤ 2 * (1 / 2) ^ n₀ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) ((le_max_right _ _).trans hm)) (by norm_num)
      _ < ε := by linarith
  refine ⟨max k₀ n₀, fun m hm n hn t ht ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact h_bound hmn hm t ht
  · rw [dist_comm]
    exact h_bound hnm hn t ht

end ProbabilityTheory
