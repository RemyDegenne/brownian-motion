/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.SemimartingaleIntegral.IntegralQuadVariation

/-!
# Weighted Bessel inequality for the jumps of a square-integrable martingale

For a square-integrable martingale `M` with values in a Hilbert space and a predictable process `V`,
the weighted sum of the squared jumps `∑_{s ≤ t} ‖V_s‖² ‖ΔM_s‖²` is dominated in expectation by
`∫ ‖V‖² dμ_M`, where `μ_M` is the Doléans measure of the predictable quadratic variation `⟨M⟩`.
Consequently, for a locally square-integrable martingale `N`, the condition
`∫_{(⊥, t]} ‖V‖² d⟨N⟩ < ∞` implies `∫_{(⊥, t]} ‖V‖² d(⟨N⟩ + ∑ ‖ΔN‖²) < ∞`: the jump term in the
conditions of integrability against `N` is redundant.

## Main statements

* `IsLocallySquareIntegrable.exists_isLocalizingSequence_lintegral_lt_top`: a
  localizing sequence `τ` along which the stopped martingales `N^τ` are square integrable and `V` is
  square integrable for the Doléans measures of `⟨N^τ⟩`.
* `IsSquareIntegrable.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le`: the weighted Bessel inequality
  `E ∑_{s ≤ t} ‖V_s‖² ‖ΔM_s‖² ≤ ∫ ‖V‖² dμ_M`.
* `IsLocallySquareIntegrable.ae_tsum_enorm_sq_mul_enorm_jump_sq_ne_top`: almost surely,
  `∑_{s ≤ t} ‖V_s‖² ‖ΔN_s‖² < ∞` for every `t`.
* `IsLocallySquareIntegrable.ae_lintegral_predQuadVariation_add_jumpSqSumReal_ne_top`: the jump term
  of `∫ ‖V‖² d(⟨N⟩ + ∑ ‖ΔN‖²)` is finite as soon as `∫ ‖V‖² d⟨N⟩` is.

## Implementation notes

For a bounded real process `W`, `∑_{s ≤ t} |W_s|² ‖ΔM_s‖²` is the sum of the squared jumps of the
square-integrable martingale `∫ W dM`: Bessel's inequality
`IsSquareIntegrable.lintegral_jumpSqSum_le` and the isometry bound give the weighted inequality.
Monotone convergence over the truncations `‖V‖ 1_{‖V‖ ≤ n}` gives the general case, and a
localizing sequence along which `V` is square integrable for the Doléans measures gives the almost
sure statement. The weighted sum is not
dominated by `∫ ‖V‖² d⟨N⟩` path by path, only in expectation.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

/-- The truncations `1_{x ≤ n} a` are nondecreasing in `n`. -/
lemma monotone_ite_le_natCast {α : Type*} [Preorder α] [Zero α] (x : ℝ) (a : α) (ha : 0 ≤ a) :
    Monotone fun n : ℕ ↦ if x ≤ n then a else 0 := by
  intro m n hmn
  dsimp only
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h₁.trans (Nat.cast_le.2 hmn)) h₂
  · exact ha
  · exact le_rfl

/-- The supremum of the truncations `1_{x ≤ n} a` is `a`. -/
lemma iSup_ite_le_natCast (x : ℝ) (a : ℝ≥0∞) :
    ⨆ n : ℕ, (if x ≤ n then a else 0) = a := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le ⌈x⌉₊ ?_)
  · split_ifs <;> simp
  · rw [ite_eq_left (Nat.le_ceil _)]

namespace ProbabilityTheory

variable {ι Ω E F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {N : ι → Ω → F} {V : ι → Ω → E}

/-- The supremum of a nondecreasing sequence of families of extended nonnegative reals commutes
with the sum. -/
private lemma tsum_iSup_of_monotone {α : Type*} {f : α → ℕ → ℝ≥0∞} (hf : ∀ a, Monotone (f a)) :
    ∑' a, ⨆ n, f a n = ⨆ n, ∑' a, f a n := by
  simp_rw [tsum_eq_iSup_sum, ENNReal.finsetSum_iSup_of_monotone hf]
  exact iSup_comm

/-! ### Localization -/


omit [NormedSpace ℝ E] in
/-- **Localization of `∫ ‖V‖² d⟨N⟩`**: for a locally square-integrable martingale `N` with càdlàg
paths and a predictable process `V` with almost surely `∫ ‖V‖² d⟨N⟩ < ∞` on every interval
`(⊥, t]`, there is a localizing sequence `τ` such that the stopped martingales `1_{τ n > ⊥} N^{τ n}`
are square integrable and `V` is square integrable against the Doléans measures of their
predictable quadratic variations. -/
theorem IsLocallySquareIntegrable.exists_isLocalizingSequence_lintegral_lt_top
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞) :
    ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
      IsSquareIntegrable (stopIndicator (τ n) N) 𝓕 P ∧
      ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure (stopIndicator (τ n) N) P 𝓕) < ∞ := by
  set Q := predQuadVariation N P 𝓕 with hQ_def
  have hQ_rc (ω : Ω) : IsRightContinuous (Q · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have hQ_mono (ω : Ω) : Monotone (Q · ω) := monotone_predQuadVariation ω
  have hQ_fv : HasFiniteVariation Q :=
    ⟨hQ_rc, fun ω ↦ ((hQ_mono ω).monotoneOn univ).locallyBoundedVariationOn⟩
  -- the null set outside which `∫ ‖V‖² d⟨N⟩` is finite
  obtain ⟨S₀, hS₀_sub, -, hS₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hVN)
  have hS₀_bot : MeasurableSet[𝓕 ⊥] S₀ := Filtration.IsComplete.measurableSet_of_null hS₀ ⊥
  have h_good (ω : Ω) (hω : ω ∉ S₀) (t : ι) :
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω)) ≠ ∞ :=
    not_not.1 (fun h ↦ hω (hS₀_sub h)) t
  -- the predictable process `C = ∫ v d⟨N⟩` with `v = 1_{S₀ᶜ} ‖V‖²`
  set v : ι → Ω → ℝ := fun t ↦ S₀ᶜ.indicator (fun ω ↦ ‖V t ω‖ ^ 2) with hv_def
  have hV2 : IsStronglyPredictable 𝓕 (fun t ω ↦ ‖V t ω‖ ^ 2) := hV.norm.pow 2
  have hv : IsStronglyPredictable 𝓕 v := hV2.indicator_of_bot hS₀_bot.compl
  have hv_good (t : ι) (ω : Ω) (hω : ω ∉ S₀) : v t ω = ‖V t ω‖ ^ 2 := indicator_of_mem hω _
  have hv_nonneg (t : ι) (ω : Ω) : 0 ≤ v t ω := indicator_nonneg (fun _ _ ↦ by positivity) _
  have hv_path (ω : Ω) : StronglyMeasurable (v · ω) :=
    (hv.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hv_lint (ω : Ω) (t : ι) :
      ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (v s ω) ∂(stieltjesMeasureOfMono (Q · ω)) ≠ ∞ := by
    by_cases hω : ω ∈ S₀
    · simp [v, hω]
    · refine ne_of_eq_of_ne (lintegral_congr fun s ↦ ?_) (h_good ω hω t)
      rw [hv_good s ω hω, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hv_int (ω : Ω) (t : ι) :
      IntegrableOn (v · ω) (Ioc ⊥ t) (stieltjesMeasureOfMono (Q · ω)) :=
    ⟨(hv_path ω).aestronglyMeasurable, (lintegral_congr fun s ↦
      Real.eNorm_of_nonneg (hv_nonneg s ω)).trans_lt (hv_lint ω t).lt_top⟩
  have hQ_var (ω : Ω) : (variationProcess Q ⊥ · ω) = (Q · ω) := funext fun s ↦ by
    rw [variationProcess_of_monotone (hQ_mono ω), hQ_def, predQuadVariation_bot_apply, sub_zero]
  have hvQ : StieltjesIntegrable v Q := fun ω t ↦ by
    change Integrable (v · ω) (stieltjesMeasureIic (Q · ω) t).variation
    rw [hQ_fv.variation_stieltjesMeasureIic_eq ω t, hQ_var ω,
      Measure.restrict_congr_set (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t)]
    exact hv_int ω t
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip v Q with hC_def
  have hC_eq (t : ι) (ω : Ω) : ENNReal.ofReal (C t ω)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (v s ω) ∂(stieltjesMeasureOfMono (Q · ω)) := by
    rw [hC_def, stieltjesIntegralProcess_apply,
      stieltjesIntegral_eq_setIntegral_of_monotone hQ_rc hQ_mono,
      StieltjesFunction.measure_rightContMono,
      ofReal_integral_eq_lintegral_ofReal (hv_int ω t) (ae_of_all _ fun s ↦ hv_nonneg s ω)]
  have hC_pred : IsStronglyPredictable 𝓕 C := hQ_fv.isStronglyPredictable_stieltjesIntegralProcess
    (isStronglyPredictable_predQuadVariation (X := N) (P := P) (𝓕 := 𝓕)) hv hvQ
  have hC_fv : HasFiniteVariation C := hasFiniteVariation_stieltjesIntegralProcess hQ_fv hvQ
  -- `C` has locally integrable variation, being predictable
  obtain ⟨ρ, hρ, hρC⟩ := ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation
    (P := P) hC_pred hC_fv
  obtain ⟨σ, hσ, hσN⟩ := id hN
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hρC hσN
  refine ⟨σ ⊓ ρ, hσ.min hρ, fun n ↦ ?_⟩
  set τ := (σ ⊓ ρ) n
  have hτ_st : IsStoppingTime 𝓕 τ := (hσ.min hρ).isStoppingTime n
  have hτσ : τ ⊓ σ n = τ := funext fun ω ↦ inf_eq_left.2 (min_le_left _ _)
  have hM : IsSquareIntegrable (stopIndicator τ N) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (hσN n) τ hτ_st
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hτσ] at this
  -- `V` is square integrable against the Doléans measure of `⟨N^τ⟩`
  have hV_meas : Measurable fun p : ι × Ω ↦ ‖V p.1 p.2‖ₑ ^ 2 :=
    (hV.mono 𝓕.predictable_le_prod).eNorm.pow_const 2
  set R := {p : ι × Ω | (p.1 : WithTop ι) ≤ ρ n p.2}
  have hR : MeasurableSet R := measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
    ((hρ.isStoppingTime n).measurable'.comp measurable_snd)
  have h_path (ω : Ω) (hω : ω ∉ S₀) :
      ∫⁻ s, R.indicator (fun p ↦ ‖V p.1 p.2‖ₑ ^ 2) (s, ω) ∂(predQuadVariationKernel N P 𝓕 ω)
        ≤ eVariationOn (stopIndicator (ρ n) C · ω) univ := by
    rw [predQuadVariationKernel, StieltjesFunction.kernelOfRightContAdaptedMono_apply,
      StieltjesFunction.measure_rightContMono]
    change ∫⁻ s, {s : ι | (s : WithTop ι) ≤ ρ n ω}.indicator (fun s ↦ ‖V s ω‖ₑ ^ 2) s ∂_ ≤ _
    rw [lintegral_indicator (measurableSet_le WithTop.measurable_coe measurable_const)]
    refine setLIntegral_le_eVariationOn fun t ht ↦ ?_
    rw [stopIndicator_apply]
    split_ifs with h_pos
    · rw [min_eq_left ht, WithTop.untopA_coe, hC_eq]
      exact lintegral_congr fun s ↦ by
        rw [hv_good s ω hω, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · have ht_bot : t = ⊥ := by
        have h_bot : ρ n ω = ⊥ := not_bot_lt_iff.1 h_pos
        rw [h_bot] at ht
        simpa using ht
      simp [ht_bot]
  have hV_fin : ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure (stopIndicator τ N) P 𝓕)
      < ∞ := by
    rw [hN.predQuadVariationMeasure_stopIndicator hN_cadlag hτ_st]
    calc ∫⁻ p in {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2}, ‖V p.1 p.2‖ₑ ^ 2
          ∂(predQuadVariationMeasure N P 𝓕)
        ≤ ∫⁻ p in R, ‖V p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure N P 𝓕) :=
          lintegral_mono_set fun p (hp : (p.1 : WithTop ι) ≤ τ p.2) ↦
            show (p.1 : WithTop ι) ≤ ρ n p.2 from hp.trans (min_le_right _ _)
      _ = ∫⁻ ω, ∫⁻ s, R.indicator (fun p ↦ ‖V p.1 p.2‖ₑ ^ 2) (s, ω)
          ∂(predQuadVariationKernel N P 𝓕 ω) ∂P := by
          rw [← lintegral_indicator hR, lintegral_predQuadVariationMeasure (hV_meas.indicator hR)]
      _ ≤ ∫⁻ ω, eVariationOn (stopIndicator (ρ n) C · ω) univ ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS₀] with ω hω
          exact h_path ω hω
      _ < ∞ := (hρC n).2
  exact ⟨hM, hV_fin⟩

/-! ### Weighted Bessel inequality for the jumps -/

/-- The bounded case of `IsSquareIntegrable.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le`, for a
real integrand `W`: `∑_{s ≤ t} |W_s|² ‖ΔM_s‖²` is a.e.-measurable and its expectation is at most
`∫ W² dμ_M`. The sum is the sum of the squared jumps of the square-integrable martingale
`∫ W dM`, to which Bessel's inequality and the isometry bound apply. -/
private lemma IsSquareIntegrable.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le_of_bound
    {M : ι → Ω → F} (hM : IsSquareIntegrable M 𝓕 P) {W : ι → Ω → ℝ}
    (hW : IsStronglyPredictable 𝓕 W) {C : ℝ} (hW_le : ∀ t ω, ‖W t ω‖ ≤ C) (t : ι) :
    AEMeasurable (fun ω ↦ ∑' s : Iic t, ‖W s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2) P ∧
      ∫⁻ ω, ∑' s : Iic t, ‖W s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2 ∂P
        ≤ ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  have hMs : IsSemimartingale M 𝓕 P := hM.martingale.isSemimartingale hM.cadlag
  have hW_mem : MemLp (uncurry W) 2 (predQuadVariationMeasure M P 𝓕) :=
    MemLp.of_bound (hW.mono 𝓕.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hW_le p.1 p.2)
  -- the isometric integral `Z = ∫ W dM`, a square-integrable martingale
  set Z : ι → Ω → F := ⇑(stochasticIntegralL2 (ContinuousLinearMap.lsmul ℝ ℝ) hM
    (hW.toL2Predictable hW_mem))
  have hZ : IsSquareIntegrable Z 𝓕 P := (stochasticIntegralL2 _ hM _).isSquareIntegrable_coe
  have h_agree : ∀ᵐ ω ∂P, ∀ t,
      stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) W M 𝓕 P t ω = Z t ω :=
    hM.ae_stochIntegral_eq_stochasticIntegralL2 hW hW_le hW_mem
  -- its squared jumps are `|W|² ‖ΔM‖²`
  have h_eq : jumpSqSum Z t
      =ᵐ[P] fun ω ↦ ∑' s : Iic t, ‖W s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2 := by
    filter_upwards [h_agree, hMs.ae_jump_stochIntegral
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F))
      (hMs.isStochIntegrable_of_bddAbove hW fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hW_le s ω⟩)]
      with ω h1 h2
    have h_path : (Z · ω) = (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) W M 𝓕 P · ω) :=
      funext fun s ↦ (h1 s).symm
    simp only [jumpSqSum]
    refine tsum_congr fun s ↦ ?_
    rw [h_path, h2 s, ContinuousLinearMap.lsmul_apply, eNorm_smul, mul_pow]
  refine ⟨((hZ.martingale.stronglyAdapted.measurable_jumpSqSum P hZ.cadlag t).mono
    (𝓕.le t) le_rfl).aemeasurable.congr h_eq, ?_⟩
  have h_lsmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  calc ∫⁻ ω, ∑' s : Iic t, ‖W s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2 ∂P
      = ∫⁻ ω, jumpSqSum Z t ω ∂P := (lintegral_congr_ae h_eq).symm
    _ ≤ ∫⁻ ω, ‖Z t ω - Z ⊥ ω‖ₑ ^ 2 ∂P := hZ.lintegral_jumpSqSum_le t
    _ = ∫⁻ ω, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) W M 𝓕 P t ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h_agree] with ω h
        rw [← h t, ← h ⊥, stochIntegral_bot, Pi.zero_apply, sub_zero]
    _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ^ 2
        * ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) :=
        hM.lintegral_enorm_stochIntegral_sq_le hW hW_le t
    _ ≤ 1 ^ 2 * ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by gcongr
    _ = ∫⁻ p, ‖W p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by rw [one_pow, one_mul]

omit [NormedSpace ℝ E] in
/-- The weighted sum `∑ ‖v_s‖² a_s` is the supremum of the sums for the truncations
`‖v‖ 1_{‖v‖ ≤ n}`. -/
private lemma tsum_enorm_sq_mul_eq_iSup_truncation {α : Type*} (v : α → E) (a : α → ℝ≥0∞) :
    ∑' s, ‖v s‖ₑ ^ 2 * a s
      = ⨆ n : ℕ, ∑' s, ‖(if ‖‖v s‖‖ ≤ n then ‖v s‖ else 0 : ℝ)‖ₑ ^ 2 * a s := by
  have h_eq (n : ℕ) (s : α) : ‖(if ‖‖v s‖‖ ≤ n then ‖v s‖ else 0 : ℝ)‖ₑ ^ 2 * a s
      = if ‖v s‖ ≤ n then ‖v s‖ₑ ^ 2 * a s else 0 := by
    simp only [norm_norm]
    split_ifs
    · rw [← ofReal_norm, norm_norm, ofReal_norm]
    · simp
  simp_rw [h_eq]
  rw [← tsum_iSup_of_monotone fun s ↦ monotone_ite_le_natCast _ _ bot_le]
  simp_rw [iSup_ite_le_natCast]

omit [NormedSpace ℝ E] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [PolishSpace ι] [InnerProductSpace ℝ F] [CompleteSpace F] [𝓕.IsRightContinuous] in
/-- The truncations `‖V‖ 1_{‖V‖ ≤ n}` of the norm of a predictable process `V`, and the
expression of the weighted sum `∑_{s ≤ t} ‖V_s‖² ‖ΔM_s‖²` as the supremum of the corresponding
sums for the truncations. -/
private lemma tsum_enorm_sq_mul_enorm_jump_sq_eq_iSup_truncation
    (hV : IsStronglyPredictable 𝓕 V) (M : ι → Ω → F) (t : ι) :
    (∀ n : ℕ, IsStronglyPredictable 𝓕 fun t ω ↦ if ‖‖V t ω‖‖ ≤ n then ‖V t ω‖ else 0) ∧
      (∀ (n : ℕ) t ω, ‖(if ‖‖V t ω‖‖ ≤ n then ‖V t ω‖ else 0 : ℝ)‖ ≤ n) ∧
      (fun ω ↦ ∑' s : Iic t, ‖V s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2) = fun ω ↦ ⨆ n : ℕ,
        ∑' s : Iic t, ‖(if ‖‖V s ω‖‖ ≤ n then ‖V s ω‖ else 0 : ℝ)‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2 := by
  have hW : IsStronglyPredictable 𝓕 fun t ω ↦ ‖V t ω‖ := hV.norm
  exact ⟨fun n ↦ hW.ite_norm_le n, fun n _ _ ↦ by split_ifs with h <;> simp_all,
    funext fun ω ↦ tsum_enorm_sq_mul_eq_iSup_truncation (fun s : Iic t ↦ V s ω) _⟩

omit [NormedSpace ℝ E] in
/-- The weighted sum `∑_{s ≤ t} ‖V_s‖² ‖ΔM_s‖²` of the squared jumps of a square-integrable
martingale `M`, for a predictable process `V`, is a.e.-measurable. -/
lemma IsSquareIntegrable.aemeasurable_tsum_enorm_sq_mul_enorm_jump_sq {M : ι → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    AEMeasurable (fun ω ↦ ∑' s : Iic t, ‖V s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2) P := by
  obtain ⟨hT, hT_le, h_eq⟩ := tsum_enorm_sq_mul_enorm_jump_sq_eq_iSup_truncation hV M t
  rw [h_eq]
  exact AEMeasurable.iSup fun n ↦
    (hM.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le_of_bound (hT n) (hT_le n) t).1

omit [NormedSpace ℝ E] in
/-- **Weighted Bessel inequality for the jumps**: for a square-integrable martingale `M` with values
in a Hilbert space and a predictable process `V`, `E ∑_{s ≤ t} ‖V_s‖² ‖ΔM_s‖² ≤ ∫ ‖V‖² dμ_M`,
where `μ_M` is the Doléans measure of `⟨M⟩`. For `V = 1` this is Bessel's inequality
`IsSquareIntegrable.lintegral_jumpSqSum_le`. For a bounded `V`, the sum is the sum of the squared
jumps of `∫ ‖V‖ dM`; the general case follows by monotone convergence. -/
theorem IsSquareIntegrable.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le {M : ι → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∫⁻ ω, ∑' s : Iic t, ‖V s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2 ∂P
      ≤ ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
  obtain ⟨hT, hT_le, h_eq⟩ := tsum_enorm_sq_mul_enorm_jump_sq_eq_iSup_truncation hV M t
  have h_bound (n : ℕ) :=
    hM.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le_of_bound (hT n) (hT_le n) t
  have h_mono (ω : Ω) (s : Iic t) : Monotone fun n : ℕ ↦
      ‖(if ‖‖V s ω‖‖ ≤ n then ‖V s ω‖ else 0 : ℝ)‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2 := by
    intro m n hmn
    dsimp only
    gcongr ?_ * _
    simp only [norm_norm]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h₁.trans (Nat.cast_le.2 hmn)) h₂
    · simp
    · exact le_rfl
  rw [h_eq, lintegral_iSup' (fun n ↦ (h_bound n).1)
    (ae_of_all _ fun ω m n hmn ↦ tsum_le_tsum fun s ↦ h_mono ω s hmn)]
  refine iSup_le fun n ↦ (h_bound n).2.trans (lintegral_mono fun p ↦ ?_)
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [norm_norm]
  split_ifs <;> simp

omit [NormedSpace ℝ E] in
/-- **Square-summability of the weighted jumps**: for a locally square-integrable martingale `N`
with càdlàg paths and a predictable process `V` with almost surely `∫ ‖V‖² d⟨N⟩ < ∞` on every
interval `(⊥, t]`, almost surely `∑_{s ≤ t} ‖V_s‖² ‖ΔN_s‖² < ∞` for every `t`. This follows from
the weighted Bessel inequality `IsSquareIntegrable.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le`
along the localizing sequence of
`IsLocallySquareIntegrable.exists_isLocalizingSequence_lintegral_lt_top`. -/
theorem IsLocallySquareIntegrable.ae_tsum_enorm_sq_mul_enorm_jump_sq_ne_top
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Iic t, ‖V s ω‖ₑ ^ 2 * ‖Δ (N · ω) (s : ι)‖ₑ ^ 2 ≠ ∞ := by
  obtain ⟨τ, hτ, hτN⟩ :=
    hN.exists_isLocalizingSequence_lintegral_lt_top hN_cadlag hV hVN
  -- for a stopped martingale, at a fixed time
  have h_kt (k : ℕ) (t : ι) : ∀ᵐ ω ∂P, ∑' s : Iic t, ‖V s ω‖ₑ ^ 2
      * ‖Δ (stopIndicator (τ k) N · ω) (s : ι)‖ₑ ^ 2 ≠ ∞ := by
    obtain ⟨hM, hV_fin⟩ := hτN k
    filter_upwards [ae_lt_top' (hM.aemeasurable_tsum_enorm_sq_mul_enorm_jump_sq hV t)
      (ne_top_of_le_ne_top hV_fin.ne (hM.lintegral_tsum_enorm_sq_mul_enorm_jump_sq_le hV t))]
      with ω hω using hω.ne
  -- for every `t`, by localization
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 fun m ↦ h_kt k (u m), hτ.tendsto_top]
    with ω hω hω_top t
  obtain ⟨k, hk⟩ := (hω_top.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  obtain ⟨m, hm⟩ := (hu.eventually_ge_atTop t).exists
  refine ne_top_of_le_ne_top (hω k m) ?_
  calc ∑' s : Iic t, ‖V s ω‖ₑ ^ 2 * ‖Δ (N · ω) (s : ι)‖ₑ ^ 2
      = ∑' s : Iic t, ‖V s ω‖ₑ ^ 2 * ‖Δ (stopIndicator (τ k) N · ω) (s : ι)‖ₑ ^ 2 := by
        refine tsum_congr fun s ↦ ?_
        rw [jump_stopIndicator,
          ite_eq_left ⟨bot_le.trans_lt hk, (WithTop.coe_le_coe.2 s.prop).trans hk.le⟩]
    _ ≤ ∑' s : Iic (u m), ‖V s ω‖ₑ ^ 2 * ‖Δ (stopIndicator (τ k) N · ω) (s : ι)‖ₑ ^ 2 :=
        tsum_mono_subtype (fun s ↦ ‖V s ω‖ₑ ^ 2 * ‖Δ (stopIndicator (τ k) N · ω) s‖ₑ ^ 2)
          (Iic_subset_Iic.2 hm)

/-! ### Integrability and predictable quadratic variation -/

/-! ### The jump term of the integrability conditions -/

omit [NormedSpace ℝ E] in
/-- The integral against `d⟨N⟩` is at most the integral against `d(⟨N⟩ + ∑ ‖ΔN‖²)`. -/
lemma setLIntegral_predQuadVariation_le_add_jumpSqSumReal (f : ι → ℝ≥0∞) (ω : Ω) (t : ι) :
    ∫⁻ s in Ioc ⊥ t, f s ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω))
      ≤ ∫⁻ s in Ioc ⊥ t, f s ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) := by
  rw [stieltjesMeasureOfMono_add (monotone_predQuadVariation (X := N) (P := P) (𝓕 := 𝓕) ω)
    (isCadlag_predQuadVariation ω).isRightContinuous (monotone_jumpSqSumReal (M := N) ω)
    (isRightContinuous_jumpSqSumReal ω), Measure.restrict_add, lintegral_add_measure]
  exact le_self_add

omit [NormedSpace ℝ E] in
/-- The condition `∫ ‖V‖² d(⟨N⟩ + ∑ ‖ΔN‖²) < ∞` implies `∫ ‖V‖² d⟨N⟩ < ∞`. -/
lemma ae_lintegral_predQuadVariation_ne_top_of_add_jumpSqSumReal
    (h : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞ :=
  h.mono fun ω hω t ↦
    ne_top_of_le_ne_top (hω t) (setLIntegral_predQuadVariation_le_add_jumpSqSumReal _ ω t)

omit [NormedSpace ℝ E] in
/-- **The jump term is redundant**: for a locally square-integrable martingale `N` with càdlàg
paths and a predictable process `V` with almost surely `∫ ‖V‖² d⟨N⟩ < ∞` on every interval
`(⊥, t]`, almost surely `∫ ‖V‖² d(⟨N⟩ + ∑ ‖ΔN‖²) < ∞` on every interval `(⊥, t]`. The integral
against the jump part is `∑_{s ≤ t} ‖V_s‖² ‖ΔN_s‖²`, finite by the weighted Bessel inequality
(`IsLocallySquareIntegrable.ae_tsum_enorm_sq_mul_enorm_jump_sq_ne_top`). -/
theorem IsLocallySquareIntegrable.ae_lintegral_predQuadVariation_add_jumpSqSumReal_ne_top
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ := by
  filter_upwards [hVN, hN.ae_tsum_enorm_sq_mul_enorm_jump_sq_ne_top hN_cadlag hV hVN,
    hN.ae_jumpSqSum_lt_top] with ω h₁ h₂ h₃ t
  rw [stieltjesMeasureOfMono_add (monotone_predQuadVariation (X := N) (P := P) (𝓕 := 𝓕) ω)
    (isCadlag_predQuadVariation ω).isRightContinuous (monotone_jumpSqSumReal (M := N) ω)
    (isRightContinuous_jumpSqSumReal ω), Measure.restrict_add, lintegral_add_measure,
    setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal (fun s ↦ (h₃ s).ne)]
  exact ENNReal.add_ne_top.2 ⟨h₁ t, h₂ t⟩

omit [NormedSpace ℝ E] in
/-- For a locally square-integrable martingale `N` with càdlàg paths and a predictable process `V`,
`∫ ‖V‖² d⟨N⟩ < ∞` holds almost surely on every interval if and only if
`∫ ‖V‖² d(⟨N⟩ + ∑ ‖ΔN‖²) < ∞` does. -/
theorem IsLocallySquareIntegrable.ae_lintegral_predQuadVariation_ne_top_iff
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hV : IsStronglyPredictable 𝓕 V) :
    (∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞) ↔
      ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ :=
  ⟨hN.ae_lintegral_predQuadVariation_add_jumpSqSumReal_ne_top hN_cadlag hV,
    ae_lintegral_predQuadVariation_ne_top_of_add_jumpSqSumReal⟩

end ProbabilityTheory
