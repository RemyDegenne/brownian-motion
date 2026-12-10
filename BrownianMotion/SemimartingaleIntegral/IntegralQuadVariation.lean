/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.PredictableLocallyIntegrable
public import BrownianMotion.SemimartingaleIntegral.Main
public import BrownianMotion.SquareIntegrable.IntegralStopping
public import BrownianMotion.SquareIntegrable.QuadVariationHilbert

/-! # Predictable quadratic variation of stochastic integrals

For a square-integrable martingale `M` and a bounded predictable process `V`, the predictable
quadratic variation of `∫ B (V, dM)` is controlled by `‖B‖² ∫ ‖V‖² d⟨M⟩`, as measures: the
difference `‖B‖² ∫ ‖V‖² d⟨M⟩ - ⟨∫ B (V, dM)⟩` is almost surely nondecreasing. The same holds for
sums of two such integrals, with a factor `2`.

The proofs go through a comparison principle
(`IsSquareIntegrable.ae_monotone_sub_predQuadVariation`): if `K` is a predictable increasing
process with `E[1_A ‖Y_b - Y_a‖²] ≤ E[1_A (K_b - K_a)]` for all `a ≤ b` and `A ∈ 𝓕_a`, then
`K - ⟨Y⟩` is nondecreasing, by uniqueness of the Doob–Meyer decomposition of the submartingale
`K - ⟨Y⟩`.

## Main statements

* `ProbabilityTheory.IsSquareIntegrable.lintegral_enorm_stochIntegral_sq_le`: the isometry bound
  `E ‖(∫ B (V, dM))_t‖² ≤ ‖B‖² E ∫ ‖V‖² d⟨M⟩`.
* `ProbabilityTheory.IsSquareIntegrable.setLIntegral_enorm_stochIntegral_sub_sq_le`:
  `E[1_A ‖(∫ B (V, dM))_b - (∫ B (V, dM))_a‖²] ≤ ‖B‖² E[1_A ∫_{(a, b]} ‖V‖² d⟨M⟩]`.
* `ProbabilityTheory.IsSquareIntegrable.ae_monotone_sub_predQuadVariation`: the comparison
  principle.
* `ProbabilityTheory.IsSquareIntegrable.ae_monotone_sub_predQuadVariation_add`,
  `ProbabilityTheory.IsLocallySquareIntegrable.ae_monotone_sub_predQuadVariation_add`: for
  `Y = ∫ B (V₁, dN₁) + ∫ B (V₂, dN₂)`, `2 ‖B‖² (∫ ‖V₁‖² d⟨N₁⟩ + ∫ ‖V₂‖² d⟨N₂⟩) - ⟨Y⟩` is
  nondecreasing.
* `ProbabilityTheory.IsSquareIntegrable.lintegral_enorm_stochIntegral_sq_eq`: the Itô isometry
  `E ‖(∫ B (V, dM))_t‖² = E ∫ ‖V‖² d⟨M⟩` when `‖B v x‖ = ‖v‖ ‖x‖`.
* `ProbabilityTheory.IsSquareIntegrable.ae_stieltjesIntegralProcess_eq_predQuadVariation`,
  `ProbabilityTheory.IsLocallySquareIntegrable.ae_stieltjesIntegralProcess_eq_predQuadVariation`:
  `⟨∫ B (V, dM)⟩ = ∫ ‖V‖² d⟨M⟩` when `‖B v x‖ = ‖v‖ ‖x‖`.
* `ProbabilityTheory.setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal`: the Stieltjes measure of
  `∑_{s ≤ ·} ‖ΔM_s‖²` is the atomic measure `∑_s ‖ΔM_s‖² δ_s`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 18.12–18.15.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F} {V : ι → Ω → E}

/-- **Comparison with the predictable quadratic variation**: let `Y` be a square-integrable
martingale and `K` a predictable process with nondecreasing càdlàg paths, vanishing at `⊥`, with
integrable values and locally integrable supremum. If `E[1_A ‖Y_b - Y_a‖²] ≤ E[1_A (K_b - K_a)]`
for all `a ≤ b` and `A ∈ 𝓕_a`, then `K - ⟨Y⟩` is almost surely nondecreasing. -/
theorem IsSquareIntegrable.ae_monotone_sub_predQuadVariation {Y : ι → Ω → G}
    (hY : IsSquareIntegrable Y 𝓕 P) {K : ι → Ω → ℝ} (hK_pred : IsStronglyPredictable 𝓕 K)
    (hK_cadlag : ∀ ω, IsCadlag (K · ω)) (hK_mono : ∀ ω, Monotone (K · ω))
    (hK_bot : ∀ ω, K ⊥ ω = 0) (hK_int : ∀ t, Integrable (K t) P)
    (hK_sup : HasLocallyIntegrableSup K 𝓕 P)
    (h_incr : ∀ a b, a ≤ b → ∀ A, MeasurableSet[𝓕 a] A →
      ∫⁻ ω in A, ‖Y b ω - Y a ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (K b ω - K a ω) ∂P) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ K t ω - predQuadVariation Y P 𝓕 t ω) := by
  set Q := predQuadVariation Y P 𝓕
  -- `K - ⟨Y⟩` is a submartingale
  have h_incr' {a b : ι} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[𝓕 a] A) :
      ∫ ω in A, (Q b ω - Q a ω) ∂P ≤ ∫ ω in A, (K b ω - K a ω) ∂P := by
    have hA_meas : MeasurableSet A := 𝓕.le a _ hA
    have h_int_N : Integrable (fun ω ↦ ‖Y b ω - Y a ω‖ ^ 2) P :=
      ((hY.memLp_two b).sub (hY.memLp_two a)).integrable_norm_pow two_ne_zero
    have h_int_K : Integrable (fun ω ↦ K b ω - K a ω) P := (hK_int b).sub (hK_int a)
    have hK_incr_nonneg (ω : Ω) : 0 ≤ K b ω - K a ω := sub_nonneg.2 (hK_mono ω hab)
    rw [← hY.setIntegral_norm_sub_sq hab hA,
      ← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hA_meas fun ω _ ↦ hK_incr_nonneg ω),
      ofReal_integral_eq_lintegral_ofReal h_int_N.integrableOn
        (ae_of_all _ fun ω ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal h_int_K.integrableOn (ae_of_all _ hK_incr_nonneg)]
    have h_eq_N (ω : Ω) : ENNReal.ofReal (‖Y b ω - Y a ω‖ ^ 2) = ‖Y b ω - Y a ω‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [h_eq_N]
    exact h_incr a b hab A hA
  have hS : Submartingale (K - Q) 𝓕 P := by
    refine submartingale_of_setIntegral_le
      (hK_pred.stronglyAdapted.sub isStronglyPredictable_predQuadVariation.stronglyAdapted)
      (fun t ↦ (hK_int t).sub (hY.integrable_predQuadVariation t)) fun a b hab A hA ↦ ?_
    have h := h_incr' hab hA
    simp only [Pi.sub_apply]
    rw [integral_sub (hK_int a).integrableOn (hY.integrable_predQuadVariation a).integrableOn,
      integral_sub (hK_int b).integrableOn (hY.integrable_predQuadVariation b).integrableOn]
    rw [integral_sub (hY.integrable_predQuadVariation b).integrableOn
        (hY.integrable_predQuadVariation a).integrableOn,
      integral_sub (hK_int b).integrableOn (hK_int a).integrableOn] at h
    linarith
  have hS_cadlag (ω : Ω) : IsCadlag ((K - Q) · ω) :=
    (hK_cadlag ω).sub (isCadlag_predQuadVariation ω)
  have hS_loc : IsLocalSubmartingale (K - Q) 𝓕 P := Locally.of_prop ⟨hS, hS_cadlag⟩
  -- by uniqueness of the Doob-Meyer decomposition, `K = ⟨Y⟩ + D` for the predictable part `D` of
  -- `K - ⟨Y⟩`, which is nondecreasing
  set D := hS_loc.predictablePart _ hS_cadlag
  have hD_rc (ω : Ω) : IsRightContinuous (D · ω) :=
    (hS_loc.cadlag_predictablePart hS_cadlag ω).isRightContinuous
  have h_mart : IsLocalMartingale (K - (Q + D)) 𝓕 P := by
    have h_eq : K - (Q + D) = hS_loc.martingalePart _ hS_cadlag := by
      have h := hS_loc.martingalePart_add_predictablePart hS_cadlag
      ext t ω
      have h' := congr_fun (congr_fun h t) ω
      simp only [Pi.sub_apply, Pi.add_apply] at h' ⊢
      linarith
    rw [h_eq]
    exact hS_loc.isLocalMartingale_martingalePart hS_cadlag
  have h_ae := indistinguishable_of_isLocalMartingale_sub hK_pred
    (fun ω ↦ (hK_cadlag ω).isRightContinuous) hK_mono hK_sup
    (isStronglyPredictable_predQuadVariation.add
      (hS_loc.isStronglyPredictable_predictablePart hS_cadlag))
    (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous.add (hD_rc ω))
    (fun ω ↦ (monotone_predQuadVariation ω).add (hS_loc.monotone_predictablePart hS_cadlag ω))
    (hasLocallyIntegrableSup_predQuadVariation.add
      (hS_loc.hasLocallyIntegrableSup_predictablePart hS_cadlag)
      isStronglyPredictable_predQuadVariation.stronglyAdapted
      (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous)
      (hS_loc.isStronglyPredictable_predictablePart hS_cadlag).stronglyAdapted hD_rc)
    (ae_of_all _ fun ω ↦ by
      simp [Q, hK_bot, hS_loc.predictablePart_bot hS_cadlag]) h_mart
  filter_upwards [h_ae] with ω hω a b hab
  have ha := hω a
  have hb := hω b
  simp only [Pi.add_apply] at ha hb
  have := hS_loc.monotone_predictablePart hS_cadlag ω hab
  simp only
  linarith

/-- **Isometry bound**: for a square-integrable martingale `M` and a bounded predictable process
`V`, `E ‖(∫ B (V, dM))_t‖² ≤ ‖B‖² ∫ ‖V‖² dμ_M`, where `μ_M` is the Doléans measure of `⟨M⟩`. -/
lemma IsSquareIntegrable.lintegral_enorm_stochIntegral_sq_le (hM : IsSquareIntegrable M 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) (t : ι) :
    ∫⁻ ω, ‖stochIntegral B V M 𝓕 P t ω‖ₑ ^ 2 ∂P
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  have hV_mem : MemLp (uncurry V) 2 (predQuadVariationMeasure M P 𝓕) :=
    MemLp.of_bound (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun q ↦ h_le q.1 q.2)
  set X := hV.toL2Predictable hV_mem
  set Y := stochasticIntegralL2 B hM X
  have hX : ‖X‖ₑ ^ 2 = ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hV.coeFn_toL2Predictable hV_mem),
      eLpNorm_trim 𝓕.predictable_le_prod hV,
      eLpNorm_two_sq (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable]
    rfl
  have hY : ‖Y‖ₑ ≤ ‖B‖ₑ * ‖X‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (((stochasticIntegralL2 B hM).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right (norm_stochasticIntegralL2_le hM) (norm_nonneg _)))
  calc ∫⁻ ω, ‖stochIntegral B V M 𝓕 P t ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ‖(Y : ι → Ω → G) t ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hM.ae_stochIntegral_eq_stochasticIntegralL2 (B := B) hV h_le hV_mem]
          with ω hω
        rw [hω t]
    _ = eLpNorm ((Y : ι → Ω → G) t) 2 P ^ 2 :=
        (eLpNorm_two_sq ((Y.isSquareIntegrable_coe.martingale.stronglyAdapted t).mono
          (𝓕.le t)).aestronglyMeasurable).symm
    _ ≤ ‖Y‖ₑ ^ 2 := by
        gcongr
        rw [SquareIntegrable.enorm_eq_iSup]
        exact le_iSup (fun t ↦ eLpNorm ((Y : ι → Ω → G) t) 2 P) t
    _ ≤ (‖B‖ₑ * ‖X‖ₑ) ^ 2 := by gcongr
    _ = ‖B‖ₑ ^ 2 * ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
        rw [mul_pow, hX]

/-- **Itô isometry**: for a bilinear map `B` with `‖B v x‖ = ‖v‖ ‖x‖`, a square-integrable
martingale `M` and a bounded predictable process `V` vanishing after `t`,
`E ‖(∫ B (V, dM))_t‖² = ∫ ‖V‖² dμ_M`, where `μ_M` is the Doléans measure of `⟨M⟩`. -/
lemma IsSquareIntegrable.lintegral_enorm_stochIntegral_sq_eq (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖)
    (hM : IsSquareIntegrable M 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (h_le : ∀ t ω, ‖V t ω‖ ≤ C) {t : ι} (hV_t : ∀ s ω, t < s → V s ω = 0) :
    ∫⁻ ω, ‖stochIntegral B V M 𝓕 P t ω‖ₑ ^ 2 ∂P
      = ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  have hV_mem : MemLp (uncurry V) 2 (predQuadVariationMeasure M P 𝓕) :=
    MemLp.of_bound (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun q ↦ h_le q.1 q.2)
  set X := hV.toL2Predictable hV_mem
  set Y := stochasticIntegralL2 B hM X
  have hX : ‖X‖ₑ ^ 2 = ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hV.coeFn_toL2Predictable hV_mem),
      eLpNorm_trim 𝓕.predictable_le_prod hV,
      eLpNorm_two_sq (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable]
    rfl
  have hY : ‖Y‖ₑ = ‖X‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_stochasticIntegralL2_apply hB]
  have hY_mart := Y.isSquareIntegrable_coe.martingale
  have h_agree := hM.ae_stochIntegral_eq_stochasticIntegralL2 (B := B) hV h_le hV_mem
  -- the integral is constant after `t`
  have hMs : IsSemimartingale M 𝓕 P := hM.martingale.isSemimartingale hM.cadlag
  obtain ⟨A, hA, hV_int⟩ := hMs.isStochIntegrable_of_bddAbove (B := B) hV
    fun ω s ↦ ⟨C, fun _ ⟨r, _, hr⟩ ↦ hr ▸ h_le r ω⟩
  have h_const := ae_stoppedProcess_stochIntegral_of_eq_zero hMs.isRightContinuous
    hMs.stronglyMeasurable hA hV_int (isStoppingTime_const 𝓕 t)
    (fun s ω hs ↦ hV_t s ω (WithTop.coe_lt_coe.1 hs))
  -- hence the norm of `Y` is the `L²` norm of `Y_t`
  have h_norm (s : ι) : eLpNorm ((Y : ι → Ω → G) s) 2 P ≤ eLpNorm ((Y : ι → Ω → G) t) 2 P := by
    rcases le_total s t with hst | hts
    · rw [← eLpNorm_congr_ae (hY_mart.condExp_ae_eq hst)]
      exact eLpNorm_condExp_le_eLpNorm _ one_le_two
    · refine (eLpNorm_congr_ae ?_).le
      filter_upwards [h_agree, h_const] with ω h1 h2
      rw [← h1 s, ← h1 t, ← h2 s]
      change stochIntegral B V M 𝓕 P (min (s : WithTop ι) t).untopA ω = _
      rw [min_eq_right (WithTop.coe_le_coe.2 hts), WithTop.untopA_coe]
  have h_sup : ‖Y‖ₑ = eLpNorm ((Y : ι → Ω → G) t) 2 P := by
    rw [SquareIntegrable.enorm_eq_iSup]
    exact le_antisymm (iSup_le h_norm) (le_iSup (fun s ↦ eLpNorm ((Y : ι → Ω → G) s) 2 P) t)
  calc ∫⁻ ω, ‖stochIntegral B V M 𝓕 P t ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ‖(Y : ι → Ω → G) t ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h_agree] with ω hω
        rw [hω t]
    _ = eLpNorm ((Y : ι → Ω → G) t) 2 P ^ 2 :=
        (eLpNorm_two_sq ((hY_mart.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable).symm
    _ = ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
        rw [← h_sup, hY, hX]

/-- The process `W = 1_A 1_{(a, b]} V` behind
`IsSquareIntegrable.setLIntegral_enorm_stochIntegral_sub_sq_le`: it is the difference of the
processes `V` stopped at the stopping times equal to `b` and `a` on `A` and to `⊤` outside `A`, it
vanishes after `b`, `E[1_A ‖I_b - I_a‖²] = E ‖(∫ B (W, dM))_b‖²` and
`∫ ‖W‖² dμ_M = E[1_A ∫_{(a, b]} ‖V‖² d⟨M⟩]`. -/
private lemma IsSquareIntegrable.exists_setLIntegral_enorm_stochIntegral_sub_sq
    (hM : IsSquareIntegrable M 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) {C₀ : ℝ}
    (h_le₀ : ∀ t ω, ‖V t ω‖ ≤ C₀) {a b : ι} (hab : a ≤ b) {A : Set Ω}
    (hA : MeasurableSet[𝓕 a] A) :
    ∃ W : ι → Ω → E, IsStronglyPredictable 𝓕 W ∧ (∀ t ω, ‖W t ω‖ ≤ 2 * max C₀ 0) ∧
      (∀ r ω, b < r → W r ω = 0) ∧
      ∫⁻ ω in A, ‖stochIntegral B V M 𝓕 P b ω - stochIntegral B V M 𝓕 P a ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, ‖stochIntegral B W M 𝓕 P b ω‖ₑ ^ 2 ∂P ∧
      ∫⁻ q, ‖W q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕)
        = ∫⁻ ω in A, ∫⁻ r in Ioc a b, ‖V r ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) ∂P := by
  classical
  have hA_meas : MeasurableSet A := 𝓕.le a _ hA
  have hMs : IsSemimartingale M 𝓕 P := hM.martingale.isSemimartingale hM.cadlag
  set I := stochIntegral B V M 𝓕 P
  -- the stopping times equal to `c` on `A` and to `⊤` outside `A`
  have hρ_st {c : ι} (hac : a ≤ c) :
      IsStoppingTime 𝓕 (fun ω ↦ if ω ∈ A then (c : WithTop ι) else ⊤) := by
    intro t
    by_cases hct : c ≤ t
    · convert 𝓕.mono (hac.trans hct) _ hA using 1
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω, hct]
    · convert @MeasurableSet.empty Ω (𝓕 t) using 1
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω, hct]
  set ρ : Ω → WithTop ι := fun ω ↦ if ω ∈ A then (a : WithTop ι) else ⊤
  set ρ' : Ω → WithTop ι := fun ω ↦ if ω ∈ A then (b : WithTop ι) else ⊤
  have hρ : IsStoppingTime 𝓕 ρ := hρ_st le_rfl
  have hρ' : IsStoppingTime 𝓕 ρ' := hρ_st hab
  set V₁ : ι → Ω → E := fun t ω ↦ if (t : WithTop ι) ≤ ρ' ω then V t ω else 0
  set V₂ : ι → Ω → E := fun t ω ↦ if (t : WithTop ι) ≤ ρ ω then V t ω else 0
  have hV₁ : IsStronglyPredictable 𝓕 V₁ := hV.ite_le hρ'
  have hV₂ : IsStronglyPredictable 𝓕 V₂ := hV.ite_le hρ
  set C := max C₀ 0
  have h_le (t : ι) (ω : Ω) : ‖V t ω‖ ≤ C := (h_le₀ t ω).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  have h_le₁ (t : ι) (ω : Ω) : ‖V₁ t ω‖ ≤ C := by
    simp only [V₁]
    split_ifs
    · exact h_le t ω
    · simpa using hC0
  have h_le₂ (t : ι) (ω : Ω) : ‖V₂ t ω‖ ≤ C := by
    simp only [V₂]
    split_ifs
    · exact h_le t ω
    · simpa using hC0
  have hW : IsStronglyPredictable 𝓕 (V₁ - V₂) := hV₁.sub hV₂
  have h_leW (t : ι) (ω : Ω) : ‖(V₁ - V₂) t ω‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans (by linarith [h_le₁ t ω, h_le₂ t ω])
  -- the integral of `V₁ - V₂` at `b` is `1_A (I_b - I_a)`
  have hC := hM.isLocallySquareIntegrable.isControlProcess_martingaleControl (B := B)
    hM.martingale.stronglyAdapted hM.cadlag
  have hVI : IsStochIntegrable B V M 𝓕 P :=
    hMs.isStochIntegrable_of_bddAbove hV fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ h_le s ω⟩
  have h_eq : ∀ᵐ ω ∂P, stochIntegral B (V₁ - V₂) M 𝓕 P b ω
      = A.indicator (fun ω ↦ I b ω - I a ω) ω := by
    filter_upwards [stochIntegral_sub hMs.isRightContinuous hMs.stronglyMeasurable hC
        (.of_bound hV₁ h_le₁) (.of_bound hV₂ h_le₂),
      hMs.ae_stoppedProcess_stochIntegral hVI hρ', hMs.ae_stoppedProcess_stochIntegral hVI hρ]
      with ω h1 h2 h3
    rw [h1 b, ← h2 b, ← h3 b]
    by_cases hω : ω ∈ A
    · simp only [stoppedProcess, ρ, ρ', hω, ite_true, indicator_of_mem hω]
      rw [min_self, min_eq_right (WithTop.coe_le_coe.2 hab), WithTop.untopA_coe,
        WithTop.untopA_coe]
    · simp only [stoppedProcess, ρ, ρ', hω, ite_false, indicator_of_notMem hω]
      rw [min_top_right, sub_self]
  have h_meas : Measurable ((Ioc a b ×ˢ A).indicator fun q : ι × Ω ↦ ‖V q.1 q.2‖ₑ ^ 2) :=
    ((hV.mono 𝓕.predictable_le_prod).eNorm.pow_const 2).indicator
      (measurableSet_Ioc.prod hA_meas)
  have hW_norm (r : ι) (ω : Ω) : ‖(V₁ - V₂) r ω‖ₑ ^ 2
      = (Ioc a b ×ˢ A).indicator (fun q : ι × Ω ↦ ‖V q.1 q.2‖ₑ ^ 2) (r, ω) := by
    simp only [Pi.sub_apply, V₁, V₂, ρ, ρ']
    by_cases hω : ω ∈ A
    · by_cases hra : r ≤ a
      · have hrb : r ≤ b := hra.trans hab
        simp [hω, hra, hrb, not_lt.2 hra]
      · by_cases hrb : r ≤ b
        · simp [hω, hra, hrb, lt_of_not_ge hra]
        · simp [hω, hra, hrb]
    · simp [hω]
  refine ⟨V₁ - V₂, hW, h_leW, fun r ω hbr ↦ ?_, ?_, ?_⟩
  · have h := hW_norm r ω
    rw [indicator_of_notMem (fun h ↦ (not_le.2 hbr) h.1.2 : (r, ω) ∉ Ioc a b ×ˢ A)] at h
    simpa using h
  · rw [← lintegral_indicator hA_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [h_eq] with ω hω
    rw [hω]
    by_cases hω' : ω ∈ A <;> simp [hω']
  · simp_rw [hW_norm]
    rw [lintegral_predQuadVariationMeasure h_meas, ← lintegral_indicator hA_meas]
    congr with ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, predQuadVariationKernel,
        StieltjesFunction.kernelOfRightContAdaptedMono_apply,
        StieltjesFunction.measure_rightContMono, ← lintegral_indicator measurableSet_Ioc]
      congr with r
      by_cases hr : r ∈ Ioc a b <;> simp [hr, hω]
    · rw [indicator_of_notMem hω]
      simp [hω]

/-- For a square-integrable martingale `M`, a bounded predictable process `V`, `a ≤ b` and
`A ∈ 𝓕_a`: `E[1_A ‖I_b - I_a‖²] ≤ ‖B‖² E[1_A ∫_{(a, b]} ‖V‖² d⟨M⟩]`, where `I = ∫ B (V, dM)`. -/
lemma IsSquareIntegrable.setLIntegral_enorm_stochIntegral_sub_sq_le
    (hM : IsSquareIntegrable M 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) {C₀ : ℝ}
    (h_le₀ : ∀ t ω, ‖V t ω‖ ≤ C₀) {a b : ι} (hab : a ≤ b) {A : Set Ω}
    (hA : MeasurableSet[𝓕 a] A) :
    ∫⁻ ω in A, ‖stochIntegral B V M 𝓕 P b ω - stochIntegral B V M 𝓕 P a ω‖ₑ ^ 2 ∂P
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ ω in A, ∫⁻ r in Ioc a b, ‖V r ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) ∂P := by
  obtain ⟨W, hW, hW_le, -, h₁, h₂⟩ :=
    hM.exists_setLIntegral_enorm_stochIntegral_sub_sq (B := B) hV h_le₀ hab hA
  rw [h₁, ← h₂]
  exact hM.lintegral_enorm_stochIntegral_sq_le hW hW_le b

/-- **Itô isometry for increments**: for a bilinear map `B` with `‖B v x‖ = ‖v‖ ‖x‖`, a
square-integrable martingale `M`, a bounded predictable process `V`, `a ≤ b` and `A ∈ 𝓕_a`:
`E[1_A ‖I_b - I_a‖²] = E[1_A ∫_{(a, b]} ‖V‖² d⟨M⟩]`, where `I = ∫ B (V, dM)`. -/
lemma IsSquareIntegrable.setLIntegral_enorm_stochIntegral_sub_sq_eq
    (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖) (hM : IsSquareIntegrable M 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C₀ : ℝ} (h_le₀ : ∀ t ω, ‖V t ω‖ ≤ C₀) {a b : ι}
    (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[𝓕 a] A) :
    ∫⁻ ω in A, ‖stochIntegral B V M 𝓕 P b ω - stochIntegral B V M 𝓕 P a ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω in A, ∫⁻ r in Ioc a b, ‖V r ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) ∂P := by
  obtain ⟨W, hW, hW_le, hW_b, h₁, h₂⟩ :=
    hM.exists_setLIntegral_enorm_stochIntegral_sub_sq (B := B) hV h_le₀ hab hA
  rw [h₁, ← h₂]
  exact hM.lintegral_enorm_stochIntegral_sq_eq hB hW hW_le hW_b

omit [NormedSpace ℝ E] in
/-- Properties of `I = ∫_{(⊥, ·]} ‖V‖² d⟨N⟩` for a bounded predictable process `V`: it is
predictable, with nondecreasing càdlàg paths vanishing at `⊥`, `I ≤ C² ⟨N⟩`, and `I_t` is the
lower integral of `‖V‖²` against `d⟨N⟩` on `(⊥, t]`. -/
lemma isStronglyPredictable_stieltjesIntegralProcess_sq_norm (N : ι → Ω → F)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hC : ∀ t ω, ‖V t ω‖ ≤ C) :
    IsStronglyPredictable 𝓕 (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation N P 𝓕)) ∧
      (∀ ω, IsCadlag (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation N P 𝓕) · ω)) ∧
      (∀ t ω, ENNReal.ofReal (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation N P 𝓕) t ω)
        = ∫⁻ r in Ioc ⊥ t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω))) ∧
      (∀ t ω, 0 ≤ stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation N P 𝓕) t ω) ∧
      (∀ t ω, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation N P 𝓕) t ω
          ≤ max C 0 ^ 2 * predQuadVariation N P 𝓕 t ω) := by
  set Q := predQuadVariation N P 𝓕
  have hQ_rc (ω : Ω) : IsRightContinuous (Q · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have hQ_mono (ω : Ω) : Monotone (Q · ω) := monotone_predQuadVariation ω
  have hQ_fv : HasFiniteVariation Q :=
    ⟨hQ_rc, fun ω ↦ ((hQ_mono ω).monotoneOn univ).locallyBoundedVariationOn⟩
  set C' := max C 0
  have hC' (t : ι) (ω : Ω) : ‖V t ω‖ ≤ C' := (hC t ω).trans (le_max_left _ _)
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  set v : ι → Ω → ℝ := fun t ω ↦ ‖V t ω‖ ^ 2
  have hv : IsStronglyPredictable 𝓕 v := hV.norm.pow 2
  have hvQ : StieltjesIntegrable v Q := hv.isStronglyProgressive.stieltjesIntegrable hQ_fv
    fun ω t ↦ ⟨C' ^ 2, fun s _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC' s ω) 2⟩
  set I := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip v Q
  have hV_path (ω : Ω) : StronglyMeasurable (V · ω) :=
    (hV.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hI_eq (t : ι) (ω : Ω) : ENNReal.ofReal (I t ω)
      = ∫⁻ r in Ioc ⊥ t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω)) :=
    ofReal_stieltjesIntegral_sq_norm hQ_rc hQ_mono (hV_path ω) (fun s ↦ hC' s ω) ω t
  have hI_nonneg (t : ι) (ω : Ω) : 0 ≤ I t ω := by
    simp only [I]
    rw [stieltjesIntegralProcess_apply, stieltjesIntegral_eq_setIntegral_of_monotone hQ_rc hQ_mono]
    exact integral_nonneg fun _ ↦ by positivity
  refine ⟨hQ_fv.isStronglyPredictable_stieltjesIntegralProcess
    (isStronglyPredictable_predQuadVariation (X := N) (P := P) (𝓕 := 𝓕)) hv hvQ,
    fun ω ↦ isCadlag_stieltjesIntegralProcess hQ_fv hvQ ω, hI_eq, hI_nonneg, fun t ω ↦ ?_⟩
  have hQ_nonneg : 0 ≤ Q t ω := predQuadVariation_nonneg t ω
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hI_eq]
  calc ∫⁻ r in Ioc ⊥ t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω))
      ≤ ∫⁻ r in Ioc ⊥ t, ENNReal.ofReal (C' ^ 2) ∂(stieltjesMeasureOfMono (Q · ω)) := by
        refine lintegral_mono fun r ↦ ?_
        rw [ENNReal.ofReal_pow hC'_nonneg, ← ofReal_norm]
        exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (hC' r ω)) 2
    _ = ENNReal.ofReal (C' ^ 2 * Q t ω) := by
        rw [setLIntegral_const, stieltjesMeasureOfMono_Ioc (hQ_mono ω) (hQ_rc ω),
          show Q ⊥ ω = 0 from predQuadVariation_bot_apply ω, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Predictable quadratic variation of a stochastic integral**: for a bilinear map `B` with
`‖B v x‖ = ‖v‖ ‖x‖` (for example the scalar multiplication), a square-integrable martingale `M`, a
bounded predictable process `V` and a square-integrable martingale `Y` indistinguishable from
`∫ B (V, dM)`, `⟨Y⟩ = ∫ ‖V‖² d⟨M⟩` up to indistinguishability. -/
theorem IsSquareIntegrable.ae_stieltjesIntegralProcess_eq_predQuadVariation
    (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖) (hM : IsSquareIntegrable M 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) {Y : ι → Ω → G}
    (hY : IsSquareIntegrable Y 𝓕 P)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V M 𝓕 P t ω) :
    ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation M P 𝓕) t ω = predQuadVariation Y P 𝓕 t ω := by
  set K := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation M P 𝓕)
  set Q := predQuadVariation Y P 𝓕
  obtain ⟨hK_pred, hK_cadlag, hK_eq, hK_nonneg, hK_le⟩ :=
    isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) M hV h_le
  have hK_mono (ω : Ω) : Monotone (K · ω) :=
    monotone_of_ofReal_eq_setLIntegral_Ioc (fun t ↦ hK_eq t ω) (fun t ↦ hK_nonneg t ω)
  have hK_bot : K ⊥ = 0 := by
    ext ω
    simp [K]
  have hK_fv : HasFiniteVariation K :=
    ⟨fun ω ↦ (hK_cadlag ω).isRightContinuous,
      fun ω ↦ ((hK_mono ω).monotoneOn univ).locallyBoundedVariationOn⟩
  have hK_sup : HasLocallyIntegrableSup K 𝓕 P :=
    (ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation (P := P) hK_pred hK_fv
      ).hasLocallyIntegrableSup hK_pred.stronglyAdapted
      (fun ω ↦ (hK_cadlag ω).isRightContinuous) hK_bot
  have hK_int (t : ι) : Integrable (K t) P := by
    refine Integrable.mono' ((hM.integrable_predQuadVariation t).const_mul (max C 0 ^ 2))
      ((hK_pred.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hK_nonneg t ω)]
    exact hK_le t ω
  -- the increments of `K` and of `⟨Y⟩` have the same expectations on the sets of `𝓕_a`
  have h_incr {a b : ι} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[𝓕 a] A) :
      ∫ ω in A, (K b ω - K a ω) ∂P = ∫ ω in A, (Q b ω - Q a ω) ∂P := by
    have hA_meas : MeasurableSet A := 𝓕.le a _ hA
    have h_int_N : Integrable (fun ω ↦ ‖Y b ω - Y a ω‖ ^ 2) P :=
      ((hY.memLp_two b).sub (hY.memLp_two a)).integrable_norm_pow two_ne_zero
    have hK_incr_nonneg (ω : Ω) : 0 ≤ K b ω - K a ω := sub_nonneg.2 (hK_mono ω hab)
    rw [← hY.setIntegral_norm_sub_sq hab hA]
    refine (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hA_meas fun ω _ ↦ hK_incr_nonneg ω)
      (setIntegral_nonneg hA_meas fun ω _ ↦ by positivity)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ K b ω - K a ω)
        ((hK_int b).sub (hK_int a)).integrableOn (ae_of_all _ hK_incr_nonneg),
      ofReal_integral_eq_lintegral_ofReal h_int_N.integrableOn
        (ae_of_all _ fun ω ↦ by positivity)]
    have h_eq_N (ω : Ω) : ENNReal.ofReal (‖Y b ω - Y a ω‖ ^ 2) = ‖Y b ω - Y a ω‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h_eq_K (ω : Ω) : ENNReal.ofReal (K b ω - K a ω) = ∫⁻ r in Ioc a b, ‖V r ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) :=
      ofReal_sub_eq_setLIntegral_Ioc (fun t ↦ hK_eq t ω) (fun t ↦ hK_nonneg t ω) hab
    simp_rw [h_eq_N, h_eq_K]
    rw [← hM.setLIntegral_enorm_stochIntegral_sub_sq_eq hB hV h_le hab hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hY_eq] with ω hω
    rw [hω a, hω b]
  -- hence `K - ⟨Y⟩` is a martingale
  have h_sub {Z₁ Z₂ : ι → Ω → ℝ} (hZ₁ : StronglyAdapted 𝓕 Z₁) (hZ₂ : StronglyAdapted 𝓕 Z₂)
      (hZ₁_int : ∀ t, Integrable (Z₁ t) P) (hZ₂_int : ∀ t, Integrable (Z₂ t) P)
      (h : ∀ a b, a ≤ b → ∀ A, MeasurableSet[𝓕 a] A →
        ∫ ω in A, (Z₁ b ω - Z₁ a ω) ∂P = ∫ ω in A, (Z₂ b ω - Z₂ a ω) ∂P) :
      Submartingale (Z₁ - Z₂) 𝓕 P := by
    refine submartingale_of_setIntegral_le (hZ₁.sub hZ₂) (fun t ↦ (hZ₁_int t).sub (hZ₂_int t))
      fun a b hab A hA ↦ ?_
    have h' := h a b hab A hA
    simp only [Pi.sub_apply]
    rw [integral_sub (hZ₁_int a).integrableOn (hZ₂_int a).integrableOn,
      integral_sub (hZ₁_int b).integrableOn (hZ₂_int b).integrableOn]
    rw [integral_sub (hZ₁_int b).integrableOn (hZ₁_int a).integrableOn,
      integral_sub (hZ₂_int b).integrableOn (hZ₂_int a).integrableOn] at h'
    linarith
  have hQ_ad : StronglyAdapted 𝓕 Q := isStronglyPredictable_predQuadVariation.stronglyAdapted
  have h₁ := h_sub hK_pred.stronglyAdapted hQ_ad hK_int hY.integrable_predQuadVariation
    fun a b hab A hA ↦ h_incr hab hA
  have h₂ := h_sub hQ_ad hK_pred.stronglyAdapted hY.integrable_predQuadVariation hK_int
    fun a b hab A hA ↦ (h_incr hab hA).symm
  have h_mart : Martingale (K - Q) 𝓕 P := by
    refine martingale_iff.2 ⟨?_, h₁⟩
    have := h₂.neg
    rwa [neg_sub] at this
  have h_loc : IsLocalMartingale (K - Q) 𝓕 P :=
    Locally.of_prop ⟨h_mart, fun ω ↦ (hK_cadlag ω).sub (isCadlag_predQuadVariation ω)⟩
  -- by uniqueness of the predictable part, `K = ⟨Y⟩`
  exact indistinguishable_of_isLocalMartingale_sub hK_pred
    (fun ω ↦ (hK_cadlag ω).isRightContinuous) hK_mono hK_sup
    isStronglyPredictable_predQuadVariation
    (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous) monotone_predQuadVariation
    hasLocallyIntegrableSup_predQuadVariation
    (ae_of_all _ fun ω ↦ by simp [K, Q]) h_loc

/-- **Predictable quadratic variation of a sum of two stochastic integrals**: for square-integrable
martingales `N₁`, `N₂`, bounded predictable processes `V₁`, `V₂` and a square-integrable martingale
`Y` indistinguishable from `∫ B (V₁, dN₁) + ∫ B (V₂, dN₂)`, the process
`2 ‖B‖² (∫ ‖V₁‖² d⟨N₁⟩ + ∫ ‖V₂‖² d⟨N₂⟩) - ⟨Y⟩` is almost surely nondecreasing. -/
theorem IsSquareIntegrable.ae_monotone_sub_predQuadVariation_add {N₁ N₂ : ι → Ω → F}
    (hN₁ : IsSquareIntegrable N₁ 𝓕 P) (hN₂ : IsSquareIntegrable N₂ 𝓕 P) {V₁ V₂ : ι → Ω → E}
    (hV₁ : IsStronglyPredictable 𝓕 V₁) (hV₂ : IsStronglyPredictable 𝓕 V₂) {C : ℝ}
    (h_le₁ : ∀ t ω, ‖V₁ t ω‖ ≤ C) (h_le₂ : ∀ t ω, ‖V₂ t ω‖ ≤ C) {Y : ι → Ω → G}
    (hY : IsSquareIntegrable Y 𝓕 P)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V₁ N₁ 𝓕 P t ω + stochIntegral B V₂ N₂ 𝓕 P t ω) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ 2 * ‖B‖ ^ 2 *
      (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V₁ t ω‖ ^ 2)
        (predQuadVariation N₁ P 𝓕) t ω
      + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V₂ t ω‖ ^ 2)
        (predQuadVariation N₂ P 𝓕) t ω) - predQuadVariation Y P 𝓕 t ω) := by
  set I₁ := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun t ω ↦ ‖V₁ t ω‖ ^ 2) (predQuadVariation N₁ P 𝓕)
  set I₂ := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun t ω ↦ ‖V₂ t ω‖ ^ 2) (predQuadVariation N₂ P 𝓕)
  obtain ⟨hI₁_pred, hI₁_cadlag, hI₁_eq, hI₁_nonneg, hI₁_le⟩ :=
    isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) N₁ hV₁ h_le₁
  obtain ⟨hI₂_pred, hI₂_cadlag, hI₂_eq, hI₂_nonneg, hI₂_le⟩ :=
    isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) N₂ hV₂ h_le₂
  set c : ℝ := 2 * ‖B‖ ^ 2
  have hc : 0 ≤ c := by positivity
  set K : ι → Ω → ℝ := fun t ω ↦ c * (I₁ t ω + I₂ t ω)
  -- monotonicity of `I₁` and `I₂`
  have hI₁_mono (ω : Ω) : Monotone (I₁ · ω) :=
    monotone_of_ofReal_eq_setLIntegral_Ioc (fun t ↦ hI₁_eq t ω) (fun t ↦ hI₁_nonneg t ω)
  have hI₂_mono (ω : Ω) : Monotone (I₂ · ω) :=
    monotone_of_ofReal_eq_setLIntegral_Ioc (fun t ↦ hI₂_eq t ω) (fun t ↦ hI₂_nonneg t ω)
  -- properties of `K`
  have hK_pred : IsStronglyPredictable 𝓕 K := (hI₁_pred.add hI₂_pred).const_mul c
  have hK_cadlag (ω : Ω) : IsCadlag (K · ω) :=
    IsCadlag.const.fun_mul ((hI₁_cadlag ω).add (hI₂_cadlag ω))
  have hK_mono (ω : Ω) : Monotone (K · ω) := fun a b hab ↦
    mul_le_mul_of_nonneg_left (add_le_add (hI₁_mono ω hab) (hI₂_mono ω hab)) hc
  have hK_bot : K ⊥ = 0 := by
    ext ω
    simp [K, I₁, I₂]
  have hK_fv : HasFiniteVariation K :=
    ⟨fun ω ↦ (hK_cadlag ω).isRightContinuous,
      fun ω ↦ ((hK_mono ω).monotoneOn univ).locallyBoundedVariationOn⟩
  have hK_sup : HasLocallyIntegrableSup K 𝓕 P :=
    (ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation (P := P) hK_pred hK_fv
      ).hasLocallyIntegrableSup hK_pred.stronglyAdapted
      (fun ω ↦ (hK_cadlag ω).isRightContinuous) hK_bot
  have hK_int (t : ι) : Integrable (K t) P := by
    refine Integrable.mono' (((hN₁.integrable_predQuadVariation t).add
      (hN₂.integrable_predQuadVariation t)).const_mul (c * max C 0 ^ 2))
      ((hK_pred.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hc (add_nonneg (hI₁_nonneg t ω) (hI₂_nonneg t ω)))]
    simp only [Pi.add_apply]
    have := hI₁_le t ω
    have := hI₂_le t ω
    nlinarith
  refine hY.ae_monotone_sub_predQuadVariation hK_pred hK_cadlag hK_mono
    (fun ω ↦ congr_fun hK_bot ω) hK_int hK_sup fun a b hab A hA ↦ ?_
  -- the increments of `Y`
  have hN₁_meas (t : ι) : StronglyMeasurable (stochIntegral B V₁ N₁ 𝓕 P t) :=
    stronglyMeasurable_stochIntegral (fun t ↦ (hN₁.martingale.stronglyAdapted t).mono (𝓕.le t)) t
  have hN₂_meas (t : ι) : StronglyMeasurable (stochIntegral B V₂ N₂ 𝓕 P t) :=
    stronglyMeasurable_stochIntegral (fun t ↦ (hN₂.martingale.stronglyAdapted t).mono (𝓕.le t)) t
  have hJ₁ := hN₁.setLIntegral_enorm_stochIntegral_sub_sq_le (B := B) hV₁ h_le₁ hab hA
  have hJ₂ := hN₂.setLIntegral_enorm_stochIntegral_sub_sq_le (B := B) hV₂ h_le₂ hab hA
  have h_incr₁ (ω : Ω) := ofReal_sub_eq_setLIntegral_Ioc (fun t ↦ hI₁_eq t ω)
    (fun t ↦ hI₁_nonneg t ω) hab
  have h_incr₂ (ω : Ω) := ofReal_sub_eq_setLIntegral_Ioc (fun t ↦ hI₂_eq t ω)
    (fun t ↦ hI₂_nonneg t ω) hab
  simp_rw [← h_incr₁] at hJ₁
  simp_rw [← h_incr₂] at hJ₂
  have hI_meas {I : ι → Ω → ℝ} (hI : IsStronglyPredictable 𝓕 I) :
      Measurable fun ω ↦ ENNReal.ofReal (I b ω - I a ω) :=
    ((((hI.stronglyAdapted b).mono (𝓕.le b)).sub
      ((hI.stronglyAdapted a).mono (𝓕.le a))).measurable).ennreal_ofReal
  calc ∫⁻ ω in A, ‖Y b ω - Y a ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω in A, (2 * ‖stochIntegral B V₁ N₁ 𝓕 P b ω - stochIntegral B V₁ N₁ 𝓕 P a ω‖ₑ ^ 2
          + 2 * ‖stochIntegral B V₂ N₂ 𝓕 P b ω - stochIntegral B V₂ N₂ 𝓕 P a ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hY_eq] with ω hω
        rw [hω b, hω a, add_sub_add_comm]
        exact eNorm_add_sq_le _ _
    _ = 2 * ∫⁻ ω in A, ‖stochIntegral B V₁ N₁ 𝓕 P b ω - stochIntegral B V₁ N₁ 𝓕 P a ω‖ₑ ^ 2 ∂P
          + 2 * ∫⁻ ω in A, ‖stochIntegral B V₂ N₂ 𝓕 P b ω
            - stochIntegral B V₂ N₂ 𝓕 P a ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left (f := fun ω ↦ 2 * ‖stochIntegral B V₁ N₁ 𝓕 P b ω
            - stochIntegral B V₁ N₁ 𝓕 P a ω‖ₑ ^ 2)
            (by exact (((hN₁_meas b).sub (hN₁_meas a)).eNorm.pow_const 2).const_mul 2),
          lintegral_const_mul (f := fun ω ↦ ‖stochIntegral B V₁ N₁ 𝓕 P b ω
            - stochIntegral B V₁ N₁ 𝓕 P a ω‖ₑ ^ 2) _
            (by exact ((hN₁_meas b).sub (hN₁_meas a)).eNorm.pow_const 2),
          lintegral_const_mul (f := fun ω ↦ ‖stochIntegral B V₂ N₂ 𝓕 P b ω
            - stochIntegral B V₂ N₂ 𝓕 P a ω‖ₑ ^ 2) _
            (by exact ((hN₂_meas b).sub (hN₂_meas a)).eNorm.pow_const 2)]
    _ ≤ 2 * (‖B‖ₑ ^ 2 * ∫⁻ ω in A, ENNReal.ofReal (I₁ b ω - I₁ a ω) ∂P)
          + 2 * (‖B‖ₑ ^ 2 * ∫⁻ ω in A, ENNReal.ofReal (I₂ b ω - I₂ a ω) ∂P) := by
        gcongr
    _ = ∫⁻ ω in A, ENNReal.ofReal (K b ω - K a ω) ∂P := by
        have h_eq (ω : Ω) : ENNReal.ofReal (K b ω - K a ω) = 2 * ‖B‖ₑ ^ 2
            * (ENNReal.ofReal (I₁ b ω - I₁ a ω) + ENNReal.ofReal (I₂ b ω - I₂ a ω)) := by
          have h₁ : 0 ≤ I₁ b ω - I₁ a ω := sub_nonneg.2 (hI₁_mono ω hab)
          have h₂ : 0 ≤ I₂ b ω - I₂ a ω := sub_nonneg.2 (hI₂_mono ω hab)
          rw [← ENNReal.ofReal_add h₁ h₂, show K b ω - K a ω
              = c * ((I₁ b ω - I₁ a ω) + (I₂ b ω - I₂ a ω)) by simp only [K]; ring,
            ENNReal.ofReal_mul hc, show c = 2 * ‖B‖ ^ 2 from rfl,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm,
            ENNReal.ofReal_ofNat]
        simp_rw [h_eq]
        rw [lintegral_const_mul (f := fun ω ↦ ENNReal.ofReal (I₁ b ω - I₁ a ω)
            + ENNReal.ofReal (I₂ b ω - I₂ a ω)) _
            (by exact (hI_meas hI₁_pred).add (hI_meas hI₂_pred)),
          lintegral_add_left (f := fun ω ↦ ENNReal.ofReal (I₁ b ω - I₁ a ω))
            (by exact hI_meas hI₁_pred)]
        ring

/-- **Predictable quadratic variation of a sum of two stochastic integrals**, for locally
square-integrable martingales: for adapted locally square-integrable martingales `N₁`, `N₂` with
càdlàg paths, bounded predictable processes `V₁`, `V₂` and a locally square-integrable martingale
`Y` with càdlàg paths indistinguishable from `∫ B (V₁, dN₁) + ∫ B (V₂, dN₂)`, the process
`2 ‖B‖² (∫ ‖V₁‖² d⟨N₁⟩ + ∫ ‖V₂‖² d⟨N₂⟩) - ⟨Y⟩` is almost surely nondecreasing. -/
theorem IsLocallySquareIntegrable.ae_monotone_sub_predQuadVariation_add {N₁ N₂ : ι → Ω → F}
    (hN₁ : IsLocallySquareIntegrable N₁ 𝓕 P) (hN₁_ad : StronglyAdapted 𝓕 N₁)
    (hN₁_cadlag : ∀ ω, IsCadlag (N₁ · ω)) (hN₂ : IsLocallySquareIntegrable N₂ 𝓕 P)
    (hN₂_ad : StronglyAdapted 𝓕 N₂) (hN₂_cadlag : ∀ ω, IsCadlag (N₂ · ω)) {V₁ V₂ : ι → Ω → E}
    (hV₁ : IsStronglyPredictable 𝓕 V₁) (hV₂ : IsStronglyPredictable 𝓕 V₂) {C : ℝ}
    (h_le₁ : ∀ t ω, ‖V₁ t ω‖ ≤ C) (h_le₂ : ∀ t ω, ‖V₂ t ω‖ ≤ C) {Y : ι → Ω → G}
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hY_cadlag : ∀ ω, IsCadlag (Y · ω))
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V₁ N₁ 𝓕 P t ω + stochIntegral B V₂ N₂ 𝓕 P t ω) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ 2 * ‖B‖ ^ 2 *
      (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V₁ t ω‖ ^ 2)
        (predQuadVariation N₁ P 𝓕) t ω
      + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V₂ t ω‖ ^ 2)
        (predQuadVariation N₂ P 𝓕) t ω) - predQuadVariation Y P 𝓕 t ω) := by
  set S₁ := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun t ω ↦ ‖V₁ t ω‖ ^ 2) (predQuadVariation N₁ P 𝓕)
  set S₂ := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (fun t ω ↦ ‖V₂ t ω‖ ^ 2) (predQuadVariation N₂ P 𝓕)
  set D : ι → Ω → ℝ := fun t ω ↦ 2 * ‖B‖ ^ 2 * (S₁ t ω + S₂ t ω) - predQuadVariation Y P 𝓕 t ω
  change ∀ᵐ ω ∂P, Monotone (D · ω)
  have hN₁s : IsSemimartingale N₁ 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN₁.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN₁_ad
      hN₁_cadlag
  have hN₂s : IsSemimartingale N₂ 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN₂.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN₂_ad
      hN₂_cadlag
  have hV₁I : IsStochIntegrable B V₁ N₁ 𝓕 P :=
    hN₁s.isStochIntegrable_of_bddAbove hV₁ fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ h_le₁ s ω⟩
  have hV₂I : IsStochIntegrable B V₂ N₂ 𝓕 P :=
    hN₂s.isStochIntegrable_of_bddAbove hV₂ fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ h_le₂ s ω⟩
  -- a common localizing sequence
  obtain ⟨τ₁, hτ₁, h₁⟩ := id hN₁
  obtain ⟨τ₂, hτ₂, h₂⟩ := id hN₂
  obtain ⟨τ₃, hτ₃, h₃⟩ := id hY
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h₁ h₂ h₃
  have hτ := hτ₁.min (hτ₂.min hτ₃)
  -- on each stochastic interval `[[⊥, τ n]]`, by the result for square-integrable martingales
  have h_n (n : ℕ) :
      ∀ᵐ ω ∂P, Monotone (MeasureTheory.stopIndicator ((τ₁ ⊓ (τ₂ ⊓ τ₃)) n) D · ω) := by
    set ρ := (τ₁ ⊓ (τ₂ ⊓ τ₃)) n
    have hρ : IsStoppingTime 𝓕 ρ := hτ.isStoppingTime n
    have hρ₁ : ρ ⊓ τ₁ n = ρ := funext fun ω ↦ inf_eq_left.2 (min_le_left _ _)
    have hρ₂ : ρ ⊓ τ₂ n = ρ := funext fun ω ↦ inf_eq_left.2
      ((min_le_right _ _).trans (min_le_left _ _))
    have hρ₃ : ρ ⊓ τ₃ n = ρ := funext fun ω ↦ inf_eq_left.2
      ((min_le_right _ _).trans (min_le_right _ _))
    have hM₁ : IsSquareIntegrable (MeasureTheory.stopIndicator ρ N₁) 𝓕 P := by
      have := isStable_isSquareIntegrable _ (h₁ n) ρ hρ
      rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ₁] at this
    have hM₂ : IsSquareIntegrable (MeasureTheory.stopIndicator ρ N₂) 𝓕 P := by
      have := isStable_isSquareIntegrable _ (h₂ n) ρ hρ
      rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ₂] at this
    have hMY : IsSquareIntegrable (MeasureTheory.stopIndicator ρ Y) 𝓕 P := by
      have := isStable_isSquareIntegrable _ (h₃ n) ρ hρ
      rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ₃] at this
    have hY_eq' : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stopIndicator ρ Y t ω
        = stochIntegral B V₁ (MeasureTheory.stopIndicator ρ N₁) 𝓕 P t ω
          + stochIntegral B V₂ (MeasureTheory.stopIndicator ρ N₂) 𝓕 P t ω := by
      filter_upwards [hY_eq, hN₁s.stochIntegral_stopIndicator hV₁I hρ,
        hN₂s.stochIntegral_stopIndicator hV₂I hρ] with ω hω h1 h2 t
      rw [h1 t, h2 t, stopIndicator_apply, stopIndicator_apply, stopIndicator_apply]
      split_ifs
      · exact hω _
      · simp
    have h_main := hM₁.ae_monotone_sub_predQuadVariation_add hM₂ hV₁ hV₂ h_le₁ h_le₂ hMY hY_eq'
    filter_upwards [h_main, predQuadVariation_stopIndicator hN₁ hN₁_cadlag hρ,
      predQuadVariation_stopIndicator hN₂ hN₂_cadlag hρ,
      predQuadVariation_stopIndicator hY hY_cadlag hρ] with ω hω hQ₁ hQ₂ hQY
    -- the Stieltjes integrals against the stopped predictable quadratic variations
    have hS {N : ι → Ω → F} {V : ι → Ω → E}
        (hQ : ∀ t, predQuadVariation (MeasureTheory.stopIndicator ρ N) P 𝓕 t ω
          = MeasureTheory.stopIndicator ρ (predQuadVariation N P 𝓕) t ω) (t : ι) :
        stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V t ω‖ ^ 2)
          (predQuadVariation (MeasureTheory.stopIndicator ρ N) P 𝓕) t ω
        = MeasureTheory.stopIndicator ρ (stieltjesIntegralProcess
          (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V t ω‖ ^ 2)
          (predQuadVariation N P 𝓕)) t ω := by
      rw [stopIndicator_stieltjesIntegralProcess, stieltjesIntegralProcess_apply,
        stieltjesIntegralProcess_apply, show (fun x ↦ predQuadVariation
          (MeasureTheory.stopIndicator ρ N) P 𝓕 x ω) = fun x ↦ MeasureTheory.stopIndicator ρ
          (predQuadVariation N P 𝓕) x ω from funext hQ]
      exact ⟨fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous,
        fun ω ↦ ((monotone_predQuadVariation ω).monotoneOn univ).locallyBoundedVariationOn⟩
    intro a b hab
    have h := hω hab
    simp only [hS hQ₁, hS hQ₂, hQY] at h
    simp only [stopIndicator_apply, D] at h ⊢
    split_ifs at h ⊢ <;> linarith
  -- letting `n → ∞`
  filter_upwards [ae_all_iff.2 h_n, hτ.tendsto_top] with ω hω hω_top a b hab
  obtain ⟨n, hn⟩ := (hω_top.eventually (lt_mem_nhds (WithTop.coe_lt_top b))).exists
  have h := hω n hab
  simp only at h
  change D a ω ≤ D b ω
  rwa [stopIndicator_apply_of_lt (X := D) hn,
    stopIndicator_apply_of_lt (X := D) ((WithTop.coe_le_coe.2 hab).trans_lt hn)] at h

/-- **Predictable quadratic variation of a stochastic integral**, for a locally square-integrable
martingale: for a bilinear map `B` with `‖B v x‖ = ‖v‖ ‖x‖`, a locally square-integrable martingale
`M`, a bounded predictable process `V` and a locally square-integrable martingale `Y`
indistinguishable from `∫ B (V, dM)`, `⟨Y⟩ = ∫ ‖V‖² d⟨M⟩` up to indistinguishability. -/
theorem IsLocallySquareIntegrable.ae_stieltjesIntegralProcess_eq_predQuadVariation
    (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖) (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_ad : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) {Y : ι → Ω → G}
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hY_cadlag : ∀ ω, IsCadlag (Y · ω))
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V M 𝓕 P t ω) :
    ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation M P 𝓕) t ω = predQuadVariation Y P 𝓕 t ω := by
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hM_ad
      hM_cadlag
  have hVI : IsStochIntegrable B V M 𝓕 P :=
    hMs.isStochIntegrable_of_bddAbove hV fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ h_le s ω⟩
  have hQ_fv : HasFiniteVariation (predQuadVariation M P 𝓕) :=
    ⟨fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous,
      fun ω ↦ ((monotone_predQuadVariation ω).monotoneOn univ).locallyBoundedVariationOn⟩
  -- a common localizing sequence
  obtain ⟨τ₁, hτ₁, h₁⟩ := id hM
  obtain ⟨τ₂, hτ₂, h₂⟩ := id hY
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h₁ h₂
  have hτ := hτ₁.min hτ₂
  -- on each stochastic interval `[[⊥, τ n]]`, by the result for square-integrable martingales
  have h_n (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stopIndicator ((τ₁ ⊓ τ₂) n)
      (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V t ω‖ ^ 2)
        (predQuadVariation M P 𝓕)) t ω
      = MeasureTheory.stopIndicator ((τ₁ ⊓ τ₂) n) (predQuadVariation Y P 𝓕) t ω := by
    set ρ := (τ₁ ⊓ τ₂) n
    have hρ : IsStoppingTime 𝓕 ρ := hτ.isStoppingTime n
    have hρ₁ : ρ ⊓ τ₁ n = ρ := funext fun ω ↦ inf_eq_left.2 (min_le_left _ _)
    have hρ₂ : ρ ⊓ τ₂ n = ρ := funext fun ω ↦ inf_eq_left.2 (min_le_right _ _)
    have hMρ : IsSquareIntegrable (MeasureTheory.stopIndicator ρ M) 𝓕 P := by
      have := isStable_isSquareIntegrable _ (h₁ n) ρ hρ
      rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ₁] at this
    have hYρ : IsSquareIntegrable (MeasureTheory.stopIndicator ρ Y) 𝓕 P := by
      have := isStable_isSquareIntegrable _ (h₂ n) ρ hρ
      rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ₂] at this
    have hY_eq' : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stopIndicator ρ Y t ω
        = stochIntegral B V (MeasureTheory.stopIndicator ρ M) 𝓕 P t ω := by
      filter_upwards [hY_eq, hMs.stochIntegral_stopIndicator hVI hρ] with ω hω h1 t
      rw [h1 t, stopIndicator_apply, stopIndicator_apply]
      split_ifs
      · exact hω _
      · rfl
    have h_main := hMρ.ae_stieltjesIntegralProcess_eq_predQuadVariation hB hV h_le hYρ hY_eq'
    filter_upwards [h_main, predQuadVariation_stopIndicator hM hM_cadlag hρ,
      predQuadVariation_stopIndicator hY hY_cadlag hρ] with ω hω hQM hQY t
    rw [← hQY t, ← hω t, stopIndicator_stieltjesIntegralProcess hQ_fv,
      stieltjesIntegralProcess_apply, stieltjesIntegralProcess_apply,
      show (fun x ↦ predQuadVariation (MeasureTheory.stopIndicator ρ M) P 𝓕 x ω)
        = fun x ↦ MeasureTheory.stopIndicator ρ (predQuadVariation M P 𝓕) x ω from funext hQM]
  -- letting `n → ∞`
  filter_upwards [ae_all_iff.2 h_n, hτ.tendsto_top] with ω hω hω_top t
  obtain ⟨n, hn⟩ := (hω_top.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have h := hω n t
  rwa [stopIndicator_apply_of_lt hn, stopIndicator_apply_of_lt hn] at h

omit [InnerProductSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- On a path with finite sums of squared jumps, the integral of `φ` on `(⊥, t]` against the
Stieltjes measure of the sum of the squared jumps of `M` is `∑_{s ≤ t} φ s ‖ΔM_s‖²`: this measure
is the atomic measure `∑_s ‖ΔM_s‖² δ_s`. -/
lemma setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal {ω : Ω}
    (h : ∀ s, jumpSqSum M s ω ≠ ∞) (φ : ι → ℝ≥0∞) (t : ι) :
    ∫⁻ s in Ioc ⊥ t, φ s ∂(stieltjesMeasureOfMono (jumpSqSumReal M · ω))
      = ∑' s : Iic t, φ s * ‖Δ (M · ω) s‖ₑ ^ 2 := by
  classical
  set f : ι → ℝ := (jumpSqSumReal M · ω)
  have hf_mono : Monotone f := monotone_jumpSqSumReal ω
  have hf_rc : IsRightContinuous f := isRightContinuous_jumpSqSumReal ω
  have h_bot : jumpSqSum M ⊥ ω = 0 := by
    refine (tsum_congr fun s ↦ ?_).trans tsum_zero
    rw [le_bot_iff.1 s.property, jump_bot]
    simp
  have hf_bot : f ⊥ = 0 := by simp [f, jumpSqSumReal_of_ne_top h, h_bot]
  -- the atomic measure of the jumps
  set ν : Measure ι := Measure.sum fun s : ι ↦ ‖Δ (M · ω) s‖ₑ ^ 2 • Measure.dirac s
  have hμ_Iic (a : ι) : stieltjesMeasureOfMono f (Iic a) = jumpSqSum M a ω := by
    rw [← Icc_bot, ← measure_sdiff_null (stieltjesMeasureOfMono_singleton_bot (f := f)),
      Icc_sdiff_left, stieltjesMeasureOfMono_Ioc hf_mono hf_rc, hf_bot, sub_zero,
      show f a = jumpSqSumReal M a ω from rfl, jumpSqSumReal_of_ne_top h,
      ENNReal.ofReal_toReal (h a)]
  have hν_Iic (a : ι) : ν (Iic a) = jumpSqSum M a ω := by
    rw [Measure.sum_apply _ measurableSet_Iic, jumpSqSum,
      tsum_subtype (Iic a) (fun s ↦ ‖Δ (M · ω) s‖ₑ ^ 2)]
    refine tsum_congr fun s ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul,
      Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp
  have h_eq : (stieltjesMeasureOfMono f).restrict (Iic t) = ν.restrict (Iic t) := by
    have : IsFiniteMeasure ((stieltjesMeasureOfMono f).restrict (Iic t)) :=
      isFiniteMeasure_restrict.2 (by rw [hμ_Iic]; exact h t)
    refine Measure.ext_of_Iic _ _ fun a ↦ ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Iic, hμ_Iic, hν_Iic]
  calc ∫⁻ s in Ioc ⊥ t, φ s ∂(stieltjesMeasureOfMono f)
      = ∫⁻ s in Iic t, φ s ∂(stieltjesMeasureOfMono f) := by
        refine setLIntegral_congr ?_
        rw [← Icc_bot, ← Icc_sdiff_left]
        exact sdiff_null_ae_eq_self (stieltjesMeasureOfMono_singleton_bot (f := f))
    _ = ∫⁻ s, (Iic t).indicator φ s ∂ν := by
        rw [h_eq, lintegral_indicator measurableSet_Iic]
    _ = ∑' s : Iic t, φ s * ‖Δ (M · ω) s‖ₑ ^ 2 := by
        rw [lintegral_sum_measure, tsum_subtype (Iic t) (fun s ↦ φ s * ‖Δ (M · ω) s‖ₑ ^ 2)]
        refine tsum_congr fun s ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Set.indicator_apply,
          Set.indicator_apply]
        split_ifs <;> simp [mul_comm]

/-- The integral against `d(⟨M⟩ + ∑ |ΔM|²)` is the sum of the integrals against `d⟨M⟩` and
`d ∑ |ΔM|²`. -/
lemma setLIntegral_predQuadVariation_add_jumpSqSumReal (N : ι → Ω → F) (ω : Ω) (φ : ι → ℝ≥0∞)
    (T : ι) :
    ∫⁻ s in Ioc ⊥ T, φ s ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω))
      = ∫⁻ s in Ioc ⊥ T, φ s ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω))
        + ∫⁻ s in Ioc ⊥ T, φ s ∂(stieltjesMeasureOfMono (jumpSqSumReal N · ω)) := by
  have h := stieltjesMeasureOfMono_add (f := (predQuadVariation N P 𝓕 · ω))
    (g := (jumpSqSumReal N · ω)) (monotone_predQuadVariation ω)
    (isCadlag_predQuadVariation ω).isRightContinuous (monotone_jumpSqSumReal ω)
    (isRightContinuous_jumpSqSumReal ω)
  rw [h, Measure.restrict_add, lintegral_add_measure]

omit [NormedSpace ℝ E] in
/-- The Stieltjes measure of `∫_{(⊥, ·]} ‖V‖² d⟨N⟩`, for a bounded predictable process `V`, has
density `‖V‖²` with respect to `d⟨N⟩` on `(⊥, ∞)`. -/
lemma setLIntegral_stieltjesMeasureOfMono_stieltjesIntegralProcess_sq_norm (N : ι → Ω → F)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hC : ∀ t ω, ‖V t ω‖ ≤ C) (ω : Ω)
    {φ : ι → ℝ≥0∞} (hφ : Measurable φ) (t : ι) :
    ∫⁻ s in Ioc ⊥ t, φ s ∂(stieltjesMeasureOfMono (stieltjesIntegralProcess
        (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation N P 𝓕) · ω))
      = ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * φ s
        ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) := by
  obtain ⟨-, -, h_eq, h_nonneg, -⟩ :=
    isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) N hV hC
  have hVI : IsControlIntegrable 𝓕 (predQuadVariation N P 𝓕) V := .of_bound hV hC
  have h_path : (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ ‖V t ω‖ ^ 2) (predQuadVariation N P 𝓕) · ω)
      = (sqNormIntegral (predQuadVariation N P 𝓕) V · ω) := by
    ext s
    rw [sqNormIntegral, ← h_eq, ENNReal.toReal_ofReal (h_nonneg s ω)]
  have h_dens : Measurable fun s ↦ ‖V s ω‖ₑ ^ 2 :=
    ((hV.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).eNorm.pow_const 2
  rw [h_path, hVI.stieltjesMeasureOfMono_sqNormIntegral ω,
    setLIntegral_withDensity_eq_setLIntegral_mul _ h_dens hφ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi, sup_eq_left.2 bot_le]
  rfl

/-- The Stieltjes measure of a nondecreasing right-continuous function `f` is dominated by that of
`g` if `g - f` is nondecreasing and right-continuous. -/
lemma stieltjesMeasureOfMono_le_of_monotone_sub {f g : ι → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (hgf : Monotone (g - f)) (hgf_rc : IsRightContinuous (g - f)) :
    stieltjesMeasureOfMono f ≤ stieltjesMeasureOfMono g := by
  have h : g = fun x ↦ f x + (g - f) x := by
    ext x
    simp
  rw [h, stieltjesMeasureOfMono_add hf hf_rc hgf hgf_rc]
  exact Measure.le_add_right le_rfl

end ProbabilityTheory
