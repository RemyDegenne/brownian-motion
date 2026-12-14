/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.MaximalInequality

/-! # Maximal inequalities for locally square-integrable martingales

The maximal inequality strictly before a stopping time extends from square-integrable martingales
to locally square-integrable martingales (Métivier 23.4): for a locally square-integrable martingale
`M` with values in a Hilbert space, with `M_⊥ = 0`, and a stopping time `τ`,
`E sup_{t < τ} ‖M_t‖² ≤ 4 E(⟨M⟩_{τ-} + Σ_{s < τ} ‖ΔM_s‖²)`, both sides being possibly infinite.

## Main statements

* `ProbabilityTheory.IsLocallySquareIntegrable.lintegral_iSup_lt_le`: the maximal inequality
  strictly before a stopping time for locally square-integrable martingales.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.4.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup F] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

section Local

variable [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] {M : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
-- TODO: move to `BrownianMotion/Auxiliary/StoppedProcess.lean`
/-- The jumps of `1_{τ > ⊥} X^τ` are bounded by the jumps of `X`. -/
lemma norm_jump_stopIndicator_le (X : ι → Ω → F) (τ : Ω → WithTop ι) (ω : Ω) (t : ι) :
    ‖Δ (stopIndicator τ X · ω) t‖ ≤ ‖Δ (X · ω) t‖ := by
  rw [stopIndicator, jump_stoppedProcess]
  split_ifs
  · by_cases hτ : ⊥ < τ ω
    · simp [indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from hτ)]
    · simp [indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from hτ)]
  · simp

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  [TopologicalSpace ι] [OrderTopology ι] in
-- TODO: move to `BrownianMotion/Auxiliary/StoppedProcess.lean`
/-- `1_{τ > ⊥} A^τ ≤ A` for a nonnegative increasing process `A`. -/
lemma stopIndicator_le_of_monotone {A : ι → Ω → ℝ} {ω : Ω} (hA : Monotone (A · ω))
    (hA0 : ∀ t, 0 ≤ A t ω) (τ : Ω → WithTop ι) (t : ι) :
    stopIndicator τ A t ω ≤ A t ω := by
  rw [stopIndicator_apply]
  split_ifs
  · refine hA ?_
    rcases le_total (t : WithTop ι) (τ ω) with h | h
    · rw [min_eq_left h, WithTop.untopA_coe]
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      rw [min_eq_right h, ← hu, WithTop.untopA_coe]
      exact WithTop.coe_le_coe.1 (hu ▸ h)
  · exact hA0 t

/-- **Maximal inequality strictly before a stopping time for locally square-integrable
martingales** (Métivier 23.4). Let `M` be a locally square-integrable martingale with values in a
Hilbert space, with càdlàg paths and `M_⊥ = 0`, and let `τ` be a stopping time. Then
`E sup_{t < τ} ‖M_t‖² ≤ 4 E(⟨M⟩_{τ-} + Σ_{s < τ} ‖ΔM_s‖²)`, both sides being possibly infinite. -/
theorem IsLocallySquareIntegrable.lintegral_iSup_lt_le (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : M ⊥ =ᵐ[P] 0) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ι // (s : WithTop ι) < τ ω}, ‖Δ (M · ω) s‖ₑ ^ 2) ∂P := by
  set σ := hM.localSeq
  have hσ : IsLocalizingSequence 𝓕 σ P := hM.isLocalizingSequence_localSeq
  set Y : ℕ → ι → Ω → F := fun n ↦ stopIndicator (σ n) M with hY_def
  have hY (n : ℕ) : IsSquareIntegrable (Y n) 𝓕 P := hM.stoppedProcess_localSeq n
  have hY0 (n : ℕ) : Y n ⊥ =ᵐ[P] 0 := by
    filter_upwards [hM0] with ω hω
    simp [hY_def, stopIndicator_bot_apply, hω]
  set C := ∫⁻ ω, ((⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
    + ∑' s : {s : ι // (s : WithTop ι) < τ ω}, ‖Δ (M · ω) s‖ₑ ^ 2) ∂P
  -- the inequality for the stopped processes
  have h_n (n : ℕ) : ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y n t ω‖ₑ ^ 2 ∂P ≤ 4 * C := by
    refine ((hY n).lintegral_iSup_lt_le (hY0 n) hτ).trans ?_
    gcongr 4 * ?_
    refine lintegral_mono_ae ?_
    filter_upwards [predQuadVariation_stopIndicator hM hM_cadlag (hσ.isStoppingTime n)] with ω hω
    refine add_le_add (iSup₂_mono fun t _ ↦ ?_) (tsum_le_tsum fun s ↦ ?_)
    · rw [hω t]
      exact ENNReal.ofReal_le_ofReal (stopIndicator_le_of_monotone
        (monotone_predQuadVariation ω) (fun t ↦ predQuadVariation_nonneg t ω) (σ n) t)
    · gcongr
      rw [eNorm_le_iff_norm_le]
      exact norm_jump_stopIndicator_le M (σ n) ω s
  -- Fatou's lemma along the localizing sequence
  have hF_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y n t ω‖ₑ ^ 2) P :=
    (measurable_iSup_lt (f := fun t ω ↦ ‖Y n t ω‖ₑ ^ 2)
      (fun ω ↦ ((hY n).isRightContinuous ω).continuous_comp
        ((ENNReal.continuous_pow 2).comp continuous_eNorm))
      (fun t ↦ (((hY n).martingale.stronglyAdapted t).mono (𝓕.le t)).eNorm.pow_const 2)
      hτ).aemeasurable
  calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y n t ω‖ₑ ^ 2) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hσ.tendsto_top] with ω hω
        refine iSup₂_le fun t ht ↦ le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
        rw [show M t ω = Y n t ω from (stopIndicator_apply_of_lt hn).symm]
        exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦ ‖Y n t ω‖ₑ ^ 2) t ht
    _ ≤ liminf (fun n ↦ ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y n t ω‖ₑ ^ 2 ∂P) atTop :=
        lintegral_liminf_le' hF_meas
    _ ≤ 4 * C := liminf_le_of_frequently_le' (Frequently.of_forall h_n)

end Local

end ProbabilityTheory

section Examples

/-! The maximal inequality applies to discrete and continuous time. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℕ) (_ : (t : WithTop ℕ) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ℕ) (_ : (t : WithTop ℕ) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ℕ // (s : WithTop ℕ) < τ ω}, ‖Function.jump (M · ω) s‖ₑ ^ 2) ∂P :=
  hM.lintegral_iSup_lt_le (fun _ ↦ continuous_of_discreteTopology.isCadlag) hM0 hτ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ℝ≥0 // (s : WithTop ℝ≥0) < τ ω}, ‖Function.jump (M · ω) s‖ₑ ^ 2) ∂P :=
  hM.lintegral_iSup_lt_le hM_cadlag hM0 hτ

end Examples

