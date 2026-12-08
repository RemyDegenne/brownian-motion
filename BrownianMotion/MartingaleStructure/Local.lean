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

* `ProbabilityTheory.measurable_iSup_lt_enorm`: the supremum of the norm of a right-continuous
  adapted process strictly before a stopping time is measurable.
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

section Measurability

variable [SecondCountableTopology ι]

/-- The supremum of the norm of a right-continuous adapted process strictly before a stopping time
is the supremum over the times of the countable dense set `denseSet ι`. -/
lemma iSup_lt_enorm_eq_iSup_denseSet {Y : ι → Ω → F} (hY_rc : ∀ ω, IsRightContinuous (Y · ω))
    (τ : Ω → WithTop ι) (ω : Ω) :
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y t ω‖ₑ
      = ⨆ d : denseSet ι, {ω | ((d : ι) : WithTop ι) < τ ω}.indicator (fun ω ↦ ‖Y d ω‖ₑ) ω := by
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup_le fun d ↦ ?_)
  · by_cases h_iso : 𝓝[>] t = ⊥
    · refine le_iSup_of_le ⟨t, mem_denseSet_of_nhdsGT_eq_bot h_iso⟩ (le_of_eq ?_)
      simp [ht]
    have hne : (𝓝[>] t).NeBot := ⟨h_iso⟩
    -- the times of the dense set in `(t, τ)` accumulate at `t` from the right
    set V := Ioi t ∩ {s : ι | (s : WithTop ι) < τ ω} with hV
    have hV_mem : V ∈ 𝓝[>] t := by
      cases hτ : τ ω with
      | top => simp [hV, hτ, self_mem_nhdsWithin]
      | coe u =>
        rw [hτ, WithTop.coe_lt_coe] at ht
        have : V = Ioo t u := by ext s; simp [hV, hτ]
        rw [this]
        exact Ioo_mem_nhdsGT ht
    have h_cl : t ∈ closure (V ∩ denseSet ι) := by
      rw [mem_closure_iff_nhds]
      intro W hW
      obtain ⟨u, hu⟩ := hne.nonempty_of_mem (self_mem_nhdsWithin (s := Ioi t) (a := t))
      obtain ⟨v, hv, hv_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu).1
        (inter_mem (nhdsWithin_le_nhds hW) hV_mem)
      have h_ne : (Ioo t v).Nonempty := by
        by_contra h_empty
        refine hne.ne (nhdsGT_eq_bot_iff.2 (.inr ⟨v, hv, fun c htc hcv ↦ h_empty ⟨c, htc, hcv⟩⟩))
      obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo h_ne
      exact ⟨d, (hv_sub hd).1, (hv_sub hd).2, hd_mem⟩
    have h_tendsto : Tendsto (fun s ↦ ‖Y s ω‖ₑ) (𝓝[V ∩ denseSet ι] t) (𝓝 ‖Y t ω‖ₑ) :=
      ((hY_rc ω t).tendsto.mono_left (nhdsWithin_mono _ (inter_subset_left.trans
        inter_subset_left))).eNorm
    have : (𝓝[V ∩ denseSet ι] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h_cl
    refine le_of_tendsto h_tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine le_iSup_of_le ⟨s, hs.2⟩ (le_of_eq ?_)
    rw [indicator_of_mem (show ω ∈ {ω | (s : WithTop ι) < τ ω} from hs.1.2)]
  · by_cases hd : ((d : ι) : WithTop ι) < τ ω
    · simp only [indicator_of_mem (show ω ∈ {ω | ((d : ι) : WithTop ι) < τ ω} from hd)]
      exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦ ‖Y t ω‖ₑ) d hd
    · simp [hd]

/-- The supremum of the norm of a right-continuous adapted process strictly before a stopping time
is measurable. -/
lemma measurable_iSup_lt_enorm {Y : ι → Ω → F} (hY : StronglyAdapted 𝓕 Y)
    (hY_rc : ∀ ω, IsRightContinuous (Y · ω)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y t ω‖ₑ := by
  simp_rw [iSup_lt_enorm_eq_iSup_denseSet hY_rc τ]
  have : Countable (denseSet ι) := (denseSet_countable ι).to_subtype
  refine Measurable.iSup fun d ↦ ?_
  refine Measurable.indicator ((hY d).mono (𝓕.le d)).eNorm ?_
  have h := (hτ.measurableSet_le (d : ι)).compl
  convert 𝓕.le d _ h using 1
  ext ω
  simp

end Measurability

section Local

variable [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] {M : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- The supremum of the squared norm of a right-continuous adapted process strictly before a
stopping time is measurable. -/
lemma measurable_iSup_lt_enorm_sq {Y : ι → Ω → F} (hY : StronglyAdapted 𝓕 Y)
    (hY_rc : ∀ ω, IsRightContinuous (Y · ω)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y t ω‖ₑ ^ 2 := by
  have h_eq : (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y t ω‖ₑ ^ 2)
      = fun ω ↦ (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y t ω‖ₑ) ^ 2 := by
    ext ω
    rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    congr 1
    ext t
    rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
  rw [h_eq]
  exact (measurable_iSup_lt_enorm hY hY_rc hτ).pow_const 2

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
-- TODO: move to `BrownianMotion/Auxiliary/StoppedProcess.lean`
/-- The jumps of `1_{τ > ⊥} X^τ` are bounded by the jumps of `X`. -/
lemma norm_jump_stopIndicator_le (X : ι → Ω → F) (τ : Ω → WithTop ι) (ω : Ω) (t : ι) :
    ‖Δ (stopIndicator τ X · ω) t‖ ≤ ‖Δ (X · ω) t‖ := by
  rw [← stoppedProcess_indicator_eq_stopIndicator, jump_stoppedProcess]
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
    (measurable_iSup_lt_enorm_sq (hY n).martingale.stronglyAdapted (hY n).isRightContinuous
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

