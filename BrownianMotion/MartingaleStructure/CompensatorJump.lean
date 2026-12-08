/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Banach
public import BrownianMotion.GeneralTheory.JumpTimes
public import BrownianMotion.MartingaleStructure.PredictableJump

/-! # Jumps of compensators at predictable times

A local martingale does not jump in conditional mean at predictable times: for a local martingale
`M` and a predictable time `S`, `∫_B ΔM_S = 0` for every `B ∈ 𝓕_{S-}` on which `ΔM_S` is
integrable. As a consequence, the jumps of a compensator `C` of a process `A` at a predictable
time `S` are the conditional expectations of the jumps of `A`: `ΔC_S = E[ΔA_S | 𝓕_{S-}]` on
`{S < ∞}`. More generally, if `X = N + C` with `N` a local martingale and `C` a predictable process
with finite variation and locally integrable variation, then `ΔC_S = E[ΔX_S | 𝓕_{S-}]`, and the
jumps of `C` are bounded by any bound of the jumps of `X`.

A predictable càdlàg process, for example a compensator, jumps only at predictable times: its jump
set is the disjoint union of the graphs of countably many predictable times
(`MeasureTheory.exists_isPredictableTime_jumpSet_eq`), and it does not jump at totally
inaccessible times.

All the results hold for processes with values in a Banach space.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.setIntegral_jumpAt_eq_zero`: a local martingale does not
  jump in mean at predictable times.
* `ProbabilityTheory.IsLocalMartingale.condExp_jumpAt_eq_zero`: `E[ΔM_S | 𝓕_{S-}] = 0` if `ΔM_S`
  is integrable.
* `ProbabilityTheory.IsLocalMartingale.jumpAt_ae_eq_condExp`: if `N = X - C` is a local martingale
  with `C` predictable with finite variation and locally integrable variation, then
  `ΔC_S = E[ΔX_S | 𝓕_{S-}]` whenever `ΔX_S` is integrable.
* `ProbabilityTheory.IsCompensator.jumpAt_ae_eq_condExp`: **jumps of the compensator at predictable
  times** (He-Wang-Yan 5.27): `ΔAᵖ_S = E[ΔA_S | 𝓕_{S-}]` on `{S < ∞}`.
* `ProbabilityTheory.IsCompensator.exists_indicator_jumpAt_ae_eq_condExp`: the same statement for a
  process `A` with locally integrable variation, whose jumps need not be integrable, with a
  localization along sets of `𝓕_{S-}`.
* `ProbabilityTheory.IsLocalMartingale.ae_norm_jump_le`: if `X = N + C` with `N` a local martingale
  and `C` predictable with finite variation and locally integrable variation, and the jumps of `X`
  are bounded by `K`, then so are the jumps of `C`.
* `ProbabilityTheory.IsCompensator.ae_norm_jump_le`: if the jumps of `A` are bounded by `K`, then so
  are the jumps of its compensator (He-Wang-Yan 5.28).
* `ProbabilityTheory.IsStronglyPredictable.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime`,
  `ProbabilityTheory.IsCompensator.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime`: a predictable
  càdlàg process, for example a compensator, does not jump at totally inaccessible times.

## Implementation notes

He, Wang and Yan state `ΔAᵖ_S = E[ΔA_S | 𝓕_{S-}]` for `A` with locally integrable variation, with
a conditional expectation in the generalized sense, since `ΔA_S` is then only `σ`-integrable with
respect to `𝓕_{S-}`. We state it either for integrable `ΔA_S`
(`ProbabilityTheory.IsCompensator.jumpAt_ae_eq_condExp`), or along sets `G n ∈ 𝓕_{S-}` which cover
`{S < ∞}` and on which `ΔA_S` is integrable
(`ProbabilityTheory.IsCompensator.exists_indicator_jumpAt_ae_eq_condExp`).

The results are stated for compensators in the sense of `ProbabilityTheory.IsCompensator`, which
applies to `ProbabilityTheory.compensator` and to the predictable part of the Doob-Meyer
decomposition of a local submartingale.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, 5.27 and 5.28.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §15.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Jumps of stopped processes -/

section StopIndicator

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E]

-- TODO: move to `BrownianMotion/Auxiliary/StoppedProcess.lean`
/-- The jump of `1_{τ > ⊥} X^τ` at `t` is the jump of `X` if `⊥ < τ` and `t ≤ τ`, and `0`
otherwise. -/
lemma jump_stopIndicator (X : ι → Ω → E) (τ : Ω → WithTop ι) (ω : Ω) (t : ι) :
    Δ (stopIndicator τ X · ω) t = if ⊥ < τ ω ∧ (t : WithTop ι) ≤ τ ω then Δ (X · ω) t else 0 := by
  rw [← stoppedProcess_indicator_eq_stopIndicator, jump_stoppedProcess]
  by_cases hτ : ⊥ < τ ω <;> simp [hτ]

/-- The jump of `1_{τ > ⊥} X^τ` at a random time `σ` is the jump of `X` at `σ` on
`{⊥ < τ, σ ≤ τ}`. -/
lemma jumpAt_stopIndicator (X : ι → Ω → E) (τ σ : Ω → WithTop ι) :
    jumpAt (stopIndicator τ X) σ = {ω | ⊥ < τ ω ∧ σ ω ≤ τ ω}.indicator (jumpAt X σ) := by
  ext ω
  cases h : σ ω with
  | top => simp [jumpAt_of_eq_top h, indicator_apply]
  | coe t =>
    rw [jumpAt_of_eq_coe h, indicator_apply, jumpAt_of_eq_coe h, jump_stopIndicator]
    simp [h]

-- TODO: move to `BrownianMotion/FiniteVariation/Process.lean`
/-- The jump of a path at a time is bounded by the total variation of the path. -/
lemma eNorm_jump_le_eVariationOn {f : ι → E} {t : ι}
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ‖Δ f t‖ₑ ≤ eVariationOn f univ := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, ← eDist_eq_eNorm_sub, edist_comm]
    exact eVariationOn.edist_le f (mem_univ _) (mem_univ _)
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto hl]
  have h_lim : Tendsto (fun s ↦ ‖f t - f s‖ₑ) (𝓝[<] t) (𝓝 ‖f t - l‖ₑ) :=
    (tendsto_const_nhds.sub hl).eNorm
  refine le_of_tendsto' h_lim fun s ↦ ?_
  rw [← eDist_eq_eNorm_sub]
  exact eVariationOn.edist_le f (mem_univ _) (mem_univ _)

end StopIndicator

section Measurability

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

-- TODO: move to `BrownianMotion/GeneralTheory/LeftSigmaAlgebra.lean`
/-- For a stopping time `σ` and a random time `S`, the set `{⊥ < σ, S ≤ σ}` belongs to
`𝓕_{S-}`. -/
lemma _root_.MeasureTheory.IsStoppingTime.measurableSet_leftMeasurableSpace_bot_lt_le
    {σ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ) (S : Ω → WithTop ι) :
    MeasurableSet[leftMeasurableSpace 𝓕 S] {ω | ⊥ < σ ω ∧ S ω ≤ σ ω} := by
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_leftMeasurableSpace_of_bot (by simpa using hσ.measurableSet_gt ⊥)
  · have h := (hσ.measurableSet_leftMeasurableSpace_lt (τ := S)).compl
    convert h using 1
    ext ω
    simp

end Measurability

/-! ### Local martingales at predictable times -/

section LocalMartingale

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [Approximable 𝓕 P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {M : ι → Ω → E} {S : Ω → WithTop ι}

/-- **A local martingale does not jump in mean at predictable times.** For a local martingale `M`,
a predictable time `S` and `B ∈ 𝓕_{S-}` such that `ΔM_S` is integrable on `B`,
`∫_B ΔM_S 1_{S < ∞} = 0`. -/
theorem IsLocalMartingale.setIntegral_jumpAt_eq_zero (hM : IsLocalMartingale M 𝓕 P)
    (hS : IsPredictableTime 𝓕 S) {B : Set Ω} (hB : MeasurableSet[leftMeasurableSpace 𝓕 S] B)
    (h_int : IntegrableOn (jumpAt M S) B P) :
    ∫ ω in B, jumpAt M S ω ∂P = 0 := by
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  -- localize: the stopped processes are càdlàg martingales with integrable supremum on bounded
  -- intervals
  obtain ⟨τ, hτ, hτM⟩ := (isStable_martingale.locally_and_iff isStable_hasIntegrableSup).2
    ⟨hM, hM.hasLocallyIntegrableSup⟩
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  -- the martingales `Z n = 1_{u n > ⊥} (1_{τ n > ⊥} M^{τ n})^{u n}`
  set Z : ℕ → ι → Ω → E := fun n ↦ MeasureTheory.stopIndicator (fun _ ↦ (u n : WithTop ι))
    (MeasureTheory.stopIndicator (τ n) M) with hZ_def
  have hZ (n : ℕ) : Martingale (Z n) 𝓕 P ∧ ∀ ω, IsCadlag (Z n · ω) :=
    isStable_martingale _ (hτM n).1 _ (isStoppingTime_const 𝓕 _)
  have hZ_sup (n : ℕ) : ∫⁻ ω, ⨆ t, ‖Z n t ω‖ₑ ∂P < ∞ := by
    have h := ((hτM n).2.2 (u n)).hasFiniteIntegral
    simp only [hasFiniteIntegral_def, eNorm_eq_self] at h
    refine (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_).trans_lt h
    simp only [hZ_def, stopIndicator_apply (fun _ ↦ (u n : WithTop ι))]
    split_ifs
    · rw [← WithTop.coe_min, WithTop.untopA_coe]
      exact le_iSup₂ (f := fun s (_ : s ≤ u n) ↦ ‖MeasureTheory.stopIndicator (τ n) M s ω‖ₑ) _
        (min_le_right _ _)
    · simp
  have h_zero (n : ℕ) : ∫ ω in B, jumpAt (Z n) S ω ∂P = 0 :=
    (hZ n).1.setIntegral_jumpAt_eq_zero (hZ n).2 (hZ_sup n) hS hB
  -- the jumps of `Z n` at `S` are the jumps of `M` on a set increasing to `{S < ∞}`
  set G : ℕ → Set Ω := fun n ↦ {ω | ⊥ < (u n : WithTop ι) ∧ S ω ≤ u n} ∩
    {ω | ⊥ < τ n ω ∧ S ω ≤ τ n ω} with hG_def
  have hZ_eq (n : ℕ) : jumpAt (Z n) S = (G n).indicator (jumpAt M S) := by
    rw [hZ_def, jumpAt_stopIndicator, jumpAt_stopIndicator, indicator_indicator]
  have hG (n : ℕ) : MeasurableSet (G n) :=
    hm _ (((isStoppingTime_const 𝓕 (u n)).measurableSet_leftMeasurableSpace_bot_lt_le S).inter
      ((hτ.isStoppingTime n).measurableSet_leftMeasurableSpace_bot_lt_le S))
  -- dominated convergence
  have h_lim : Tendsto (fun n ↦ ∫ ω in B, jumpAt (Z n) S ω ∂P) atTop
      (𝓝 (∫ ω in B, jumpAt M S ω ∂P)) := by
    simp_rw [hZ_eq]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖jumpAt M S ω‖)
      (fun n ↦ h_int.aestronglyMeasurable.indicator (hG n)) h_int.norm
      (fun n ↦ ae_of_all _ fun ω ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [ae_restrict_of_ae hτ.tendsto_top] with ω hω
    cases hSω : S ω with
    | top => simp [indicator_apply, jumpAt_of_eq_top hSω]
    | coe s =>
      by_cases hs : s = ⊥
      · have : jumpAt M S ω = 0 := by rw [jumpAt_of_eq_coe hSω, hs, jump_bot]
        simp [indicator_apply, this]
      have hs_bot : (⊥ : WithTop ι) < s := by
        rw [← WithTop.coe_bot, WithTop.coe_lt_coe]
        exact bot_lt_iff_ne_bot.2 hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually_ge_atTop s,
        hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top s))] with n hn hτn
      rw [indicator_of_mem]
      refine ⟨⟨hs_bot.trans_le (WithTop.coe_le_coe.2 hn), hSω ▸ WithTop.coe_le_coe.2 hn⟩,
        ⟨hs_bot.trans hτn, hSω ▸ (le_of_lt hτn)⟩⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (h_zero n).symm) h_lim |>.symm

/-- **A local martingale does not jump in conditional mean at predictable times.** For a local
martingale `M` and a predictable time `S` such that `ΔM_S 1_{S < ∞}` is integrable,
`E[ΔM_S 1_{S < ∞} | 𝓕_{S-}] = 0`. -/
theorem IsLocalMartingale.condExp_jumpAt_eq_zero (hM : IsLocalMartingale M 𝓕 P)
    (hS : IsPredictableTime 𝓕 S) (h_int : Integrable (jumpAt M S) P) :
    P[jumpAt M S | leftMeasurableSpace 𝓕 S] =ᵐ[P] 0 :=
  (ae_eq_condExp_of_forall_setIntegral_eq hS.isStoppingTime.leftMeasurableSpace_le_ambient
    h_int (fun _ _ _ ↦ integrableOn_zero) (fun _ hB _ ↦ by
      rw [hM.setIntegral_jumpAt_eq_zero hS hB h_int.integrableOn]
      simp) aestronglyMeasurable_zero).symm

end LocalMartingale

/-! ### Local integrability of the jumps at a stopping time -/

section LocallyIntegrable

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [CompleteSpace E]
  {A : ι → Ω → E} {S : Ω → WithTop ι}

/-- **The jumps of a process with locally integrable variation are locally integrable**: for an
adapted process `A` with finite variation and locally integrable variation and a stopping time `S`,
there are sets `G n ∈ 𝓕_{S-}`, eventually containing almost every point of `{S < ∞}`, on which
the jump `ΔA_S` is integrable. -/
lemma HasLocallyIntegrableVariation.exists_integrable_indicator_jumpAt [SFinite P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hA_int : HasLocallyIntegrableVariation A 𝓕 P)
    (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A) (hS : IsStoppingTime 𝓕 S) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[leftMeasurableSpace 𝓕 S] (G n)) ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ → ∀ᶠ n in atTop, ω ∈ G n) ∧
      ∀ n, Integrable ((G n).indicator (jumpAt A S)) P := by
  obtain ⟨σ, hσ, hσA⟩ := hA_int
  refine ⟨fun n ↦ {ω | ⊥ < σ n ω ∧ S ω ≤ σ n ω},
    fun n ↦ (hσ.isStoppingTime n).measurableSet_leftMeasurableSpace_bot_lt_le S, ?_, fun n ↦ ?_⟩
  · filter_upwards [hσ.tendsto_top] with ω hω hSω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hSω
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top s))] with n hn
    have hn' : S ω < σ n ω := hs ▸ hn
    exact ⟨bot_le.trans_lt hn', hn'.le⟩
  · rw [← jumpAt_stopIndicator]
    have hY_cadlag := isCadlag_stopIndicator hA_fv.isCadlag (hσ.isStoppingTime n)
    have hY : StronglyAdapted 𝓕 (stopIndicator (σ n) A) :=
      stronglyAdapted_stopIndicator hA hA_fv.isRightContinuous (hσ.isStoppingTime n)
    refine ⟨((hY.stronglyMeasurable_jumpAt P hY_cadlag hS).mono
      hS.measurableSpace_le).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun ω ↦ ?_).trans_lt (hσA n).2
    cases hSω : S ω with
    | top => simp [jumpAt_of_eq_top hSω]
    | coe t =>
      rw [jumpAt_of_eq_coe hSω]
      exact eNorm_jump_le_eVariationOn ((hY_cadlag ω).tendsto_nhdsLT t)

end LocallyIntegrable

/-! ### Jumps of the predictable part of a special semimartingale at predictable times -/

section Predictable

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [Approximable 𝓕 P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {A X C : ι → Ω → E} {S : Ω → WithTop ι}

omit [𝓕.IsRightContinuous] [NormedSpace ℝ E] [CompleteSpace E] in
/-- The jump at `S` of a predictable process with càdlàg paths, on `{S < ∞}`, is
`𝓕_{S-}`-measurable. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.stronglyMeasurable_jumpAt
    (hC : IsStronglyPredictable 𝓕 C)
    (hC_cadlag : ∀ ω, IsCadlag (C · ω)) (S : Ω → WithTop ι) :
    StronglyMeasurable[leftMeasurableSpace 𝓕 S] (jumpAt C S) :=
  (hC.isStronglyPredictable_jump
    fun ω ↦ (hC_cadlag ω).tendsto_nhdsLT).stronglyMeasurable_indicator_stoppedValue_left

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P] [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [Approximable 𝓕 P] [CompleteSpace E] in
/-- If `X - C` is a local martingale and `C` has càdlàg paths, the jump of `X - C` at a random time
`S` is almost surely the difference of the jumps of `X` and `C`. -/
lemma IsLocalMartingale.ae_jumpAt_sub (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hC_cadlag : ∀ ω, IsCadlag (C · ω)) (S : Ω → WithTop ι) :
    ∀ᵐ ω ∂P, jumpAt (X - C) S ω = jumpAt X S ω - jumpAt C S ω := by
  filter_upwards [(hXC.mono fun _ h ↦ h.2).isCadlag] with ω hω
  cases hSω : S ω with
  | top => simp [jumpAt_of_eq_top hSω]
  | coe t =>
    rw [jumpAt_of_eq_coe hSω, jumpAt_of_eq_coe hSω, jumpAt_of_eq_coe hSω]
    have hXl : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l) := by
      obtain ⟨l₁, h₁⟩ := hω.tendsto_nhdsLT t
      obtain ⟨l₂, h₂⟩ := (hC_cadlag ω).tendsto_nhdsLT t
      refine ⟨l₁ + l₂, (h₁.add h₂).congr fun s ↦ ?_⟩
      simp
    exact jump_sub hXl ((hC_cadlag ω).tendsto_nhdsLT t)

/-- Let `X - C` be a local martingale, with `C` predictable with càdlàg paths, and let `S` be a
predictable time. On every `G ∈ 𝓕_{S-}` on which the jumps of `X` and `C` at `S` are integrable,
`ΔC_S = E[ΔX_S | 𝓕_{S-}]`. -/
lemma IsLocalMartingale.indicator_jumpAt_ae_eq_condExp (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_cadlag : ∀ ω, IsCadlag (C · ω))
    (hS : IsPredictableTime 𝓕 S) {G : Set Ω} (hG : MeasurableSet[leftMeasurableSpace 𝓕 S] G)
    (hX_int : Integrable (G.indicator (jumpAt X S)) P)
    (hC_int : Integrable (G.indicator (jumpAt C S)) P) :
    G.indicator (jumpAt C S) =ᵐ[P] P[G.indicator (jumpAt X S) | leftMeasurableSpace 𝓕 S] := by
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  have hG' : MeasurableSet G := hm _ hG
  have hXG : IntegrableOn (jumpAt X S) G P := (integrable_indicator_iff hG').1 hX_int
  have hCG : IntegrableOn (jumpAt C S) G P := (integrable_indicator_iff hG').1 hC_int
  have h_jump := hXC.ae_jumpAt_sub hC_cadlag S
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hX_int (fun _ _ _ ↦ hC_int.integrableOn)
    (fun B hB _ ↦ ?_) ((hC.stronglyMeasurable_jumpAt hC_cadlag S).indicator hG).aestronglyMeasurable
  have hXB : IntegrableOn (jumpAt X S) (B ∩ G) P := hXG.mono_set inter_subset_right
  have hCB : IntegrableOn (jumpAt C S) (B ∩ G) P := hCG.mono_set inter_subset_right
  have h_eq : ∫ ω in B ∩ G, jumpAt (X - C) S ω ∂P
      = ∫ ω in B ∩ G, jumpAt X S ω ∂P - ∫ ω in B ∩ G, jumpAt C S ω ∂P := by
    rw [← integral_sub hXB hCB]
    exact integral_congr_ae (ae_restrict_of_ae h_jump)
  have h_int : IntegrableOn (jumpAt (X - C) S) (B ∩ G) P :=
    (hXB.sub hCB).congr_fun_ae (ae_restrict_of_ae (h_jump.mono fun _ h ↦ h.symm))
  rw [hXC.setIntegral_jumpAt_eq_zero hS (hB.inter hG) h_int, eq_comm, sub_eq_zero] at h_eq
  rw [setIntegral_indicator hG', setIntegral_indicator hG', h_eq]

/-- **Jumps of the predictable part at predictable times.** Let `C` be a predictable process with
finite variation and locally integrable variation such that `X - C` is a local martingale, and let
`S` be a predictable time such that the jump `ΔX_S 1_{S < ∞}` is integrable. Then
`ΔC_S 1_{S < ∞} = E[ΔX_S 1_{S < ∞} | 𝓕_{S-}]`. -/
theorem IsLocalMartingale.jumpAt_ae_eq_condExp (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_fv : HasFiniteVariation C)
    (hC_int : HasLocallyIntegrableVariation C 𝓕 P) (hS : IsPredictableTime 𝓕 S)
    (hX_int : Integrable (jumpAt X S) P) :
    jumpAt C S =ᵐ[P] P[jumpAt X S | leftMeasurableSpace 𝓕 S] := by
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  obtain ⟨G, hG, hG_cover, hG_int⟩ :=
    hC_int.exists_integrable_indicator_jumpAt (P := P) hC.stronglyAdapted hC_fv hS.isStoppingTime
  have h_n (n : ℕ) : (G n).indicator (jumpAt C S)
      =ᵐ[P] (G n).indicator (P[jumpAt X S | leftMeasurableSpace 𝓕 S]) :=
    (hXC.indicator_jumpAt_ae_eq_condExp hC hC_fv.isCadlag hS (hG n)
      (hX_int.indicator (hm _ (hG n))) (hG_int n)).trans (condExp_indicator hX_int (hG n))
  have h_top : {ω | S ω ≠ ⊤}.indicator (P[jumpAt X S | leftMeasurableSpace 𝓕 S])
      =ᵐ[P] P[jumpAt X S | leftMeasurableSpace 𝓕 S] := by
    have hT : MeasurableSet[leftMeasurableSpace 𝓕 S] {ω | S ω ≠ ⊤} :=
      measurable_leftMeasurableSpace 𝓕 S (measurableSet_singleton ⊤).compl
    have h_eq : {ω | S ω ≠ ⊤}.indicator (jumpAt X S) = jumpAt X S := by
      rw [jumpAt_def, indicator_indicator, inter_self]
    refine (condExp_indicator hX_int hT).symm.trans ?_
    rw [h_eq]
  filter_upwards [ae_all_iff.2 h_n, hG_cover, h_top] with ω hω h_cover h_top
  by_cases hSω : S ω = ⊤
  · rw [jumpAt_of_eq_top hSω, ← h_top, indicator_of_notMem (by simpa using hSω)]
  · obtain ⟨n, hn⟩ := (h_cover hSω).exists
    have h := hω n
    rwa [indicator_of_mem hn, indicator_of_mem hn] at h

/-- **Jumps of the compensator at predictable times** (He-Wang-Yan 5.27): if `C`
is a compensator of `A` and `S` is a predictable time such that the jump `ΔA_S 1_{S < ∞}` is
integrable, then `ΔC_S 1_{S < ∞} = E[ΔA_S 1_{S < ∞} | 𝓕_{S-}]`. -/
theorem IsCompensator.jumpAt_ae_eq_condExp (hC : IsCompensator A C 𝓕 P)
    (hS : IsPredictableTime 𝓕 S) (hA_int : Integrable (jumpAt A S) P) :
    jumpAt C S =ᵐ[P] P[jumpAt A S | leftMeasurableSpace 𝓕 S] :=
  hC.isLocalMartingale_sub.jumpAt_ae_eq_condExp hC.isStronglyPredictable hC.hasFiniteVariation
    hC.hasLocallyIntegrableVariation hS hA_int

/-- **Jumps of the compensator at predictable times**, for a process `A` with locally integrable
variation (He-Wang-Yan 5.27): there are sets `G n ∈ 𝓕_{S-}`, eventually containing almost every
point of `{S < ∞}`, on which the jump `ΔA_S` is integrable and
`ΔC_S = E[ΔA_S | 𝓕_{S-}]`. -/
theorem IsCompensator.exists_indicator_jumpAt_ae_eq_condExp (hC : IsCompensator A C 𝓕 P)
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hS : IsPredictableTime 𝓕 S) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[leftMeasurableSpace 𝓕 S] (G n)) ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ → ∀ᶠ n in atTop, ω ∈ G n) ∧
      ∀ n, Integrable ((G n).indicator (jumpAt A S)) P ∧
        (G n).indicator (jumpAt C S)
          =ᵐ[P] P[(G n).indicator (jumpAt A S) | leftMeasurableSpace 𝓕 S] := by
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  obtain ⟨G, hG, hG_cover, hG_int⟩ :=
    hA_int.exists_integrable_indicator_jumpAt (P := P) hA hA_fv hS.isStoppingTime
  obtain ⟨G', hG', hG'_cover, hG'_int⟩ :=
    hC.hasLocallyIntegrableVariation.exists_integrable_indicator_jumpAt (P := P)
      hC.isStronglyPredictable.stronglyAdapted hC.hasFiniteVariation hS.isStoppingTime
  have hA_n (n : ℕ) : Integrable ((G n ∩ G' n).indicator (jumpAt A S)) P := by
    rw [inter_comm, ← indicator_indicator]
    exact (hG_int n).indicator (hm _ (hG' n))
  refine ⟨fun n ↦ G n ∩ G' n, fun n ↦ (hG n).inter (hG' n), ?_, fun n ↦ ⟨hA_n n, ?_⟩⟩
  · filter_upwards [hG_cover, hG'_cover] with ω h h' hSω
    exact (h hSω).and (h' hSω)
  · refine hC.isLocalMartingale_sub.indicator_jumpAt_ae_eq_condExp hC.isStronglyPredictable
      hC.hasFiniteVariation.isCadlag hS ((hG n).inter (hG' n)) (hA_n n) ?_
    change Integrable ((G n ∩ G' n).indicator (jumpAt C S)) P
    rw [← indicator_indicator]
    exact (hG'_int n).indicator (hm _ (hG n))

/-- **Bounded jumps of the predictable part**: let `C` be a predictable process with finite
variation and locally integrable variation such that `X - C` is a local martingale, for an adapted
process `X` with càdlàg paths whose jumps are almost surely bounded by `K`. Then the jumps of `C`
are almost surely bounded by `K`. -/
theorem IsLocalMartingale.ae_norm_jump_le (hXC : IsLocalMartingale (X - C) 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hC : IsStronglyPredictable 𝓕 C) (hC_fv : HasFiniteVariation C)
    (hC_int : HasLocallyIntegrableVariation C 𝓕 P) {K : ℝ}
    (hK : ∀ᵐ ω ∂P, ∀ t, ‖Δ (X · ω) t‖ ≤ K) :
    ∀ᵐ ω ∂P, ∀ t, ‖Δ (C · ω) t‖ ≤ K := by
  rcases lt_or_ge K 0 with hK0 | hK0
  · filter_upwards [hK] with ω hω
    exact absurd (hω ⊥) (by simpa using hK0)
  -- the jumps of `C` at a predictable time are bounded by `K`
  have h_pred (T : Ω → WithTop ι) (hT : IsPredictableTime 𝓕 T) :
      ∀ᵐ ω ∂P, ‖jumpAt C T ω‖ ≤ K := by
    have hm := hT.isStoppingTime.leftMeasurableSpace_le_ambient
    obtain ⟨G, hG, hG_cover, hG_int⟩ :=
      hC_int.exists_integrable_indicator_jumpAt (P := P) hC.stronglyAdapted hC_fv hT.isStoppingTime
    have hXT : ∀ᵐ ω ∂P, ‖jumpAt X T ω‖ ≤ K := by
      filter_upwards [hK] with ω hω
      cases hTω : T ω with
      | top => simpa [jumpAt_of_eq_top hTω] using hK0
      | coe t => rw [jumpAt_of_eq_coe hTω]; exact hω t
    have hX_meas : AEStronglyMeasurable (jumpAt X T) P :=
      ((hX.stronglyMeasurable_jumpAt P hX_cadlag hT.isStoppingTime).mono
        hT.isStoppingTime.measurableSpace_le).aestronglyMeasurable
    have h_n (n : ℕ) : ∀ᵐ ω ∂P, ‖(G n).indicator (jumpAt C T) ω‖ ≤ K := by
      have hb : ∀ᵐ ω ∂P, ‖(G n).indicator (jumpAt X T) ω‖ ≤ K := by
        filter_upwards [hXT] with ω hω
        exact (norm_indicator_le_norm_self _ _).trans hω
      have hXn : Integrable ((G n).indicator (jumpAt X T)) P :=
        Integrable.of_bound (hX_meas.indicator (hm _ (hG n))) K hb
      filter_upwards [hXC.indicator_jumpAt_ae_eq_condExp hC hC_fv.isCadlag hT (hG n) hXn
        (hG_int n), ae_bdd_norm_condExp_of_ae_bdd_norm (m := leftMeasurableSpace 𝓕 T) hb]
        with ω h1 h2
      rw [h1]
      exact h2
    filter_upwards [ae_all_iff.2 h_n, hG_cover] with ω hω h_cover
    by_cases hTω : T ω = ⊤
    · simpa [jumpAt_of_eq_top hTω] using hK0
    · obtain ⟨n, hn⟩ := (h_cover hTω).exists
      have h := hω n
      rwa [indicator_of_mem hn] at h
  -- the jumps of `C` are exhausted by predictable times
  obtain ⟨T, hT, -, hT_eq⟩ := exists_isPredictableTime_jumpSet_eq P hC hC_fv.isCadlag
  filter_upwards [ae_all_iff.2 fun n ↦ h_pred (T n) (hT n)] with ω hω t
  by_cases h : Δ (C · ω) t = 0
  · rw [h, norm_zero]
    exact hK0
  · have h_mem : (t, ω) ∈ ⋃ n, stochGraph (T n) := by
      rw [hT_eq]
      exact h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h_mem
    have h' := hω n
    rwa [jumpAt_of_eq_coe hn.symm] at h'

/-- **Bounded jumps of the compensator** (He-Wang-Yan 5.28): if the jumps of an adapted process
`A` with finite variation are almost surely bounded by `K`, then so are the jumps of its
compensator. In particular, the compensator of a process without jumps has no jumps. -/
theorem IsCompensator.ae_norm_jump_le (hC : IsCompensator A C 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) {K : ℝ} (hK : ∀ᵐ ω ∂P, ∀ t, ‖Δ (A · ω) t‖ ≤ K) :
    ∀ᵐ ω ∂P, ∀ t, ‖Δ (C · ω) t‖ ≤ K :=
  hC.isLocalMartingale_sub.ae_norm_jump_le hA hA_fv.isCadlag hC.isStronglyPredictable
    hC.hasFiniteVariation hC.hasLocallyIntegrableVariation hK

omit [IsFiniteMeasure P] [Approximable 𝓕 P] [NormedSpace ℝ E] [CompleteSpace E] in
/-- **A predictable process does not jump at totally inaccessible times**: for a predictable process
`C` with càdlàg paths and a totally inaccessible time `T`, `ΔC_T 1_{T < ∞} = 0` almost surely. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime
    [SFinite P] (hC : IsStronglyPredictable 𝓕 C) (hC_cadlag : ∀ ω, IsCadlag (C · ω))
    {T : Ω → WithTop ι} (hT : IsTotallyInaccessibleTime 𝓕 T P) :
    jumpAt C T =ᵐ[P] 0 := by
  obtain ⟨S, hS, -, hS_eq⟩ := exists_isPredictableTime_jumpSet_eq P hC hC_cadlag
  have h_null (n : ℕ) : ∀ᵐ ω ∂P, ω ∉ {ω | T ω = S n ω ∧ S n ω < ⊤} :=
    measure_eq_zero_iff_ae_notMem.1 (hT.measure_eq_lt_top_eq_zero _ (hS n))
  filter_upwards [ae_all_iff.2 h_null] with ω hω
  cases hTω : T ω with
  | top => exact jumpAt_of_eq_top hTω
  | coe t =>
    rw [jumpAt_of_eq_coe hTω, Pi.zero_apply]
    by_contra h
    have h_mem : (t, ω) ∈ ⋃ n, stochGraph (S n) := by
      rw [hS_eq]
      exact h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h_mem
    exact hω n ⟨hTω.trans hn, hn ▸ WithTop.coe_lt_top t⟩

omit [Approximable 𝓕 P] in
/-- **A compensator does not jump at totally inaccessible times.** -/
theorem IsCompensator.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime (hC : IsCompensator A C 𝓕 P)
    {T : Ω → WithTop ι} (hT : IsTotallyInaccessibleTime 𝓕 T P) :
    jumpAt C T =ᵐ[P] 0 :=
  hC.isStronglyPredictable.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime
    hC.hasFiniteVariation.isCadlag hT

end Predictable

end ProbabilityTheory

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) {S : Ω → WithTop ℕ} (hS : IsPredictableTime 𝓕 S)
    (h_int : Integrable (jumpAt M S) P) :
    P[jumpAt M S | leftMeasurableSpace 𝓕 S] =ᵐ[P] 0 :=
  hM.condExp_jumpAt_eq_zero hS h_int

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {A C : ℝ≥0 → Ω → F}
    (hC : IsCompensator A C 𝓕 P) {S : Ω → WithTop ℝ≥0} (hS : IsPredictableTime 𝓕 S)
    (hA_int : Integrable (jumpAt A S) P) :
    jumpAt C S =ᵐ[P] P[jumpAt A S | leftMeasurableSpace 𝓕 S] :=
  hC.jumpAt_ae_eq_condExp hS hA_int

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {A : ℕ → Ω → ℝ}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    {S : Ω → WithTop ℕ} (hS : IsPredictableTime 𝓕 S) :
    ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet[leftMeasurableSpace 𝓕 S] (G n)) ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ → ∀ᶠ n in Filter.atTop, ω ∈ G n) ∧
      ∀ n, Integrable ((G n).indicator (jumpAt A S)) P ∧
        (G n).indicator (jumpAt (compensator A 𝓕 P) S)
          =ᵐ[P] P[(G n).indicator (jumpAt A S) | leftMeasurableSpace 𝓕 S] :=
  (hA_int.isCompensator_compensator hA (hasFiniteVariation_of_locallyFiniteOrder A)
    ).exists_indicator_jumpAt_ae_eq_condExp hA_int hA (hasFiniteVariation_of_locallyFiniteOrder A)
    hS

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X C : ℝ≥0 → Ω → F}
    (hXC : IsLocalMartingale (X - C) 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hC : IsStronglyPredictable 𝓕 C)
    (hC_fv : HasFiniteVariation C) (hC_int : HasLocallyIntegrableVariation C 𝓕 P) {K : ℝ}
    (hK : ∀ᵐ ω ∂P, ∀ t, ‖Δ (X · ω) t‖ ≤ K) :
    ∀ᵐ ω ∂P, ∀ t, ‖Δ (C · ω) t‖ ≤ K :=
  hXC.ae_norm_jump_le hX hX_cadlag hC hC_fv hC_int hK

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {A C : ℝ≥0 → Ω → F}
    (hC : IsCompensator A C 𝓕 P) {T : Ω → WithTop ℝ≥0} (hT : IsTotallyInaccessibleTime 𝓕 T P) :
    jumpAt C T =ᵐ[P] 0 :=
  hC.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime hT

/-- A compensator jumps only at predictable times. -/
example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {A C : ℝ≥0 → Ω → F}
    (hC : IsCompensator A C 𝓕 P) :
    ∃ T : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ℝ≥0 × Ω | Δ (C · p.2) p.1 ≠ 0} :=
  exists_isPredictableTime_jumpSet_eq P hC.isStronglyPredictable hC.hasFiniteVariation.isCadlag

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {A C : ℕ → Ω → F}
    (hC : IsCompensator A C 𝓕 P) (hA : StronglyAdapted 𝓕 A) {K : ℝ}
    (hK : ∀ᵐ ω ∂P, ∀ t, ‖Δ (A · ω) t‖ ≤ K) :
    ∀ᵐ ω ∂P, ∀ t, ‖Δ (C · ω) t‖ ≤ K :=
  hC.ae_norm_jump_le hA (hasFiniteVariation_of_locallyFiniteOrder A) hK

end Examples
