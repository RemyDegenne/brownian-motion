/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.PredictableVariation
public import BrownianMotion.Semimartingale.Stability

/-! # Special semimartingales

A semimartingale `X` is special if it admits a semimartingale decomposition `X = X ⊥ + M + A` in
which `A` has locally integrable variation. Then `A` can be chosen predictable, and the
decomposition with `A` predictable is unique up to indistinguishability: it is the canonical
decomposition of `X`.

## Main definitions

* `ProbabilityTheory.IsSpecialSemimartingale X 𝓕 P`: `X` is a special semimartingale.

## Main statements

* `ProbabilityTheory.IsSpecialSemimartingale.add`, `IsSpecialSemimartingale.const_smul`,
  `ProbabilityTheory.isStable_isSpecialSemimartingale`: special semimartingales form a vector space
  and a stable class.
* `ProbabilityTheory.IsSemimartingaleDecomposition.ae_eq_of_isStronglyPredictable`: uniqueness of
  the canonical decomposition.
* `ProbabilityTheory.IsLocalSubmartingale.isSpecialSemimartingale`: a càdlàg real local
  submartingale is a special semimartingale.
* `ProbabilityTheory.HasLocallyIntegrableSup.hasLocallyIntegrableVariation`: an adapted process with
  finite variation and locally integrable supremum has locally integrable variation.
* `ProbabilityTheory.HasFiniteVariation.hasLocallyIntegrableVariation_of_jump_le`: an adapted
  process with finite variation and bounded jumps has locally integrable variation.
* `ProbabilityTheory.IsSemimartingale.isSpecialSemimartingale_iff`: a semimartingale `X` is special
  if and only if `sup_{s ≤ t} ‖X_s - X_⊥‖` is locally integrable (He-Wang-Yan 8.6).
* `ProbabilityTheory.IsSemimartingale.isSpecialSemimartingale_of_jump_le`: a semimartingale with
  bounded jumps is special.

## Implementation notes

We define special semimartingales as in He-Wang-Yan (8.4), with a finite variation part of locally
integrable variation (the class `𝒜_loc`). The uniqueness statement of this file assumes that both
finite variation parts have locally integrable variation: that every predictable process with
finite variation has locally integrable variation is proved in
`BrownianMotion.Compensator.PredictableLocallyIntegrable`, and the versions of the uniqueness
statement without that assumption, as well as the existence of the canonical decomposition for
processes with values in a space with the Radon-Nikodym property, are in
`BrownianMotion.Semimartingale.Canonical`.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

section Definition

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ι → Ω → F}

/-- A **special semimartingale** is an adapted process with càdlàg paths which admits a
semimartingale decomposition `X = X ⊥ + M + A` in which the finite variation part `A` has locally
integrable variation. -/
structure IsSpecialSemimartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 X
  isCadlag : ∀ ω, IsCadlag (X · ω)
  exists_hasLocallyIntegrableVariation :
    ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ HasLocallyIntegrableVariation A 𝓕 P

/-- A special semimartingale is a semimartingale. -/
lemma IsSpecialSemimartingale.isSemimartingale (hX : IsSpecialSemimartingale X 𝓕 P) :
    IsSemimartingale X 𝓕 P :=
  have ⟨M, A, h, _⟩ := hX.exists_hasLocallyIntegrableVariation
  ⟨hX.stronglyAdapted, hX.isCadlag, M, A, h⟩

end Definition

section Stability

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {X Y : ι → Ω → F}

namespace IsSpecialSemimartingale

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
/-- A scalar multiple of a special semimartingale is a special semimartingale. -/
lemma const_smul (hX : IsSpecialSemimartingale X 𝓕 P) (c : ℝ) :
    IsSpecialSemimartingale (c • X) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  ⟨hX.stronglyAdapted.smul c, fun ω ↦ (hX.isCadlag ω).const_smul c, _, _, h.const_smul c,
    hA.const_smul c⟩

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
/-- The negation of a special semimartingale is a special semimartingale. -/
lemma neg (hX : IsSpecialSemimartingale X 𝓕 P) : IsSpecialSemimartingale (-X) 𝓕 P := by
  simpa using hX.const_smul (-1)

/-- A special semimartingale stopped at a stopping time `τ` and multiplied by `1_{τ > ⊥}` is a
special semimartingale. -/
lemma stopIndicator [IsFiniteMeasure P] [Approximable 𝓕 P] (hX : IsSpecialSemimartingale X 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    IsSpecialSemimartingale (MeasureTheory.stopIndicator τ X) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  ⟨stronglyAdapted_stopIndicator hX.stronglyAdapted (fun ω ↦ (hX.isCadlag ω).isRightContinuous) hτ,
    isCadlag_stopIndicator hX.isCadlag hτ, _, _, h.stopIndicator hτ,
    isStable_hasLocallyIntegrableVariation _ hA τ hτ⟩

/-- Special semimartingales form a stable class. -/
lemma _root_.ProbabilityTheory.isStable_isSpecialSemimartingale [IsFiniteMeasure P]
    [Approximable 𝓕 P] :
    IsStable 𝓕 (IsSpecialSemimartingale (F := F) · 𝓕 P) :=
  fun _ hX _ hτ ↦ hX.stopIndicator hτ

/-- The sum of two special semimartingales is a special semimartingale. -/
lemma add [IsFiniteMeasure P] [Approximable 𝓕 P] (hX : IsSpecialSemimartingale X 𝓕 P)
    (hY : IsSpecialSemimartingale Y 𝓕 P) :
    IsSpecialSemimartingale (X + Y) 𝓕 P :=
  have ⟨_, _, h, hA⟩ := hX.exists_hasLocallyIntegrableVariation
  have ⟨_, _, h', hB⟩ := hY.exists_hasLocallyIntegrableVariation
  ⟨hX.stronglyAdapted.add hY.stronglyAdapted, fun ω ↦ (hX.isCadlag ω).add (hY.isCadlag ω), _, _,
    h.add h', hA.add hB h.stronglyAdapted h.hasFiniteVariation.isRightContinuous⟩

/-- The difference of two special semimartingales is a special semimartingale. -/
lemma sub [IsFiniteMeasure P] [Approximable 𝓕 P] (hX : IsSpecialSemimartingale X 𝓕 P)
    (hY : IsSpecialSemimartingale Y 𝓕 P) :
    IsSpecialSemimartingale (X - Y) 𝓕 P := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

end IsSpecialSemimartingale

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [CompleteSpace F] in
/-- An adapted local martingale with càdlàg paths, vanishing at `⊥`, is a special
semimartingale. -/
lemma IsLocalMartingale.isSpecialSemimartingale_of_bot_eq_zero {M : ι → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_bot : M ⊥ = 0) :
    IsSpecialSemimartingale M 𝓕 P := by
  have h0 : HasIntegrableVariation (0 : ι → Ω → F) P := by
    refine ⟨hasFiniteVariation_const 0, ?_⟩
    have h (ω : Ω) : eVariationOn (fun t ↦ (0 : ι → Ω → F) t ω) univ = 0 :=
      eVariationOn.constant_on (subsingleton_singleton.anti (by rintro _ ⟨x, -, rfl⟩; rfl))
    rw [lintegral_congr fun ω ↦ h ω, lintegral_zero]
    exact ENNReal.zero_lt_top
  exact ⟨hM_adapted, hM_cadlag, M, 0, ⟨hM, stronglyAdapted_zero F 𝓕, hasFiniteVariation_const 0,
    hM_bot, rfl, fun t ω ↦ by simp [hM_bot]⟩, h0.hasLocallyIntegrableVariation⟩

end Stability

section Uniqueness

variable {ι Ω F F' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [Approximable 𝓕 P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

variable {X M A N B : ι → Ω → F}

/-- **Uniqueness of the canonical decomposition**: if `X = X ⊥ + M + A = X ⊥ + N + B` are two
semimartingale decompositions in which `A` and `B` are predictable with locally integrable
variation, then `A` and `B` are indistinguishable. -/
theorem IsSemimartingaleDecomposition.ae_eq_of_isStronglyPredictable
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B)
    (hB_int : HasLocallyIntegrableVariation B 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω := by
  have h_eq : A - B = N - M := by
    ext t ω
    have h1 := h.eq_add t ω
    have h2 := h'.eq_add t ω
    simp only [Pi.sub_apply]
    rw [h1] at h2
    rw [sub_eq_sub_iff_add_eq_add]
    have := congrArg (· - X ⊥ ω) h2
    simp only [add_assoc, add_sub_cancel_left] at this
    rw [add_comm (A t ω), this, add_comm]
  have hC := (h'.isLocalMartingale.sub h.isLocalMartingale).ae_eq_zero_of_isStronglyPredictable
    (h_eq ▸ hA.sub hB) (h_eq ▸ h.hasFiniteVariation.sub h'.hasFiniteVariation)
    (h_eq ▸ hA_int.sub hB_int h.stronglyAdapted h.hasFiniteVariation.isRightContinuous)
    (ae_of_all _ fun ω ↦ by simp [h.localMartingale_bot, h'.localMartingale_bot])
  filter_upwards [hC] with ω hω t
  have := congr_fun (congr_fun h_eq t) ω
  simp only [Pi.sub_apply] at this
  rw [← sub_eq_zero, this]
  exact hω t

/-- **Uniqueness of the canonical decomposition**: if `X = X ⊥ + M + A = X ⊥ + N + B` are two
semimartingale decompositions in which `A` and `B` are predictable with locally integrable
variation, then `M` and `N` are indistinguishable. -/
theorem IsSemimartingaleDecomposition.ae_eq_of_isStronglyPredictable'
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B)
    (hB_int : HasLocallyIntegrableVariation B 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  filter_upwards [h.ae_eq_of_isStronglyPredictable hA hA_int h' hB hB_int] with ω hω t
  rw [h.localMartingale_apply, h'.localMartingale_apply, hω t]

end Uniqueness

section Canonical

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [Approximable 𝓕 P] {X M A : ι → Ω → ℝ}

/-- **A càdlàg local submartingale is a special semimartingale**: its canonical decomposition is
its Doob-Meyer decomposition `X = X ⊥ + (X - X ⊥ - Xᵖ) + Xᵖ`, with `Xᵖ` its compensator. -/
theorem IsLocalSubmartingale.isSpecialSemimartingale (hX : IsLocalSubmartingale X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P := by
  refine ⟨stronglyAdapted_of_locally (hX.mono fun _ h ↦ h.1.stronglyAdapted), hX_cadlag,
    fun t ω ↦ X t ω - X ⊥ ω - compensator X 𝓕 P t ω, compensator X 𝓕 P,
    ⟨?_, stronglyAdapted_compensator, hasFiniteVariation_compensator, ?_, compensator_bot,
      fun t ω ↦ by abel⟩, hasLocallyIntegrableVariation_compensator⟩
  · have h := (hX.isLocalMartingale_sub_compensator hX_cadlag).sub_bot
    convert h using 1
    ext t ω
    simp
    abel
  · ext ω
    simp

/-- **A càdlàg submartingale is a special semimartingale.** -/
theorem _root_.MeasureTheory.Submartingale.isSpecialSemimartingale (hX : Submartingale X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  (Submartingale.IsLocalSubmartingale hX hX_cadlag).isSpecialSemimartingale hX_cadlag

end Canonical

section VariationAux

/-! ### Auxiliary results on the variation of paths -/

-- TODO: move to `Mathlib/Topology/EMetricSpace/BoundedVariation.lean`
/-- If the increments of `f` are bounded by those of `g`, the variation of `f` is bounded by the
variation of `g`. -/
lemma eVariationOn_le_of_edist_le {α E E' : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    [PseudoEMetricSpace E'] {f : α → E} {g : α → E'} {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) ≤ edist (g x) (g y)) :
    eVariationOn f s ≤ eVariationOn g s := by
  refine iSup_mono fun ⟨n, u, hu, hus⟩ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rw [edist_comm, edist_comm (g _)]
  exact h _ (hus i) _ (hus (i + 1)) (hu (Nat.le_succ i))

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E]

/-- The variation of a path of locally bounded variation is at most the variation of the path of its
variation process. -/
lemma eVariationOn_le_eVariationOn_variationProcess {A : ι → Ω → E} {ω : Ω}
    (hA : LocallyBoundedVariationOn (A · ω) univ) (s : Set ι) :
    eVariationOn (A · ω) s ≤ eVariationOn (variationProcess A ⊥ · ω) s := by
  refine eVariationOn_le_of_edist_le fun x _ y _ hxy ↦ ?_
  have h_sub : variationProcess A ⊥ y ω - variationProcess A ⊥ x ω
      = (eVariationOn (A · ω) (Icc x y)).toReal := by
    rw [variationProcess, variationProcess, ← variationOnFromTo.add hA (mem_univ ⊥) (mem_univ x)
      (mem_univ y), add_sub_cancel_left, variationOnFromTo.eq_of_le _ _ hxy, univ_inter]
  have h_fin : BoundedVariationOn (A · ω) (Icc x y) := by
    simpa using hA x y (mem_univ _) (mem_univ _)
  rw [edist_dist (variationProcess A ⊥ x ω) (variationProcess A ⊥ y ω), Real.dist_eq,
    abs_sub_comm, h_sub, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h_fin]
  exact eVariationOn.edist_le (A · ω) (show x ∈ Icc x y from ⟨le_rfl, hxy⟩)
    (show y ∈ Icc x y from ⟨hxy, le_rfl⟩)

end VariationAux

section IntegrableVariation

/-! ### Processes with finite variation and locally integrable supremum -/

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup E] [CompleteSpace E] {A Y : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The variation process of a process `Y` with finite variation, stopped when it first reaches
`r ≥ 0`, is bounded by `r` plus twice the running supremum of `‖Y‖`. -/
lemma eNorm_stopIndicator_leastGE_variationProcess_le (hY : HasFiniteVariation Y) {r : ℝ}
    (hr : 0 ≤ r) (t : ι) (ω : Ω) :
    ‖stopIndicator (leastGE (variationProcess Y ⊥) r) (variationProcess Y ⊥) t ω‖ₑ
      ≤ ENNReal.ofReal r + 2 * ⨆ s ≤ t, ‖Y s ω‖ₑ := by
  set V := variationProcess Y ⊥ with hV_def
  set σ := leastGE V r with hσ_def
  have hV_lt {s : ι} (hs : (s : WithTop ι) < σ ω) : V s ω < r := by
    have := Function.notMem_of_lt_hittingAfter (f := (V · ω)) (A := Ici r) (t₀ := ⊥) (t := s)
      bot_le hs
    simpa using this
  have hV_nonneg (s : ι) : 0 ≤ V s ω := variationOnFromTo.nonneg_of_le _ _ bot_le
  have hV_cadlag : IsCadlag (V · ω) := hY.hasFiniteVariation_variationProcess.isCadlag ω
  rw [stopIndicator_apply]
  split_ifs with hσ
  swap
  · simp
  rcases lt_or_ge (t : WithTop ι) (σ ω) with ht | ht
  · rw [min_eq_left ht.le, WithTop.untopA_coe, Real.eNorm_of_nonneg (hV_nonneg t)]
    exact (ENNReal.ofReal_le_ofReal (hV_lt ht).le).trans le_self_add
  obtain ⟨a, ha⟩ : ∃ a : ι, σ ω = a :=
    (WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)).imp
      fun _ h ↦ h.symm
  rw [min_eq_right ht, ha, WithTop.untopA_coe, Real.eNorm_of_nonneg (hV_nonneg a)]
  have hat : a ≤ t := WithTop.coe_le_coe.1 (ha ▸ ht)
  -- the value of `V` at `a` is its value before `a`, at most `r`, plus its jump `‖Δ Y a‖`
  have h_key : V a ω ≤ r + ‖Δ (Y · ω) a‖ := by
    have hJ := jump_variationProcess (hY.locallyBoundedVariationOn ω) a
    have h_le : V a ω - Δ (V · ω) a ≤ r := by
      by_cases h_cov : ∃ s, s ⋖ a
      · obtain ⟨s, hs⟩ := h_cov
        rw [jump_of_covBy hs, sub_sub_cancel]
        exact (hV_lt (ha ▸ WithTop.coe_lt_coe.2 hs.lt)).le
      push Not at h_cov
      rw [jump_of_not_covBy h_cov, sub_sub_cancel]
      rcases eq_or_neBot (𝓝[<] a) with h | h
      · rw [leftLim_eq_of_eq_bot _ h]
        have ha_bot : IsBot a := by
          rcases nhdsLT_eq_bot_iff.1 h with h | ⟨b, hb⟩
          · exact h
          · exact absurd hb (h_cov b)
        rw [ha_bot.eq_bot, hV_def, variationProcess_self]
        exact hr
      · exact le_of_tendsto (hV_cadlag.tendsto_nhdsLT_leftLim a)
          (eventually_nhdsWithin_of_forall fun s (hs : s < a) ↦
            (hV_lt (ha ▸ WithTop.coe_lt_coe.2 hs)).le)
    rw [hJ] at h_le
    linarith
  calc ENNReal.ofReal (V a ω) ≤ ENNReal.ofReal (r + ‖Δ (Y · ω) a‖) := ENNReal.ofReal_le_ofReal h_key
    _ = ENNReal.ofReal r + ‖Δ (Y · ω) a‖ₑ := by
      rw [ENNReal.ofReal_add hr (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal r + 2 * ⨆ s ≤ a, ‖Y s ω‖ₑ := by
      gcongr
      exact eNorm_jump_le ((hY.isCadlag ω).tendsto_nhdsLT a)
    _ ≤ ENNReal.ofReal r + 2 * ⨆ s ≤ t, ‖Y s ω‖ₑ := add_le_add le_rfl (mul_le_mul_right
      (iSup₂_le fun s (hs : s ≤ a) ↦ le_iSup₂ (f := fun s _ ↦ ‖Y s ω‖ₑ) s (hs.trans hat)) 2)

/-- An adapted process with finite variation and integrable supremum has locally a variation
process with integrable supremum. -/
lemma HasIntegrableSup.locally_hasIntegrableSup_variationProcess (hY_sup : HasIntegrableSup Y P)
    (hY : StronglyAdapted 𝓕 Y) (hY_fv : HasFiniteVariation Y) :
    Locally (fun Z ↦ HasIntegrableSup (variationProcess Z ⊥) P) 𝓕 Y P := by
  set V := variationProcess Y ⊥ with hV_def
  have hV : StronglyAdapted 𝓕 V := hY_fv.stronglyAdapted_variationProcess hY
  have hV_cadlag (ω : Ω) : IsCadlag (V · ω) := hY_fv.hasFiniteVariation_variationProcess.isCadlag ω
  have hσ := isLocalizingSequence_leastGE (P := P) 𝓕 hV hV_cadlag
  refine ⟨_, hσ, fun n ↦ ?_⟩
  change HasIntegrableSup (variationProcess (stopIndicator (leastGE V n) Y) ⊥) P
  rw [variationProcess_stopIndicator]
  set W := stopIndicator (leastGE V n) V with hW_def
  have hW : StronglyAdapted 𝓕 W :=
    stronglyAdapted_stopIndicator hV (fun ω ↦ (hV_cadlag ω).isRightContinuous) (hσ.isStoppingTime n)
  have hW_rc (ω : Ω) : IsRightContinuous (W · ω) :=
    (isCadlag_stopIndicator hV_cadlag (hσ.isStoppingTime n) ω).isRightContinuous
  have h_sup : HasStronglyMeasurableSupProcess (mΩ := mΩ) W :=
    (hW.isStronglyProgressive_of_rightContinuous hW_rc).hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  have h_le (ω : Ω) : ⨆ s ≤ t, ‖W s ω‖ₑ ≤ ENNReal.ofReal n + 2 * ⨆ s ≤ t, ‖Y s ω‖ₑ := by
    refine iSup₂_le fun s hs ↦ ?_
    refine (eNorm_stopIndicator_leastGE_variationProcess_le hY_fv n.cast_nonneg s ω).trans ?_
    exact add_le_add le_rfl (mul_le_mul_right
      (iSup₂_le fun u (hu : u ≤ s) ↦ le_iSup₂ (f := fun u _ ↦ ‖Y u ω‖ₑ) u (hu.trans hs)) 2)
  have h_fin : ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞ := by
    have h := (hY_sup.2 t).2
    simpa only [HasFiniteIntegral, eNorm_eq_self] using h
  simp only [HasFiniteIntegral, eNorm_eq_self]
  calc ∫⁻ ω, ⨆ s ≤ t, ‖W s ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal n + 2 * ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P := lintegral_mono h_le
    _ = ENNReal.ofReal n * P univ + 2 * ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ (by simp)]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _),
      ENNReal.mul_lt_top (by simp) h_fin⟩

/-- **A process with finite variation and locally integrable supremum has locally integrable
variation** (He-Wang-Yan 5.?): an adapted process `A` with finite variation such that
`sup_{s ≤ t} ‖A_s‖` is locally integrable belongs to the class `𝒜_loc`. -/
theorem HasLocallyIntegrableSup.hasLocallyIntegrableVariation
    (hA_sup : HasLocallyIntegrableSup A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    HasLocallyIntegrableVariation A 𝓕 P := by
  have hp : IsStable 𝓕 (fun Z : ι → Ω → E ↦
      (StronglyAdapted 𝓕 Z ∧ HasFiniteVariation Z) ∧ HasIntegrableSup Z P) :=
    isStable_stronglyAdapted_hasFiniteVariation.and isStable_hasIntegrableSup
  have hq : IsStable 𝓕 (fun Z : ι → Ω → E ↦ HasIntegrableSup (variationProcess Z ⊥) P) := by
    intro Z hZ τ hτ
    simp only [stoppedProcess_indicator_eq_stopIndicator]
    rw [variationProcess_stopIndicator]
    exact isStable_hasIntegrableSup _ hZ τ hτ
  -- the variation process of `A` has locally integrable supremum
  have h_loc : Locally (fun Z ↦ HasIntegrableSup (variationProcess Z ⊥) P) 𝓕 A P :=
    hq.locally_induction' (fun Z hZ ↦
        hZ.2.locally_hasIntegrableSup_variationProcess hZ.1.1 hZ.1.2)
      (locally_and_of_isStable isStable_stronglyAdapted_hasFiniteVariation ⟨hA, hA_fv⟩ hA_sup)
  have hV_sup : HasLocallyIntegrableSup (variationProcess A ⊥) 𝓕 P := by
    obtain ⟨τ, hτ, h⟩ := h_loc
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    have h' := h n
    simp only [stoppedProcess_indicator_eq_stopIndicator] at h' ⊢
    rwa [variationProcess_stopIndicator] at h'
  -- so the variation process of `A` has locally integrable variation
  have hV_int := hV_sup.hasLocallyIntegrableVariation_of_monotone
    (hA_fv.stronglyAdapted_variationProcess hA)
    hA_fv.hasFiniteVariation_variationProcess.isRightContinuous hA_fv.monotone_variationProcess
    (by ext ω; simp)
  obtain ⟨τ, hτ, h⟩ := hV_int
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  have h' := h n
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h' ⊢
  rw [← variationProcess_stopIndicator] at h'
  have hZ_fv := isStable_hasFiniteVariation A hA_fv (τ n) (hτ.isStoppingTime n)
  exact ⟨hZ_fv, (lintegral_mono fun ω ↦ eVariationOn_le_eVariationOn_variationProcess
    (hZ_fv.locallyBoundedVariationOn ω) univ).trans_lt h'.2⟩

end IntegrableVariation

section Characterization

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [CompleteSpace F] {X M A : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Along a semimartingale decomposition `X = X ⊥ + M + A` with `M` càdlàg, the jumps of `X` are
the sums of the jumps of `M` and `A`. -/
lemma IsSemimartingaleDecomposition.jump_eq_add [NormedSpace ℝ F]
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (ω : Ω)
    (t : ι) :
    Δ (X · ω) t = Δ (M · ω) t + Δ (A · ω) t := by
  have hX : (X · ω) = ((fun _ ↦ X ⊥ ω) + (M · ω)) + (A · ω) := funext fun s ↦ h.eq_add s ω
  rw [hX, jump_add ((IsCadlag.const.add (hM_cadlag ω)).tendsto_nhdsLT t)
      ((h.hasFiniteVariation.isCadlag ω).tendsto_nhdsLT t),
    jump_add ⟨_, tendsto_const_nhds⟩ ((hM_cadlag ω).tendsto_nhdsLT t), jump_const, zero_add]

omit [CompleteSpace F] in
/-- A process with integrable variation vanishing at `⊥`, progressively measurable, has
integrable supremum. -/
lemma HasIntegrableVariation.hasIntegrableSup (hA_int : HasIntegrableVariation A P)
    (hA : IsStronglyProgressive 𝓕 A) (hA_bot : A ⊥ = 0) :
    HasIntegrableSup A P := by
  have h_sup := hA.hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  simp only [HasFiniteIntegral, eNorm_eq_self]
  refine (lintegral_mono fun ω ↦ iSup₂_le fun s _ ↦ ?_).trans_lt hA_int.2
  calc ‖A s ω‖ₑ = edist (A s ω) (A ⊥ ω) := by rw [hA_bot, Pi.zero_apply, edist_zero_right]
    _ ≤ eVariationOn (A · ω) univ := eVariationOn.edist_le (A · ω) (mem_univ _) (mem_univ _)

omit [CompleteSpace F] in
/-- An adapted right-continuous process vanishing at `⊥` with locally integrable variation has
locally integrable supremum. -/
lemma HasLocallyIntegrableVariation.hasLocallyIntegrableSup
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_bot : A ⊥ = 0) :
    HasLocallyIntegrableSup A 𝓕 P := by
  have h_bot : IsStable 𝓕 (fun Z : ι → Ω → F ↦ Z ⊥ = 0) := fun Z hZ τ _ ↦ by
    change stopIndicator τ Z ⊥ = 0
    rw [stopIndicator_bot, hZ]
    simp
  refine (locally_and_of_isStable (isStable_stronglyAdapted_rightContinuous.and h_bot)
    ⟨⟨hA, hA_rc⟩, hA_bot⟩ hA_int).mono fun Z hZ ↦ ?_
  exact hZ.2.hasIntegrableSup (hZ.1.1.1.isStronglyProgressive_of_rightContinuous hZ.1.1.2) hZ.1.2

omit [CompleteSpace F] in
/-- An adapted process with càdlàg paths and almost surely bounded jumps is locally bounded, hence
has locally integrable supremum. -/
lemma hasLocallyIntegrableSup_of_jump_le (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, ‖Δ (X · ω) t‖ ≤ C) :
    HasLocallyIntegrableSup X 𝓕 P := by
  have hτ := isLocalizingSequence_leastGE (P := P) 𝓕 hX.norm fun ω ↦ (hX_cadlag ω).norm
  refine ⟨_, hτ, fun n ↦ ?_⟩
  change HasIntegrableSup (stoppedAtNorm X n) P
  have hW : StronglyAdapted 𝓕 (stoppedAtNorm X n) :=
    stronglyAdapted_stopIndicator hX (fun ω ↦ (hX_cadlag ω).isRightContinuous)
      (hτ.isStoppingTime n)
  have hW_rc (ω : Ω) : IsRightContinuous (stoppedAtNorm X n · ω) :=
    (isCadlag_stopIndicator hX_cadlag (hτ.isStoppingTime n) ω).isRightContinuous
  have h_sup :=
    (hW.isStronglyProgressive_of_rightContinuous hW_rc).hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  simp only [HasFiniteIntegral, eNorm_eq_self]
  have h_le : ∀ᵐ ω ∂P, ⨆ s ≤ t, ‖stoppedAtNorm X n s ω‖ₑ ≤ ENNReal.ofReal (n + C) := by
    filter_upwards [hC] with ω hω
    refine iSup₂_le fun s _ ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((stoppedAtNorm_le_add_jump hX_cadlag s ω n.cast_nonneg).trans
      (add_le_add le_rfl (hω _)))
  refine (lintegral_mono_ae h_le).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

/-- **A process with finite variation and bounded jumps has locally integrable variation**: an
adapted process with finite variation and almost surely bounded jumps belongs to `𝒜_loc`. -/
theorem HasFiniteVariation.hasLocallyIntegrableVariation_of_jump_le (hA_fv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, ‖Δ (A · ω) t‖ ≤ C) :
    HasLocallyIntegrableVariation A 𝓕 P :=
  (hasLocallyIntegrableSup_of_jump_le hA hA_fv.isCadlag hC).hasLocallyIntegrableVariation hA hA_fv

variable [NormedSpace ℝ F] [Approximable 𝓕 P]

/-- A local martingale has locally integrable supremum. -/
lemma IsLocalMartingale.hasLocallyIntegrableSup (hM : IsLocalMartingale M 𝓕 P) :
    HasLocallyIntegrableSup M 𝓕 P := by
  have h_norm : IsLocalSubmartingale (fun t ω ↦ ‖M t ω‖) 𝓕 P :=
    Locally.map (g := fun x : F ↦ ‖x‖) norm_zero
      (fun _ h ↦ ⟨h.1.submartingale_norm, fun ω ↦ (h.2 ω).norm⟩) hM
  obtain ⟨τ, hτ, h⟩ := h_norm.hasLocallyIntegrableSup
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  have h' := h n
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h' ⊢
  rw [stopIndicator_comp (g := fun x : F ↦ ‖x‖) norm_zero] at h'
  simpa [HasIntegrableSup, HasStronglyMeasurableSupProcess] using h'

/-- **Characterization of special semimartingales** (He-Wang-Yan 8.6): a semimartingale `X` is
special if and only if `sup_{s ≤ t} ‖X_s - X_⊥‖` is locally integrable. -/
theorem IsSemimartingale.isSpecialSemimartingale_iff (hX : IsSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P ↔ HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  have hX₀ : StronglyAdapted 𝓕 (X - fun _ ↦ X ⊥) :=
    hX.stronglyAdapted.sub fun _ ↦ (hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le)
  have hX₀_rc (ω : Ω) : IsRightContinuous (fun t ↦ (X - fun (_ : ι) ↦ X ⊥) t ω) :=
    ((hX.isCadlag ω).sub IsCadlag.const).isRightContinuous
  have hM_rc {M A : ι → Ω → F} (h : IsSemimartingaleDecomposition X M A 𝓕 P) (ω : Ω) :
      IsRightContinuous (M · ω) := by
    rw [h.localMartingale_eq]
    exact (((hX.isCadlag ω).sub IsCadlag.const).sub
      (h.hasFiniteVariation.isCadlag ω)).isRightContinuous
  constructor
  · rintro ⟨-, -, M, A, h, hA_int⟩
    have h_eq : (X - fun _ ↦ X ⊥) = M + A := by
      ext t ω
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [h.eq_add t ω]
      abel
    rw [h_eq]
    exact h.isLocalMartingale.hasLocallyIntegrableSup.add
      (hA_int.hasLocallyIntegrableSup h.stronglyAdapted h.hasFiniteVariation.isRightContinuous
        h.finiteVariation_bot) (h.stronglyAdapted_localMartingale hX.stronglyAdapted) (hM_rc h)
      h.stronglyAdapted h.hasFiniteVariation.isRightContinuous
  · intro hX_sup
    obtain ⟨M, A, h⟩ := hX.exists_isSemimartingaleDecomposition
    refine ⟨hX.stronglyAdapted, hX.isCadlag, M, A, h, ?_⟩
    have h_eq : A = (X - fun _ ↦ X ⊥) - M := by
      ext t ω
      simp only [Pi.sub_apply]
      rw [h.eq_add t ω]
      abel
    have hA_sup : HasLocallyIntegrableSup A 𝓕 P := by
      rw [h_eq]
      exact hX_sup.sub h.isLocalMartingale.hasLocallyIntegrableSup hX₀ hX₀_rc
        (h.stronglyAdapted_localMartingale hX.stronglyAdapted) (hM_rc h)
    exact hA_sup.hasLocallyIntegrableVariation h.stronglyAdapted h.hasFiniteVariation

/-- **A semimartingale with bounded jumps is special.** -/
theorem IsSemimartingale.isSpecialSemimartingale_of_jump_le (hX : IsSemimartingale X 𝓕 P)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, ‖Δ (X · ω) t‖ ≤ C) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale_iff.2 <| (hasLocallyIntegrableSup_of_jump_le hX.stronglyAdapted
    hX.isCadlag hC).sub_bot hX.stronglyAdapted hX.isRightContinuous

end Characterization

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P ↔ HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P :=
  hX.isSpecialSemimartingale_iff

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, ‖Δ (X · ω) t‖ ≤ C) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale_of_jump_le hC

example {𝓕 : Filtration ℕ mΩ} {X M A N B : ℕ → Ω → F}
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B)
    (hB_int : HasLocallyIntegrableVariation B 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω :=
  h.ae_eq_of_isStronglyPredictable hA hA_int h' hB hB_int

example {𝓕 : Filtration ℝ≥0 mΩ} {X M A N B : ℝ≥0 → Ω → F}
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B)
    (hB_int : HasLocallyIntegrableVariation B 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω :=
  h.ae_eq_of_isStronglyPredictable hA hA_int h' hB hB_int

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℝ≥0 → Ω → F}
    (hA_fv : HasFiniteVariation A) (hA : StronglyAdapted 𝓕 A) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ t, ‖Δ (A · ω) t‖ ≤ C) :
    HasLocallyIntegrableVariation A 𝓕 P :=
  hA_fv.hasLocallyIntegrableVariation_of_jump_le hA hC

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℕ → Ω → F}
    (hA_sup : HasLocallyIntegrableSup A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    HasLocallyIntegrableVariation A 𝓕 P :=
  hA_sup.hasLocallyIntegrableVariation hA hA_fv

example {𝓕 : Filtration ℝ≥0 mΩ} {X Y : ℝ≥0 → Ω → F} (hX : IsSpecialSemimartingale X 𝓕 P)
    (hY : IsSpecialSemimartingale Y 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsSpecialSemimartingale (stopIndicator τ (X + Y)) 𝓕 P :=
  (hX.add hY).stopIndicator hτ

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale hX_cadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale hX_cadlag

end Examples
