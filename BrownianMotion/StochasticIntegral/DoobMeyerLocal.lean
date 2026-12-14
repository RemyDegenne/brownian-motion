/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.DoobMeyerUniqueness

/-! # Doob-Meyer decomposition of local submartingales

A càdlàg local submartingale `X` can be written as `X = M + A`, in which `M` is a càdlàg local
martingale and `A` is a predictable, càdlàg, monotone process with locally integrable supremum.

## Main definitions

* `ProbabilityTheory.IsLocalSubmartingale.martingalePart`: the local martingale part of the
  Doob-Meyer decomposition of a local submartingale.
* `ProbabilityTheory.IsLocalSubmartingale.predictablePart`: the predictable part of the
  Doob-Meyer decomposition of a local submartingale.

## Main statements

* `ProbabilityTheory.IsLocalSubmartingale.doob_meyer`: Doob-Meyer decomposition of a càdlàg local
  submartingale.
-/

@[expose] public section

open MeasureTheory Filter Order ProbabilityTheory
open scoped NNReal ENNReal Topology

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {X : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P]

namespace ProbabilityTheory

namespace IsLocalSubmartingale

/-- **Doob–Meyer decomposition** of a càdlàg local submartingale.

The hypotheses are those of `IsLocalSubmartingale.locally_classD_real`, which imply the ones of
`ClassDL.doob_meyer`, `MeasureTheory.doob_meyer_unique` and `isStable_martingale`. -/
theorem doob_meyer (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ (M A : ι → Ω → ℝ), X = M + A ∧ IsLocalMartingale M 𝓕 P ∧ (∀ ω, IsCadlag (M · ω)) ∧
      IsStronglyPredictable 𝓕 A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (HasLocallyIntegrableSup A 𝓕 P)
      ∧ (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0 := by
  -- a localizing sequence `τ` along which `X` is a càdlàg submartingale of class D
  have h_loc : Locally (fun Y ↦ (Submartingale Y 𝓕 P ∧ ∀ ω, IsCadlag (Y · ω)) ∧ ClassD Y 𝓕 P)
      𝓕 X P :=
    (isStable_submartingale.locally_and_iff isStable_classD).2 ⟨hX, hX.locally_classD_real⟩
  obtain ⟨τ, hτ, hτ_mono, hτX⟩ :=
    (isStable_submartingale.and isStable_classD).exists_monotone_localSeq h_loc
  have hτ_st (n : ℕ) : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
  -- the Doob-Meyer decomposition `M' n + A' n` of `X` stopped at `τ n`
  have h_dm (n : ℕ) := ClassDL.doob_meyer (hτX n).2.classDL (hτX n).1.1 (hτX n).1.2
  choose M' A' hMA hM hMc hA hAc hAm hA0 using h_dm
  have hA'_int (n : ℕ) (t : ι) : Integrable (A' n t) P := by
    have h_eq : A' n t = stopIndicator (τ n) X t - M' n t := by
      rw [hMA n]
      simp
    rw [h_eq]
    exact ((hτX n).1.1.integrable t).sub ((hM n).integrable t)
  -- `A' (n + 1)` stopped at `τ n` is indistinguishable from `A' n`, by uniqueness
  have h_succ (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (A' (n + 1)) t ω = A' n t ω := by
    have hS' : stopIndicator (τ n) X
        = stopIndicator (τ n) (M' (n + 1)) + stopIndicator (τ n) (A' (n + 1)) := by
      rw [← stopIndicator_add, ← hMA (n + 1), stopIndicator_stopIndicator,
        inf_of_le_left fun ω ↦ hτ_mono ω n.le_succ]
    refine (doob_meyer_unique_of_integrable (hτX n).1.1.integrable (hMA n) hS' (hM n)
      (isStable_martingale _ ⟨hM (n + 1), hMc (n + 1)⟩ (τ n) (hτ_st n)).1 (hA n)
      (fun ω ↦ (hAc n ω).isRightContinuous) (hAm n)
      (isStable_isStronglyPredictable _ (hA (n + 1)) (τ n) (hτ_st n))
      (fun ω ↦ (isStable_isCadlag _ (hAc (n + 1)) (τ n) (hτ_st n) ω).isRightContinuous)
      (fun ω ↦ (hAm (n + 1) ω).stoppedProcess_indicator _ _) ?_).1.mono fun ω hω t ↦ (hω t).symm
    refine ae_of_all _ fun ω ↦ ?_
    rw [stopIndicator_bot_apply]
    simp [hA0]
  -- the predictable part: glue the processes `A' n`
  obtain ⟨A, G, hG_meas, hA_ev, hA_zero, hA_lim, hA_cadlag, hA_stop⟩ :=
    exists_eventually_eq_of_compatible (𝓕 := 𝓕) hτ.tendsto_top hAc
      fun _ _ ↦ ae_stopIndicator_eq_of_succ hτ.mono h_succ
  have hA_pred : IsStronglyPredictable 𝓕 A :=
    stronglyMeasurable_of_tendsto atTop
      (f := fun n ↦ Function.uncurry fun t ↦ G.indicator (A' n t))
      (fun n ↦ (hA n).indicator_of_bot hG_meas) (tendsto_pi_nhds.2 fun p ↦ hA_lim p.1 p.2)
  have hA_mono (ω : Ω) : Monotone (A · ω) := by
    intro s t hst
    by_cases hω : ω ∈ G
    · obtain ⟨n, hn⟩ := (hA_ev ω hω t).exists
      simp only [hn s hst, hn t le_rfl]
      exact hAm n ω hst
    · simp [hA_zero ω hω]
  have hA_bot : A ⊥ = 0 := by
    ext ω
    by_cases hω : ω ∈ G
    · obtain ⟨n, hn⟩ := (hA_ev ω hω ⊥).exists
      simp [hn ⊥ le_rfl, hA0 n]
    · exact hA_zero ω hω ⊥
  have hA_nonneg : 0 ≤ A := fun t ω ↦ by
    have h := hA_mono ω (bot_le (a := t))
    simpa [hA_bot] using h
  have hA_stop_pred (n : ℕ) : IsStronglyPredictable 𝓕 (stopIndicator (τ n) A) :=
    isStable_isStronglyPredictable _ hA_pred (τ n) (hτ_st n)
  have hA_sup : HasLocallyIntegrableSup A 𝓕 P := by
    refine ⟨τ, hτ, fun n ↦ hasIntegrableSup_of_monotone
      ((hA_stop_pred n).mono 𝓕.predictable_le_prod)
      (fun ω ↦ (hA_mono ω).stoppedProcess_indicator _ _) (fun t ω ↦ ?_) fun t ↦ ?_⟩
    · rw [stoppedProcess_indicator_comm]
      exact Set.indicator_nonneg (fun _ _ ↦ hA_nonneg _ _) _
    · refine (hA'_int n t).congr ?_
      filter_upwards [hA_stop n] with ω hω using (hω t).symm
  -- the local martingale part: `X - A` stopped at `τ n` is a modification of `M' n`
  have hM_loc : IsLocalMartingale (X - A) 𝓕 P := by
    refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ⟨?_, isStable_isCadlag _
      (fun ω ↦ (hX_cadlag ω).sub (hA_cadlag ω)) (τ n) (hτ_st n)⟩⟩
    refine (hM n).congr ?_ fun t ↦ ?_
    · rw [stopIndicator_sub]
      exact fun t ↦ ((hτX n).1.1.stronglyAdapted t).sub ((hA_stop_pred n).stronglyAdapted t)
    · filter_upwards [hA_stop n] with ω hω
      rw [stopIndicator_sub, Pi.sub_apply, Pi.sub_apply, hω t, hMA n]
      simp
  exact ⟨X - A, A, (sub_add_cancel X A).symm, hM_loc, fun ω ↦ (hX_cadlag ω).sub (hA_cadlag ω),
    hA_pred, hA_cadlag, hA_sup, hA_mono, hA_bot⟩

/-- The local martingale part of the Doob-Meyer decomposition of the local submartingale. -/
noncomputable
def martingalePart (X : ι → Ω → ℝ)
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ι → Ω → ℝ :=
  (hX.doob_meyer hX_cadlag).choose

/-- The predictable part of the Doob-Meyer decomposition of the local submartingale. -/
noncomputable
def predictablePart (X : ι → Ω → ℝ)
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ι → Ω → ℝ :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose

lemma martingalePart_add_predictablePart
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    X = hX.martingalePart X hX_cadlag + hX.predictablePart X hX_cadlag :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.1

lemma isLocalMartingale_martingalePart
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale (hX.martingalePart X hX_cadlag) 𝓕 P :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.2.1

lemma cadlag_martingalePart (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∀ ω, IsCadlag (hX.martingalePart X hX_cadlag · ω) :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.2.2.1

lemma isStronglyPredictable_predictablePart
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyPredictable 𝓕 (hX.predictablePart X hX_cadlag) :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.2.2.2.1

lemma cadlag_predictablePart (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∀ ω, IsCadlag (hX.predictablePart X hX_cadlag · ω) :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.2.2.2.2.1

lemma hasLocallyIntegrableSup_predictablePart
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    HasLocallyIntegrableSup (hX.predictablePart X hX_cadlag) 𝓕 P :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.2.2.2.2.2.1

lemma monotone_predictablePart (hX : IsLocalSubmartingale X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∀ ω, Monotone (hX.predictablePart X hX_cadlag · ω) :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.2.2.2.2.2.2.1

lemma predictablePart_bot (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    hX.predictablePart X hX_cadlag ⊥ = 0 :=
  (hX.doob_meyer hX_cadlag).choose_spec.choose_spec.2.2.2.2.2.2.2

end IsLocalSubmartingale

end ProbabilityTheory
