/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.IsStoppingTime
public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.Locally
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-! # Local (sub)martingales

-/

@[expose] public section

open MeasureTheory Filter TopologicalSpace Function
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

/-- A stochastic process is a local martingale if it satisfies the martingale property locally. -/
def IsLocalMartingale (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) :
    Prop :=
  Locally (fun X ↦ Martingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) 𝓕 X P

/-- A stochastic process is a local submartingale if it satisfies the submartingale property
locally. -/
def IsLocalSubmartingale [LE E] (X : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop :=
  Locally (fun X ↦ Submartingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) 𝓕 X P

lemma Martingale.IsLocalMartingale (hX : Martingale X 𝓕 P) (hC : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale X 𝓕 P :=
  .of_prop ⟨hX, hC⟩

lemma Submartingale.IsLocalSubmartingale [LE E]
    (hX : Submartingale X 𝓕 P) (hC : ∀ ω, IsCadlag (X · ω)) :
    IsLocalSubmartingale X 𝓕 P :=
  .of_prop ⟨hX, hC⟩

/-- A local martingale minus its initial value is a local martingale. -/
lemma IsLocalMartingale.sub_bot [CompleteSpace E] [IsFiniteMeasure P] {M : ι → Ω → E}
    (hM : IsLocalMartingale M 𝓕 P) :
    IsLocalMartingale (M - fun _ ↦ M ⊥) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hM
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator]
  rw [stopIndicator_sub, stopIndicator_const_bot]
  have h1 : Martingale (stopIndicator (τ n) M) 𝓕 P := (h n).1
  exact ⟨h1.sub (martingale_const_fun 𝓕 P (h1.stronglyAdapted ⊥) (h1.integrable ⊥)),
    fun ω ↦ ((h n).2 ω).sub IsCadlag.const⟩

/-- For a complete filtration, a local martingale with values in a separable Banach space is
indistinguishable from an adapted càdlàg process, which is a local martingale. -/
lemma IsLocalMartingale.exists_modification [CompleteSpace E] [SecondCountableTopology E]
    [𝓕.IsComplete P] {M : ι → Ω → E} (hM : IsLocalMartingale M 𝓕 P) :
    ∃ N : ι → Ω → E, StronglyAdapted 𝓕 N ∧ (∀ ω, IsCadlag (N · ω)) ∧
      IsLocalMartingale N 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  have hMa : StronglyAdapted 𝓕 M :=
    stronglyAdapted_of_locally (hM.mono fun _ h ↦ h.1.stronglyAdapted)
  have hc : ∀ᵐ ω ∂P, IsCadlag (M · ω) := (hM.mono fun _ h ↦ h.2).isCadlag
  have hG : MeasurableSet[𝓕 ⊥] {ω | IsCadlag (M · ω)} :=
    Filtration.IsComplete.measurableSet_of_ae hc ⊥
  refine ⟨fun t ↦ {ω | IsCadlag (M · ω)}.indicator (M t), hMa.indicator_of_bot hG,
    fun ω ↦ ?_, ?_, ?_⟩
  · by_cases hω : IsCadlag (M · ω)
    · simpa [Set.indicator_of_mem (show ω ∈ {ω | IsCadlag (M · ω)} from hω)] using hω
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω | IsCadlag (M · ω)} from hω)]
      exact IsCadlag.const
  · obtain ⟨τ, hτ, h⟩ := hM
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    simp only [stoppedProcess_indicator_eq_stopIndicator]
    rw [stopIndicator_indicator]
    exact ⟨(h n).1.indicator hG, isCadlag_indicator (h n).2 _⟩
  · filter_upwards [hc] with ω hω t
    exact (Set.indicator_of_mem (show ω ∈ {ω | IsCadlag (M · ω)} from hω) _).symm

variable [SecondCountableTopology ι]

lemma IsLocalMartingale.locally_isStronglyProgressive [MeasurableSpace ι] [BorelSpace ι]
    (hX : IsLocalMartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ ⟨hX, hC⟩ ↦ hX.stronglyAdapted.isStronglyProgressive_of_rightContinuous
    (fun ω ↦ (hC ω).isRightContinuous)) hX

lemma IsLocalSubmartingale.locally_isStronglyProgressive [MeasurableSpace ι] [BorelSpace ι] [LE E]
    (hX : IsLocalSubmartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ ⟨hX, hC⟩ ↦ hX.stronglyAdapted.isStronglyProgressive_of_rightContinuous
    (fun ω ↦ (hC ω).isRightContinuous)) hX

variable [PseudoMetrizableSpace ι]

omit [NormedSpace ℝ E] in
lemma _root_.MeasureTheory.StronglyAdapted.stoppedProcess_indicator
    (hX : StronglyAdapted 𝓕 X) (hC : ∀ ω, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) := by
  borelize ι
  exact (isStable_isStronglyProgressive X (hX.isStronglyProgressive_of_rightContinuous hC)
    τ hτ).stronglyAdapted

omit [NormedSpace ℝ E] in
lemma stronglyAdapted_stopIndicator (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stopIndicator τ X) :=
  hX.stoppedProcess_indicator hXc hτ

variable [IsFiniteMeasure P] [Approximable 𝓕 P]

lemma _root_.MeasureTheory.Martingale.stoppedProcess_indicator [CompleteSpace E]
    (hX : Martingale X 𝓕 P) (hC : ∀ ω, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) 𝓕 P :=
  (hX.indicator (hτ.measurableSet_gt _)).stoppedProcess
    (fun ω ↦ rightContinuous_indicator hC _ ω) hτ

/-- Càdlàg martingales are a stable class. -/
lemma isStable_martingale [CompleteSpace E] :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ Martingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) :=
  fun X ⟨hX, hC⟩ τ hτ ↦ ⟨hX.stoppedProcess_indicator (fun ω ↦ (hC ω).isRightContinuous) hτ,
    isStable_isCadlag X hC τ hτ⟩

lemma _root_.MeasureTheory.Submartingale.stoppedProcess_indicator {X : ι → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hC : ∀ ω, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Submartingale (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) 𝓕 P :=
  (hX.indicator (hτ.measurableSet_gt _)).stoppedProcess_of_approximable
    (fun ω ↦ rightContinuous_indicator hC _ ω) hτ

/-- Càdlàg real submartingales are a stable class.

This does not extend to submartingales with values in a general ordered Banach space: the stopped
process may fail to be integrable. -/
lemma isStable_submartingale :
    IsStable 𝓕 (fun (X : ι → Ω → ℝ) ↦ Submartingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) :=
  fun X ⟨hX, hC⟩ τ hτ ↦ ⟨hX.stoppedProcess_indicator (fun ω ↦ (hC ω).isRightContinuous) hτ,
    isStable_isCadlag X hC τ hτ⟩

end ProbabilityTheory
