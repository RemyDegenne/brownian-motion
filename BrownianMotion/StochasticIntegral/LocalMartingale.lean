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
  obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hM
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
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
  · obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 hM
    refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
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

variable [IsFiniteMeasure P] [Approximable 𝓕 P]

/-- A right-continuous martingale stopped at a stopping time `τ` and multiplied by `1_{τ > ⊥}` is a
martingale. -/
lemma _root_.MeasureTheory.Martingale.stoppedProcess_indicator [CompleteSpace E]
    (hX : Martingale X 𝓕 P) (hC : ∀ ω, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (stopIndicator τ X) 𝓕 P :=
  (hX.indicator (hτ.measurableSet_gt _)).stoppedProcess
    (fun ω ↦ rightContinuous_indicator hC _ ω) hτ

/-- Càdlàg martingales are a stable class. -/
lemma isStable_martingale [CompleteSpace E] :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ Martingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) :=
  fun X ⟨hX, hC⟩ τ hτ ↦ ⟨hX.stoppedProcess_indicator (fun ω ↦ (hC ω).isRightContinuous) hτ,
    isStable_isCadlag X hC τ hτ⟩

/-- A right-continuous real submartingale stopped at a stopping time `τ` and multiplied by
`1_{τ > ⊥}` is a submartingale. -/
lemma _root_.MeasureTheory.Submartingale.stoppedProcess_indicator {X : ι → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hC : ∀ ω, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Submartingale (stopIndicator τ X) 𝓕 P :=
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

namespace ProbabilityTheory

section ConstProcess

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- The bounded process `1_{‖f‖ ≤ n} f`, for an `𝓕 ⊥`-measurable `f`, is integrable. -/
lemma integrable_indicator_norm_le [NormedAddCommGroup E] [IsFiniteMeasure P] {f : Ω → E}
    (hf : StronglyMeasurable[𝓕 ⊥] f) (n : ℕ) :
    Integrable ({ω | ‖f ω‖ ≤ n}.indicator f) P := by
  have hS : MeasurableSet[𝓕 ⊥] {ω | ‖f ω‖ ≤ n} :=
    measurableSet_le hf.norm.measurable measurable_const
  refine Integrable.of_bound ((hf.indicator hS).mono (𝓕.le ⊥)).aestronglyMeasurable n
    (ae_of_all _ fun ω ↦ ?_)
  by_cases h : ‖f ω‖ ≤ n
  · simpa [Set.indicator_of_mem (show ω ∈ {ω | ‖f ω‖ ≤ n} from h)] using h
  · simp [Set.indicator_of_notMem (show ω ∉ {ω | ‖f ω‖ ≤ n} from h)]

/-- A process constant in time, whose value is `𝓕 ⊥`-measurable, is a local martingale. -/
lemma isLocalMartingale_const_of_stronglyMeasurable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure P] {f : Ω → E} (hf : StronglyMeasurable[𝓕 ⊥] f) :
    IsLocalMartingale (fun _ ↦ f) 𝓕 P := by
  refine locally_const_of_stronglyMeasurable hf fun n ↦
    ⟨martingale_const_fun 𝓕 P (hf.indicator ?_) (integrable_indicator_norm_le hf n),
      fun _ ↦ IsCadlag.const⟩
  exact measurableSet_le hf.norm.measurable measurable_const

end ConstProcess

end ProbabilityTheory

namespace ProbabilityTheory

section ContinuousLinearMap

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : ι → Ω → E}

/-- The image of a local martingale by a continuous linear map is a local martingale. -/
lemma IsLocalMartingale.continuousLinearMap_comp [CompleteSpace E] [CompleteSpace F]
    (hM : IsLocalMartingale M 𝓕 P) (L : E →L[ℝ] F) :
    IsLocalMartingale (fun t ω ↦ L (M t ω)) 𝓕 P := by
  refine locally_iff_stopIndicator.2 ⟨hM.localSeq, hM.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  rw [stopIndicator_comp (map_zero L)]
  have hX := hM.stopIndicator_localSeq n
  exact ⟨hX.1.continuousLinearMap_comp L, fun ω ↦ (hX.2 ω).continuous_comp L.continuous⟩

end ContinuousLinearMap

end ProbabilityTheory

namespace ProbabilityTheory

section Congr

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M N : ι → Ω → E}

/-- An adapted process with càdlàg paths which is indistinguishable from a local martingale is a
local martingale. -/
lemma IsLocalMartingale.congr [CompleteSpace E] (hM : IsLocalMartingale M 𝓕 P)
    (hN : StronglyAdapted 𝓕 N) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hMN : ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω) :
    IsLocalMartingale N 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hM
  refine ⟨τ, hτ, fun n ↦ ⟨?_, isCadlag_stopIndicator hN_cadlag (hτ.isStoppingTime n)⟩⟩
  refine (h n).1.congr_ae (stronglyAdapted_stopIndicator hN
    (fun ω ↦ (hN_cadlag ω).isRightContinuous) (hτ.isStoppingTime n)) fun t ↦ ?_
  filter_upwards [hMN] with ω hω
  exact stopIndicator_apply_congr rfl fun s _ ↦ hω s

end Congr

end ProbabilityTheory

namespace ProbabilityTheory

section StopIndicator

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure P]
  [Approximable 𝓕 P] {M : ι → Ω → F} {τ : Ω → WithTop ι}

/-- A local martingale stopped at a stopping time `τ` and multiplied by `1_{τ > ⊥}` is a local
martingale. -/
lemma IsLocalMartingale.stopIndicator (hM : IsLocalMartingale M 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalMartingale (stopIndicator τ M) 𝓕 P :=
  isStable_martingale.locally M hM τ hτ

end StopIndicator

end ProbabilityTheory
