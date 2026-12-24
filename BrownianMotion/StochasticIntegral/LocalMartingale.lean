/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Robert Martin
-/
module

public import BrownianMotion.Auxiliary.IsStoppingTime
public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.Locally
public import BrownianMotion.StochasticIntegral.OptionalSampling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Local (sub)martingales

-/

@[expose] public section

open MeasureTheory Filter TopologicalSpace Function
open scoped ENNReal Topology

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

/-- An adapted local martingale that is bounded up to every time `T`, uniformly in `ω`, is a
martingale. -/
lemma IsLocalMartingale.martingale_of_forall_norm_le [CompleteSpace E] [IsFiniteMeasure P]
    (hX : IsLocalMartingale X 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hb : ∀ T, ∃ C, ∀ t ≤ T, ∀ ω, ‖X t ω‖ ≤ C) : Martingale X 𝓕 P := by
  obtain ⟨τ, hτ, hloc⟩ := hX
  set Y : ℕ → ι → Ω → E := fun n ↦ stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator (X t)) (τ n)
  have hY n : Martingale (Y n) 𝓕 P := (hloc n).1
  have hlim (t : ι) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (X t ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
    simp [Y, stoppedProcess_eq_of_le hn.le, bot_le.trans_lt hn]
  have hint (t : ι) : Integrable (X t) P :=
    let ⟨C, hC⟩ := hb t
    (integrable_const C).mono' ((hXa t).mono (𝓕.le t)).aestronglyMeasurable
      (.of_forall (hC t le_rfl))
  refine ⟨hXa, fun i j hij ↦ EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) (hint j)
    (fun _ _ _ ↦ (hint i).integrableOn) (fun s hs _ ↦ ?_) (hXa i).aestronglyMeasurable
  have hconv (t : ι) : Tendsto (fun n ↦ ∫ ω in s, Y n t ω ∂P) atTop (𝓝 (∫ ω in s, X t ω ∂P)) := by
    obtain ⟨C, hC⟩ := hb t
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ ((hY n).integrable t).aestronglyMeasurable.restrict) (integrable_const C)
      (fun n ↦ .of_forall fun ω ↦ ?_) (ae_restrict_of_ae (hlim t))
    exact (norm_indicator_le_norm_self _ _).trans
      (hC _ (WithTop.untopA_le (min_le_left _ _)) ω)
  exact tendsto_nhds_unique (by simpa only [(hY _).setIntegral_eq hij hs] using hconv i) (hconv j)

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

/-- Càdlàg submartingales are a stable class. -/
lemma isStable_submartingale [LE E] :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ Submartingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) := by
  sorry

end ProbabilityTheory
