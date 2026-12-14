/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/
module

public import BrownianMotion.Auxiliary.Adapted
public import BrownianMotion.StochasticIntegral.Cadlag
public import BrownianMotion.StochasticIntegral.LocalizingSequence

/-! # Local properties of processes

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory

namespace Filtration.IsComplete

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [PartialOrder ι]
  {𝓕 : Filtration ι mΩ}

/-- For a complete filtration, a set of full measure is in `𝓕 i`. -/
lemma measurableSet_of_ae [𝓕.IsComplete P] {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G) (i : ι) :
    MeasurableSet[𝓕 i] G :=
  (Filtration.IsComplete.measurableSet_of_null (ae_iff.1 hG) i).of_compl

/-- For a complete filtration, a function almost surely equal to a `𝓕 t`-measurable function with
values in a separable pseudo-metrizable space is `𝓕 t`-measurable. -/
lemma stronglyMeasurable_of_ae_eq [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [𝓕.IsComplete P] {t : ι} {f g : Ω → E}
    (hf : StronglyMeasurable[𝓕 t] f) (hfg : f =ᵐ[P] g) : StronglyMeasurable[𝓕 t] g := by
  borelize E
  have hfg' : f =ᵐ[P.trim (𝓕.le t)] g := by
    rw [EventuallyEq, ae_iff] at hfg ⊢
    rw [trim_measurableSet_eq _ (Filtration.IsComplete.measurableSet_of_null hfg t)]
    exact hfg
  exact (@Measurable.congr_ae Ω E (𝓕 t) _ _ _ f g hf.measurable hfg').stronglyMeasurable

variable [OrderBot ι]

/-- An adapted process multiplied by the indicator of a set in `𝓕 ⊥` is adapted. -/
lemma _root_.MeasureTheory.StronglyAdapted.indicator_of_bot [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X) {G : Set Ω} (hG : MeasurableSet[𝓕 ⊥] G) :
    StronglyAdapted 𝓕 fun t ↦ G.indicator (X t) :=
  fun t ↦ (hX t).indicator (𝓕.mono bot_le _ hG)

end Filtration.IsComplete

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [Zero E] [TopologicalSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

lemma locally_and_of_isStable (hp : IsStable 𝓕 p) (hpX : p X) (hqX : Locally q 𝓕 X P) :
    Locally (fun Y ↦ p Y ∧ q Y) 𝓕 X P := by
  refine ⟨hqX.localSeq, hqX.isLocalizingSequence_localSeq,
    fun n ↦ ⟨?_, hqX.stoppedProcess_localSeq n⟩⟩
  convert hp _ hpX _ <| hqX.isLocalizingSequence_localSeq.isStoppingTime n using 1

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] [NoMaxOrder ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end ConditionallyCompleteLinearOrderBot

section cadlag

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

open Classical in
/-- If the filtration satisfies the usual conditions, then a property of the paths of a process
that holds almost surely holds locally. -/
lemma locally_of_ae [𝓕.IsComplete P] {p : (ι → E) → Prop} (hpX : ∀ᵐ ω ∂P, p (X · ω))
    (hp₀ : p (0 : ι → E)) :
    Locally (fun X ↦ ∀ ω, p (X · ω)) 𝓕 X P := by
  refine ⟨_, isLocalizingSequence_localizingSequenceOfProp hpX, fun _ ω ↦ ?_⟩
  by_cases hω : p (X · ω)
  · convert hω using 2
    rw [stoppedProcess_eq_of_le, Set.indicator_of_mem]
    · simp [LocalizingSequenceOfProp, ite_eq_left hω]
    · simp [LocalizingSequenceOfProp, ite_eq_left hω]
  · convert hp₀ using 2
    rw [stoppedProcess_eq_of_ge, Set.indicator_of_notMem]
    · rfl
    · simp [LocalizingSequenceOfProp, ite_eq_right hω]
    · simp [LocalizingSequenceOfProp, ite_eq_right hω]

section TopologicalSpace

lemma Locally.ae (p : (ι → E) → ι → Prop)
    (hp_congr : ∀ X Y i, (∃ k, i < k ∧ ∀ j < k, X j = Y j) → (p X i ↔ p Y i))
    (hX : Locally (fun X ↦ ∀ ω i, p (X · ω) i) 𝓕 X P) :
    ∀ᵐ ω ∂P, ∀ i, p (X · ω) i := by
  obtain ⟨τ, hτ⟩ := hX
  filter_upwards [hτ.1.tendsto_top] with ω hω i
  simp only [tendsto_atTop_nhds] at hω
  obtain ⟨N, hN⟩ := hω (Set.Ioi i) (by simp) isOpen_Ioi
  have hNi := hN N (le_refl N)
  have hτ_ne_bot : τ N ω ≠ ⊥ := by
    intro h_eq
    simp [h_eq] at hNi
  have h := hτ.2 N ω i
  by_cases hτ_top : τ N ω = ⊤
  · simpa [stoppedProcess, hτ_top] using h
  simp only [stoppedProcess, Set.mem_ofPred_eq, Ne.bot_lt hτ_ne_bot, Set.indicator_of_mem] at h
  refine (hp_congr _ _ i ?_).mp h
  simp only [Set.mem_Ioi] at hNi
  have hNi' : i < (τ N ω).untopA := by rwa [WithTop.lt_untopA_iff hτ_top]
  refine ⟨(τ N ω).untopA, hNi', fun j hj ↦ ?_⟩
  rw [min_eq_left]
  · simp
  · rw [WithTop.lt_untopA_iff hτ_top] at hj
    exact hj.le

/-- A property of almost all paths which holds locally holds, if the property at time `i` depends
only on the path before some time `k > i`. This is the version of `Locally.ae` for a property of
almost all paths, instead of all paths. -/
lemma Locally.ae_of_ae (p : (ι → E) → ι → Prop)
    (hp_congr : ∀ X Y i, (∃ k, i < k ∧ ∀ j < k, X j = Y j) → (p X i ↔ p Y i))
    (hX : Locally (fun Y ↦ ∀ᵐ ω ∂P, ∀ i, p (Y · ω) i) 𝓕 X P) :
    ∀ᵐ ω ∂P, ∀ i, p (X · ω) i := by
  obtain ⟨τ, hτ, h⟩ := hX
  filter_upwards [hτ.tendsto_top, ae_all_iff.2 h] with ω hω h i
  obtain ⟨n, hn⟩ := (hω.eventually (lt_mem_nhds (WithTop.coe_lt_top i))).exists
  have hpn : p (stopIndicator (τ n) X · ω) i := h n i
  by_cases hτ_top : τ n ω = ⊤
  · have h_eq : (stopIndicator (τ n) X · ω) = (X · ω) :=
      funext fun t ↦ stopIndicator_apply_of_lt (by simp [hτ_top])
    rwa [h_eq] at hpn
  · refine (hp_congr _ _ i ⟨(τ n ω).untop hτ_top, ?_, fun j hj ↦ ?_⟩).1 hpn
    · rwa [WithTop.lt_untop_iff]
    · exact stopIndicator_apply_of_lt ((WithTop.lt_untop_iff hτ_top).1 hj)

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma isStable_pathwise (p : (ι → E) → ι → Prop)
    (hp_zero : ∀ i, p 0 i) (hp_stop : ∀ X a, (∀ i, p X i) → ∀ i, a ≤ i → p (fun x ↦ X (min x a)) i)
    (hp_congr : ∀ X Y i, (∃ k, i < k ∧ ∀ j < k, X j = Y j) → (p X i ↔ p Y i)) :
    IsStable 𝓕 (fun X ↦ ∀ ω i, p (X · ω) i) := by
  intro X hX τ hτ ω i
  by_cases hτ_bot : τ ω = ⊥
  · simp only [stoppedProcess, hτ_bot, bot_le, inf_of_le_right, Set.mem_ofPred_eq,
      lt_self_iff_false, not_false_eq_true, Set.indicator_of_notMem]
    exact hp_zero i
  simp only [stoppedProcess, Set.mem_ofPred_eq, Ne.bot_lt hτ_bot, Set.indicator_of_mem]
  specialize hX ω
  by_cases hτ_top : τ ω = ⊤
  · simpa [hτ_top] using hX i
  rcases lt_or_ge i (τ ω).untopA with hlt | hge
  · refine (hp_congr _ _ i ?_).mp (hX i)
    refine ⟨(τ ω).untopA, hlt, fun j hj ↦ ?_⟩
    rw [min_eq_left]
    · simp
    · rw [WithTop.lt_untopA_iff hτ_top] at hj
      exact hj.le
  · convert hp_stop (X · ω) (τ ω).untopA hX i hge with j
    rcases le_total j (τ ω).untopA with h | h
    · rw [min_eq_left h, min_eq_left]
      · simp
      · rwa [WithTop.le_untopA_iff hτ_top] at h
    · rw [min_eq_right h, min_eq_right]
      rwa [WithTop.untopA_le_iff hτ_top] at h

lemma locally_iff_ae [𝓕.IsComplete P] (p : (ι → E) → ι → Prop) (hp_zero : ∀ i, p 0 i)
    (hp_congr : ∀ X Y i, (∃ k, i < k ∧ ∀ j < k, X j = Y j) → (p X i ↔ p Y i)) :
    Locally (fun X ↦ ∀ ω i, p (X · ω) i) 𝓕 X P ↔ ∀ᵐ ω ∂P, ∀ i, p (X · ω) i :=
  ⟨fun h ↦ h.ae p hp_congr, fun h ↦ locally_of_ae (p := fun X ↦ ∀ i, p X i) h hp_zero⟩

variable [TopologicalSpace E]

lemma Locally.rightContinuous
    (hX : Locally (fun X ↦ ∀ ω, IsRightContinuous (X · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, IsRightContinuous (X · ω) := by
  refine Locally.ae (fun X i ↦ ContinuousWithinAt X (Set.Ioi i) i) (fun X Y i hXY ↦ ?_) hX
  refine EventuallyEq.congr_continuousWithinAt ?_ ?_
  · rw [eventuallyEq_nhdsWithin_iff]
    obtain ⟨k, hik, hk⟩ := hXY
    filter_upwards [eventually_lt_nhds hik] with j hjk _
    exact hk j hjk
  · obtain ⟨k, hik, hk⟩ := hXY
    exact hk i hik

lemma Locally.left_limit
    (hX : Locally (fun X ↦ ∀ ω, ∀ x, ∃ l, Tendsto (X · ω) (𝓝[<] x) (𝓝 l)) 𝓕 X P) :
    ∀ᵐ ω ∂P, ∀ x, ∃ l, Tendsto (X · ω) (𝓝[<] x) (𝓝 l) := by
  refine Locally.ae (fun X i ↦ ∃ l, Tendsto X (𝓝[<] i) (𝓝 l)) (fun X Y i hXY ↦ ?_) hX
  have h_eq : X =ᶠ[𝓝[<] i] Y := by
    rw [eventuallyEq_nhdsWithin_iff]
    obtain ⟨k, hik, hk⟩ := hXY
    filter_upwards [eventually_lt_nhds hik] with j hjk _
    exact hk j hjk
  constructor <;> rintro ⟨l, hl⟩ <;> refine ⟨l, hl.congr' ?_⟩
  · exact h_eq
  · exact h_eq.symm

lemma Locally.isCadlag
    (hX : Locally (fun X ↦ ∀ ω, IsCadlag (X · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) := by
  filter_upwards [(hX.mono <| fun X h ω ↦ (h ω).isRightContinuous).rightContinuous,
    (hX.mono <| fun X h ω ↦ (h ω).tendsto_nhdsLT).left_limit] with _ hω₁ hω₂ using ⟨hω₁, hω₂⟩

lemma Locally.continuous (hX : Locally (fun X ↦ ∀ ω, Continuous (X · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, Continuous (X · ω) := by
  simp_rw [continuous_iff_continuousAt] at hX ⊢
  refine Locally.ae (fun X i ↦ ContinuousAt X i) (fun X Y i hXY ↦ ?_) hX
  rw [continuousAt_congr]
  obtain ⟨k, hik, hk⟩ := hXY
  filter_upwards [eventually_lt_nhds hik] with j hjk
  exact hk j hjk

/-- The processes with right-continuous paths are a stable class. -/
lemma isStable_rightContinuous :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, IsRightContinuous (X · ω)) := by
  refine isStable_pathwise (fun X i ↦ ContinuousWithinAt X (Set.Ioi i) i) (fun _ ↦ by fun_prop)
    ?_ ?_
  · intro X a hX i hai
    specialize hX i
    have h_eq : (fun x ↦ X (min x a)) =ᶠ[𝓝[>] i] fun _ ↦ X a := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [] with j hji
      rw [min_eq_right]
      grind
    refine (EventuallyEq.congr_continuousWithinAt h_eq ?_).mpr ?_
    · simp [hai]
    · fun_prop
  · intro X Y i hXY
    refine EventuallyEq.congr_continuousWithinAt ?_ ?_
    · rw [eventuallyEq_nhdsWithin_iff]
      obtain ⟨k, hik, hk⟩ := hXY
      filter_upwards [eventually_lt_nhds hik] with j hjk _
      exact hk j hjk
    · obtain ⟨k, hik, hk⟩ := hXY
      exact hk i hik

/-- The processes with left limits are a stable class. -/
lemma isStable_left_limit :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, ∀ x, ∃ l, Tendsto (X · ω) (𝓝[<] x) (𝓝 l)) := by
  refine isStable_pathwise (fun X i ↦ ∃ l, Tendsto X (𝓝[<] i) (𝓝 l)) (fun i ↦ ?_) ?_ ?_
  · exact ⟨0, tendsto_const_nhds⟩
  · intro X a hX i hai
    cases lt_or_eq_of_le hai with
    | inl hai =>
      refine ⟨X a, ?_⟩
      have h_eq : (fun x ↦ X (min x a)) =ᶠ[𝓝[<] i] fun _ ↦ X a := by
        rw [eventuallyEq_nhdsWithin_iff]
        filter_upwards [eventually_gt_nhds hai] with j haj
        rw [min_eq_right haj.le]
        grind
      rw [tendsto_congr' h_eq]
      exact tendsto_const_nhds
    | inr hai =>
      simp only [hai]
      obtain ⟨l, hl⟩ := hX i
      refine ⟨l, hl.congr' ?_⟩
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [] with j hji
      rw [min_eq_left]
      grind
  · intro X Y i hXY
    have h_eq : X =ᶠ[𝓝[<] i] Y := by
      rw [eventuallyEq_nhdsWithin_iff]
      obtain ⟨k, hik, hk⟩ := hXY
      filter_upwards [eventually_lt_nhds hik] with j hjk _
      exact hk j hjk
    constructor <;> rintro ⟨l, hl⟩ <;> refine ⟨l, hl.congr' ?_⟩
    · exact h_eq
    · exact h_eq.symm

/-- The càdlàg processes are a stable class. -/
lemma isStable_isCadlag :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, IsCadlag (X · ω)) :=
  fun X hX τ hτ ω ↦
    ⟨isStable_rightContinuous X (fun ω' ↦ (hX ω').isRightContinuous) τ hτ ω,
      isStable_left_limit X (fun ω' ↦ (hX ω').tendsto_nhdsLT) τ hτ ω⟩

lemma isStable_continuous :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, Continuous (X · ω)) := by
  simp_rw [continuous_iff_continuousAt]
  refine isStable_pathwise (fun X i ↦ ContinuousAt X i) (fun _ ↦ by fun_prop) ?_ ?_
  · intro X a hX i hai
    cases lt_or_eq_of_le hai with
    | inl hai =>
      have h_eq : (fun x ↦ X (min x a)) =ᶠ[𝓝 i] fun _ ↦ X a := by
        filter_upwards [eventually_gt_nhds hai] with j haj
        rw [min_eq_right haj.le]
      rw [continuousAt_congr h_eq]
      fun_prop
    | inr hai =>
      simp only [hai]
      specialize hX i
      rw [continuousAt_iff_continuous_left'_right'] at hX ⊢
      replace hX := hX.1
      constructor
      · refine (continuousWithinAt_congr ?_ (by simp)).mpr hX
        grind
      · have h_eq : (fun x ↦ X (min x i)) =ᶠ[𝓝[>] i] fun _ ↦ X i := by
          rw [eventuallyEq_nhdsWithin_iff]
          filter_upwards [] with j hij
          grind
        exact ContinuousWithinAt.congr_of_eventuallyEq (by fun_prop) h_eq (by simp)
  · intro X Y i hXY
    rw [continuousAt_congr]
    obtain ⟨k, hik, hk⟩ := hXY
    filter_upwards [eventually_lt_nhds hik] with j hjk
    exact hk j hjk

variable [𝓕.IsComplete P]

lemma locally_rightContinuous_iff :
    Locally (fun X ↦ ∀ ω, IsRightContinuous (X · ω)) 𝓕 X P ↔
      ∀ᵐ ω ∂P, IsRightContinuous (X · ω) :=
  ⟨fun h ↦ h.rightContinuous, fun h ↦ locally_of_ae h <| fun _ ↦ continuousWithinAt_const⟩

lemma locally_left_limit_iff :
    Locally (fun X ↦ ∀ ω, ∀ x, ∃ l, Tendsto (X · ω) (𝓝[<] x) (𝓝 l)) 𝓕 X P ↔
      ∀ᵐ ω ∂P, ∀ x, ∃ l, Tendsto (X · ω) (𝓝[<] x) (𝓝 l) :=
  ⟨fun h ↦ h.left_limit, fun h ↦ locally_of_ae
    (p := fun f ↦ ∀ x, ∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) h <| fun _ ↦ ⟨0, tendsto_const_nhds⟩⟩

lemma locally_isCadlag_iff :
    Locally (fun X ↦ ∀ ω, IsCadlag (X · ω)) 𝓕 X P ↔ ∀ᵐ ω ∂P, IsCadlag (X · ω) :=
  ⟨fun h ↦ h.isCadlag, fun h ↦ locally_of_ae h
    ⟨fun _ ↦ continuousWithinAt_const, fun _ ↦ ⟨0, tendsto_const_nhds⟩⟩⟩

lemma locally_continuous_iff :
    Locally (fun X ↦ ∀ ω, Continuous (X · ω)) 𝓕 X P ↔ ∀ᵐ ω ∂P, Continuous (X · ω) := by
  refine ⟨fun h ↦ h.continuous, fun h ↦ ?_⟩
  simp_rw [continuous_iff_continuousAt] at h ⊢
  exact locally_of_ae (p := fun f ↦ ∀ i, ContinuousAt f i) h (fun _ ↦ continuousAt_const)

end TopologicalSpace

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E]
  [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

lemma locally_isCadlag_iff_locally_ae :
    Locally (fun X ↦ ∀ ω, IsCadlag (X · ω)) 𝓕 X P
    ↔ Locally (fun X ↦ ∀ᵐ ω ∂P, IsCadlag (X · ω)) 𝓕 X P := by
  simp_rw [← locally_isCadlag_iff (𝓕 := 𝓕) (P := P), isStable_isCadlag.locally_locally_iff']

end ConditionallyCompleteLinearOrderBot

end cadlag

section ProgMeasurable

open Function

variable [LinearOrder ι] [TopologicalSpace E] [Zero E] {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

lemma rightContinuous_indicator [TopologicalSpace ι]
    (hC : ∀ ω, IsRightContinuous (X · ω)) (s : Set Ω) (ω : Ω) :
    IsRightContinuous fun t ↦ s.indicator (X t) ω := by
  by_cases hω : ω ∈ s
  · simpa [Set.indicator_of_mem hω] using hC ω
  · simp [Set.indicator_of_notMem hω]

lemma stronglyAdapted_indicator [OrderBot ι]
    (hX : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 fun i ↦ {ω | ⊥ < τ ω}.indicator (X i) :=
  fun i ↦ (hX i).indicator <| 𝓕.mono bot_le _ <| hτ.measurableSet_gt _

lemma isStronglyProgressive_indicator [OrderBot ι] [MeasurableSpace ι]
    (hX : IsStronglyProgressive 𝓕 X) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyProgressive 𝓕 fun i ↦ {ω | ⊥ < τ ω}.indicator (X i) := by
  refine fun i ↦ StronglyMeasurable.indicator (s := {p : Set.Iic i × Ω | ⊥ < τ p.2}) (hX i) ?_
  exact MeasurableSet.preimage (𝓕.mono bot_le _ <| hτ.measurableSet_gt _) measurable_snd

variable [TopologicalSpace ι] [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  [OrderBot ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι]

/-- The class of strongly progressive processes is stable. -/
lemma isStable_isStronglyProgressive : IsStable 𝓕 (IsStronglyProgressive 𝓕 (β := E) ·) :=
  fun _ hX _ hτ ↦ (isStronglyProgressive_indicator hX hτ).stoppedProcess hτ

end ProgMeasurable

section StronglyAdaptedStop

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [TopologicalSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E] [Zero E] {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

/-- An adapted process with right-continuous paths gives an adapted process `1_{τ > ⊥} X^τ`. -/
lemma stronglyAdapted_stopIndicator (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stopIndicator τ X) := by
  borelize ι
  exact (isStable_isStronglyProgressive X (hX.isStronglyProgressive_of_rightContinuous hXc)
    τ hτ).stronglyAdapted

end StronglyAdaptedStop

section StopIndicator

/-! ### Stopped processes, separation and gluing -/

variable [LinearOrder ι]

section Indicator

variable [TopologicalSpace ι]

/-- A càdlàg process multiplied by the indicator of a set is càdlàg. -/
lemma isCadlag_indicator [TopologicalSpace E] [Zero E] {X : ι → Ω → E}
    (hXc : ∀ ω, IsCadlag (X · ω)) (G : Set Ω) (ω : Ω) : IsCadlag (fun t ↦ G.indicator (X t) ω) := by
  by_cases hω : ω ∈ G
  · simpa [hω] using hXc ω
  · simp only [hω, not_false_eq_true, Set.indicator_of_notMem]
    exact IsCadlag.const

end Indicator

variable [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- The class of strongly predictable processes is stable. -/
lemma isStable_isStronglyPredictable [TopologicalSpace E] [Zero E] :
    IsStable 𝓕 (IsStronglyPredictable 𝓕 (E := E) ·) :=
  fun _ hX _ hτ ↦ (hX.indicator_of_bot (hτ.measurableSet_gt ⊥)).stoppedProcess hτ

variable [TopologicalSpace ι] [OrderTopology ι]

lemma isCadlag_stopIndicator [TopologicalSpace E] [Zero E] {X : ι → Ω → E}
    (hXc : ∀ ω, IsCadlag (X · ω)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (ω : Ω) :
    IsCadlag (stopIndicator τ X · ω) :=
  isStable_isCadlag (𝓕 := 𝓕) X hXc τ hτ ω

/-- For a complete filtration, a process with values in a separable pseudo-metrizable space which
is locally adapted is adapted. -/
lemma stronglyAdapted_of_locally [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [Zero E] [𝓕.IsComplete P] {X : ι → Ω → E}
    (h : Locally (StronglyAdapted 𝓕) 𝓕 X P) : StronglyAdapted 𝓕 X := by
  obtain ⟨τ, hτ, hX⟩ := h
  let G : Set Ω := {ω | Tendsto (τ · ω) atTop (𝓝 ⊤)}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := hτ.tendsto_top
  have hG : MeasurableSet[𝓕 ⊥] G := Filtration.IsComplete.measurableSet_of_ae hG_ae ⊥
  intro t
  refine Filtration.IsComplete.stronglyMeasurable_of_ae_eq (P := P) (f := G.indicator (X t)) ?_ ?_
  · refine stronglyMeasurable_of_tendsto atTop
      (f := fun n ↦ G.indicator (stopIndicator (τ n) X t))
      (fun n ↦ (hX n t).indicator (𝓕.mono bot_le _ hG)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
      exact (stopIndicator_apply_of_lt hn).symm
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  · filter_upwards [hG_ae] with ω hω using Set.indicator_of_mem hω _

/-- A property `p` together with `X ⊥ = 0` almost surely holds locally if and only if `p` holds
locally and `X ⊥ = 0` almost surely. -/
lemma locally_ae_bot_eq_zero_and_iff [Zero E] {p : (ι → Ω → E) → Prop} {X : ι → Ω → E} :
    Locally (fun Y ↦ (∀ᵐ ω ∂P, Y ⊥ ω = 0) ∧ p Y) 𝓕 X P ↔
      (∀ᵐ ω ∂P, X ⊥ ω = 0) ∧ Locally p 𝓕 X P := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, τ, hτ, h⟩ ↦ locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ⟨?_, h n⟩⟩⟩
  · obtain ⟨τ, hτ, h⟩ := locally_iff_stopIndicator.1 h
    refine ⟨?_, τ, hτ, fun n ↦ (h n).2⟩
    filter_upwards [ae_all_iff.2 fun n ↦ (h n).1, hτ.tendsto_top] with ω h1 h2
    obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds (WithTop.coe_lt_top (⊥ : ι)))).exists
    have h1n := h1 n
    rwa [stopIndicator_bot_apply, ite_eq_left (bot_le.trans_lt hn)] at h1n
  · filter_upwards [h0] with ω hω
    rw [stopIndicator_bot_apply, hω, ite_self]

section Gluing

variable {τ : ℕ → Ω → WithTop ι}

/-- Separation: if `1_{τ n > ⊥} X^{τ n}` and `1_{τ n > ⊥} Y^{τ n}` are indistinguishable for all
`n`, along a sequence of times which tends to `⊤` almost surely, then `X` and `Y` are
indistinguishable. -/
lemma indistinguishable_of_stopIndicator [Zero E] (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    {X Y : ι → Ω → E}
    (h : ∀ n, ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) X t ω = stopIndicator (τ n) Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [ae_all_iff.2 h, hτ] with ω hω hω' t
  obtain ⟨n, hn⟩ := (hω'.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  rw [← stopIndicator_apply_of_lt (X := X) hn, hω n t, stopIndicator_apply_of_lt hn]

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- If `1_{τ n > ⊥} (X (n + 1))^{τ n}` is indistinguishable from `X n` for all `n`, along a
sequence of times which is nondecreasing almost surely, then `1_{τ n > ⊥} (X m)^{τ n}` is
indistinguishable from `X n` for all `n ≤ m`. -/
lemma ae_stopIndicator_eq_of_succ [Zero E] (hτ : ∀ᵐ ω ∂P, Monotone (τ · ω))
    {X : ℕ → ι → Ω → E}
    (h_succ : ∀ n, ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (X (n + 1)) t ω = X n t ω) {n m : ℕ}
    (hnm : n ≤ m) :
    ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (X m) t ω = X n t ω := by
  filter_upwards [hτ, ae_all_iff.2 h_succ] with ω hω h t
  -- stopping `X k = 1_{τ k > ⊥} (X (k + 1))^{τ k}` at `τ n ≤ τ k` is stopping `X (k + 1)` at `τ n`
  have h_stop {k : ℕ} (hk : n ≤ k) :
      stopIndicator (τ n) (X k) t ω = stopIndicator (τ n) (X (k + 1)) t ω := by
    rw [stopIndicator_apply_congr rfl fun s _ ↦ (h k s).symm, stopIndicator_stopIndicator]
    exact stopIndicator_apply_congr (inf_of_le_left (hω hk)) fun _ _ ↦ rfl
  induction m, hnm using Nat.le_induction with
  | base => rw [h_stop le_rfl, h n t]
  | succ k hk ih => rw [← h_stop hk, ih]

/-- Gluing, with a description of the glued process: let `τ` be a sequence of times which tends to
`⊤` almost surely, and let `X n` be càdlàg processes such that `1_{τ n > ⊥} (X m)^{τ n}` is
indistinguishable from `X n` for `n ≤ m`. Then there are a set `G ∈ 𝓕 ⊥` and a càdlàg process `Y`
such that
* for `ω ∈ G` and `t : ι`, the path of `Y` agrees with the path of `X n` up to time `t` for all
  `n` large enough, and `Y` vanishes outside `G`; hence `Y` is the pointwise limit of `1_G X n`;
* `1_{τ n > ⊥} Y^{τ n}` is indistinguishable from `X n` for all `n`.

Measurability properties of `Y`, such as adaptedness or predictability, follow from those of the
processes `X n`. -/
lemma exists_eventually_eq_of_compatible [TopologicalSpace E] [Zero E] [𝓕.IsComplete P]
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤)) {X : ℕ → ι → Ω → E}
    (hXc : ∀ n ω, IsCadlag (X n · ω))
    (h_cons : ∀ n m, n ≤ m → ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (X m) t ω = X n t ω) :
    ∃ (Y : ι → Ω → E) (G : Set Ω), MeasurableSet[𝓕 ⊥] G ∧
      (∀ ω ∈ G, ∀ t, ∀ᶠ n in atTop, ∀ s ≤ t, Y s ω = X n s ω) ∧ (∀ ω ∉ G, ∀ t, Y t ω = 0) ∧
      (∀ t ω, Tendsto (fun n ↦ G.indicator (X n t) ω) atTop (𝓝 (Y t ω))) ∧
      (∀ ω, IsCadlag (Y · ω)) ∧ ∀ n, ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) Y t ω = X n t ω := by
  -- the almost sure event on which we glue the processes `X n`
  let G : Set Ω := {ω | Tendsto (τ · ω) atTop (𝓝 ⊤) ∧
    ∀ n m, n ≤ m → ∀ t, stopIndicator (τ n) (X m) t ω = X n t ω}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    have h_cons' : ∀ᵐ ω ∂P, ∀ n m, n ≤ m → ∀ t, stopIndicator (τ n) (X m) t ω = X n t ω := by
      simp only [ae_all_iff, eventually_imp_distrib_left]
      exact h_cons
    filter_upwards [hτ, h_cons'] with ω h₁ h₂ using ⟨h₁, h₂⟩
  have h_ex {ω : Ω} (hω : ω ∈ G) (t : ι) (n : ℕ) : ∃ m, n ≤ m ∧ (t : WithTop ι) < τ m ω :=
    ((eventually_ge_atTop n).and (hω.1.eventually (lt_mem_nhds (WithTop.coe_lt_top t)))).exists
  have h_eq {ω : Ω} (hω : ω ∈ G) {n m : ℕ} (hnm : n ≤ m) {t : ι}
      (ht : (t : WithTop ι) < τ n ω) : X m t ω = X n t ω := by
    rw [← hω.2 n m hnm t, stopIndicator_apply_of_lt ht]
  -- the glued process: `Y t ω = X n t ω` for `ω ∈ G` and any `n` such that `t < τ n ω`
  classical
  let Y : ι → Ω → E := fun t ω ↦ if h : ω ∈ G then X (h_ex h t 0).choose t ω else 0
  have hY_eq {ω : Ω} (hω : ω ∈ G) {n : ℕ} {t : ι} (ht : (t : WithTop ι) < τ n ω) :
      Y t ω = X n t ω := by
    have hk := (h_ex hω t 0).choose_spec.2
    simp only [Y, hω, ↓reduceDIte]
    rw [← h_eq hω (le_max_left _ n) hk, h_eq hω (le_max_right _ n) ht]
  have hY_zero {ω : Ω} (hω : ω ∉ G) (t : ι) : Y t ω = 0 := by simp [Y, hω]
  have hY_ev {ω : Ω} (hω : ω ∈ G) (t : ι) : ∀ᶠ n in atTop, ∀ s ≤ t, Y s ω = X n s ω := by
    filter_upwards [hω.1.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn s hs
    exact hY_eq hω ((WithTop.coe_le_coe.2 hs).trans_lt hn)
  refine ⟨Y, G, Filtration.IsComplete.measurableSet_of_ae hG_ae ⊥, fun ω hω ↦ hY_ev hω,
    fun ω hω ↦ hY_zero hω, fun t ω ↦ ?_, fun ω ↦ ?_, fun n ↦ ?_⟩
  · by_cases hω : ω ∈ G
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hY_ev hω t] with n hn
      rw [Set.indicator_of_mem hω, hn t le_rfl]
    · simp only [Set.indicator_of_notMem hω, hY_zero hω]
      exact tendsto_const_nhds
  · by_cases hω : ω ∈ G
    · have h_ev (s : ι) : ∃ n, ∀ᶠ t in 𝓝 s, Y t ω = X n t ω := by
        obtain ⟨n, -, hn⟩ := h_ex hω s 0
        have h_open : IsOpen {t : ι | (t : WithTop ι) < τ n ω} :=
          isOpen_lt WithTop.continuous_coe continuous_const
        exact ⟨n, Filter.mem_of_superset (h_open.mem_nhds hn) fun t ht ↦ hY_eq hω ht⟩
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · obtain ⟨n, hn⟩ := h_ev s
        exact ((hXc n ω).isRightContinuous s).congr_of_eventuallyEq
          (hn.filter_mono nhdsWithin_le_nhds) hn.self_of_nhds
      · obtain ⟨n, hn⟩ := h_ev s
        obtain ⟨l, hl⟩ := (hXc n ω).tendsto_nhdsLT s
        exact ⟨l, hl.congr' ((hn.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ ht.symm)⟩
    · have h_zero : (Y · ω) = fun _ ↦ 0 := funext fun t ↦ hY_zero hω t
      rw [h_zero]
      exact IsCadlag.const
  · filter_upwards [hG_ae] with ω hω t
    obtain ⟨m, hnm, hm⟩ := h_ex hω t n
    rw [← hω.2 n m hnm t]
    exact stopIndicator_apply_congr rfl fun s hs ↦ hY_eq hω ((WithTop.coe_le_coe.2 hs).trans_lt hm)

/-- Gluing: let `τ` be a sequence of times which tends to `⊤` almost surely, and let `X n` be
adapted càdlàg processes such that `1_{τ n > ⊥} (X m)^{τ n}` is indistinguishable from `X n` for
`n ≤ m`. Then there is an adapted càdlàg process `Y` such that `1_{τ n > ⊥} Y^{τ n}` is
indistinguishable from `X n` for all `n`. -/
lemma exists_stopIndicator_eq_of_compatible [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [Zero E] [𝓕.IsComplete P]
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤)) {X : ℕ → ι → Ω → E}
    (hX : ∀ n, StronglyAdapted 𝓕 (X n)) (hXc : ∀ n ω, IsCadlag (X n · ω))
    (h_cons : ∀ n m, n ≤ m → ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (X m) t ω = X n t ω) :
    ∃ Y : ι → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) Y t ω = X n t ω := by
  obtain ⟨Y, G, hG, -, -, hY_lim, hYc, hY⟩ :=
    exists_eventually_eq_of_compatible (𝓕 := 𝓕) hτ hXc h_cons
  exact ⟨Y, fun t ↦ stronglyMeasurable_of_tendsto atTop
    (fun n ↦ (hX n t).indicator (𝓕.mono bot_le _ hG)) (tendsto_pi_nhds.2 (hY_lim t)), hYc, hY⟩

end Gluing

end StopIndicator

end ProbabilityTheory

namespace ProbabilityTheory

section ConstProcess

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-- A process constant in time, whose value `f` is `𝓕 ⊥`-measurable, satisfies locally every
property `p` which holds for the bounded processes `1_{‖f‖ ≤ n} f`. -/
lemma locally_const_of_stronglyMeasurable [NormedAddCommGroup E] {p : (ι → Ω → E) → Prop}
    {f : Ω → E} (hf : StronglyMeasurable[𝓕 ⊥] f)
    (hp : ∀ n : ℕ, p fun _ ↦ {ω | ‖f ω‖ ≤ n}.indicator f) :
    Locally p 𝓕 (fun _ ↦ f) P := by
  classical
  have hS (n : ℕ) : MeasurableSet[𝓕 ⊥] {ω | ‖f ω‖ ≤ n} :=
    measurableSet_le hf.norm.measurable measurable_const
  set τ : ℕ → Ω → WithTop ι := fun n ω ↦ if ‖f ω‖ ≤ n then ⊤ else ⊥ with hτ_def
  have hτ : IsLocalizingSequence 𝓕 τ P := by
    refine ⟨⟨fun n i ↦ ?_, ae_of_all _ fun ω ↦ ?_⟩, ae_of_all _ fun ω m n hmn ↦ ?_⟩
    · have h_eq : {ω | τ n ω ≤ i} = {ω | ‖f ω‖ ≤ n}ᶜ := by
        ext ω
        by_cases h : ‖f ω‖ ≤ n <;> simp [τ, h]
      rw [h_eq]
      exact 𝓕.mono bot_le _ (hS n).compl
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖f ω‖⌉₊) fun n hn ↦ ?_
      simp only [τ, ite_eq_left_iff, not_le]
      intro h
      exact absurd ((Nat.le_ceil _).trans (Nat.cast_le.2 hn)) (not_le.2 h)
    · simp only [τ]
      by_cases h : ‖f ω‖ ≤ m
      · rw [ite_eq_left h, ite_eq_left (h.trans (Nat.cast_le.2 hmn))]
      · rw [ite_eq_right h]
        exact bot_le
  refine locally_iff_stopIndicator.2 ⟨τ, hτ, fun n ↦ ?_⟩
  have h_eq : stopIndicator (τ n) (fun _ ↦ f) = fun _ ↦ {ω | ‖f ω‖ ≤ n}.indicator f := by
    ext t ω
    rw [stopIndicator_apply]
    by_cases h : ‖f ω‖ ≤ n <;> simp [τ, h]
  rw [h_eq]
  exact hp n

end ConstProcess

section Modification

open MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [Zero E]

/-- For a complete filtration, an adapted process with almost surely càdlàg paths is
indistinguishable from an adapted process with càdlàg paths. -/
lemma exists_stronglyAdapted_isCadlag_ae_eq [𝓕.IsComplete P] {I : ι → Ω → E}
    (hI : StronglyAdapted 𝓕 I) (hI_cadlag : ∀ᵐ ω ∂P, IsCadlag (I · ω)) :
    ∃ I' : ι → Ω → E, StronglyAdapted 𝓕 I' ∧ (∀ ω, IsCadlag (I' · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, I' t ω = I t ω := by
  classical
  obtain ⟨N, hN_sub, -, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hI_cadlag)
  refine ⟨fun t ω ↦ if ω ∈ N then 0 else I t ω, fun t ↦ stronglyMeasurable_const.ite
    (Filtration.IsComplete.measurableSet_of_null hN0 t) (hI t), fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
      exact IsCadlag.const
    · simp only [hω, ite_false]
      exact not_not.1 fun h ↦ hω (hN_sub h)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp [hω]

end Modification

end ProbabilityTheory
