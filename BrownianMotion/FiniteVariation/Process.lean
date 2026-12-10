/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.FiniteVariation.StieltjesIntegral
public import BrownianMotion.StochasticIntegral.Locally
public import BrownianMotion.StochasticIntegral.VariationProcess

/-!
# Processes with finite variation

We define the classes of processes with finite variation used in the theory of semimartingales.

* `𝒱` : adapted processes with finite variation, `StronglyAdapted 𝓕 X ∧ HasFiniteVariation X`;
* `𝒱⁺` : the processes in `𝒱` with real values and monotone paths;
* `𝒜` : adapted processes with integrable variation,
  `StronglyAdapted 𝓕 X ∧ HasIntegrableVariation X P`;
* `𝒜_loc` : adapted processes with locally integrable variation,
  `StronglyAdapted 𝓕 X ∧ HasLocallyIntegrableVariation X 𝓕 P`.

## Main definitions

* `ProbabilityTheory.HasFiniteVariation X`: all paths of `X` are right-continuous and have locally
  bounded variation.
* `ProbabilityTheory.HasIntegrableVariation X P`: `X` has finite variation and the expectation of
  its total variation is finite.
* `ProbabilityTheory.HasLocallyIntegrableVariation X 𝓕 P`: `X` has locally integrable variation.

## Main statements

* `ProbabilityTheory.HasFiniteVariation.isCadlag`: a process with finite variation is càdlàg.
* `ProbabilityTheory.isStable_hasFiniteVariation`,
  `ProbabilityTheory.isStable_hasIntegrableVariation`:
  these classes are stable under stopping, so that they can be localized.
* `ProbabilityTheory.HasFiniteVariation.hasFiniteVariation_variationProcess`,
  `ProbabilityTheory.HasFiniteVariation.stronglyAdapted_variationProcess`: the variation process of
  a process with finite variation is right-continuous, monotone and adapted
  (Métivier, 23.2).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §15.1 and §23.2.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → E}

/-- A constant function has bounded variation. -/
lemma boundedVariationOn_const {α : Type*} [LinearOrder α] [PseudoEMetricSpace E] (c : E)
    (s : Set α) : BoundedVariationOn (fun _ ↦ c) s := by
  rw [BoundedVariationOn, eVariationOn.constant_on]
  · exact ENNReal.zero_ne_top
  · exact subsingleton_singleton.anti (by rintro _ ⟨x, -, rfl⟩; rfl)

section Defs

variable [LinearOrder ι] [TopologicalSpace ι] [PseudoEMetricSpace E] {𝓕 : Filtration ι mΩ}

/-- A process has finite variation if all its paths are right-continuous and have locally bounded
variation. Together with adaptedness, this defines the class `𝒱` of processes with finite
variation. -/
structure HasFiniteVariation (X : ι → Ω → E) : Prop where
  isRightContinuous : ∀ ω, IsRightContinuous (X · ω)
  locallyBoundedVariationOn : ∀ ω, LocallyBoundedVariationOn (X · ω) univ

/-- A process has integrable variation if it has finite variation and the expectation of its total
variation is finite. Together with adaptedness, this defines the class `𝒜` of processes with
integrable variation. -/
def HasIntegrableVariation (X : ι → Ω → E) (P : Measure Ω := by volume_tac) : Prop :=
  HasFiniteVariation X ∧ ∫⁻ ω, eVariationOn (X · ω) univ ∂P < ∞

/-- A process has locally integrable variation if it has integrable variation locally, in the
sense of `ProbabilityTheory.Locally`. Together with adaptedness, this defines the class `𝒜_loc`. -/
def HasLocallyIntegrableVariation [OrderBot ι] [OrderTopology ι] [Zero E] (X : ι → Ω → E)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) : Prop :=
  Locally (HasIntegrableVariation · P) 𝓕 X P

lemma HasIntegrableVariation.hasFiniteVariation (hX : HasIntegrableVariation X P) :
    HasFiniteVariation X := hX.1

lemma HasIntegrableVariation.lintegral_eVariationOn_lt_top (hX : HasIntegrableVariation X P) :
    ∫⁻ ω, eVariationOn (X · ω) univ ∂P < ∞ := hX.2

lemma HasIntegrableVariation.hasLocallyIntegrableVariation [OrderBot ι] [OrderTopology ι] [Zero E]
    (hX : HasIntegrableVariation X P) : HasLocallyIntegrableVariation X 𝓕 P :=
  Locally.of_prop hX

/-- A process with finite variation has paths of bounded variation on `Iic t`. -/
lemma HasFiniteVariation.boundedVariationOn_Iic [OrderBot ι] (hX : HasFiniteVariation X) (ω : Ω)
    (t : ι) : BoundedVariationOn (X · ω) (Iic t) := by
  simpa [Icc_bot] using hX.locallyBoundedVariationOn ω ⊥ t (mem_univ _) (mem_univ _)

lemma hasFiniteVariation_const (c : E) : HasFiniteVariation (fun _ _ ↦ c : ι → Ω → E) where
  isRightContinuous _ := IsRightContinuous.const
  locallyBoundedVariationOn _ := (boundedVariationOn_const _ univ).locallyBoundedVariationOn

/-- A process which is constant in time has finite variation. -/
lemma hasFiniteVariation_const_fun (f : Ω → E) :
    HasFiniteVariation (fun _ ↦ f : ι → Ω → E) where
  isRightContinuous _ := IsRightContinuous.const
  locallyBoundedVariationOn ω := (boundedVariationOn_const (f ω) univ).locallyBoundedVariationOn

/-- A real process with right-continuous and monotone paths has finite variation. -/
lemma hasFiniteVariation_of_monotone {X : ι → Ω → ℝ} (h_rc : ∀ ω, IsRightContinuous (X · ω))
    (h_mono : ∀ ω, Monotone (X · ω)) : HasFiniteVariation X where
  isRightContinuous := h_rc
  locallyBoundedVariationOn ω := ((h_mono ω).monotoneOn univ).locallyBoundedVariationOn

end Defs

section Cadlag

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [EMetricSpace E] [CompleteSpace E]

/-- A function of locally bounded variation on a linear order with a bottom element has left
limits. -/
lemma LocallyBoundedVariationOn.tendsto_leftLim {f : ι → E}
    (hf : LocallyBoundedVariationOn f univ) (t : ι) :
    Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) := by
  have hg : BoundedVariationOn (fun s ↦ f (min s t)) univ := by
    refine ne_top_of_le_ne_top (hf ⊥ t (mem_univ _) (mem_univ _)) ?_
    exact eVariationOn.comp_le_of_monotoneOn f (fun s ↦ min s t)
      (fun x _ y _ hxy ↦ min_le_min_right t hxy)
      (fun x _ ↦ ⟨mem_univ _, bot_le, min_le_right _ _⟩)
  have h_eq : (fun s ↦ f (min s t)) =ᶠ[𝓝[<] t] f :=
    eventually_nhdsWithin_of_forall fun s (hs : s < t) ↦ by simp [min_eq_left hs.le]
  have h_lim : Function.leftLim (fun s ↦ f (min s t)) t = Function.leftLim f t :=
    leftLim_congr fun s hs ↦ by simp [min_eq_left hs]
  rw [← h_lim]
  exact (hg.tendsto_leftLim t).congr' h_eq

/-- A process with finite variation is càdlàg. -/
lemma HasFiniteVariation.isCadlag (hX : HasFiniteVariation X) (ω : Ω) : IsCadlag (X · ω) where
  isRightContinuous := hX.isRightContinuous ω
  tendsto_nhdsLT t :=
    ⟨_, LocallyBoundedVariationOn.tendsto_leftLim (hX.locallyBoundedVariationOn ω) t⟩

end Cadlag

section Algebra

variable [LinearOrder ι] [TopologicalSpace ι] [NormedAddCommGroup E]

lemma HasFiniteVariation.add (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) :
    HasFiniteVariation (X + Y) where
  isRightContinuous ω := (hX.isRightContinuous ω).add (hY.isRightContinuous ω)
  locallyBoundedVariationOn ω :=
    (hX.locallyBoundedVariationOn ω).add (hY.locallyBoundedVariationOn ω)

lemma HasFiniteVariation.neg (hX : HasFiniteVariation X) : HasFiniteVariation (-X) where
  isRightContinuous ω := (hX.isRightContinuous ω).neg
  locallyBoundedVariationOn ω := (hX.locallyBoundedVariationOn ω).neg

lemma HasFiniteVariation.sub (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) :
    HasFiniteVariation (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

lemma HasFiniteVariation.smul [NormedSpace ℝ E] (c : ℝ) (hX : HasFiniteVariation X) :
    HasFiniteVariation (c • X) where
  isRightContinuous ω := (hX.isRightContinuous ω).const_smul c
  locallyBoundedVariationOn ω :=
    (lipschitzWith_smul c).comp_locallyBoundedVariationOn (hX.locallyBoundedVariationOn ω)

/-- A process with finite variation, minus its initial value, has finite variation. -/
lemma HasFiniteVariation.sub_bot [OrderBot ι] (hX : HasFiniteVariation X) :
    HasFiniteVariation (X - fun _ ↦ X ⊥) :=
  hX.sub (hasFiniteVariation_const_fun _)

end Algebra

section Stable

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ}

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma stopIndicator_apply_of_eq_bot [Zero E] {τ : Ω → WithTop ι} {ω : Ω} (h : τ ω = ⊥)
    (X : ι → Ω → E) (t : ι) : stopIndicator τ X t ω = 0 := by
  simp [stopIndicator_apply, h]

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma stopIndicator_apply_of_eq_top [Zero E] {τ : Ω → WithTop ι} {ω : Ω} (h : τ ω = ⊤)
    (X : ι → Ω → E) (t : ι) : stopIndicator τ X t ω = X t ω :=
  stopIndicator_apply_of_lt (by simp [h])

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma stopIndicator_apply_of_eq_coe [Zero E] {τ : Ω → WithTop ι} {ω : Ω} {a : ι}
    (h : τ ω = a) (ha : ⊥ < a) (X : ι → Ω → E) (t : ι) :
    stopIndicator τ X t ω = X (min t a) ω := by
  have ha' : (⊥ : WithTop ι) < a := WithTop.coe_lt_coe.2 ha
  simp only [stopIndicator_apply, h, ← WithTop.coe_min, ite_eq_left ha']
  rfl

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- A path of `stopIndicator τ X` is either `0`, the path of `X`, or the path of `X` stopped at
some time `a`. -/
lemma stopIndicator_path_cases [Zero E] (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω) :
    (fun t ↦ stopIndicator τ X t ω) = 0 ∨ (fun t ↦ stopIndicator τ X t ω) = (X · ω) ∨
      ∃ a : ι, (fun t ↦ stopIndicator τ X t ω) = fun t ↦ X (min t a) ω := by
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · left
    ext t
    simp [stopIndicator_apply, h]
  right
  induction h' : τ ω with
  | top =>
    left
    ext t
    simp [stopIndicator_apply, h']
  | coe a =>
    right
    refine ⟨a, ?_⟩
    ext t
    rw [h'] at h
    simp only [stopIndicator_apply, h', h, ↓reduceIte, ← WithTop.coe_min]
    rfl

/-- The class of processes with finite variation is stable under stopping. -/
lemma isStable_hasFiniteVariation [NormedAddCommGroup E] :
    IsStable 𝓕 (HasFiniteVariation (E := E) (Ω := Ω) (ι := ι)) := by
  intro X hX τ _
  rw [stoppedProcess_indicator_eq_stopIndicator]
  constructor
  · intro ω
    rcases stopIndicator_path_cases τ X ω with h | h | ⟨a, h⟩ <;> rw [h]
    · exact IsRightContinuous.const
    · exact hX.isRightContinuous ω
    · exact (hX.isRightContinuous ω).comp_min a
  · intro ω
    rcases stopIndicator_path_cases τ X ω with h | h | ⟨a, h⟩ <;> rw [h]
    · exact (boundedVariationOn_const _ univ).locallyBoundedVariationOn
    · exact hX.locallyBoundedVariationOn ω
    · exact ((hX.locallyBoundedVariationOn ω).boundedVariationOn_comp_min a)
        |>.locallyBoundedVariationOn

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- The total variation of `stopIndicator τ X` is bounded by the total variation of `X`. -/
lemma eVariationOn_stopIndicator_le [NormedAddCommGroup E] (τ : Ω → WithTop ι)
    (X : ι → Ω → E) (ω : Ω) (s : Set ι) :
    eVariationOn (fun t ↦ stopIndicator τ X t ω) s ≤ eVariationOn (X · ω) univ := by
  rcases stopIndicator_path_cases τ X ω with h | h | ⟨a, h⟩ <;> rw [h]
  · rw [eVariationOn.constant_on (subsingleton_singleton.anti (by rintro _ ⟨x, -, rfl⟩; rfl))]
    exact zero_le
  · exact eVariationOn.mono _ (subset_univ _)
  · exact eVariationOn.comp_le_of_monotoneOn (X · ω) (fun t ↦ min t a)
      (fun x _ y _ hxy ↦ min_le_min_right a hxy) (mapsTo_univ _ _)

/-- The class of processes with integrable variation is stable under stopping. -/
lemma isStable_hasIntegrableVariation [NormedAddCommGroup E] :
    IsStable 𝓕 (HasIntegrableVariation (E := E) (Ω := Ω) (ι := ι) · P) := by
  intro X hX τ hτ
  refine ⟨isStable_hasFiniteVariation X hX.1 τ hτ, lt_of_le_of_lt ?_ hX.2⟩
  rw [stoppedProcess_indicator_eq_stopIndicator]
  exact lintegral_mono fun ω ↦ eVariationOn_stopIndicator_le τ X ω univ

/-- The class `𝒱` of adapted processes with finite variation is stable under stopping. -/
lemma isStable_stronglyAdapted_hasFiniteVariation [NormedAddCommGroup E]
    [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] :
    IsStable 𝓕 (fun X : ι → Ω → E ↦ StronglyAdapted 𝓕 X ∧ HasFiniteVariation X) :=
  fun X hX τ hτ ↦ ⟨stronglyAdapted_stopIndicator hX.1 hX.2.isRightContinuous hτ,
    isStable_hasFiniteVariation X hX.2 τ hτ⟩

/-- The class of processes with locally integrable variation is stable under stopping. -/
lemma isStable_hasLocallyIntegrableVariation [NormedAddCommGroup E] :
    IsStable 𝓕 (HasLocallyIntegrableVariation (E := E) (Ω := Ω) (ι := ι) · 𝓕 P) :=
  isStable_hasIntegrableVariation.locally

/-- A process with integrable variation, stopped, has integrable variation. -/
lemma HasIntegrableVariation.stopIndicator [NormedAddCommGroup E] (hX : HasIntegrableVariation X P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    HasIntegrableVariation (stopIndicator τ X) P :=
  isStable_hasIntegrableVariation (𝓕 := 𝓕) X hX τ hτ

/-- A process constant in time has locally integrable variation. -/
lemma hasLocallyIntegrableVariation_const_fun [NormedAddCommGroup E] (f : Ω → E) :
    HasLocallyIntegrableVariation (fun _ ↦ f : ι → Ω → E) 𝓕 P := by
  refine Locally.of_prop ⟨hasFiniteVariation_const_fun f, ?_⟩
  have h (ω : Ω) : eVariationOn (fun _ : ι ↦ f ω) univ = 0 :=
    eVariationOn.constant_on (subsingleton_singleton.anti (by rintro _ ⟨x, -, rfl⟩; rfl))
  simp [h]

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- Stopping commutes with taking the variation process. -/
lemma variationProcess_stopIndicator [NormedAddCommGroup E] (τ : Ω → WithTop ι) (A : ι → Ω → E) :
    variationProcess (stopIndicator τ A) ⊥ = stopIndicator τ (variationProcess A ⊥) := by
  ext t ω
  rw [variationProcess_eq_toReal_eVariationOn_Icc _ bot_le]
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · have h_path : (fun s ↦ stopIndicator τ A s ω) = fun _ ↦ 0 :=
      funext fun s ↦ stopIndicator_apply_of_eq_bot h A s
    rw [h_path, stopIndicator_apply_of_eq_bot h, eVariationOn.constant_on (by simp)]
    rfl
  induction h' : τ ω with
  | top =>
    have h_path : (fun s ↦ stopIndicator τ A s ω) = (A · ω) :=
      funext fun s ↦ stopIndicator_apply_of_eq_top h' A s
    rw [h_path, stopIndicator_apply_of_eq_top h', variationProcess_eq_toReal_eVariationOn_Icc _
      bot_le]
  | coe a =>
    rw [h'] at h
    have ha : ⊥ < a := WithTop.coe_lt_coe.1 (by simpa using h)
    have h_path : (fun s ↦ stopIndicator τ A s ω) = fun s ↦ A (min s a) ω :=
      funext fun s ↦ stopIndicator_apply_of_eq_coe h' ha A s
    rw [h_path, stopIndicator_apply_of_eq_coe h' ha, eVariationOn_comp_min_Icc (A · ω),
      variationProcess_eq_toReal_eVariationOn_Icc _ bot_le, min_eq_left bot_le]

/-- The zero process has locally integrable variation. -/
lemma hasLocallyIntegrableVariation_zero [NormedAddCommGroup E] :
    HasLocallyIntegrableVariation (0 : ι → Ω → E) 𝓕 P :=
  hasLocallyIntegrableVariation_const_fun 0

end Stable

section ContinuousLinearMap

variable {F : Type*} [LinearOrder ι] [TopologicalSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The image of a process with integrable variation by a continuous linear map has integrable
variation. -/
lemma HasIntegrableVariation.continuousLinearMap_comp (hX : HasIntegrableVariation X P)
    (L : E →L[ℝ] F) :
    HasIntegrableVariation (fun t ω ↦ L (X t ω)) P := by
  refine ⟨⟨fun ω ↦ (hX.1.isRightContinuous ω).continuous_comp L.continuous,
    fun ω ↦ L.lipschitzWith.comp_locallyBoundedVariationOn (hX.1.locallyBoundedVariationOn ω)⟩,
    ?_⟩
  have h (ω : Ω) : eVariationOn (fun t ↦ L (X t ω)) univ ≤ ‖L‖₊ * eVariationOn (X · ω) univ :=
    L.lipschitzWith.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
  calc ∫⁻ ω, eVariationOn (fun t ↦ L (X t ω)) univ ∂P
      ≤ ∫⁻ ω, ‖L‖₊ * eVariationOn (X · ω) univ ∂P := lintegral_mono h
    _ = ‖L‖₊ * ∫⁻ ω, eVariationOn (X · ω) univ ∂P := lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) hX.2

/-- The image of a process with locally integrable variation by a continuous linear map has
locally integrable variation. -/
lemma HasLocallyIntegrableVariation.continuousLinearMap_comp [OrderBot ι] [OrderTopology ι]
    {𝓕 : Filtration ι mΩ} (hX : HasLocallyIntegrableVariation X 𝓕 P) (L : E →L[ℝ] F) :
    HasLocallyIntegrableVariation (fun t ω ↦ L (X t ω)) 𝓕 P := by
  refine ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_comp (map_zero L)]
  exact (hX.stoppedProcess_localSeq n).continuousLinearMap_comp L

end ContinuousLinearMap

section VariationProcess

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ}

/-- The variation process (from `⊥`) of a process with finite variation has finite variation: its
paths are right-continuous and monotone. -/
lemma HasFiniteVariation.hasFiniteVariation_variationProcess [PseudoEMetricSpace E]
    (hX : HasFiniteVariation X) : HasFiniteVariation (variationProcess X ⊥) :=
  hasFiniteVariation_of_monotone
    (fun ω ↦ isRightContinuous_variationProcess (hX.isRightContinuous ω)
      (hX.locallyBoundedVariationOn ω))
    (fun ω ↦ monotone_variationProcess (hX.locallyBoundedVariationOn ω) ⊥)

omit [OrderTopology ι] in
/-- The variation process (from `⊥`) of a process with finite variation has monotone paths. -/
lemma HasFiniteVariation.monotone_variationProcess [PseudoEMetricSpace E]
    (hX : HasFiniteVariation X) (ω : Ω) : Monotone (variationProcess X ⊥ · ω) :=
  _root_.monotone_variationProcess (hX.locallyBoundedVariationOn ω) ⊥

/-- The variation process (from `⊥`) of an adapted process with finite variation is adapted
(Métivier, 23.2). -/
lemma HasFiniteVariation.stronglyAdapted_variationProcess [PseudoEMetricSpace E]
    [SecondCountableTopology ι] (hX_adapt : StronglyAdapted 𝓕 X) (hX : HasFiniteVariation X) :
    StronglyAdapted 𝓕 (variationProcess X ⊥) :=
  fun t ↦ (hX_adapt.adapted_variationProcess_of_continuousWithinAt_Ioi
    hX.isRightContinuous t).stronglyMeasurable

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- The variation process at time `t` is the variation of the path on `Iic t`. -/
lemma variationProcess_bot_eq_toReal_eVariationOn_Iic [PseudoEMetricSpace E] (t : ι) (ω : Ω) :
    variationProcess X ⊥ t ω = (eVariationOn (X · ω) (Iic t)).toReal := by
  rw [variationProcess_eq_toReal_eVariationOn_Icc X bot_le, Icc_bot]

variable [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [CompleteSpace E]

/-- The total variation of the Stieltjes measure of a path of `X` on `Iic t` is the value at `t`
of the variation process. -/
lemma HasFiniteVariation.variation_stieltjesMeasureIic_univ (hX : HasFiniteVariation X) (ω : Ω)
    (t : ι) :
    (stieltjesMeasureIic (X · ω) t).variation univ =
      ENNReal.ofReal (variationProcess X ⊥ t ω) := by
  rw [_root_.variation_stieltjesMeasureIic_univ (hX.locallyBoundedVariationOn ω)
    (hX.isRightContinuous ω), variationProcess_bot_eq_toReal_eVariationOn_Iic,
    ENNReal.ofReal_toReal (hX.boundedVariationOn_Iic ω t)]

end VariationProcess

section LocallyFiniteOrder

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [LocallyFiniteOrder ι]

/-- If the index set is a locally finite order with the order topology (for example `ℕ`), every
function is càdlàg. -/
lemma isCadlag_of_locallyFiniteOrder {Y : Type*} [TopologicalSpace Y] (f : ι → Y) :
    IsCadlag f := by
  have := LinearLocallyFiniteOrder.succOrder ι
  have := LinearLocallyFiniteOrder.predOrder ι
  have := DiscreteTopology.of_predOrder_succOrder (α := ι)
  exact continuous_of_discreteTopology.isCadlag

/-- If the index set is a locally finite order with the order topology (for example `ℕ`), every
process has finite variation. -/
lemma hasFiniteVariation_of_locallyFiniteOrder [PseudoMetricSpace E] (A : ι → Ω → E) :
    HasFiniteVariation A where
  isRightContinuous _ := (isCadlag_of_locallyFiniteOrder _).isRightContinuous
  locallyBoundedVariationOn _ a b _ _ :=
    have : Finite (univ ∩ Icc a b : Set ι) :=
      ((finite_Icc a b).subset inter_subset_right).to_subtype
    BoundedVariationOn.of_finite _ _

end LocallyFiniteOrder

/-- The image of a process with finite variation by a continuous linear map has finite
variation. -/
lemma HasFiniteVariation.continuousLinearMap_comp {ι Ω E E' : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {A : ι → Ω → E} (hA : HasFiniteVariation A) (L : E →L[ℝ] E') :
    HasFiniteVariation (fun t ω ↦ L (A t ω)) :=
  ⟨fun ω ↦ (hA.isRightContinuous ω).continuous_comp L.continuous,
    fun ω ↦ L.lipschitzWith.comp_locallyBoundedVariationOn (hA.locallyBoundedVariationOn ω)⟩

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [CompleteSpace E]

example {𝓕 : Filtration ℕ mΩ} : IsStable 𝓕 (HasFiniteVariation (E := E) (Ω := Ω) (ι := ℕ)) :=
  isStable_hasFiniteVariation

example {𝓕 : Filtration ℝ≥0 mΩ} :
    IsStable 𝓕 (fun X : ℝ≥0 → Ω → E ↦ StronglyAdapted 𝓕 X ∧ HasFiniteVariation X) :=
  isStable_stronglyAdapted_hasFiniteVariation

example {𝓕 : Filtration ℝ≥0 mΩ} : IsStable 𝓕 (HasIntegrableVariation (ι := ℝ≥0) (E := E) · P) :=
  isStable_hasIntegrableVariation

example {X : ℝ≥0 → Ω → E} (hX : HasFiniteVariation X) (ω : Ω) : IsCadlag (X · ω) :=
  hX.isCadlag ω

example {X : ℕ → Ω → E} (hX : HasFiniteVariation X) (ω : Ω) : IsCadlag (X · ω) :=
  hX.isCadlag ω

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} (hX_adapt : StronglyAdapted 𝓕 X)
    (hX : HasFiniteVariation X) :
    StronglyAdapted 𝓕 (variationProcess X ⊥) ∧ HasFiniteVariation (variationProcess X ⊥) :=
  ⟨hX.stronglyAdapted_variationProcess hX_adapt, hX.hasFiniteVariation_variationProcess⟩

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → E} (hX_adapt : StronglyAdapted 𝓕 X)
    (hX : HasFiniteVariation X) :
    StronglyAdapted 𝓕 (variationProcess X ⊥) ∧ HasFiniteVariation (variationProcess X ⊥) :=
  ⟨hX.stronglyAdapted_variationProcess hX_adapt, hX.hasFiniteVariation_variationProcess⟩

end Examples
