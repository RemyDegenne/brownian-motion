/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.FiniteVariation.Process
public import BrownianMotion.SquareIntegrable.DoobMeyerLocalUnique
public import BrownianMotion.StochasticIntegral.DoleansMeasureOfMono

/-! # Compensator of a process with locally integrable variation

The compensator (or dual predictable projection) `Aᵖ` of an adapted process `A` with finite
variation and locally integrable variation (a process of the class `𝒜_loc`) is the unique, up to
indistinguishability, predictable process with finite variation and locally integrable variation,
vanishing at `⊥`, such that `A - Aᵖ` is a local martingale.

We define `compensator A 𝓕 P` by choice among the processes with these properties, for processes
with values in any normed space, and `0` if there is none. It exists for a càdlàg real local
submartingale, for example an adapted process with right-continuous increasing paths of the class
`𝒜⁺_loc`: the predictable part of its Doob-Meyer decomposition is a compensator. Existence for
processes of the class `𝒜_loc` with values in a space with the Radon-Nikodym property is proved
in `BrownianMotion.Compensator.Banach` and uniqueness in
`BrownianMotion.Compensator.PredictableVariation`.

## Main definitions

* `ProbabilityTheory.posVariationProcess A`, `ProbabilityTheory.negVariationProcess A`: the
  positive and negative variation processes `(Var(A) ± (A - A ⊥)) / 2`.
* `ProbabilityTheory.IsCompensator A C 𝓕 P`: `C` is a compensator of `A`.
* `ProbabilityTheory.compensator A 𝓕 P`: the compensator of `A`.

## Main statements

* `ProbabilityTheory.HasLocallyIntegrableVariation.isLocalSubmartingale`: a process of `𝒜⁺_loc` is
  a local submartingale.
* `ProbabilityTheory.isStronglyPredictable_compensator`, `ProbabilityTheory.isCadlag_compensator`,
  `ProbabilityTheory.hasFiniteVariation_compensator`,
  `ProbabilityTheory.hasLocallyIntegrableVariation_compensator`,
  `ProbabilityTheory.compensator_bot`: the compensator is predictable and càdlàg, has finite
  variation and locally integrable variation, and vanishes at `⊥`.
* `ProbabilityTheory.IsLocalSubmartingale.isCompensator_predictablePart`: the predictable part of
  the Doob-Meyer decomposition of a càdlàg local submartingale is a compensator (Métivier 15.4).
* `ProbabilityTheory.IsLocalSubmartingale.isLocalMartingale_sub_compensator`: `A - Aᵖ` is a local
  martingale for a càdlàg local submartingale `A`.

## Implementation notes

We use the convention `Aᵖ ⊥ = 0`, consistent with the Stieltjes integrals over `(⊥, t]` and with
the Doléans measures, which do not charge `{⊥} × Ω`. The value `A ⊥` is then part of the local
martingale `A - Aᵖ`: with the convention of `ProbabilityTheory.Locally`, a process constant in time
with an `𝓕 ⊥`-measurable value is a local martingale. He, Wang and Yan use the convention
`Aᵖ_0 = A_0` instead.

Since `compensator A 𝓕 P` is defined by choice, its paths are only almost surely increasing when
`A` is increasing (`ProbabilityTheory.IsLocalSubmartingale.ae_monotone_compensator`). The results
which need a compensator with increasing paths everywhere, such as the equality of Doléans
measures, are stated for any compensator with increasing paths, for example the predictable part
of the Doob-Meyer decomposition.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §14 and §15.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter V, §2.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

section VariationParts

/-! ### Positive and negative variation processes -/

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {A : ι → Ω → ℝ}
  {ω : Ω}

/-- The positive variation process `A⁺ = (Var(A) + A - A ⊥) / 2` of a real process `A`, in which
`Var(A)` is the variation process of `A` from `⊥`. If `A` has paths of locally bounded variation,
`A⁺` is increasing, vanishes at `⊥`, and `A - A ⊥ = A⁺ - A⁻`
(`posVariationProcess_sub_negVariationProcess`). -/
noncomputable def posVariationProcess (A : ι → Ω → ℝ) : ι → Ω → ℝ :=
  fun t ω ↦ (variationProcess A ⊥ t ω + (A t ω - A ⊥ ω)) / 2

/-- The negative variation process `A⁻ = (Var(A) - (A - A ⊥)) / 2` of a real process `A`, in
which `Var(A)` is the variation process of `A` from `⊥`. -/
noncomputable def negVariationProcess (A : ι → Ω → ℝ) : ι → Ω → ℝ :=
  fun t ω ↦ (variationProcess A ⊥ t ω - (A t ω - A ⊥ ω)) / 2

lemma posVariationProcess_sub_negVariationProcess (A : ι → Ω → ℝ) :
    posVariationProcess A - negVariationProcess A = A - fun _ ↦ A ⊥ := by
  ext t ω
  simp only [posVariationProcess, negVariationProcess, Pi.sub_apply]
  ring

lemma posVariationProcess_add_negVariationProcess (A : ι → Ω → ℝ) :
    posVariationProcess A + negVariationProcess A = variationProcess A ⊥ := by
  ext t ω
  simp only [posVariationProcess, negVariationProcess, Pi.add_apply]
  ring

@[simp]
lemma posVariationProcess_bot : posVariationProcess A ⊥ = 0 := by
  ext ω
  simp [posVariationProcess]

@[simp]
lemma negVariationProcess_bot : negVariationProcess A ⊥ = 0 := by
  ext ω
  simp [negVariationProcess]

/-- The increments of a real path of locally bounded variation are bounded by the increments of its
variation process. -/
lemma abs_sub_le_variationProcess_sub (hA : LocallyBoundedVariationOn (A · ω) univ) {s t : ι}
    (hst : s ≤ t) :
    |A t ω - A s ω| ≤ variationProcess A ⊥ t ω - variationProcess A ⊥ s ω := by
  have h := edist_le_variationProcess_sub hA ⊥ hst
  rw [edist_dist, Real.dist_eq] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (sub_nonneg.2 (monotone_variationProcess hA ⊥ hst))).1 h

lemma monotone_posVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ) :
    Monotone (posVariationProcess A · ω) := fun s t hst ↦ by
  have h := abs_sub_le_variationProcess_sub hA hst
  have h' := neg_abs_le (A t ω - A s ω)
  simp only [posVariationProcess]
  linarith

lemma monotone_negVariationProcess (hA : LocallyBoundedVariationOn (A · ω) univ) :
    Monotone (negVariationProcess A · ω) := fun s t hst ↦ by
  have h := abs_sub_le_variationProcess_sub hA hst
  have h' := le_abs_self (A t ω - A s ω)
  simp only [negVariationProcess]
  linarith

lemma posVariationProcess_nonneg (hA : LocallyBoundedVariationOn (A · ω) univ) (t : ι) :
    0 ≤ posVariationProcess A t ω := by
  simpa using monotone_posVariationProcess hA (bot_le (a := t))

lemma negVariationProcess_nonneg (hA : LocallyBoundedVariationOn (A · ω) univ) (t : ι) :
    0 ≤ negVariationProcess A t ω := by
  simpa using monotone_negVariationProcess hA (bot_le (a := t))

lemma posVariationProcess_le_variationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (t : ι) :
    posVariationProcess A t ω ≤ variationProcess A ⊥ t ω := by
  have h := negVariationProcess_nonneg hA t
  simp only [posVariationProcess, negVariationProcess] at h ⊢
  linarith

lemma negVariationProcess_le_variationProcess (hA : LocallyBoundedVariationOn (A · ω) univ)
    (t : ι) :
    negVariationProcess A t ω ≤ variationProcess A ⊥ t ω := by
  have h := posVariationProcess_nonneg hA t
  simp only [posVariationProcess, negVariationProcess] at h ⊢
  linarith

/-- The variation process of a monotone real path is its increment from `⊥`. -/
lemma variationProcess_of_monotone (hA : Monotone (A · ω)) (t : ι) :
    variationProcess A ⊥ t ω = A t ω - A ⊥ ω := by
  rw [variationProcess_eq_toReal_eVariationOn_Icc A bot_le, ← univ_inter (Icc ⊥ t),
    (hA.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _),
    ENNReal.toReal_ofReal (sub_nonneg.2 (hA bot_le))]

lemma posVariationProcess_of_monotone (hA : Monotone (A · ω)) (t : ι) :
    posVariationProcess A t ω = A t ω - A ⊥ ω := by
  simp only [posVariationProcess, variationProcess_of_monotone hA]
  ring

lemma negVariationProcess_of_monotone (hA : Monotone (A · ω)) (t : ι) :
    negVariationProcess A t ω = 0 := by
  simp only [negVariationProcess, variationProcess_of_monotone hA]
  ring

/-- Stopping commutes with taking the positive variation process. -/
lemma posVariationProcess_stopIndicator (τ : Ω → WithTop ι) (A : ι → Ω → ℝ) :
    posVariationProcess (stopIndicator τ A) = stopIndicator τ (posVariationProcess A) := by
  ext t ω
  simp only [posVariationProcess, variationProcess_stopIndicator, stopIndicator_apply]
  split_ifs with h
  · rw [min_eq_left (WithTop.coe_le_coe.2 bot_le |>.trans h.le), WithTop.untopA_coe]
  · simp

/-- Stopping commutes with taking the negative variation process. -/
lemma negVariationProcess_stopIndicator (τ : Ω → WithTop ι) (A : ι → Ω → ℝ) :
    negVariationProcess (stopIndicator τ A) = stopIndicator τ (negVariationProcess A) := by
  ext t ω
  simp only [negVariationProcess, variationProcess_stopIndicator, stopIndicator_apply]
  split_ifs with h
  · rw [min_eq_left (WithTop.coe_le_coe.2 bot_le |>.trans h.le), WithTop.untopA_coe]
  · simp

section Topology

variable [TopologicalSpace ι] [OrderTopology ι]

lemma HasFiniteVariation.isRightContinuous_posVariationProcess (hA_fv : HasFiniteVariation A)
    (ω : Ω) :
    IsRightContinuous (posVariationProcess A · ω) := fun a ↦
  (((isRightContinuous_variationProcess (hA_fv.isRightContinuous ω)
    (hA_fv.locallyBoundedVariationOn ω)) a).add
    ((hA_fv.isRightContinuous ω a).sub continuousWithinAt_const)).div_const 2

lemma HasFiniteVariation.isRightContinuous_negVariationProcess (hA_fv : HasFiniteVariation A)
    (ω : Ω) :
    IsRightContinuous (negVariationProcess A · ω) := fun a ↦
  (((isRightContinuous_variationProcess (hA_fv.isRightContinuous ω)
    (hA_fv.locallyBoundedVariationOn ω)) a).sub
    ((hA_fv.isRightContinuous ω a).sub continuousWithinAt_const)).div_const 2

variable [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

lemma HasFiniteVariation.stronglyAdapted_posVariationProcess (hA_fv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) :
    StronglyAdapted 𝓕 (posVariationProcess A) := fun t ↦
  ((((hA_fv.stronglyAdapted_variationProcess hA) t).add
    ((hA t).sub ((hA ⊥).mono (𝓕.mono bot_le)))).measurable.div_const 2).stronglyMeasurable

lemma HasFiniteVariation.stronglyAdapted_negVariationProcess (hA_fv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) :
    StronglyAdapted 𝓕 (negVariationProcess A) := fun t ↦
  ((((hA_fv.stronglyAdapted_variationProcess hA) t).sub
    ((hA t).sub ((hA ⊥).mono (𝓕.mono bot_le)))).measurable.div_const 2).stronglyMeasurable

end Topology

end VariationParts

section Integrability

/-! ### Integrability of the positive and negative variation processes -/

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

/-- An adapted right-continuous process with monotone nonnegative paths, bounded by the variation
process of a process with integrable variation, has integrable supremum. -/
lemma HasIntegrableVariation.hasIntegrableSup_of_le_variationProcess
    (hA : HasIntegrableVariation A P) (hB : StronglyAdapted 𝓕 B)
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_nonneg : 0 ≤ B) (hBA : ∀ t ω, B t ω ≤ variationProcess A ⊥ t ω) :
    HasIntegrableSup B P := by
  refine hasIntegrableSup_of_monotone
    (ProgMeasurable.stronglyMeasurable_uncurry_of_isCountablyGenerated_atTop
      (hB.isStronglyProgressive_of_rightContinuous hB_rc)) hB_mono hB_nonneg fun t ↦ ?_
  refine ⟨((hB t).mono (𝓕.le t)).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hA.lintegral_eVariationOn_lt_top
  rw [Real.eNorm_of_nonneg (hB_nonneg t ω)]
  refine (ENNReal.ofReal_le_ofReal (hBA t ω)).trans ?_
  rw [variationProcess_eq_toReal_eVariationOn_Icc _ bot_le]
  exact ENNReal.ofReal_toReal_le.trans (eVariationOn.mono _ (subset_univ _))

/-- The positive variation process of a process with locally integrable variation has locally
integrable supremum. -/
lemma HasLocallyIntegrableVariation.hasLocallyIntegrableSup_posVariationProcess
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    HasLocallyIntegrableSup (posVariationProcess A) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hA_int
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h ⊢
  rw [← posVariationProcess_stopIndicator]
  have hZ : StronglyAdapted 𝓕 (stopIndicator (τ n) A) :=
    stronglyAdapted_stopIndicator hA hA_fv.isRightContinuous (hτ.isStoppingTime n)
  have hZ_fv := (h n).hasFiniteVariation
  exact (h n).hasIntegrableSup_of_le_variationProcess
    (hZ_fv.stronglyAdapted_posVariationProcess hZ) hZ_fv.isRightContinuous_posVariationProcess
    (fun ω ↦ monotone_posVariationProcess (hZ_fv.locallyBoundedVariationOn ω))
    (fun t ω ↦ posVariationProcess_nonneg (hZ_fv.locallyBoundedVariationOn ω) t)
    (fun t ω ↦ posVariationProcess_le_variationProcess (hZ_fv.locallyBoundedVariationOn ω) t)

/-- The negative variation process of a process with locally integrable variation has locally
integrable supremum. -/
lemma HasLocallyIntegrableVariation.hasLocallyIntegrableSup_negVariationProcess
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    HasLocallyIntegrableSup (negVariationProcess A) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hA_int
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h ⊢
  rw [← negVariationProcess_stopIndicator]
  have hZ : StronglyAdapted 𝓕 (stopIndicator (τ n) A) :=
    stronglyAdapted_stopIndicator hA hA_fv.isRightContinuous (hτ.isStoppingTime n)
  have hZ_fv := (h n).hasFiniteVariation
  exact (h n).hasIntegrableSup_of_le_variationProcess
    (hZ_fv.stronglyAdapted_negVariationProcess hZ) hZ_fv.isRightContinuous_negVariationProcess
    (fun ω ↦ monotone_negVariationProcess (hZ_fv.locallyBoundedVariationOn ω))
    (fun t ω ↦ negVariationProcess_nonneg (hZ_fv.locallyBoundedVariationOn ω) t)
    (fun t ω ↦ negVariationProcess_le_variationProcess (hZ_fv.locallyBoundedVariationOn ω) t)

omit [BorelSpace ι] in
/-- An adapted right-continuous process with monotone paths and locally integrable supremum is a
local submartingale. -/
lemma isLocalSubmartingale_of_monotone [IsFiniteMeasure P] (hB : StronglyAdapted 𝓕 B)
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hB_int : HasLocallyIntegrableSup B 𝓕 P) :
    IsLocalSubmartingale B 𝓕 P := by
  have h_stable : IsStable 𝓕 (fun Z : ι → Ω → ℝ ↦ (StronglyAdapted 𝓕 Z ∧
      ∀ ω, IsRightContinuous (Z · ω)) ∧ ∀ ω, Monotone (Z · ω)) :=
    isStable_stronglyAdapted_rightContinuous.and
      fun Z hZ τ _ ω ↦ (hZ ω).stoppedProcess_indicator _ _
  refine (locally_and_of_isStable h_stable ⟨⟨hB, hB_rc⟩, hB_mono⟩ hB_int).mono
    fun Z ⟨⟨⟨hZ, hZ_rc⟩, hZ_mono⟩, hZ_int⟩ ↦ ⟨submartingale_of_monotone hZ hZ_mono
      (hZ_int.integrable fun t ↦ ((hZ t).mono (𝓕.le t)).aestronglyMeasurable),
      fun ω ↦ (hasFiniteVariation_of_monotone hZ_rc hZ_mono).isCadlag ω⟩

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- A monotone real path vanishing at `⊥` has total variation at most its supremum. -/
lemma eVariationOn_univ_le_iSup_enorm_of_monotone {f : ι → ℝ} (hf : Monotone f) (hf0 : f ⊥ = 0) :
    eVariationOn f univ ≤ ⨆ t, ‖f t‖ₑ := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p _ ↦ ?_
  rw [(hf.monotoneOn univ).eVariationOn_eq (mem_univ _) (mem_univ _)]
  have h1 := hf (bot_le (a := p.1))
  have h2 := hf (bot_le (a := p.2))
  rw [hf0] at h1 h2
  refine le_iSup_of_le p.2 ?_
  rw [Real.eNorm_of_nonneg h2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- An adapted right-continuous process with monotone paths, vanishing at `⊥`, with locally
integrable supremum has locally integrable variation. -/
lemma HasLocallyIntegrableSup.hasLocallyIntegrableVariation_of_monotone [IsFiniteMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hB_int : HasLocallyIntegrableSup B 𝓕 P)
    (hB : StronglyAdapted 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_bot : B ⊥ = 0) :
    HasLocallyIntegrableVariation B 𝓕 P := by
  have h_mono : IsStable 𝓕 (fun Z : ι → Ω → ℝ ↦ ∀ ω, Monotone (Z · ω)) :=
    fun Z hZ τ _ ω ↦ (hZ ω).stoppedProcess_indicator _ _
  have h_bot : IsStable 𝓕 (fun Z : ι → Ω → ℝ ↦ Z ⊥ = 0) := fun Z hZ τ _ ↦ by
    change stopIndicator τ Z ⊥ = 0
    rw [stopIndicator_bot, hZ]
    simp
  have h_stable := (isStable_rightContinuous.and h_mono).and h_bot
  refine (locally_and_of_isStable h_stable ⟨⟨hB_rc, hB_mono⟩, hB_bot⟩
    ((locally_monotone_lintegral_iff hB hB_rc).2 ⟨ae_of_all _ hB_mono, hB_int⟩)).mono
    fun Z hZ ↦ ⟨hasFiniteVariation_of_monotone hZ.1.1.1 hZ.1.1.2, ?_⟩
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hZ.2.2
  exact eVariationOn_univ_le_iSup_enorm_of_monotone (hZ.1.1.2 ω) (congr_fun hZ.1.2 ω)

end Integrability

section FiniteVariationAlgebra

/-! ### Algebra of processes with (locally) integrable variation -/

-- TODO: move to `BrownianMotion/FiniteVariation/Process.lean`

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E}

omit [OrderBot ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
lemma HasIntegrableVariation.add (hX : HasIntegrableVariation X P)
    (hY : HasIntegrableVariation Y P) (hX_meas : ∀ t, StronglyMeasurable (X t)) :
    HasIntegrableVariation (X + Y) P := by
  refine ⟨hX.1.add hY.1, ?_⟩
  have h_meas : Measurable fun ω ↦ eVariationOn (X · ω) univ :=
    measurable_eVariationOn_of_continuousWithinAt_Ioi (fun t _ ↦ hX_meas t)
      fun ω t _ ↦ (hX.1.isRightContinuous ω t).mono inter_subset_right
  calc ∫⁻ ω, eVariationOn ((X + Y) · ω) univ ∂P
      ≤ ∫⁻ ω, eVariationOn (X · ω) univ + eVariationOn (Y · ω) univ ∂P :=
        lintegral_mono fun ω ↦ eVariationOn_add_le (X · ω) (Y · ω) univ
    _ = ∫⁻ ω, eVariationOn (X · ω) univ ∂P + ∫⁻ ω, eVariationOn (Y · ω) univ ∂P :=
        lintegral_add_left h_meas _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hX.2, hY.2⟩

omit [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι]
  [TopologicalSpace.PseudoMetrizableSpace ι] in
lemma HasIntegrableVariation.neg (hX : HasIntegrableVariation X P) :
    HasIntegrableVariation (-X) P := by
  refine ⟨hX.1.neg, ?_⟩
  have h (ω : Ω) : ((-X) · ω) = -(X · ω) := rfl
  simpa only [h, eVariationOn_neg] using hX.2

omit [OrderBot ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
lemma HasIntegrableVariation.sub (hX : HasIntegrableVariation X P)
    (hY : HasIntegrableVariation Y P) (hX_meas : ∀ t, StronglyMeasurable (X t)) :
    HasIntegrableVariation (X - Y) P := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg hX_meas

omit [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι]
  [TopologicalSpace.PseudoMetrizableSpace ι] in
lemma HasIntegrableVariation.const_smul [NormedSpace ℝ E] (hX : HasIntegrableVariation X P)
    (c : ℝ) :
    HasIntegrableVariation (c • X) P := by
  refine ⟨hX.1.smul c, ?_⟩
  have h (ω : Ω) : eVariationOn ((c • X) · ω) univ ≤ ‖c‖₊ * eVariationOn (X · ω) univ :=
    (lipschitzWith_smul c).lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
  calc ∫⁻ ω, eVariationOn ((c • X) · ω) univ ∂P
      ≤ ∫⁻ ω, ‖c‖₊ * eVariationOn (X · ω) univ ∂P := lintegral_mono h
    _ = ‖c‖₊ * ∫⁻ ω, eVariationOn (X · ω) univ ∂P := lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) hX.2

lemma HasLocallyIntegrableVariation.add (hX : HasLocallyIntegrableVariation X 𝓕 P)
    (hY : HasLocallyIntegrableVariation Y 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) :
    HasLocallyIntegrableVariation (X + Y) 𝓕 P :=
  Locally.map₂ (f := (· + ·)) (add_zero 0)
    (isStable_stronglyAdapted_rightContinuous.and isStable_hasIntegrableVariation)
    isStable_hasIntegrableVariation
    (fun _ _ hX hY ↦ hX.2.add hY fun t ↦ (hX.1.1 t).mono (𝓕.le t))
    (locally_and_of_isStable isStable_stronglyAdapted_rightContinuous ⟨hXa, hXc⟩ hX) hY

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
lemma HasLocallyIntegrableVariation.neg (hX : HasLocallyIntegrableVariation X 𝓕 P) :
    HasLocallyIntegrableVariation (-X) 𝓕 P :=
  Locally.map (g := (- ·)) neg_zero (fun _ hX ↦ hX.neg) hX

lemma HasLocallyIntegrableVariation.sub (hX : HasLocallyIntegrableVariation X 𝓕 P)
    (hY : HasLocallyIntegrableVariation Y 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) :
    HasLocallyIntegrableVariation (X - Y) 𝓕 P := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg hXa hXc

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] in
lemma HasLocallyIntegrableVariation.const_smul [NormedSpace ℝ E]
    (hX : HasLocallyIntegrableVariation X 𝓕 P) (c : ℝ) :
    HasLocallyIntegrableVariation (c • X) 𝓕 P :=
  Locally.map (g := (c • ·)) (smul_zero c) (fun _ hX ↦ hX.const_smul c) hX

end FiniteVariationAlgebra

end ProbabilityTheory

namespace ProbabilityTheory

/-! ### Definition of the compensator -/

section Defs

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A C : ι → Ω → F}

/-- `C` is a **compensator** (or dual predictable projection) of `A`: `C` is a predictable process
with finite variation and locally integrable variation, vanishing at `⊥`, such that `A - C` is a
local martingale. For an adapted process `A` with finite variation and locally integrable
variation, with values in a space with the Radon-Nikodym property, a compensator exists
(`ProbabilityTheory.HasLocallyIntegrableVariation.exists_isCompensator`) and is unique up to
indistinguishability (`ProbabilityTheory.IsCompensator.ae_eq`). -/
structure IsCompensator (A C : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop where
  isStronglyPredictable : IsStronglyPredictable 𝓕 C
  hasFiniteVariation : HasFiniteVariation C
  hasLocallyIntegrableVariation : HasLocallyIntegrableVariation C 𝓕 P
  bot_eq_zero : C ⊥ = 0
  isLocalMartingale_sub : IsLocalMartingale (A - C) 𝓕 P

/-- A local martingale has the compensator `0`. -/
lemma IsLocalMartingale.isCompensator_zero (hA : IsLocalMartingale A 𝓕 P) :
    IsCompensator A 0 𝓕 P where
  isStronglyPredictable := isStronglyPredictable_const 𝓕 0
  hasFiniteVariation := hasFiniteVariation_const 0
  hasLocallyIntegrableVariation := hasLocallyIntegrableVariation_zero
  bot_eq_zero := rfl
  isLocalMartingale_sub := by rwa [sub_zero]

open Classical in
/-- The **compensator** (or dual predictable projection) `Aᵖ` of a process `A` with values in a
normed space: a predictable process with finite variation and locally integrable variation,
vanishing at `⊥`, such that `A - Aᵖ` is a local martingale (see
`ProbabilityTheory.IsCompensator`), chosen if such a process exists, and `0` otherwise.

It exists for every adapted process with finite variation and locally integrable variation with
values in a space with the Radon-Nikodym property
(`ProbabilityTheory.HasLocallyIntegrableVariation.isCompensator_compensator`), and for every càdlàg
real local submartingale (`ProbabilityTheory.IsLocalSubmartingale.isCompensator_compensator`), and
it is then unique up to indistinguishability (`ProbabilityTheory.IsCompensator.compensator_ae_eq`).
For a càdlàg local submartingale, it is indistinguishable from the predictable part of the
Doob-Meyer decomposition (`ProbabilityTheory.compensator_eq_predictablePart`).

We use the convention `Aᵖ ⊥ = 0`, consistent with Stieltjes integrals over `(⊥, t]` and with
Doléans measures which do not charge `{⊥} × Ω`: the value `A ⊥` is part of the local martingale
`A - Aᵖ`. -/
noncomputable def compensator (A : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    ι → Ω → F :=
  if h : ∃ C, IsCompensator A C 𝓕 P then h.choose else 0

/-- If `A` has a compensator, then `compensator A 𝓕 P` is a compensator of `A`. -/
lemma isCompensator_compensator_of_exists (h : ∃ C, IsCompensator A C 𝓕 P) :
    IsCompensator A (compensator A 𝓕 P) 𝓕 P := by
  rw [compensator, dite_eq_left h]
  exact h.choose_spec

/-- If `A` has a compensator, then `compensator A 𝓕 P` is a compensator of `A`. -/
lemma IsCompensator.isCompensator_compensator (h : IsCompensator A C 𝓕 P) :
    IsCompensator A (compensator A 𝓕 P) 𝓕 P :=
  isCompensator_compensator_of_exists ⟨C, h⟩

/-- The compensator is predictable. -/
lemma isStronglyPredictable_compensator : IsStronglyPredictable 𝓕 (compensator A 𝓕 P) := by
  by_cases h : ∃ C, IsCompensator A C 𝓕 P
  · exact (isCompensator_compensator_of_exists h).isStronglyPredictable
  · rw [compensator, dite_eq_right h]
    exact isStronglyPredictable_const 𝓕 0

/-- The compensator is adapted. -/
lemma stronglyAdapted_compensator [MeasurableSpace ι] [OpensMeasurableSpace ι] :
    StronglyAdapted 𝓕 (compensator A 𝓕 P) :=
  isStronglyPredictable_compensator.stronglyAdapted

/-- The compensator has finite variation. -/
lemma hasFiniteVariation_compensator : HasFiniteVariation (compensator A 𝓕 P) := by
  by_cases h : ∃ C, IsCompensator A C 𝓕 P
  · exact (isCompensator_compensator_of_exists h).hasFiniteVariation
  · rw [compensator, dite_eq_right h]
    exact hasFiniteVariation_const 0

/-- The compensator has locally integrable variation. -/
lemma hasLocallyIntegrableVariation_compensator :
    HasLocallyIntegrableVariation (compensator A 𝓕 P) 𝓕 P := by
  by_cases h : ∃ C, IsCompensator A C 𝓕 P
  · exact (isCompensator_compensator_of_exists h).hasLocallyIntegrableVariation
  · rw [compensator, dite_eq_right h]
    exact hasLocallyIntegrableVariation_zero

/-- The compensator vanishes at `⊥`. -/
@[simp]
lemma compensator_bot : compensator A 𝓕 P ⊥ = 0 := by
  by_cases h : ∃ C, IsCompensator A C 𝓕 P
  · exact (isCompensator_compensator_of_exists h).bot_eq_zero
  · rw [compensator, dite_eq_right h]
    rfl

lemma compensator_bot_apply (ω : Ω) : compensator A 𝓕 P ⊥ ω = 0 := by simp

/-- The compensator has càdlàg paths. -/
lemma isCadlag_compensator [CompleteSpace F] (ω : Ω) : IsCadlag (compensator A 𝓕 P · ω) :=
  hasFiniteVariation_compensator.isCadlag ω

end Defs

/-! ### Compensator of a local submartingale -/

section Compensator

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] {A B C : ι → Ω → ℝ}

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The sum of a local submartingale and a local martingale is a local submartingale. -/
lemma IsLocalSubmartingale.add_isLocalMartingale (hA : IsLocalSubmartingale A 𝓕 P)
    (hB : IsLocalMartingale B 𝓕 P) :
    IsLocalSubmartingale (A + B) 𝓕 P :=
  Locally.map₂ (f := (· + ·)) (add_zero 0) isStable_submartingale isStable_martingale
    (fun _ _ hA hB ↦ ⟨hA.1.add_martingale hB.1, fun ω ↦ (hA.2 ω).add (hB.2 ω)⟩) hA hB

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- An adapted process with right-continuous monotone paths and locally integrable variation
(a process of the class `𝒜⁺_loc`) is a local submartingale. -/
lemma HasLocallyIntegrableVariation.isLocalSubmartingale
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω)) :
    IsLocalSubmartingale A 𝓕 P := by
  have hA_fv : HasFiniteVariation A := hasFiniteVariation_of_monotone hA_rc hA_mono
  have h_eq : posVariationProcess A = A - fun _ ↦ A ⊥ :=
    funext fun t ↦ funext fun ω ↦ posVariationProcess_of_monotone (hA_mono ω) t
  have h_sub : IsLocalSubmartingale (A - fun _ ↦ A ⊥) 𝓕 P := by
    rw [← h_eq]
    exact isLocalSubmartingale_of_monotone (hA_fv.stronglyAdapted_posVariationProcess hA)
      hA_fv.isRightContinuous_posVariationProcess
      (fun ω ↦ monotone_posVariationProcess (hA_fv.locallyBoundedVariationOn ω))
      (hA_int.hasLocallyIntegrableSup_posVariationProcess hA hA_fv)
  have h := h_sub.add_isLocalMartingale
    (isLocalMartingale_const_of_stronglyMeasurable (P := P) (hA ⊥))
  rwa [sub_add_cancel] at h

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- The positive variation process of an adapted process with finite variation and locally
integrable variation is a local submartingale with càdlàg paths. -/
lemma HasLocallyIntegrableVariation.isLocalSubmartingale_posVariationProcess
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    IsLocalSubmartingale (posVariationProcess A) 𝓕 P ∧
      ∀ ω, IsCadlag (posVariationProcess A · ω) :=
  ⟨isLocalSubmartingale_of_monotone (hA_fv.stronglyAdapted_posVariationProcess hA)
      hA_fv.isRightContinuous_posVariationProcess
      (fun ω ↦ monotone_posVariationProcess (hA_fv.locallyBoundedVariationOn ω))
      (hA_int.hasLocallyIntegrableSup_posVariationProcess hA hA_fv),
    fun ω ↦ (hasFiniteVariation_of_monotone hA_fv.isRightContinuous_posVariationProcess
      fun ω ↦ monotone_posVariationProcess (hA_fv.locallyBoundedVariationOn ω)).isCadlag ω⟩

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- The negative variation process of an adapted process with finite variation and locally
integrable variation is a local submartingale with càdlàg paths. -/
lemma HasLocallyIntegrableVariation.isLocalSubmartingale_negVariationProcess
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    IsLocalSubmartingale (negVariationProcess A) 𝓕 P ∧
      ∀ ω, IsCadlag (negVariationProcess A · ω) :=
  ⟨isLocalSubmartingale_of_monotone (hA_fv.stronglyAdapted_negVariationProcess hA)
      hA_fv.isRightContinuous_negVariationProcess
      (fun ω ↦ monotone_negVariationProcess (hA_fv.locallyBoundedVariationOn ω))
      (hA_int.hasLocallyIntegrableSup_negVariationProcess hA hA_fv),
    fun ω ↦ (hasFiniteVariation_of_monotone hA_fv.isRightContinuous_negVariationProcess
      fun ω ↦ monotone_negVariationProcess (hA_fv.locallyBoundedVariationOn ω)).isCadlag ω⟩

/-- The predictable part of the Doob-Meyer decomposition of a càdlàg local submartingale is a
compensator. -/
lemma IsLocalSubmartingale.isCompensator_predictablePart (hA : IsLocalSubmartingale A 𝓕 P)
    (hA_cadlag : ∀ ω, IsCadlag (A · ω)) :
    IsCompensator A (hA.predictablePart A hA_cadlag) 𝓕 P where
  isStronglyPredictable := hA.isStronglyPredictable_predictablePart hA_cadlag
  hasFiniteVariation := hasFiniteVariation_of_monotone
    (fun ω ↦ (hA.cadlag_predictablePart hA_cadlag ω).isRightContinuous)
    (hA.monotone_predictablePart hA_cadlag)
  hasLocallyIntegrableVariation :=
    (hA.hasLocallyIntegrableSup_predictablePart hA_cadlag).hasLocallyIntegrableVariation_of_monotone
      (hA.isStronglyPredictable_predictablePart hA_cadlag).stronglyAdapted
      (fun ω ↦ (hA.cadlag_predictablePart hA_cadlag ω).isRightContinuous)
      (hA.monotone_predictablePart hA_cadlag) (hA.predictablePart_bot hA_cadlag)
  bot_eq_zero := hA.predictablePart_bot hA_cadlag
  isLocalMartingale_sub := by
    have h := hA.martingalePart_add_predictablePart hA_cadlag
    nth_rw 1 [h]
    rw [add_sub_cancel_right]
    exact hA.isLocalMartingale_martingalePart hA_cadlag

/-- The compensator of a càdlàg local submartingale is a compensator. -/
lemma IsLocalSubmartingale.isCompensator_compensator (hA : IsLocalSubmartingale A 𝓕 P)
    (hA_cadlag : ∀ ω, IsCadlag (A · ω)) :
    IsCompensator A (compensator A 𝓕 P) 𝓕 P :=
  (hA.isCompensator_predictablePart hA_cadlag).isCompensator_compensator

/-- A càdlàg local submartingale minus its compensator is a local martingale. -/
lemma IsLocalSubmartingale.isLocalMartingale_sub_compensator (hA : IsLocalSubmartingale A 𝓕 P)
    (hA_cadlag : ∀ ω, IsCadlag (A · ω)) :
    IsLocalMartingale (A - compensator A 𝓕 P) 𝓕 P :=
  (hA.isCompensator_compensator hA_cadlag).isLocalMartingale_sub

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- A compensator with monotone paths has locally integrable supremum. -/
lemma IsCompensator.hasLocallyIntegrableSup_of_monotone (hC : IsCompensator A C 𝓕 P)
    (hC_mono : ∀ ω, Monotone (C · ω)) :
    HasLocallyIntegrableSup C 𝓕 P := by
  have h_eq : posVariationProcess C = C := funext fun t ↦ funext fun ω ↦ by
    rw [posVariationProcess_of_monotone (hC_mono ω) t, hC.bot_eq_zero, Pi.zero_apply, sub_zero]
  rw [← h_eq]
  exact hC.hasLocallyIntegrableVariation.hasLocallyIntegrableSup_posVariationProcess
    hC.isStronglyPredictable.stronglyAdapted hC.hasFiniteVariation

end Compensator

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℕ → Ω → ℝ}
    (hA : IsLocalSubmartingale A 𝓕 P) :
    IsCompensator A (compensator A 𝓕 P) 𝓕 P :=
  hA.isCompensator_compensator fun _ ↦ isCadlag_of_locallyFiniteOrder _

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℝ≥0 → Ω → ℝ}
    (hA : IsLocalSubmartingale A 𝓕 P) (hA_cadlag : ∀ ω, IsCadlag (A · ω)) :
    IsLocalMartingale (A - compensator A 𝓕 P) 𝓕 P :=
  hA.isLocalMartingale_sub_compensator hA_cadlag

end Examples
