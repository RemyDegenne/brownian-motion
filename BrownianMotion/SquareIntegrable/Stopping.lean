/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Basic
public import BrownianMotion.StochasticIntegral.QuadraticVariation

/-! # Stopping and the predictable quadratic variation

The predictable quadratic variation commutes with stopping: `⟨X^τ⟩ = ⟨X⟩^τ` up to
indistinguishability, for the stopped process `X^τ = stoppedProcess X τ`. The version for the
process `1_{τ > ⊥} X^τ` used in localization is `ProbabilityTheory.predQuadVariation_stopIndicator`.

## Main statements

* `ProbabilityTheory.isLocallySquareIntegrable_const_of_stronglyMeasurable`: a process constant in
  time with an `𝓕 ⊥`-measurable value is locally square-integrable.
* `ProbabilityTheory.IsLocallySquareIntegrable.stoppedProcess`: a stopped locally square-integrable
  adapted process is locally square-integrable.
* `ProbabilityTheory.predQuadVariation_stoppedProcess`: `⟨X^τ⟩ = ⟨X⟩^τ`.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §2.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {X : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] [CompleteSpace E] in
/-- A process constant in time, whose value is `𝓕 ⊥`-measurable, is locally square-integrable. -/
lemma isLocallySquareIntegrable_const_of_stronglyMeasurable {f : Ω → E}
    (hf : StronglyMeasurable[𝓕 ⊥] f) :
    IsLocallySquareIntegrable (fun _ ↦ f) 𝓕 P := by
  refine locally_const_of_stronglyMeasurable hf fun n ↦ ?_
  have hS : MeasurableSet[𝓕 ⊥] {ω | ‖f ω‖ ≤ n} :=
    measurableSet_le hf.norm.measurable measurable_const
  have h_int := integrable_indicator_norm_le (P := P) hf n
  have h_memLp : MemLp ({ω | ‖f ω‖ ≤ n}.indicator f) 2 P := by
    refine MemLp.of_bound h_int.aestronglyMeasurable n (ae_of_all _ fun ω ↦ ?_)
    by_cases h : ‖f ω‖ ≤ n
    · simpa [Set.indicator_of_mem (show ω ∈ {ω | ‖f ω‖ ≤ n} from h)] using h
    · simp [Set.indicator_of_notMem (show ω ∉ {ω | ‖f ω‖ ≤ n} from h)]
  refine ⟨martingale_const_fun 𝓕 P (hf.indicator hS) h_int, fun _ ↦ IsCadlag.const, ?_⟩
  rw [iSup_const]
  exact h_memLp.eLpNorm_lt_top

/-- The predictable quadratic variation of the zero process vanishes. -/
lemma ae_predQuadVariation_zero : ∀ᵐ ω ∂P, ∀ t, predQuadVariation (0 : ι → Ω → E) P 𝓕 t ω = 0 := by
  have h0 : IsLocallySquareIntegrable (0 : ι → Ω → E) 𝓕 P :=
    isLocallySquareIntegrable_const_of_stronglyMeasurable (f := 0) stronglyMeasurable_zero
  filter_upwards [predQuadVariation_const_smul h0 (fun _ ↦ IsCadlag.const) 0] with ω hω t
  simpa using hω t

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] [CompleteSpace E] [IsFiniteMeasure P] [OrderTopology ι] [NormedSpace ℝ E] in
omit [TopologicalSpace ι] in
/-- The stopped process `X^τ` is the sum of `1_{τ > ⊥} X^τ` and of the process constant in time
equal to `1_{τ = ⊥} X ⊥`. -/
lemma stoppedProcess_eq_stopIndicator_add (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    stoppedProcess X τ
      = stopIndicator τ X + fun _ ↦ {ω | τ ω ≤ ((⊥ : ι) : WithTop ι)}.indicator (X ⊥) := by
  ext t ω
  simp only [Pi.add_apply]
  rw [stopIndicator_apply]
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · have h' : ω ∈ {ω | τ ω ≤ ((⊥ : ι) : WithTop ι)} := by simp [h]
    rw [ite_eq_right (by simp [h]), zero_add, Set.indicator_of_mem h', stoppedProcess, h,
      min_eq_right bot_le, ← WithTop.coe_bot, WithTop.untopA_coe]
  · have h' : ω ∉ {ω | τ ω ≤ ((⊥ : ι) : WithTop ι)} := not_le.2 h
    rw [ite_eq_left h, Set.indicator_of_notMem h', add_zero]
    rfl

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
omit [MeasurableSpace ι] [BorelSpace ι] in
/-- A stopped locally square-integrable adapted process is locally square-integrable. -/
lemma IsLocallySquareIntegrable.stoppedProcess (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_adapt : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocallySquareIntegrable (stoppedProcess X τ) 𝓕 P := by
  have h₁ : IsLocallySquareIntegrable (stopIndicator τ X) 𝓕 P :=
    isStable_isSquareIntegrable.locally X hX τ hτ
  rw [stoppedProcess_eq_stopIndicator_add]
  exact h₁.add
    (isLocallySquareIntegrable_const_of_stronglyMeasurable ((hX_adapt ⊥).indicator (hτ ⊥)))

/-- **Stopping the predictable quadratic variation**: for a locally square-integrable adapted
process `X` with càdlàg paths and a stopping time `τ`, `⟨X^τ⟩` and `⟨X⟩^τ` are
indistinguishable. -/
theorem predQuadVariation_stoppedProcess (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX_adapt : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨stoppedProcess X τ; P, 𝓕⟩ₘ t ω = stoppedProcess ⟨X; P, 𝓕⟩ₘ τ t ω := by
  set S := {ω | τ ω ≤ ((⊥ : ι) : WithTop ι)} with hS_def
  have hS : MeasurableSet[𝓕 ⊥] S := hτ ⊥
  have h_stop : stoppedProcess ⟨X; P, 𝓕⟩ₘ τ = stopIndicator τ ⟨X; P, 𝓕⟩ₘ := by
    rw [stoppedProcess_eq_stopIndicator_add, predQuadVariation_bot]
    ext t ω
    simp
  have hXτ_cadlag (ω : Ω) : IsCadlag (stoppedProcess X τ · ω) := by
    rw [stoppedProcess_eq_stopIndicator_add]
    exact (isCadlag_stopIndicator hX_cadlag hτ ω).add IsCadlag.const
  rw [h_stop]
  refine predQuadVariation_eq_of_isLocalMartingale (hX.stoppedProcess hX_adapt hτ) hXτ_cadlag ?_
    (isStable_isStronglyPredictable ⟨X; P, 𝓕⟩ₘ isStronglyPredictable_predQuadVariation τ hτ)
    (isStable_rightContinuous ⟨X; P, 𝓕⟩ₘ
      (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous) τ hτ)
    (fun ω ↦ (monotone_predQuadVariation ω).stoppedProcess_indicator _ _)
    (isStable_hasLocallyIntegrableSup ⟨X; P, 𝓕⟩ₘ hasLocallyIntegrableSup_predQuadVariation τ hτ)
    (ae_of_all _ fun ω ↦ by simp [stopIndicator_bot_apply])
  have h₁ : IsLocalMartingale
      (fun t ω ↦ ‖stopIndicator τ X t ω‖ ^ 2 - stopIndicator τ ⟨X; P, 𝓕⟩ₘ t ω) 𝓕 P := by
    have h := isStable_martingale.locally _
      (isLocalMartingale_sq_norm_sub_predQuadVariation hX hX_cadlag) τ hτ
    rw [stoppedProcess_indicator_eq_stopIndicator,
      stopIndicator_comp₂ (f := fun (x : E) (a : ℝ) ↦ ‖x‖ ^ 2 - a) (by simp)] at h
    exact h
  have h₂ := isLocalMartingale_const_of_stronglyMeasurable (P := P)
    (((hX_adapt ⊥).norm.pow 2).indicator hS)
  convert h₁.add h₂ using 1
  ext t ω
  simp only [stoppedProcess_eq_stopIndicator_add, Pi.add_apply]
  by_cases hω : ω ∈ S
  · have hτω : τ ω = ⊥ := le_bot_iff.1 (by simpa [hS_def] using hω)
    simp [hω, stopIndicator_apply_of_eq_bot hτω, hτω]
  · have hτω : τ ω ≠ ⊥ := fun h ↦ hω (by simp [hS_def, h])
    simp [hω, hτω]

section Examples

open scoped NNReal

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → E}
    (hX : IsLocallySquareIntegrable X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX_adapt : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨stoppedProcess X τ; P, 𝓕⟩ₘ t ω = stoppedProcess ⟨X; P, 𝓕⟩ₘ τ t ω :=
  predQuadVariation_stoppedProcess hX hX_cadlag hX_adapt hτ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → E}
    (hX : IsLocallySquareIntegrable X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX_adapt : StronglyAdapted 𝓕 X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨stoppedProcess X τ; P, 𝓕⟩ₘ t ω = stoppedProcess ⟨X; P, 𝓕⟩ₘ τ t ω :=
  predQuadVariation_stoppedProcess hX hX_cadlag hX_adapt hτ

end Examples

end ProbabilityTheory
