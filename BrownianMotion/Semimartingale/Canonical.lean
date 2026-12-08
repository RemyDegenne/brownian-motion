/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Banach
public import BrownianMotion.Compensator.PredictableLocallyIntegrable

/-! # Canonical decomposition of special semimartingales with values in a Banach space

A special semimartingale `X` with values in a Banach space with the Radon-Nikodym property admits a
canonical decomposition `X = X ⊥ + M + A` in which `A` is predictable: if `X = X ⊥ + M + A` is a
decomposition in which `A` has locally integrable variation, then `X = X ⊥ + (M + A - Aᵖ) + Aᵖ` is
one, for the compensator `Aᵖ` of `A`. Since a predictable process with finite variation has locally
integrable variation, the canonical decomposition is unique up to indistinguishability among all
the decompositions with a predictable finite variation part, and a semimartingale is special if
and only if it admits a decomposition with a predictable finite variation part.

## Main statements

* `ProbabilityTheory.IsSemimartingaleDecomposition.compensator`: from a decomposition with a
  finite variation part of locally integrable variation to the canonical decomposition.
* `ProbabilityTheory.IsSpecialSemimartingale.exists_isStronglyPredictable`: existence of the
  canonical decomposition of a special semimartingale with values in a space with the
  Radon-Nikodym property (He-Wang-Yan 8.2).
* `ProbabilityTheory.IsSemimartingaleDecomposition.ae_eq_finiteVariation_of_isStronglyPredictable`,
  `ProbabilityTheory.IsSemimartingaleDecomposition.ae_eq_localMartingale_of_isStronglyPredictable`:
  uniqueness of the canonical decomposition among decompositions with a predictable finite
  variation part.
* `ProbabilityTheory.IsSemimartingale.isSpecialSemimartingale_iff_exists_isStronglyPredictable`: a
  semimartingale is special iff it admits a decomposition with a predictable finite variation part.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 15.8.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [Approximable 𝓕 P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X M A N B : ι → Ω → F}

section Existence

variable [HasRadonNikodymProp F]

/-- If `X = X ⊥ + M + A` is a semimartingale decomposition in which `A` has locally integrable
variation, with values in a space with the Radon-Nikodym property, then
`X = X ⊥ + (M + A - Aᵖ) + Aᵖ`, for the compensator `Aᵖ` of `A`, is a semimartingale decomposition
with a predictable finite variation part: the canonical decomposition of `X`. -/
theorem IsSemimartingaleDecomposition.compensator
    (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) :
    IsSemimartingaleDecomposition X (M + A - compensator A 𝓕 P) (compensator A 𝓕 P)
      𝓕 P where
  isLocalMartingale := by
    have := HasRadonNikodymProp.completeSpace F
    rw [add_sub_assoc]
    exact h.isLocalMartingale.add
      (hA_int.isLocalMartingale_sub_compensator h.stronglyAdapted h.hasFiniteVariation)
  stronglyAdapted := isStronglyPredictable_compensator.stronglyAdapted
  hasFiniteVariation := hasFiniteVariation_compensator
  localMartingale_bot := by simp [h.localMartingale_bot, h.finiteVariation_bot]
  finiteVariation_bot := compensator_bot
  eq_add t ω := by
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [h.eq_add t ω]
    abel

/-- **Canonical decomposition of a special semimartingale** (He-Wang-Yan 8.2): a special
semimartingale with values in a space with the Radon-Nikodym property admits a semimartingale
decomposition `X = X ⊥ + M + A` in which `A` is predictable with locally integrable variation. It
is unique up to indistinguishability, see
`ProbabilityTheory.IsSemimartingaleDecomposition.ae_eq_finiteVariation_of_isStronglyPredictable`.
-/
theorem IsSpecialSemimartingale.exists_isStronglyPredictable
    (hX : IsSpecialSemimartingale X 𝓕 P) :
    ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧
      HasLocallyIntegrableVariation A 𝓕 P := by
  obtain ⟨M, A, h, hA_int⟩ := hX.exists_hasLocallyIntegrableVariation
  exact ⟨_, _, h.compensator hA_int, isStronglyPredictable_compensator,
    hasLocallyIntegrableVariation_compensator⟩

end Existence

section Uniqueness

variable [CompleteSpace F]

/-- **Uniqueness of the canonical decomposition**: if `X = X ⊥ + M + A = X ⊥ + N + B` are two
semimartingale decompositions in which `A` and `B` are predictable, then `A` and `B` are
indistinguishable. Unlike
`ProbabilityTheory.IsSemimartingaleDecomposition.ae_eq_of_isStronglyPredictable`, no integrability
is assumed: a predictable process with finite variation has locally integrable variation. -/
theorem IsSemimartingaleDecomposition.ae_eq_finiteVariation_of_isStronglyPredictable
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω :=
  h.ae_eq_of_isStronglyPredictable hA
    (IsStronglyPredictable.hasLocallyIntegrableVariation hA h.hasFiniteVariation) h' hB
    (IsStronglyPredictable.hasLocallyIntegrableVariation hB h'.hasFiniteVariation)

/-- **Uniqueness of the canonical decomposition**: if `X = X ⊥ + M + A = X ⊥ + N + B` are two
semimartingale decompositions in which `A` and `B` are predictable, then `M` and `N` are
indistinguishable. -/
theorem IsSemimartingaleDecomposition.ae_eq_localMartingale_of_isStronglyPredictable
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω :=
  h.ae_eq_of_isStronglyPredictable' hA
    (IsStronglyPredictable.hasLocallyIntegrableVariation hA h.hasFiniteVariation) h' hB
    (IsStronglyPredictable.hasLocallyIntegrableVariation hB h'.hasFiniteVariation)

omit [Approximable 𝓕 P] in
/-- A semimartingale which admits a decomposition `X = X ⊥ + M + A` with `A` predictable is
special. -/
lemma IsSemimartingaleDecomposition.isSpecialSemimartingale_of_isStronglyPredictable
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  ⟨hX, hX_cadlag, M, A, h,
    IsStronglyPredictable.hasLocallyIntegrableVariation hA h.hasFiniteVariation⟩

/-- **Characterization of special semimartingales** (He-Wang-Yan 8.2): a semimartingale with values
in a space with the Radon-Nikodym property is special iff it admits a semimartingale decomposition
`X = X ⊥ + M + A` with `A` predictable. -/
theorem IsSemimartingale.isSpecialSemimartingale_iff_exists_isStronglyPredictable
    [HasRadonNikodymProp F] (hX : IsSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P ↔
      ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A := by
  refine ⟨fun h ↦ ?_, fun ⟨M, A, h, hA⟩ ↦
    h.isSpecialSemimartingale_of_isStronglyPredictable hA hX.stronglyAdapted hX.isCadlag⟩
  obtain ⟨M, A, h, hA, -⟩ := h.exists_isStronglyPredictable
  exact ⟨M, A, h, hA⟩

end Uniqueness

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HasRadonNikodymProp F]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSpecialSemimartingale X 𝓕 P) :
    ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧
      HasLocallyIntegrableVariation A 𝓕 P :=
  hX.exists_isStronglyPredictable

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSpecialSemimartingale X 𝓕 P) :
    ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧
      HasLocallyIntegrableVariation A 𝓕 P :=
  hX.exists_isStronglyPredictable

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X M A N B : ℕ → Ω → F}
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω :=
  have := HasRadonNikodymProp.completeSpace F
  h.ae_eq_finiteVariation_of_isStronglyPredictable hA h' hB

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    {X M A N B : ℝ≥0 → Ω → F}
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (h' : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω :=
  have := HasRadonNikodymProp.completeSpace F
  h.ae_eq_finiteVariation_of_isStronglyPredictable hA h' hB

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P ↔
      ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A :=
  have := HasRadonNikodymProp.completeSpace F
  hX.isSpecialSemimartingale_iff_exists_isStronglyPredictable

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P ↔
      ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A :=
  have := HasRadonNikodymProp.completeSpace F
  hX.isSpecialSemimartingale_iff_exists_isStronglyPredictable

end Examples
