/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.FiniteVariation.Process
public import BrownianMotion.SquareIntegrable.DoobMeyerLocalUnique
public import BrownianMotion.StochasticIntegral.SquareIntegrable

/-! # Semimartingales

A process `X` is a semimartingale if it is adapted with càdlàg paths and can be written
`X = X ⊥ + M + A`, in which `M` is a local martingale and `A` is an adapted process with finite
variation, both vanishing at `⊥`.

## Main definitions

* `ProbabilityTheory.IsSemimartingaleDecomposition X M A 𝓕 P`: `X = X ⊥ + M + A` is a
  semimartingale decomposition of `X`.
* `ProbabilityTheory.IsSemimartingale X 𝓕 P`: `X` is a semimartingale.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.congr`: an adapted càdlàg process indistinguishable from a
  local martingale is a local martingale.
* `ProbabilityTheory.IsSemimartingale.of_ae_eq`: a process is a semimartingale as soon as it is
  adapted and càdlàg and is almost surely equal to `X ⊥ + M + A` for a local martingale `M` and an
  adapted process `A` with finite variation.
* `ProbabilityTheory.IsSemimartingale.of_isLocallySquareIntegrable`: Métivier's definition, with a
  locally square-integrable martingale `M`, gives a semimartingale.
* `ProbabilityTheory.IsLocalMartingale.isSemimartingale`,
  `ProbabilityTheory.HasFiniteVariation.isSemimartingale`: adapted càdlàg local martingales and
  adapted processes with finite variation are semimartingales.
* `ProbabilityTheory.isSemimartingale_of_locallyFiniteOrder`: in discrete time (for example for
  `ι = ℕ`), every adapted process is a semimartingale.

## Implementation notes

We use the definition of He, Wang and Yan: `M` is a local martingale, not necessarily locally square
integrable as in Métivier's book. The two definitions are equivalent by the fundamental theorem of
local martingales, which is not proved here.

The decomposition `X = X ⊥ + M + A` is required to hold everywhere, and `M ⊥ = A ⊥ = 0`
everywhere. Then `M = X - X ⊥ - A` is determined by `X` and `A`. The constructor
`ProbabilityTheory.IsSemimartingale.of_ae_eq` builds such a decomposition from one which holds
only up to indistinguishability.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.7.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

section LocalMartingale

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero process is a local martingale. -/
lemma isLocalMartingale_zero : IsLocalMartingale (0 : ι → Ω → E) 𝓕 P :=
  Martingale.IsLocalMartingale (martingale_zero E 𝓕 P) fun _ ↦ IsCadlag.const

end LocalMartingale

section Defs

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `X = X ⊥ + M + A` is a **semimartingale decomposition** of the process `X`: `M` is a local
martingale, `A` is an adapted process with finite variation, `M ⊥ = A ⊥ = 0` and
`X t ω = X ⊥ ω + M t ω + A t ω` for all `t` and `ω`. -/
structure IsSemimartingaleDecomposition (X M A : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop where
  isLocalMartingale : IsLocalMartingale M 𝓕 P
  stronglyAdapted : StronglyAdapted 𝓕 A
  hasFiniteVariation : HasFiniteVariation A
  localMartingale_bot : M ⊥ = 0
  finiteVariation_bot : A ⊥ = 0
  eq_add (t : ι) (ω : Ω) : X t ω = X ⊥ ω + M t ω + A t ω

/-- A **semimartingale** is an adapted process with càdlàg paths which admits a semimartingale
decomposition `X = X ⊥ + M + A`, with `M` a local martingale and `A` an adapted process with finite
variation, both vanishing at `⊥` (see `ProbabilityTheory.IsSemimartingaleDecomposition`). -/
structure IsSemimartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 X
  isCadlag : ∀ ω, IsCadlag (X · ω)
  exists_isSemimartingaleDecomposition : ∃ M A, IsSemimartingaleDecomposition X M A 𝓕 P

variable {X M A : ι → Ω → F}

namespace IsSemimartingaleDecomposition

/-- In a semimartingale decomposition `X = X ⊥ + M + A`, the local martingale part is
`M = X - X ⊥ - A`. -/
lemma localMartingale_eq (h : IsSemimartingaleDecomposition X M A 𝓕 P) :
    M = fun t ω ↦ X t ω - X ⊥ ω - A t ω := by
  ext t ω
  rw [h.eq_add t ω]
  abel

/-- In a semimartingale decomposition `X = X ⊥ + M + A`, `M t ω = X t ω - X ⊥ ω - A t ω`. -/
lemma localMartingale_apply (h : IsSemimartingaleDecomposition X M A 𝓕 P) (t : ι) (ω : Ω) :
    M t ω = X t ω - X ⊥ ω - A t ω := by
  rw [h.localMartingale_eq]

/-- The local martingale part of a semimartingale decomposition of an adapted process is
adapted. -/
lemma stronglyAdapted_localMartingale (h : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 M := by
  rw [h.localMartingale_eq]
  exact (hX.sub fun t ↦ (hX ⊥).mono (𝓕.mono bot_le)).sub h.stronglyAdapted

end IsSemimartingaleDecomposition

namespace IsSemimartingale

/-- A semimartingale has right-continuous paths. -/
lemma isRightContinuous (hX : IsSemimartingale X 𝓕 P) (ω : Ω) : IsRightContinuous (X · ω) :=
  (hX.isCadlag ω).isRightContinuous

/-- The values of a semimartingale are strongly measurable. -/
lemma stronglyMeasurable (hX : IsSemimartingale X 𝓕 P) (t : ι) : StronglyMeasurable (X t) :=
  (hX.stronglyAdapted t).mono (𝓕.le t)

end IsSemimartingale

/-- An adapted process `A` with finite variation and càdlàg paths is a semimartingale, with
`M = 0` and finite variation part `A - A ⊥`. See `ProbabilityTheory.HasFiniteVariation.isCadlag`
for the càdlàg property of processes with finite variation with values in a complete space. -/
lemma HasFiniteVariation.isSemimartingale_of_isCadlag (hA_fv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) (hA_cadlag : ∀ ω, IsCadlag (A · ω)) :
    IsSemimartingale A 𝓕 P :=
  ⟨hA, hA_cadlag, 0, A - fun _ ↦ A ⊥, isLocalMartingale_zero,
    hA.sub fun _ ↦ (hA ⊥).mono (𝓕.mono bot_le), hA_fv.sub_bot, rfl, by ext; simp,
    fun t ω ↦ by simp⟩

/-- **Semimartingales in discrete time**: if the index set is a locally finite order (for example
`ℕ`), every adapted process is a semimartingale, with `M = 0` and `A = X - X ⊥`. -/
theorem isSemimartingale_of_locallyFiniteOrder [LocallyFiniteOrder ι] (hX : StronglyAdapted 𝓕 X) :
    IsSemimartingale X 𝓕 P :=
  (hasFiniteVariation_of_locallyFiniteOrder X).isSemimartingale_of_isCadlag hX
    fun _ ↦ isCadlag_of_locallyFiniteOrder _

end Defs

section FiniteVariation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : ι → Ω → F}

/-- An adapted process with finite variation is a semimartingale. -/
theorem HasFiniteVariation.isSemimartingale (hA_fv : HasFiniteVariation A)
    (hA : StronglyAdapted 𝓕 A) :
    IsSemimartingale A 𝓕 P :=
  hA_fv.isSemimartingale_of_isCadlag hA hA_fv.isCadlag

end FiniteVariation

section Constructors

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {X M A : ι → Ω → F}

/-- A process `X` is a semimartingale as soon as it is adapted with càdlàg paths and almost surely
`X = X ⊥ + M + A` for a local martingale `M` and an adapted process `A` with finite variation.
The values of `M` and `A` at `⊥` are arbitrary. -/
theorem IsSemimartingale.of_ae_eq (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hM : IsLocalMartingale M 𝓕 P) (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) :
    IsSemimartingale X 𝓕 P := by
  -- the new finite variation part `A - A ⊥` and local martingale part `X - X ⊥ - (A - A ⊥)`
  set A' : ι → Ω → F := A - fun _ ↦ A ⊥ with hA'_def
  set M' : ι → Ω → F := fun t ω ↦ X t ω - X ⊥ ω - A' t ω with hM'_def
  have hA' : StronglyAdapted 𝓕 A' := hA.sub fun t ↦ (hA ⊥).mono (𝓕.mono bot_le)
  have hA'_fv : HasFiniteVariation A' := hA_fv.sub_bot
  have hM' : StronglyAdapted 𝓕 M' := (hX.sub fun t ↦ (hX ⊥).mono (𝓕.mono bot_le)).sub hA'
  have hM'_cadlag (ω : Ω) : IsCadlag (M' · ω) :=
    ((hX_cadlag ω).sub IsCadlag.const).sub (hA'_fv.isCadlag ω)
  refine ⟨hX, hX_cadlag, M', A', ⟨?_, hA', hA'_fv, ?_, ?_, fun t ω ↦ ?_⟩⟩
  · -- `M'` is indistinguishable from the local martingale `M - M ⊥`
    refine hM.sub_bot.congr hM' hM'_cadlag ?_
    filter_upwards [hXMA] with ω hω t
    have h_bot := hω ⊥
    simp only [hM'_def, hA'_def, Pi.sub_apply]
    rw [hω t]
    have : M ⊥ ω + A ⊥ ω = 0 := by
      have h := congrArg (· - X ⊥ ω) h_bot
      simp only [sub_self, add_assoc, add_sub_cancel_left] at h
      exact h.symm
    rw [← sub_eq_zero]
    calc M t ω - M ⊥ ω - (X ⊥ ω + M t ω + A t ω - X ⊥ ω - (A t ω - A ⊥ ω))
        = -(M ⊥ ω + A ⊥ ω) := by abel
      _ = 0 := by rw [this, neg_zero]
  · ext ω
    simp [hM'_def, hA'_def]
  · ext ω
    simp [hA'_def]
  · simp only [hM'_def]
    abel

/-- **Métivier's definition of semimartingales**: a process `X` is a semimartingale as soon as it
is adapted with càdlàg paths and almost surely `X = X ⊥ + M + A` for a locally square-integrable
martingale `M` and an adapted process `A` with finite variation. -/
theorem IsSemimartingale.of_isLocallySquareIntegrable (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) :
    IsSemimartingale X 𝓕 P :=
  .of_ae_eq hX hX_cadlag (hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hA hA_fv hXMA

/-- An adapted process with càdlàg paths which is indistinguishable from a semimartingale is a
semimartingale. -/
lemma IsSemimartingale.of_indistinguishable {X Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    IsSemimartingale X 𝓕 P := by
  obtain ⟨M, A, hMA⟩ := hY.exists_isSemimartingaleDecomposition
  refine .of_ae_eq hX hX_cadlag hMA.isLocalMartingale hMA.stronglyAdapted hMA.hasFiniteVariation ?_
  filter_upwards [h] with ω hω t
  rw [hω t, hω ⊥, hMA.eq_add t ω]

/-- An adapted local martingale with càdlàg paths is a semimartingale. -/
theorem IsLocalMartingale.isSemimartingale (hM : IsLocalMartingale M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsSemimartingale M 𝓕 P :=
  .of_ae_eq hM_adapted hM_cadlag hM.sub_bot (stronglyAdapted_zero F 𝓕)
    (hasFiniteVariation_const 0) (ae_of_all _ fun ω t ↦ by simp)

/-- A martingale with càdlàg paths is a semimartingale. -/
theorem _root_.MeasureTheory.Martingale.isSemimartingale (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsSemimartingale M 𝓕 P :=
  (Martingale.IsLocalMartingale hM hM_cadlag).isSemimartingale hM.stronglyAdapted hM_cadlag

end Constructors

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} (hX : StronglyAdapted 𝓕 X) :
    IsSemimartingale X 𝓕 P :=
  isSemimartingale_of_locallyFiniteOrder hX

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} (hX : StronglyAdapted 𝓕 X)
    (hX_fv : HasFiniteVariation X) :
    IsSemimartingale X 𝓕 P :=
  hX_fv.isSemimartingale hX

example {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → F} (hM : IsLocalMartingale M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsSemimartingale M 𝓕 P :=
  hM.isSemimartingale hM_adapted hM_cadlag

example {𝓕 : Filtration ℕ mΩ} {X M A : ℕ → Ω → F} (hX : StronglyAdapted 𝓕 X)
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) :
    IsSemimartingale X 𝓕 P :=
  .of_isLocallySquareIntegrable hX (fun _ ↦ isCadlag_of_locallyFiniteOrder _) hM hA hA_fv hXMA

end Examples
