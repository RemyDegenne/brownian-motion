/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Theorem

/-!
# Hilbert-valued processes with a control process are semimartingales

An adapted process with càdlàg paths and values in a separable Hilbert space `H`, which has a
control process for the elementary integral of simple processes with values in the dual `H →L[ℝ] ℝ`,
is a semimartingale (Métivier, 23.14). Together with the existence of control processes for
semimartingales (`IsSemimartingale.exists_isControlProcess`), this characterizes the `H`-valued
semimartingales.

A process with a control process is a good integrator (`IsControlProcess.isGoodIntegrator`), hence
a semimartingale by the Bichteler–Dellacherie theorem (`IsGoodIntegrator.isSemimartingale_eval`).

For `H = ℝ`, the real integrands and the integrands in `ℝ →L[ℝ] ℝ` give the same elementary
integrals, so that a real adapted càdlàg process with a control process for the real integrands is
a semimartingale (Métivier, 23.11). The class of integrators of the control-process construction of
the stochastic integral cannot be enlarged.

## Main statements

* `IsControlProcess.isSemimartingale_eval`: an adapted càdlàg process with values in a separable
  Hilbert space which has a control process is a semimartingale.
* `isSemimartingale_iff_exists_isControlProcess_eval`: an adapted càdlàg process with values in a
  separable Hilbert space is a semimartingale if and only if it has a control process.
* `IsControlProcess.isSemimartingale`, `isSemimartingale_iff_exists_isControlProcess`: the same for
  real processes and real integrands.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.11 and 23.14.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] {A : ι → Ω → ℝ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {X : ι → Ω → H}

/-- **A Hilbert-valued process with a control process is a semimartingale** (Métivier, 23.14): an
adapted process with càdlàg paths and values in a separable Hilbert space `H`, which has a control
process for the elementary integral of simple processes with values in `H →L[ℝ] ℝ`, is a
semimartingale. -/
theorem IsControlProcess.isSemimartingale_eval
    (hA : IsControlProcess (.id ℝ (H →L[ℝ] ℝ)) X A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P :=
  (hA.isGoodIntegrator fun t ↦ (hX t).mono (𝓕.le t)).isSemimartingale_eval hX hX_cadlag

/-- **Characterization of Hilbert-valued semimartingales by control processes** (Métivier, 23.14):
an adapted process with càdlàg paths and values in a separable Hilbert space `H` is a semimartingale
if and only if it has a control process for the elementary integral of simple processes with values
in `H →L[ℝ] ℝ`. -/
theorem isSemimartingale_iff_exists_isControlProcess_eval (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (.id ℝ (H →L[ℝ] ℝ)) X A 𝓕 P :=
  ⟨fun h ↦ h.exists_isControlProcess _, fun ⟨_, hA⟩ ↦ hA.isSemimartingale_eval hX hX_cadlag⟩

section Real

variable {X : ι → Ω → ℝ}

/-- **A process with a control process is a semimartingale** (Métivier, 23.11): a real adapted
process with càdlàg paths which has a control process for the elementary integral is a
semimartingale. This is the case `H = ℝ` of `IsControlProcess.isSemimartingale_eval`, through the
real Bichteler–Dellacherie theorem. -/
theorem IsControlProcess.isSemimartingale
    (hA : IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P :=
  (hA.isGoodIntegrator fun t ↦ (hX t).mono (𝓕.le t)).isSemimartingale hX hX_cadlag

/-- **Characterization of real semimartingales by control processes** (Métivier, 23.11 and 23.14):
a real adapted process with càdlàg paths is a semimartingale if and only if it has a control
process for the elementary integral. -/
theorem isSemimartingale_iff_exists_isControlProcess (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  ⟨fun h ↦ h.exists_isControlProcess _, fun ⟨_, hA⟩ ↦ hA.isSemimartingale hX hX_cadlag⟩

end Real

end ProbabilityTheory

section Examples

open ProbabilityTheory MeasureTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  isSemimartingale_iff_exists_isControlProcess hX hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  isSemimartingale_iff_exists_isControlProcess hX hX_cadlag

end Examples
