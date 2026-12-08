/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.FiniteVariation.Integral
public import BrownianMotion.StochasticIntegral.SimpleProcess

/-!
# The Stieltjes integral of a simple process

The Stieltjes integral of a simple process against a process with finite variation coincides with
the elementary stochastic integral `SimpleProcess.integral`.

## Main statements

* `ProbabilityTheory.stieltjesIntegralProcess_simpleProcess`: for a simple process `V` and a
  process `A` with finite variation, `stieltjesIntegralProcess B V A = V ●[B] A`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {A : ι → Ω → F}

/-- The Stieltjes integral of a simple process against a process with finite variation is the
elementary stochastic integral. The value of the simple process at `⊥` does not contribute. -/
lemma stieltjesIntegralProcess_simpleProcess (hA : HasFiniteVariation A)
    (V : SimpleProcess E 𝓕) :
    stieltjesIntegralProcess B V A = SimpleProcess.integral B V A := by
  ext t ω
  rw [SimpleProcess.integral_apply_eq_sum, stieltjesIntegralProcess_apply]
  simp_rw [SimpleProcess.apply_eq, Finsupp.sum]
  exact stieltjesIntegral_indicator_bot_add_sum_indicator_Ioc (hA.locallyBoundedVariationOn ω)
    (hA.isRightContinuous ω) _ (fun p hp ↦ V.le_of_mem_support_value p hp) _ _

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {A : ℕ → Ω → F} (hA : HasFiniteVariation A)
    (V : SimpleProcess E 𝓕) :
    stieltjesIntegralProcess B V A = SimpleProcess.integral B V A :=
  stieltjesIntegralProcess_simpleProcess hA V

example {𝓕 : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → F} (hA : HasFiniteVariation A)
    (V : SimpleProcess E 𝓕) :
    stieltjesIntegralProcess B V A = SimpleProcess.integral B V A :=
  stieltjesIntegralProcess_simpleProcess hA V

end Examples
