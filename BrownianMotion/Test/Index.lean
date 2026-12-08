/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.ElementaryIntegralJump
public import BrownianMotion.StochasticIntegral.L2M
public import BrownianMotion.StochasticIntegral.LeftLimitProcess
public import BrownianMotion.StochasticIntegral.MartingaleTransform

/-!
# The main theorems apply to `ℕ` and to `ℝ≥0`

The stochastic calculus of this project is stated for a general time index: a conditionally
complete linear order with a bottom element and a Polish order topology. This file instantiates the
main theorems on `ℕ` (discrete time) and on `ℝ≥0` (continuous time), so that an assumption which
excludes one of them (such as `DenselyOrdered`, `NoMaxOrder` or `OrderTop`) breaks the build.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal ProbabilityTheory.SimpleProcess

noncomputable section

namespace BrownianMotion.Test

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Nat

variable {𝓕 : Filtration ℕ mΩ}

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hc : ∀ ω, IsCadlag (X · ω)) :=
  hX.doob_meyer hc

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {S : ℕ → Ω → ℝ}
    (hd : ClassDL S 𝓕 P) (hs : Submartingale S 𝓕 P) (hc : ∀ ω, IsCadlag (S · ω)) :=
  hd.doob_meyer hs hc

example [IsFiniteMeasure P] {M M' A A' : ℕ → Ω → ℝ} (h : M + A = M' + A')
    (hM : Martingale M 𝓕 P) (hM' : Martingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_rc : ∀ ω, IsRightContinuous (A' · ω))
    (hA'_mono : ∀ ω, Monotone (A' · ω)) (hA'_int : ∀ t, Integrable (A' t) P)
    (h_bot : A ⊥ =ᵐ[P] A' ⊥) :=
  doob_meyer_unique h hM hM' hA hA_rc hA_mono hA_int hA' hA'_rc hA'_mono hA'_int h_bot

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ} :
    IsStronglyPredictable 𝓕 ⟨X; P, 𝓕⟩ₘ :=
  isStronglyPredictable_predQuadVariation

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ} :
    InnerProductSpace ℝ (L2M ℝ X P 𝓕) :=
  inferInstance

example [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] {E : Set (ℕ × Ω)}
    (hE : ProgMeasurableSet E 𝓕) (n : ℕ) :
    IsStoppingTime 𝓕 (debut E n) :=
  isStoppingTime_debut P hE n

example [SigmaFiniteFiltration P 𝓕] {X : ℕ → Ω → ℝ} (V : SimpleProcess ℝ 𝓕)
    (hX : Martingale X 𝓕 P) :
    Martingale (V ● X) 𝓕 P :=
  V.martingale_integral hX

example [SigmaFiniteFiltration P 𝓕] {X : ℕ → Ω → ℝ} (V : SimpleProcess ℝ 𝓕)
    (hV : ∀ p ω, 0 ≤ V.value p ω) (hX : Submartingale X 𝓕 P) :
    Submartingale (V ● X) 𝓕 P :=
  V.submartingale_integral hV hX

example {X : ℕ → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) :=
  hX.isStronglyPredictable_leftLimProcess_of_isCadlag
    fun _ ↦ continuous_of_discreteTopology.isCadlag

/-- On `ℕ`, the jump of the elementary integral at `n` is `V n * (X n - X (n - 1))`. -/
example {X : ℕ → Ω → ℝ} (V : SimpleProcess ℝ 𝓕) (ω : Ω) (n : ℕ) :
    Δ (fun s ↦ (V ● X) s ω) n = V n ω * (X n ω - X (n - 1) ω) := by
  rw [V.jump_integral (B := ContinuousLinearMap.mul ℝ ℝ)
    ((continuous_of_discreteTopology (f := (X · ω))).isCadlag.tendsto_nhdsLT n)]
  simp

end Nat

section NNReal

variable {𝓕 : Filtration ℝ≥0 mΩ}

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hc : ∀ ω, IsCadlag (X · ω)) :=
  hX.doob_meyer hc

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {S : ℝ≥0 → Ω → ℝ}
    (hd : ClassDL S 𝓕 P) (hs : Submartingale S 𝓕 P) (hc : ∀ ω, IsCadlag (S · ω)) :=
  hd.doob_meyer hs hc

example [IsFiniteMeasure P] {M M' A A' : ℝ≥0 → Ω → ℝ} (h : M + A = M' + A')
    (hM : Martingale M 𝓕 P) (hM' : Martingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : ∀ t, Integrable (A t) P)
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_rc : ∀ ω, IsRightContinuous (A' · ω))
    (hA'_mono : ∀ ω, Monotone (A' · ω)) (hA'_int : ∀ t, Integrable (A' t) P)
    (h_bot : A ⊥ =ᵐ[P] A' ⊥) :=
  doob_meyer_unique h hM hM' hA hA_rc hA_mono hA_int hA' hA'_rc hA'_mono hA'_int h_bot

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ} :
    IsStronglyPredictable 𝓕 ⟨X; P, 𝓕⟩ₘ :=
  isStronglyPredictable_predQuadVariation

example [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ} :
    InnerProductSpace ℝ (L2M ℝ X P 𝓕) :=
  inferInstance

example [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] {E : Set (ℝ≥0 × Ω)}
    (hE : ProgMeasurableSet E 𝓕) (n : ℝ≥0) :
    IsStoppingTime 𝓕 (debut E n) :=
  isStoppingTime_debut P hE n

example [SigmaFiniteFiltration P 𝓕] {X : ℝ≥0 → Ω → ℝ} (V : SimpleProcess ℝ 𝓕)
    (hX : Martingale X 𝓕 P) :
    Martingale (V ● X) 𝓕 P :=
  V.martingale_integral hX

example [SigmaFiniteFiltration P 𝓕] {X : ℝ≥0 → Ω → ℝ} (V : SimpleProcess ℝ 𝓕)
    (hV : ∀ p ω, 0 ≤ V.value p ω) (hX : Submartingale X 𝓕 P) :
    Submartingale (V ● X) 𝓕 P :=
  V.submartingale_integral hV hX

example {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) :=
  hX.isStronglyPredictable_leftLimProcess_of_isCadlag hc

example {X : ℝ≥0 → Ω → ℝ} (V : SimpleProcess ℝ 𝓕) {ω : Ω} (hc : IsCadlag (X · ω)) (t : ℝ≥0) :
    Δ (fun s ↦ (V ● X) s ω) t = V t ω * Δ (X · ω) t :=
  -- `rw` fails here: the two `LinearOrder ℝ≥0` instances are not reducibly defeq
  V.jump_integral (B := ContinuousLinearMap.mul ℝ ℝ) (hc.tendsto_nhdsLT t)

end NNReal

end BrownianMotion.Test

end
