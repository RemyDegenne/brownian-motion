/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.DenseCountable
public import BrownianMotion.StochasticIntegral.Jump
public import BrownianMotion.StochasticIntegral.Predictable

/-!
# The left-limit process

The left-limit process `X₋` of a process `X` is `X₋ t ω = X t ω - Δ (X · ω) t`, with the order
convention of `Function.jump`: at a time `t` that covers some `s`, `X₋ t = X s`; at any other time
`t ≠ ⊥` it is the left limit of the path at `t`; and `X₋ ⊥ = X ⊥`. On `ℕ`, `X₋ n = X (n - 1)`, so
statements about `X₋` specialize to discrete time without change.

The main result is that the left-limit process of an adapted process whose paths have left limits
is predictable, for any second-countable linearly ordered index with a bottom element. No density
of the order is needed: the approximating step processes are built on a countable dense set that
contains the points isolated from the right, which are exactly the predecessors.

## Main definitions

* `leftLimProcess X`: the left-limit process of `X`.

## Main statements

* `tendsto_leftStep_denseFinset`: the values of a function with left limits at the left steps
  `leftStep (denseFinset ι n) t` converge to its left value `f t - Δ f t`.
* `StronglyAdapted.isStronglyPredictable_leftLimProcess`: the left-limit process of an adapted
  process whose paths have left limits is predictable.

The proof uses the predictable step processes `t ↦ X (leftStep s t)`, for finite sets `s`
(`MeasureTheory.StronglyAdapted.isStronglyPredictable_comp_leftStep`).
-/

@[expose] public section

open MeasureTheory Filter Set Function TopologicalSpace
open scoped Topology

namespace ProbabilityTheory

section LeftLimProcess

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] {X : ι → Ω → E} {s t : ι} {ω : Ω}

/-- The **left-limit process** `X₋` of a process `X`: `X₋ t ω = X t ω - Δ (X · ω) t`. At a time
`t` that covers some `s` it is `X s ω`, at any other time `t ≠ ⊥` it is the left limit of the path
of `X` at `t`, and at `⊥` it is `X ⊥ ω`. On `ℕ`, `X₋ n = X (n - 1)`. -/
noncomputable def leftLimProcess (X : ι → Ω → E) : ι → Ω → E :=
  fun t ω ↦ X t ω - Δ (X · ω) t

lemma leftLimProcess_apply (X : ι → Ω → E) (t : ι) (ω : Ω) :
    leftLimProcess X t ω = X t ω - Δ (X · ω) t := rfl

@[simp]
lemma leftLimProcess_add_jump (X : ι → Ω → E) (t : ι) (ω : Ω) :
    leftLimProcess X t ω + Δ (X · ω) t = X t ω := sub_add_cancel _ _

lemma leftLimProcess_of_covBy (h : s ⋖ t) (X : ι → Ω → E) (ω : Ω) :
    leftLimProcess X t ω = X s ω := by
  rw [leftLimProcess_apply, jump_of_covBy h, sub_sub_cancel]

lemma leftLimProcess_of_not_covBy (h : ∀ s, ¬ s ⋖ t) (X : ι → Ω → E) (ω : Ω) :
    leftLimProcess X t ω = leftLim (X · ω) t := by
  rw [leftLimProcess_apply, jump_of_not_covBy h, sub_sub_cancel]

variable [TopologicalSpace ι] [OrderTopology ι]

@[simp]
lemma leftLimProcess_bot (X : ι → Ω → E) : leftLimProcess X ⊥ = X ⊥ := by
  ext ω
  simp [leftLimProcess_apply]

/-- At a time `t ≠ ⊥` that covers no point, the left-limit process is the limit of the path from
the left. -/
lemma tendsto_leftLimProcess_of_not_covBy (ht : t ≠ ⊥) (h : ∀ s, ¬ s ⋖ t) {l : E}
    (hl : Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess X t ω = l := by
  have : (𝓝[<] t).NeBot := by
    rw [neBot_iff, ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
    exact ⟨fun h_bot ↦ ht h_bot.eq_bot, fun s hs ↦ h s hs⟩
  rw [leftLimProcess_of_not_covBy h, leftLim_eq_of_tendsto hl]

variable [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- The values of a function `f` with a left limit at `t` at the left steps
`leftStep (denseFinset ι n) t`, along the finite sets `denseFinset ι n` increasing to the countable
dense set `denseSet ι`, converge to its left value `f t - Δ f t`: at a time `t` that covers some
`s`, `s` is isolated from the right, so `leftStep (denseFinset ι n) t = s` for `n` large; at any
other time `t ≠ ⊥`, the left steps increase to `t` strictly from the left. -/
lemma tendsto_leftStep_denseFinset {f : ι → E}
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun n ↦ f (leftStep (denseFinset ι n) t)) atTop (𝓝 (f t - Δ f t)) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_sub_cancel]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_denseFinset
      (mem_denseSet_of_nhdsGT_eq_bot (nhdsGT_eq_bot_iff.2 (.inr ⟨t, hs⟩)))] with n hn
    rw [le_antisymm (hs.le_of_lt (leftStep_lt ht)) (le_leftStep hn hs.lt)]
  · simp only [not_exists] at h_cov
    obtain ⟨l, hl⟩ := hf
    have : (𝓝[<] t).NeBot := by
      rw [neBot_iff, ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
      exact ⟨fun h_bot ↦ ht h_bot.eq_bot, h_cov⟩
    rw [jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl]
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ leftStep_lt ht⟩)
    refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun u hu ↦ .of_forall fun n ↦ (leftStep_lt ht).trans hu⟩
    obtain ⟨c, huc, hct⟩ : ∃ c, u < c ∧ c < t := by
      by_contra! h
      exact h_cov u ⟨hu, fun c huc hct ↦ (h c huc).not_gt hct⟩
    obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo ⟨c, huc, hct⟩
    filter_upwards [eventually_mem_denseFinset hd_mem] with n hn
    exact hd.1.trans_le (le_leftStep hn hd.2)

/-- The step processes `X (leftStep (denseFinset ι n) ·)` converge pointwise to the left-limit
process, for paths with left limits. -/
lemma tendsto_comp_leftStep_denseFinset
    (hX_lim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (t : ι) (ω : Ω) :
    Tendsto (fun n ↦ X (leftStep (denseFinset ι n) t) ω) atTop (𝓝 (leftLimProcess X t ω)) :=
  tendsto_leftStep_denseFinset (hX_lim ω t)

/-- The left-limit process of an adapted process whose paths have left limits is predictable: it
is the pointwise limit of the predictable step processes `X (leftStep (denseFinset ι n) ·)`. -/
lemma _root_.MeasureTheory.StronglyAdapted.isStronglyPredictable_leftLimProcess
    (hX : StronglyAdapted 𝓕 X) (hX_lim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) := by
  rw [IsStronglyPredictable]
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n (x : ι × Ω) ↦ X (leftStep (denseFinset ι n) x.1) x.2)
    (fun n ↦ hX.isStronglyPredictable_comp_leftStep (denseFinset ι n)) ?_
  rw [tendsto_pi_nhds]
  rintro ⟨t, ω⟩
  exact tendsto_comp_leftStep_denseFinset hX_lim t ω

/-- The left-limit process of an adapted càdlàg process is predictable. -/
lemma _root_.MeasureTheory.StronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) :=
  hX.isStronglyPredictable_leftLimProcess fun ω t ↦ (hX_cadlag ω).tendsto_nhdsLT t

end LeftLimProcess

section Nat

variable {Ω E : Type*} [NormedAddCommGroup E]

@[simp]
lemma leftLimProcess_nat (X : ℕ → Ω → E) (n : ℕ) : leftLimProcess X n = X (n - 1) := by
  ext ω
  simp [leftLimProcess_apply]

end Nat

section Examples

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → E} (hX : StronglyAdapted 𝓕 X) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) :=
  hX.isStronglyPredictable_leftLimProcess_of_isCadlag
    fun _ ↦ continuous_of_discreteTopology.isCadlag

example {𝓕 : Filtration NNReal mΩ} {X : NNReal → Ω → E} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) :=
  hX.isStronglyPredictable_leftLimProcess_of_isCadlag hX_cadlag

end Examples

end ProbabilityTheory
