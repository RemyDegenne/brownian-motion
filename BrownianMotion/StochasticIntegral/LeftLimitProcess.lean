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

/-- The left-limit process of an adapted process whose paths have left limits is predictable.

The proof approximates `X₋ t` by `X (leftStep Dₙ t)` for finite sets `Dₙ` increasing to a
countable dense set containing the points isolated from the right: at a time that covers some `s`,
`s` is isolated from the right, so `leftStep Dₙ t = s` for `n` large; at any other time
`t ≠ ⊥`, `leftStep Dₙ t` increases to `t` strictly from the left. -/
lemma _root_.MeasureTheory.StronglyAdapted.isStronglyPredictable_leftLimProcess
    (hX : StronglyAdapted 𝓕 X) (hX_lim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) := by
  set e := enumerateCountable (denseSet_countable ι) ⊥ with he
  set D : ℕ → Finset ι := fun n ↦ (Finset.range n).image e with hD
  have hD_mem {d : ι} (hd : d ∈ denseSet ι) : ∃ k, ∀ n, k < n → d ∈ D n := by
    obtain ⟨k, hk⟩ := mem_range.mp (subset_range_enumerate (denseSet_countable ι) ⊥ hd)
    exact ⟨k, fun n hn ↦ Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩⟩
  rw [IsStronglyPredictable]
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n (x : ι × Ω) ↦ X (leftStep (D n) x.1) x.2)
    (fun n ↦ hX.isStronglyPredictable_comp_leftStep (D n)) ?_
  rw [tendsto_pi_nhds]
  rintro ⟨t, ω⟩
  simp only [uncurry_apply_pair]
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  by_cases h_cov : ∃ s, s ⋖ t
  · -- `t` covers `s`, which is isolated from the right: eventually `leftStep (D n) t = s`
    obtain ⟨s, hs⟩ := h_cov
    obtain ⟨k, hk⟩ := hD_mem (mem_denseSet_of_nhdsGT_eq_bot (nhdsGT_eq_bot_iff.2 (.inr ⟨t, hs⟩)))
    rw [leftLimProcess_of_covBy hs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [le_antisymm (hs.le_of_lt (leftStep_lt ht)) (le_leftStep (hk n hn) hs.lt)]
  · -- otherwise `leftStep (D n) t` increases to `t` strictly from the left
    simp only [not_exists] at h_cov
    obtain ⟨l, hl⟩ := hX_lim ω t
    rw [tendsto_leftLimProcess_of_not_covBy ht h_cov hl]
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ leftStep_lt ht⟩)
    refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun u hu ↦ .of_forall fun n ↦ (leftStep_lt ht).trans hu⟩
    obtain ⟨c, huc, hct⟩ : ∃ c, u < c ∧ c < t := by
      by_contra! h
      exact h_cov u ⟨hu, fun c huc hct ↦ (h c huc).not_gt hct⟩
    obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo ⟨c, huc, hct⟩
    obtain ⟨k, hk⟩ := hD_mem hd_mem
    filter_upwards [eventually_gt_atTop k] with n hn
    exact hd.1.trans_le (le_leftStep (hk n hn) hd.2)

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
