/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# A dense countable subset of a second-countable topological space

`denseCountable T` is a countable dense subset of a second-countable space. For an ordered space,
`denseSet ι` adds the points isolated from the right or from the left, which the values of a
right-continuous (or left-continuous) function on a dense set do not control. If `ι` has a least
element, `denseEnum ι : ℕ → ι` is an enumeration of `denseSet ι`.
-/

@[expose] public section

/-- A countable dense subset of a second-countable topological space. -/
noncomputable def denseCountable (T : Type*) [TopologicalSpace T] [SecondCountableTopology T] :
    Set T :=
  (TopologicalSpace.exists_countable_dense T).choose

lemma dense_denseCountable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    Dense (denseCountable T) :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.2

lemma countable_denseCountable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    (denseCountable T).Countable :=
  (TopologicalSpace.exists_countable_dense T).choose_spec.1

open scoped Topology

/-- The countable dense set `denseCountable ι`, with the points that are isolated from the right or
from the left. Those points are not limits of other points from the corresponding side, hence the
values of a process at these times are not controlled by its values on a set which is merely dense.
If `ι` is densely ordered, the only such points are its least and greatest elements, if any. -/
noncomputable def denseSet (ι : Type*) [Preorder ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] : Set ι :=
  denseCountable ι ∪ {t | 𝓝[>] t = ⊥} ∪ {t | 𝓝[<] t = ⊥}

lemma denseSet_countable (ι : Type*) [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] : (denseSet ι).Countable :=
  (countable_denseCountable.union countable_setOfPred_isolated_right).union
    countable_setOfPred_isolated_left

lemma denseSet_dense (ι : Type*) [Preorder ι] [TopologicalSpace ι] [SecondCountableTopology ι] :
    Dense (denseSet ι) :=
  dense_denseCountable.mono fun _ h ↦ .inl (.inl h)

/-- The points that are isolated from the right belong to the dense set. -/
lemma mem_denseSet_of_nhdsGT_eq_bot {ι : Type*} [Preorder ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] {t : ι} (ht : 𝓝[>] t = ⊥) : t ∈ denseSet ι :=
  .inl (.inr ht)

/-- The points that are isolated from the left belong to the dense set. -/
lemma mem_denseSet_of_nhdsLT_eq_bot {ι : Type*} [Preorder ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] {t : ι} (ht : 𝓝[<] t = ⊥) : t ∈ denseSet ι :=
  .inr ht

lemma bot_mem_denseSet (ι : Type*) [Preorder ι] [OrderBot ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] : ⊥ ∈ denseSet ι :=
  mem_denseSet_of_nhdsLT_eq_bot (by rw [isMin_bot.Iio_eq, nhdsWithin_empty])

lemma top_mem_denseSet (ι : Type*) [Preorder ι] [OrderTop ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] : ⊤ ∈ denseSet ι :=
  mem_denseSet_of_nhdsGT_eq_bot (by rw [isMax_top.Ioi_eq, nhdsWithin_empty])

/-- Between two times `a < b` there is a point `d` of the dense set with `a ≤ d < b`: a point of
the open interval `(a, b)` if that interval is nonempty, and `a` itself otherwise since `a` is
then isolated from the right. -/
lemma exists_mem_denseSet_Ico {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] {a b : ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a ≤ d ∧ d < b := by
  by_cases h : (Set.Ioo a b).Nonempty
  · obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo h
    exact ⟨d, hd_mem, hd.1.le, hd.2⟩
  · exact ⟨a, mem_denseSet_of_nhdsGT_eq_bot
      (nhdsGT_eq_bot_iff.2 (.inr ⟨b, hab, fun c hac hcb ↦ h ⟨c, hac, hcb⟩⟩)), le_rfl, hab⟩

/-- A choice of enumeration of the countable dense set `denseSet ι`. -/
noncomputable def denseEnum (ι : Type*) [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] : ℕ → ι :=
  have : Nonempty (denseSet ι) := ⟨⟨⊥, bot_mem_denseSet ι⟩⟩
  Subtype.val ∘ (countable_iff_exists_surjective.mp (denseSet_countable ι)).choose

/-- Every element of the dense set is attained by the enumeration. -/
lemma exists_denseEnum_eq (ι : Type*) [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] {d : ι}
    (hd : d ∈ denseSet ι) :
    ∃ k, denseEnum ι k = d := by
  have : Nonempty (denseSet ι) := ⟨⟨⊥, bot_mem_denseSet ι⟩⟩
  obtain ⟨k, hk⟩ :=
    (countable_iff_exists_surjective.mp (denseSet_countable ι)).choose_spec ⟨d, hd⟩
  exact ⟨k, congrArg Subtype.val hk⟩
