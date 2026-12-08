/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.StochasticIntegral.SimpleProcess
public import Mathlib.Probability.Process.Stopping

/-!
# Stochastic intervals

This file defines the **stochastic intervals** `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`,
`]]σ,τ[[` and the graph `[[σ]]` (blueprint `def:stochasticInterval`), and proves
that `]]σ,τ]]` is an `ElementaryPredictableSet` for bounded stopping times on `ℕ`
(blueprint `lem:elementaryPredictableSet_stochasticInterval`, issue
<https://github.com/RemyDegenne/brownian-motion/issues/440>).

For `σ, τ : Ω → T ∪ {∞}` (modelled as `Ω → WithTop ι`) over a time domain `ι`, a
stochastic interval is the subset of `ι × Ω` cut out by comparing the time
coordinate with `σ` and `τ`. Note these are subsets of `ι × Ω`, *not* of
`WithTop ι × Ω` — the time coordinate is a genuine time.

## Main definitions

* `stochIcc`, `stochIco`, `stochIoc`, `stochIoo` — the four
  stochastic intervals `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`, `]]σ,τ[[`.
* `stochGraph` — the graph `[[σ]] = {(t, ω) | t = σ ω}`.

## Main results

* `stochIco_eq_diff`, `stochIcc_eq_diff`, `stochIoc_eq_diff`, `stochIoo_eq_diff`,
  `stochGraph_eq_diff`: expressions of the stochastic intervals as differences of the intervals
  `[[τ, ∞[[` and `]]τ, ∞[[`, which are the generators used for the optional and predictable
  σ-algebras.
* `snd_image_stochGraph_inter`: the projection of `[[τ]] ∩ B` on `Ω`.

* `stochIoc.exists_elementaryPredictableSet` — for stopping times `σ, τ` with
  `τ` bounded by `n` on `ℕ`, the interval `]]σ,τ]]` is an `ElementaryPredictableSet`.
  It decomposes as the finite disjoint union `⋃_{i < n} (i, i+1] × {σ ≤ i < τ}`
  of predictable rectangles, which is exactly the data of an
  `ElementaryPredictableSet`. Only `τ` need be bounded (not `σ`).
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Stochastic intervals (general time domain) -/

section Defs
variable [Preorder ι]

/-- The closed stochastic interval `[[σ, τ]] = {(t, ω) | σ ω ≤ t ≤ τ ω}`. -/
def stochIcc (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 ≤ p.1 ∧ p.1 ≤ τ p.2}

/-- The right-open stochastic interval `[[σ, τ[[ = {(t, ω) | σ ω ≤ t < τ ω}`. -/
def stochIco (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 ≤ p.1 ∧ p.1 < τ p.2}

/-- The left-open stochastic interval `]]σ, τ]] = {(t, ω) | σ ω < t ≤ τ ω}`. -/
def stochIoc (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 < p.1 ∧ p.1 ≤ τ p.2}

/-- The open stochastic interval `]]σ, τ[[ = {(t, ω) | σ ω < t < τ ω}`. -/
def stochIoo (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 < p.1 ∧ p.1 < τ p.2}

/-- The graph of a stopping time `[[σ]] = {(t, ω) | t = σ ω}`. -/
def stochGraph (σ : Ω → WithTop ι) : Set (ι × Ω) := {p | p.1 = σ p.2}

@[simp] lemma mem_stochIcc {σ τ : Ω → WithTop ι} {t : ι} {ω : Ω} :
    (t, ω) ∈ stochIcc σ τ ↔ σ ω ≤ t ∧ t ≤ τ ω := Iff.rfl

@[simp] lemma mem_stochIco {σ τ : Ω → WithTop ι} {t : ι} {ω : Ω} :
    (t, ω) ∈ stochIco σ τ ↔ σ ω ≤ t ∧ t < τ ω := Iff.rfl

@[simp] lemma mem_stochIoc {σ τ : Ω → WithTop ι} {t : ι} {ω : Ω} :
    (t, ω) ∈ stochIoc σ τ ↔ σ ω < t ∧ t ≤ τ ω := Iff.rfl

@[simp] lemma mem_stochIoo {σ τ : Ω → WithTop ι} {t : ι} {ω : Ω} :
    (t, ω) ∈ stochIoo σ τ ↔ σ ω < t ∧ t < τ ω := Iff.rfl

omit [Preorder ι] in
@[simp] lemma mem_stochGraph {σ : Ω → WithTop ι} {t : ι} {ω : Ω} :
    (t, ω) ∈ stochGraph σ ↔ t = σ ω := Iff.rfl

end Defs

/-- The graph is the diagonal stochastic interval, `[[σ]] = [[σ, σ]]`. -/
lemma stochGraph_eq_stochIcc [PartialOrder ι] (σ : Ω → WithTop ι) :
    stochGraph σ = stochIcc σ σ := by
  ext ⟨t, ω⟩
  exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ h.2.antisymm h.1⟩

/-! ### Expressions of the stochastic intervals in terms of `[[τ, ∞[[` and `]]τ, ∞[[` -/

section LinearOrder

variable [LinearOrder ι]

/-- `[[τ, ∞[[ = {(t, ω) | τ ω ≤ t}`. -/
lemma stochIco_top_eq (τ : Ω → WithTop ι) :
    stochIco τ (fun _ ↦ ⊤) = {p : ι × Ω | τ p.2 ≤ p.1} := by
  ext ⟨t, ω⟩; simp

/-- `]]τ, ∞[[ = {(t, ω) | τ ω < t}`. -/
lemma stochIoo_top_eq (τ : Ω → WithTop ι) :
    stochIoo τ (fun _ ↦ ⊤) = {p : ι × Ω | τ p.2 < p.1} := by
  ext ⟨t, ω⟩; simp

lemma stochIco_eq_diff (σ τ : Ω → WithTop ι) :
    stochIco σ τ = stochIco σ (fun _ ↦ ⊤) \ stochIco τ (fun _ ↦ ⊤) := by
  ext ⟨t, ω⟩; simp

lemma stochIcc_eq_diff (σ τ : Ω → WithTop ι) :
    stochIcc σ τ = stochIco σ (fun _ ↦ ⊤) \ stochIoo τ (fun _ ↦ ⊤) := by
  ext ⟨t, ω⟩; simp

lemma stochIoc_eq_diff (σ τ : Ω → WithTop ι) :
    stochIoc σ τ = stochIoo σ (fun _ ↦ ⊤) \ stochIoo τ (fun _ ↦ ⊤) := by
  ext ⟨t, ω⟩; simp

lemma stochIoo_eq_diff (σ τ : Ω → WithTop ι) :
    stochIoo σ τ = stochIoo σ (fun _ ↦ ⊤) \ stochIco τ (fun _ ↦ ⊤) := by
  ext ⟨t, ω⟩; simp

/-- `[[τ]] = [[τ, ∞[[ \ ]]τ, ∞[[`. -/
lemma stochGraph_eq_diff (τ : Ω → WithTop ι) :
    stochGraph τ = stochIco τ (fun _ ↦ ⊤) \ stochIoo τ (fun _ ↦ ⊤) := by
  ext ⟨t, ω⟩
  simp only [mem_stochGraph, Set.mem_sdiff, mem_stochIco, WithTop.coe_lt_top, and_true,
    mem_stochIoo, not_lt]
  exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩

lemma stochIco_inter_stochIco (σ τ σ' τ' : Ω → WithTop ι) :
    stochIco σ τ ∩ stochIco σ' τ'
      = stochIco (fun ω ↦ max (σ ω) (σ' ω)) (fun ω ↦ min (τ ω) (τ' ω)) := by
  ext ⟨t, ω⟩
  simp only [mem_inter_iff, mem_stochIco, max_le_iff, lt_min_iff]
  tauto

end LinearOrder

/-! ### Projections of intersections with graphs -/

section Projection

/-- The projection on `Ω` of `[[τ]] ∩ B` is the set of `ω` such that `τ ω < ∞` and
`(τ ω, ω) ∈ B`. -/
lemma snd_image_stochGraph_inter (τ : Ω → WithTop ι) (B : Set (ι × Ω)) :
    Prod.snd '' (stochGraph τ ∩ B) = {ω | ∃ t : ι, τ ω = t ∧ (t, ω) ∈ B} := by
  ext ω
  simp only [mem_image, mem_inter_iff, Prod.exists, exists_eq_right,
    mem_ofPred_eq, mem_stochGraph]
  exact ⟨fun ⟨t, h1, h2⟩ ↦ ⟨t, h1.symm, h2⟩, fun ⟨t, h1, h2⟩ ↦ ⟨t, h1.symm, h2⟩⟩

/-- The projection on `Ω` of the intersection of two graphs is `{σ = τ < ∞}`. -/
lemma snd_image_stochGraph_inter_stochGraph (σ τ : Ω → WithTop ι) :
    Prod.snd '' (stochGraph σ ∩ stochGraph τ) = {ω | σ ω = τ ω ∧ τ ω ≠ ⊤} := by
  ext ω
  simp only [mem_image, mem_inter_iff, mem_stochGraph, Prod.exists, exists_eq_right,
    mem_ofPred_eq]
  refine ⟨fun ⟨t, h1, h2⟩ ↦ ⟨h1 ▸ h2, h2 ▸ WithTop.coe_ne_top⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  lift τ ω to ι using h2 with t ht
  exact ⟨t, h1.symm, rfl⟩

/-- If the graph of `τ` is contained in `A`, the projection of `[[τ]] ∩ A` on `Ω` is `{τ < ∞}`. -/
lemma snd_image_stochGraph_inter_of_subset {τ : Ω → WithTop ι} {A : Set (ι × Ω)}
    (h : stochGraph τ ⊆ A) :
    Prod.snd '' (stochGraph τ ∩ A) = {ω | τ ω ≠ ⊤} := by
  rw [inter_eq_left.2 h]
  ext ω
  simp only [mem_image, mem_stochGraph, Prod.exists, exists_eq_right, mem_ofPred_eq]
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ WithTop.coe_ne_top, fun h ↦ ?_⟩
  lift τ ω to ι using h with t ht
  exact ⟨t, rfl⟩

end Projection

/-! ### `]]σ,τ]]` on `ℕ`: an elementary predictable set

The blueprint decomposition `]]σ,τ]] = ⋃ₖ (k-1, k] × {σ ≤ k-1 < τ}`. We index by
the *left* endpoint `i = k - 1`, so the building blocks are
`(i, i+1] × {σ ≤ i < τ}` for `i : ℕ`. -/

namespace stochIoc

variable {𝓕 : Filtration ℕ mΩ} {σ τ : Ω → ℕ∞}

/-- The slice `{ω | σ ω ≤ i < τ ω}` over the interval `(i, i+1]`. It is
`𝓕 i`-measurable for stopping times `σ, τ`: it is `{σ ≤ i} ∩ {τ ≤ i}ᶜ`. -/
lemma measurableSet_slice (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (i : ℕ) :
    MeasurableSet[𝓕 i] {ω | σ ω ≤ i ∧ i < τ ω} := by
  have h2 : {ω | i < τ ω} = {ω | τ ω ≤ i}ᶜ := by ext ω; simp [not_le]
  have : {ω | σ ω ≤ i ∧ i < τ ω} = {ω | σ ω ≤ i} ∩ {ω | τ ω ≤ i}ᶜ := by rw [← h2]; rfl
  rw [this]
  exact (hσ.measurableSet_le i).inter (hτ.measurableSet_le i).compl

/-- `a < t ↔ a ≤ t - 1 ∧ t ≥ 1` in `ℕ∞` (the left-endpoint shift). -/
private lemma lt_coe_iff_le_coe_sub_one {a : ℕ∞} {t : ℕ} :
    a < t ↔ a ≤ (t - 1 : ℕ) ∧ 1 ≤ t := by
  induction a with
  | top => simp
  | coe m => simp; norm_cast; grind

/-- `i < a ↔ i + 1 ≤ a` in `ℕ∞` (the right-endpoint shift). -/
private lemma coe_lt_iff_coe_succ_le {a : ℕ∞} {i : ℕ} :
    i < a ↔ (i + 1 : ℕ) ≤ a := by
  rw [Nat.cast_add_one]
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top i)).symm

/-- `]]σ,τ]] = ⋃ᵢ (i, i+1] × {σ ≤ i < τ}` as subsets
of `ℕ × Ω` — a purely arithmetic identity on `ℕ∞`, valid for any `σ, τ`. -/
lemma eq_iUnion (σ τ : Ω → ℕ∞) :
    stochIoc σ τ = ⋃ i : ℕ, Set.Ioc i (i + 1) ×ˢ {ω | σ ω ≤ i ∧ i < τ ω} := by
  ext ⟨t, ω⟩
  simp only [mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlt, hle⟩
    obtain ⟨hsub, ht1⟩ := lt_coe_iff_le_coe_sub_one.mp hlt
    refine ⟨t - 1, ⟨by lia, by lia⟩, hsub, ?_⟩
    refine lt_of_lt_of_le ?_ hle
    refine coe_lt_iff_coe_succ_le.mpr ?_
    simp only [ht1, Nat.sub_add_cancel, ENat.some_eq_natCast]
    norm_cast
  · rintro ⟨i, ⟨hi_lt, hi_le⟩, hσi, hiτ⟩
    have ht : t = i + 1 := by lia
    subst ht
    exact ⟨lt_of_le_of_lt hσi (Nat.cast_lt.mpr (by lia)),
      (coe_lt_iff_coe_succ_le).mp hiτ⟩

/-- For `τ` bounded by `n`, the slice `{σ ≤ i < τ}` is empty once `i ≥ n`
(`i < τ ω ≤ n`), so the decomposition `eq_iUnion` truncates to `i ∈ range n`. -/
private lemma slice_eq_empty_of_bound {n : ℕ} (hτn : ∀ ω, τ ω ≤ n) {i : ℕ} (hi : n ≤ i) :
    {ω | σ ω ≤ i ∧ i < τ ω} = ∅ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_lt.mpr ((hτn ω).trans (mod_cast hi))

-- TODO: turn `ElementaryPredictableSet` into a predicate?

/-- **`]]σ,τ]]` is an elementary predictable set** for bounded stopping times on
`ℕ` (blueprint `lem:elementaryPredictableSet_stochasticInterval`). With `τ ≤ n`,
`]]σ,τ]] = ⋃_{i < n} (i, i+1] × {σ ≤ i < τ}` is a finite disjoint union of
predictable rectangles, which is exactly the data of an `ElementaryPredictableSet`. -/
lemma exists_elementaryPredictableSet (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    {n : ℕ} (hτn : ∀ ω, τ ω ≤ n) :
    ∃ S : ElementaryPredictableSet 𝓕, (S : Set (ℕ × Ω)) = stochIoc σ τ := by
  refine ⟨{
    setBot := ∅
    I := (Finset.range n).image (fun i ↦ (i, i + 1))
    set := fun p ↦ {ω | σ ω ≤ (p.1 : ℕ∞) ∧ (p.1 : ℕ∞) < τ ω}
    le_of_mem_I p hp := ?_
    measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
    measurableSet_set p hp := ?_
    pairwiseDisjoint p hp q hq hpq := ?_ }, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact Nat.le_succ i
  · simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact measurableSet_slice hσ hτ i
  · simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp hq
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨j, _, rfl⟩ := hq
    have hij : i ≠ j := fun h ↦ hpq (by rw [h])
    apply Set.disjoint_left.mpr
    rintro ⟨t, ω⟩ ht ht'
    simp only [Set.mem_prod, Set.mem_Ioc] at ht ht'
    lia
  · rw [ElementaryPredictableSet.toSet]
    simp only [Set.prod_empty, Set.empty_union]
    rw [Finset.set_biUnion_finset_image, eq_iUnion σ τ]
    ext ⟨t, ω⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_prod, Set.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · grind
    · rintro ⟨i, ht, hσi, hiτ⟩
      refine ⟨i, ?_, ht, hσi, hiτ⟩
      suffices (i : ℕ∞) < n by norm_cast at this
      grind

end stochIoc

end ProbabilityTheory
