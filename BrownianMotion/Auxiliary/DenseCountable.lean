/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.WithTop

/-!
# A countable dense set of times, its finite meshes, and rounding up to a finite set

`denseCountable T` is a countable dense subset of a second-countable space. For an ordered space,
`denseSet ι` adds the points isolated from the right or from the left, which the values of a
right-continuous (or left-continuous) function on a dense set do not control. Two right-continuous
functions which agree on `denseSet ι` agree everywhere, and a right-continuous function which is
monotone on `denseSet ι` is monotone.

If `ι` has a least element, `denseFinset ι n` is the set of the first `n` points of an enumeration
of `denseSet ι`, and `mesh ι n` adds the least and greatest elements to it, if `ι` is bounded.

`Finset.ceil D t` is the least element of a finite set `D` above `t : WithTop ι` (or `⊤`). Composed
with a stopping time `τ`, it rounds `τ` up to `D` and gives a stopping time with finite range. If
every point of `denseSet ι` eventually belongs to `D n`, then `(D n).ceil t` converges to `t`.

The supremum of a right-continuous function over the times before some `s : WithTop ι` is its
supremum over the times of `denseSet ι` before `s`. As a consequence, the supremum over the times
`t < τ` before a stopping time `τ` of a process with right-continuous paths and measurable values is
measurable.

## Main definitions

* `denseSet ι`: a countable dense set containing the points isolated from the right or the left.
* `denseFinset ι n`, `mesh ι n`: finite sets increasing to `denseSet ι`.
* `Finset.ceil D t`: the least element of the finite set `D` above `t : WithTop ι`, or `⊤`.

## Main statements

* `Dense.eq_of_isRightContinuous`, `Dense.monotone_of_isRightContinuous`: right-continuous
  functions are determined by their values on a dense set containing the points isolated from the
  right.
* `limsup_le_of_eventually_monotone_of_tendsto_on_dense`,
  `leftLim_le_liminf_of_eventually_monotone_of_tendsto_on_dense`: if monotone functions `F i`
  converge to `f` on a dense set, then `limsup F i a ≤ f a` if `f` is right-continuous at `a`, and
  `f.leftLim a ≤ liminf F i a`.
* `MeasureTheory.IsStoppingTime.ceil`: the ceiling of a stopping time in a finite set is a stopping
  time.
* `Finset.tendsto_ceil`, `Finset.tendsto_untopA_ceil`: convergence of the ceilings in finite sets
  increasing to `denseSet ι`.
* `ProbabilityTheory.iSup_coe_lt_eq_iSup_denseSet`: the supremum of a right-continuous function
  before `s` is its supremum over the times of `denseSet ι` before `s`.
* `ProbabilityTheory.measurable_iSup_lt`, `ProbabilityTheory.aemeasurable_iSup_lt`: the supremum
  over `t < τ` of a process with (almost surely) right-continuous paths is (almost everywhere)
  measurable.
-/

@[expose] public section

open Filter Set
open scoped Topology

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

/-! ### Points of the dense set in an interval -/

section Interval

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- Between two times `a < b` there is a point `d` of the dense set with `a ≤ d < b`: a point of
the open interval `(a, b)` if that interval is nonempty, and `a` itself otherwise since `a` is
then isolated from the right. -/
lemma exists_mem_denseSet_Ico {a b : ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a ≤ d ∧ d < b := by
  by_cases h : (Ioo a b).Nonempty
  · obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo h
    exact ⟨d, hd_mem, hd.1.le, hd.2⟩
  · exact ⟨a, mem_denseSet_of_nhdsGT_eq_bot
      (nhdsGT_eq_bot_iff.2 (.inr ⟨b, hab, fun c hac hcb ↦ h ⟨c, hac, hcb⟩⟩)), le_rfl, hab⟩

/-- Between two times `a < b` there is a point `d` of the dense set with `a < d ≤ b`: a point of
the open interval `(a, b)` if that interval is nonempty, and `b` itself otherwise since `b` is
then isolated from the left. -/
lemma exists_mem_denseSet_Ioc {a b : ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a < d ∧ d ≤ b := by
  by_cases h : (Ioo a b).Nonempty
  · obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo h
    exact ⟨d, hd_mem, hd.1, hd.2.le⟩
  · exact ⟨b, mem_denseSet_of_nhdsLT_eq_bot
      (nhdsLT_eq_bot_iff.2 (.inr ⟨a, hab, fun c hac hcb ↦ h ⟨c, hac, hcb⟩⟩)), hab, le_rfl⟩

/-- For `a < b` in `WithTop ι`, there is a point `d` of the dense set of `ι` with `a ≤ d < b`. -/
lemma exists_mem_denseSet_coe_Ico {a b : WithTop ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a ≤ d ∧ (d : WithTop ι) < b := by
  lift a to ι using hab.ne_top
  cases b with
  | top =>
    by_cases ha : IsMax a
    · exact ⟨a, mem_denseSet_of_nhdsGT_eq_bot (by rw [ha.Ioi_eq, nhdsWithin_empty]), le_rfl,
        WithTop.coe_lt_top a⟩
    · obtain ⟨b, hab⟩ := not_isMax_iff.mp ha
      obtain ⟨d, hd, had, -⟩ := exists_mem_denseSet_Ico hab
      exact ⟨d, hd, mod_cast had, WithTop.coe_lt_top d⟩
  | coe b =>
    obtain ⟨d, hd, had, hdb⟩ := exists_mem_denseSet_Ico (WithTop.coe_lt_coe.mp hab)
    exact ⟨d, hd, mod_cast had, mod_cast hdb⟩

end Interval

/-! ### Right-continuous functions on a dense set -/

section RightContinuous

/-- If `D` is a dense set and `a` is not isolated from the right, then the comap of `𝓝[>] a`
under the inclusion `D → α` is nontrivial. -/
lemma Dense.comap_val_nhdsWithin_Ioi_neBot {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {D : Set α} (hD : Dense D) {a : α} (ha : (𝓝[>] a).NeBot) :
    ((𝓝[>] a).comap ((↑) : D → α)).NeBot := by
  refine comap_neBot_iff.2 fun t ht => ?_
  obtain ⟨u, hu, hau, hut⟩ := mem_nhdsWithin.1 ht
  have hmem : u ∩ Ioi a ∈ 𝓝[>] a :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hau)) self_mem_nhdsWithin
  obtain ⟨d, hd⟩ := hD.inter_open_nonempty (u ∩ Ioi a) (hu.inter isOpen_Ioi)
    (ha.nonempty_of_mem hmem)
  exact ⟨⟨d, hd.2⟩, hut hd.1⟩

/-- A neighbourhood of `a` at its right, when `a` is not isolated from the right, contains points
of a dense set strictly above `a`. -/
lemma Dense.exists_mem_of_mem_nhdsGT {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {D : Set α} (hD : Dense D) {a : α} [ha : (𝓝[>] a).NeBot] {S : Set α}
    (hS : S ∈ 𝓝[>] a) :
    ∃ d ∈ D, d ∈ S ∧ a < d := by
  obtain ⟨d, hdS, hda⟩ := (hD.comap_val_nhdsWithin_Ioi_neBot ha).nonempty_of_mem
    (preimage_mem_comap (inter_mem hS self_mem_nhdsWithin))
  exact ⟨d, d.property, hdS, hda⟩

/-- This is the dual of `Dense.comap_val_nhdsWithin_Ioi_neBot`. -/
lemma Dense.comap_val_nhdsWithin_Iio_neBot {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] {D : Set α} (hD : Dense D) {a : α} (ha : (𝓝[<] a).NeBot) :
    ((𝓝[<] a).comap ((↑) : D → α)).NeBot :=
  hD.comap_val_nhdsWithin_Ioi_neBot (α := αᵒᵈ) ha

/-- Two right-continuous functions which agree on a dense set containing the points isolated on
their right (for example `⊤`) are equal. Right-continuity gives no information at those points. -/
lemma Dense.eq_of_isRightContinuous {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [TopologicalSpace β] [T2Space β] {f g : α → β} {D : Set α} (hD : Dense D)
    (hD_iso : ∀ a, 𝓝[>] a = ⊥ → a ∈ D) (h : ∀ d ∈ D, f d = g d)
    (hf : IsRightContinuous f) (hg : IsRightContinuous g) :
    f = g := by
  ext a
  rcases eq_or_neBot (𝓝[>] a) with ha | ha
  · exact h a (hD_iso a ha)
  · have : (comap ((↑) : D → α) (𝓝[>] a)).NeBot := hD.comap_val_nhdsWithin_Ioi_neBot ha
    have hf' := (hf a).tendsto.comp (tendsto_comap (f := ((↑) : D → α)))
    have hg' := (hg a).tendsto.comp (tendsto_comap (f := ((↑) : D → α)))
    exact tendsto_nhds_unique hf' (hg'.congr fun d ↦ (h d d.property).symm)

/-- If `f` is right continuous and is monotone on a dense set `D` which contains the points that
are isolated from the right, then `f` is monotone. The assumption on `D` is necessary since
right-continuity gives no information at the points that are isolated from the right, for example
at a top element. -/
lemma Dense.monotone_of_isRightContinuous {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [TopologicalSpace β] [Preorder β] [OrderClosedTopology β] {f : α → β}
    {D : Set α} (hD : Dense D) (hiso : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hm : Monotone (f ∘ (↑) : D → β)) (hf : IsRightContinuous f) :
    Monotone f := by
  -- we first compare `f a` to the values of `f` at the points of `D` after `a`
  have key {a d : α} (hd : d ∈ D) (had : a < d) : f a ≤ f d := by
    by_cases ha : 𝓝[>] a = ⊥
    · exact hm (a := ⟨a, hiso a ha⟩) (b := ⟨d, hd⟩) had.le
    · have := hD.comap_val_nhdsWithin_Ioi_neBot ⟨ha⟩
      refine le_of_tendsto (Tendsto.comp (hf a) (tendsto_comap (f := ((↑) : D → α)))) ?_
      rw [eventually_comap]
      filter_upwards [Ioo_mem_nhdsGT had] with z hz x rfl
      exact hm (a := x) (b := ⟨d, hd⟩) hz.2.le
  refine monotone_iff_forall_lt.2 fun a b hab => ?_
  by_cases hb : 𝓝[>] b = ⊥
  · exact key (hiso b hb) hab
  · have := hD.comap_val_nhdsWithin_Ioi_neBot ⟨hb⟩
    refine ge_of_tendsto (Tendsto.comp (hf b) (tendsto_comap (f := ((↑) : D → α)))) ?_
    rw [eventually_comap]
    filter_upwards [self_mem_nhdsWithin] with z hz x rfl
    exact key x.property (hab.trans hz)

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- **Two right-continuous functions which agree on the dense set `denseSet ι` agree.** -/
lemma eq_of_forall_mem_denseSet {M : Type*} [TopologicalSpace M] [T2Space M] {f g : ι → M}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g) (h : ∀ d ∈ denseSet ι, f d = g d)
    (t : ι) :
    f t = g t :=
  congrFun ((denseSet_dense ι).eq_of_isRightContinuous (fun _ ↦ mem_denseSet_of_nhdsGT_eq_bot) h
    hf hg) t

end RightContinuous

/-! ### Limits of monotone functions converging on a dense set -/

section MonotoneLim

/-- If `r (u i) (v i)` holds eventually, for a transitive relation `r`, and `u` is cobounded for
`r`, then so is `v`. -/
lemma Filter.IsCoboundedUnder.trans {ι α : Type*} {r : α → α → Prop} {l : Filter ι}
    [IsTrans α r] {u v : ι → α} (hle : ∀ᶠ i in l, r (u i) (v i)) (h : IsCoboundedUnder r l u) :
    IsCoboundedUnder r l v := by
  simp only [IsCoboundedUnder, IsCobounded, eventually_map] at *
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun a ha => hb a ?_⟩
  filter_upwards [ha, hle] with i hi huv using Trans.trans huv hi

/-- Convergence on a dense set of a collection of monotone function controls the `limsup` at a point
if `f` is right continuous at `a`. The dense set has to contain the points that are isolated from
the right, at which right-continuity gives no information. We prove this under the assumption that
`α` has a bottom element which belongs to the dense set, because otherwise `limsup` may have a junk
value which breaks the inequality. -/
lemma limsup_le_of_eventually_monotone_of_tendsto_on_dense {ι α β : Type*} [LinearOrder α]
    [OrderBot α] [TopologicalSpace α] [OrderTopology α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {l : Filter ι}
    [l.NeBot] {D : Set α} {F : ι → α → β} {f : α → β} (hF : ∀ᶠ i in l, Monotone (F i))
    (hD : Dense D) (hiso : ∀ t, 𝓝[>] t = ⊥ → t ∈ D) (hbot : ⊥ ∈ D) {a : α}
    (hfa : ContinuousWithinAt f (Set.Ioi a) a) (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    limsup (F · a) l ≤ f a := by
  by_cases ha : 𝓝[>] a = ⊥
  · rw [(hlim a (hiso a ha)).limsup_eq]
  · have : (comap ((↑) : D → α) (𝓝[>] a)).NeBot := hD.comap_val_nhdsWithin_Ioi_neBot ⟨ha⟩
    refine (isClosed_Ici (a := limsup (F · a) l)).mem_of_tendsto (Tendsto.comp hfa
      (tendsto_comap (f := ((↑) : D → α)))) ?_
    rw [eventually_comap, eventually_nhdsWithin_iff]
    filter_upwards with z hz d rfl
    simp only [Function.comp_apply, Set.mem_Ici, ← (hlim d d.property).limsup_eq]
    refine limsup_le_limsup ?_ ?_ (hlim d d.property).isBoundedUnder_le
    · filter_upwards [hF] with i hi using hi hz.le
    · refine (hlim ⊥ hbot).isCoboundedUnder_le.trans ?_
      filter_upwards [hF] with i hi using hi bot_le

/-- This is the dual of `limsup_le_of_eventually_monotone_of_tendsto_on_dense`. -/
lemma le_liminf_of_eventually_monotone_of_tendsto_on_dense {ι α β : Type*} [LinearOrder α]
    [OrderTop α] [TopologicalSpace α] [OrderTopology α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {l : Filter ι}
    [l.NeBot] {D : Set α} {F : ι → α → β} {f : α → β} (hF : ∀ᶠ i in l, Monotone (F i))
    (hD : Dense D) (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ D) (htop : ⊤ ∈ D) {a : α}
    (hfa : ContinuousWithinAt f (Set.Iio a) a) (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    f a ≤ liminf (F · a) l := by
  by_cases ha : 𝓝[<] a = ⊥
  · rw [(hlim a (hiso a ha)).liminf_eq]
  · have : (comap ((↑) : D → α) (𝓝[<] a)).NeBot := hD.comap_val_nhdsWithin_Iio_neBot ⟨ha⟩
    refine (isClosed_Iic (a := liminf (F · a) l)).mem_of_tendsto (Tendsto.comp hfa
      (tendsto_comap (f := ((↑) : D → α)))) ?_
    rw [eventually_comap, eventually_nhdsWithin_iff]
    filter_upwards with z hz d rfl
    simp only [Function.comp_apply, Set.mem_Iic, ← (hlim d d.property).liminf_eq]
    refine liminf_le_liminf ?_ (hlim d d.property).isBoundedUnder_ge ?_
    · filter_upwards [hF] with i hi using hi hz.le
    · refine (hlim ⊤ htop).isCoboundedUnder_ge.trans ?_
      filter_upwards [hF] with i hi using hi le_top

-- TODO: unused
/-- We combine `limsup_le_of_eventually_monotone_of_tendsto_on_dense` and
`le_liminf_of_eventually_monotone_of_tendsto_on_dense` to prove that `F · a` converges to `f a`
if `f` is continuous at `a`. -/
lemma tendsto_of_eventually_monotone_of_tendsto_on_dense {ι α β : Type*} [LinearOrder α]
    [BoundedOrder α] [TopologicalSpace α] [OrderTopology α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {l : Filter ι}
    [l.NeBot] {D : Set α} {F : ι → α → β} {f : α → β} (hF : ∀ᶠ i in l, Monotone (F i))
    (hD : Dense D) (hiso_right : ∀ t, 𝓝[>] t = ⊥ → t ∈ D) (hiso_left : ∀ t, 𝓝[<] t = ⊥ → t ∈ D)
    (htop : ⊤ ∈ D) (hbot : ⊥ ∈ D) (a : α) (hfa : ContinuousAt f a)
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    Tendsto (F · a) l (𝓝 (f a)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ ?_ ?_
  · exact le_liminf_of_eventually_monotone_of_tendsto_on_dense hF hD hiso_left htop
      hfa.continuousWithinAt hlim
  · exact limsup_le_of_eventually_monotone_of_tendsto_on_dense hF hD hiso_right hbot
      hfa.continuousWithinAt hlim
  · -- create an analogue of `Filter.IsCoboundedUnder.trans` for `IsBoundedUnder` to replace
    -- `isBoundedUnder_le.mono_le`
    refine (hlim ⊤ htop).isBoundedUnder_le.mono_le ?_
    filter_upwards [hF] with i hi using hi le_top
  · refine (hlim ⊥ hbot).isBoundedUnder_ge.mono_ge ?_
    filter_upwards [hF] with i hi using hi bot_le

/-- A variant of `le_liminf_of_eventually_monotone_of_tendsto_on_dense` in which `f` is only assumed
to have a left limit at `a`: that left limit is at most the `liminf` of `F · a`. At a point `a`
which is isolated from the left, `f.leftLim a = f a` and the inequality follows from the convergence
at `a`, which belongs to `D`. -/
lemma leftLim_le_liminf_of_eventually_monotone_of_tendsto_on_dense {ι α β : Type*} [LinearOrder α]
    [OrderTop α] [TopologicalSpace α] [OrderTopology α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {l : Filter ι}
    [l.NeBot] {D : Set α} {F : ι → α → β} {f : α → β} (hF : ∀ᶠ i in l, Monotone (F i))
    (hD : Dense D) (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ D) (htop : ⊤ ∈ D) {a : α}
    (hfa : ∃ c, Tendsto f (𝓝[<] a) (𝓝 c)) (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    f.leftLim a ≤ liminf (F · a) l := by
  by_cases ha : 𝓝[<] a = ⊥
  · rw [(hlim a (hiso a ha)).liminf_eq, leftLim_eq_of_eq_bot f ha]
  · have : (comap ((↑) : D → α) (𝓝[<] a)).NeBot := hD.comap_val_nhdsWithin_Iio_neBot ⟨ha⟩
    refine (isClosed_Iic (a := liminf (F · a) l)).mem_of_tendsto
      (Tendsto.comp (tendsto_leftLim_of_tendsto hfa) (tendsto_comap (f := ((↑) : D → α)))) ?_
    rw [eventually_comap, eventually_nhdsWithin_iff]
    filter_upwards with z hz d rfl
    simp only [Function.comp_apply, Set.mem_Iic, ← (hlim d d.property).liminf_eq]
    refine liminf_le_liminf ?_ (hlim d d.property).isBoundedUnder_ge ?_
    · filter_upwards [hF] with i hi using hi hz.le
    · refine (hlim ⊤ htop).isCoboundedUnder_ge.trans ?_
      filter_upwards [hF] with i hi using hi le_top

end MonotoneLim

/-! ### Finite sets increasing to the dense set -/

section DenseFinset

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

variable (ι) in
/-- The finite set of the first `n` elements of an enumeration of the countable dense set
`denseSet ι`. -/
noncomputable def denseFinset (n : ℕ) : Finset ι :=
  (Finset.range n).image (enumerateCountable (denseSet_countable ι) ⊥)

variable (ι) in
lemma denseFinset_mono : Monotone (denseFinset ι) :=
  fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn)

/-- A point of `denseSet ι` belongs to the sets `denseFinset ι n` of large enough index. -/
lemma eventually_mem_denseFinset {d : ι} (hd : d ∈ denseSet ι) :
    ∀ᶠ n in atTop, d ∈ denseFinset ι n := by
  obtain ⟨k, hk⟩ := mem_range.mp (subset_range_enumerate (denseSet_countable ι) ⊥ hd)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩

variable [OrderTop ι]

variable (ι) in
/-- The `n`-th finite mesh: the set `denseFinset ι n`, with the endpoints `⊥` and `⊤`. -/
noncomputable def mesh (n : ℕ) : Finset ι :=
  insert ⊥ (insert ⊤ (denseFinset ι n))

variable (ι) in
lemma bot_mem_mesh (n : ℕ) : (⊥ : ι) ∈ mesh ι n := Finset.mem_insert_self _ _

variable (ι) in
lemma top_mem_mesh (n : ℕ) : (⊤ : ι) ∈ mesh ι n :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

variable (ι) in
/-- The meshes are increasing. -/
lemma mesh_mono : Monotone (mesh ι) := fun _ _ hmn ↦
  Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (denseFinset_mono ι hmn))

/-- A point of `denseSet ι` belongs to the meshes `mesh ι n` of large enough index. -/
lemma eventually_mem_mesh {d : ι} (hd : d ∈ denseSet ι) : ∀ᶠ n in atTop, d ∈ mesh ι n :=
  (eventually_mem_denseFinset hd).mono fun _ hn ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hn)

end DenseFinset

/-! ### Rounding up to a finite set -/

namespace Finset

section Ceil

variable {ι : Type*} [LinearOrder ι] {D D' : Finset ι} {t : WithTop ι} {u : ι}

/-- The ceiling of `t : WithTop ι` in the finite set `D`: the least element of `D` which is at
least `t`, or `⊤` if there is none. For a random time `τ`, `D.ceil ∘ τ` rounds `τ` up to `D`. -/
noncomputable def ceil (D : Finset ι) (t : WithTop ι) : WithTop ι :=
  (D.filter fun u : ι ↦ t ≤ (u : WithTop ι)).min

lemma le_ceil (D : Finset ι) (t : WithTop ι) : t ≤ D.ceil t :=
  Finset.le_min fun _ hu ↦ (Finset.mem_filter.1 hu).2

lemma ceil_le (hu : u ∈ D) (htu : t ≤ u) : D.ceil t ≤ u :=
  Finset.min_le (Finset.mem_filter.2 ⟨hu, htu⟩)

lemma mem_of_ceil_eq_coe (h : D.ceil t = u) : u ∈ D :=
  (Finset.mem_filter.1 (Finset.mem_of_min h)).1

lemma ceil_le_coe_iff : D.ceil t ≤ u ↔ ∃ v ∈ D, v ≤ u ∧ t ≤ v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hvu, htv⟩ ↦ (ceil_le hv htv).trans (WithTop.coe_le_coe.2 hvu)⟩
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  exact ⟨v, mem_of_ceil_eq_coe hv.symm, WithTop.coe_le_coe.1 (hv ▸ h), hv ▸ le_ceil D t⟩

lemma ceil_ne_top (hu : u ∈ D) (htu : t ≤ u) : D.ceil t ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (ceil_le hu htu)

lemma ceil_coe_of_mem (hu : u ∈ D) : D.ceil u = u :=
  le_antisymm (ceil_le hu le_rfl) (le_ceil D u)

lemma ceil_mono (D : Finset ι) : Monotone D.ceil := fun _ _ hst ↦
  Finset.le_min fun _ hv ↦ ceil_le (Finset.mem_filter.1 hv).1 (hst.trans (Finset.mem_filter.1 hv).2)

/-- The ceiling in a larger finite set is smaller. -/
lemma ceil_le_ceil_of_subset (h : D ⊆ D') (t : WithTop ι) : D'.ceil t ≤ D.ceil t :=
  Finset.min_mono (Finset.filter_subset_filter _ h)

lemma finite_range_ceil (D : Finset ι) : (Set.range D.ceil).Finite := by
  refine ((D.finite_toSet.image ((↑) : ι → WithTop ι)).insert ⊤).subset ?_
  rintro _ ⟨t, rfl⟩
  rcases eq_or_ne (D.ceil t) ⊤ with h | h
  · exact h ▸ Set.mem_insert _ _
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h
    exact hu ▸ Set.mem_insert_of_mem _ ⟨u, mem_of_ceil_eq_coe hu.symm, rfl⟩

lemma finite_range_ceil_comp {Ω : Type*} (D : Finset ι) (τ : Ω → WithTop ι) :
    (Set.range (D.ceil ∘ τ)).Finite :=
  D.finite_range_ceil.subset (Set.range_comp_subset_range τ D.ceil)

end Ceil

/-! The ceiling of a time `t : ι` in a finite set containing a point above `t` is not `⊤`, and the
following lemmas describe it as an element of `ι`. -/

section CeilUntop

variable {ι : Type*} [LinearOrder ι] [Nonempty ι] {D : Finset ι} {t u : ι}

lemma untopA_ceil_mem (hu : u ∈ D) (htu : t ≤ u) : (D.ceil t).untopA ∈ D := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ceil_ne_top hu (WithTop.coe_le_coe.2 htu))
  rw [← hv]
  exact mem_of_ceil_eq_coe hv.symm

lemma le_untopA_ceil (hu : u ∈ D) (htu : t ≤ u) : t ≤ (D.ceil t).untopA :=
  (WithTop.le_untopA_iff (ceil_ne_top hu (WithTop.coe_le_coe.2 htu))).2 (le_ceil D t)

lemma untopA_ceil_le (hu : u ∈ D) (htu : t ≤ u) : (D.ceil t).untopA ≤ u :=
  WithTop.untopA_le (ceil_le hu (WithTop.coe_le_coe.2 htu))

lemma coe_untopA_ceil (hu : u ∈ D) (htu : t ≤ u) :
    ((D.ceil t).untopA : WithTop ι) = D.ceil t := by
  rw [WithTop.untopA_eq_untop (ceil_ne_top hu (WithTop.coe_le_coe.2 htu)), WithTop.coe_untop]

end CeilUntop

section Tendsto

variable {ι α : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {l : Filter α} {D : α → Finset ι}

/-- If every point of `denseSet ι` eventually belongs to `D n`, the ceilings of `t` in the finite
sets `D n` converge to `t`. -/
lemma tendsto_ceil (hD : ∀ d ∈ denseSet ι, ∀ᶠ n in l, d ∈ D n) (t : WithTop ι) :
    Tendsto (fun n ↦ (D n).ceil t) l (𝓝 t) := by
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le (le_ceil _ t), fun b hb ↦ ?_⟩
  obtain ⟨d, hd, htd, hdb⟩ := exists_mem_denseSet_coe_Ico hb
  filter_upwards [hD d hd] with n hn using (ceil_le hn htd).trans_lt hdb

/-- If every point of `denseSet ι` eventually belongs to `D n`, the ceilings of `t : ι` in the
finite sets `D n` converge to `t` from the right. -/
lemma tendsto_untopA_ceil [Nonempty ι] (hD : ∀ d ∈ denseSet ι, ∀ᶠ n in l, d ∈ D n) (t : ι) :
    Tendsto (fun n ↦ ((D n).ceil t).untopA) l (𝓝[≥] t) := by
  obtain ⟨d, hd, htd, -⟩ := exists_mem_denseSet_coe_Ico (WithTop.coe_lt_top t)
  refine tendsto_nhdsWithin_iff.2
    ⟨(WithTop.tendsto_untopA WithTop.coe_ne_top).comp (tendsto_ceil hD t), ?_⟩
  filter_upwards [hD d hd] with n hn using le_untopA_ceil hn (WithTop.coe_le_coe.1 htd)

end Tendsto

end Finset

/-- The ceiling of a stopping time in a finite set is a stopping time. -/
lemma MeasureTheory.IsStoppingTime.ceil {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (D : Finset ι) :
    IsStoppingTime 𝓕 (D.ceil ∘ τ) := by
  intro t
  have h_eq : {ω | (D.ceil ∘ τ) ω ≤ t} = ⋃ u ∈ {u ∈ D | u ≤ t}, {ω | τ ω ≤ u} := by
    ext ω
    simp [Finset.ceil_le_coe_iff, and_assoc]
  rw [h_eq]
  exact Finset.measurableSet_biUnion _ fun u hu ↦ 𝓕.mono (Finset.mem_filter.1 hu).2 _ (hτ u)

/-! ### Suprema over the times before a stopping time -/

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

section SupBefore

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- For a right-continuous function `f`, the supremum of `f` over the times `t < s` is its
supremum over the times `t < s` of the countable set `denseSet ι`. -/
lemma iSup_coe_lt_eq_iSup_denseSet {f : ι → ℝ≥0∞} (hf : IsRightContinuous f) (s : WithTop ι) :
    ⨆ (t : ι) (_ : (t : WithTop ι) < s), f t =
      ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < s), f t := by
  refine le_antisymm (iSup₂_le fun t hts ↦ ?_) (iSup_mono fun t ↦ iSup_le fun _ ↦ le_rfl)
  rcases eq_or_neBot (𝓝[>] t) with h | h
  · exact le_iSup₂_of_le t (mem_denseSet_of_nhdsGT_eq_bot h) (le_iSup_of_le hts le_rfl)
  -- `f t` is the limit of `f` along the points of `denseSet ι` in `(t, s)`
  obtain ⟨w, htw, hws⟩ : ∃ w, t < w ∧ (w : WithTop ι) ≤ s := by
    cases s with
    | top =>
      obtain ⟨w, hw⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin (s := Ioi t) (a := t))
      exact ⟨w, hw, le_top⟩
    | coe s => exact ⟨s, WithTop.coe_lt_coe.1 hts, le_rfl⟩
  have hne : (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s}).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU ↦ ?_
    obtain ⟨d, hd, hdU, -⟩ :=
      (denseSet_dense ι).exists_mem_of_mem_nhdsGT (inter_mem hU (Ioo_mem_nhdsGT htw))
    exact ⟨d, hdU.1, hd, (WithTop.coe_lt_coe.2 hdU.2.2).trans_le hws⟩
  have h_tendsto : Tendsto f (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s})
      (𝓝 (f t)) := (hf t).mono_left inf_le_left
  refine le_of_tendsto h_tendsto ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with u hu
  exact le_iSup₂_of_le u hu.1 (le_iSup_of_le hu.2 le_rfl)

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- The supremum over the times `t < τ` in the countable set `denseSet ι` of a process with
measurable values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_denseSet_lt {f : ι → Ω → ℝ≥0∞} (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  refine Measurable.biSup _ (denseSet_countable ι) fun t _ ↦ ?_
  have h_eq : (fun ω ↦ ⨆ (_ : (t : WithTop ι) < τ ω), f t ω) =
      {ω | (t : WithTop ι) < τ ω}.indicator (f t) := by
    ext ω
    by_cases h : (t : WithTop ι) < τ ω <;> simp [h]
  rw [h_eq]
  refine (hf t).indicator ?_
  have := (hτ.measurableSet_le t).compl
  simp only [compl_ofPred, not_le] at this
  exact 𝓕.le t _ this

/-- The supremum over the times `t < τ` of a process with right-continuous paths and measurable
values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_lt {f : ι → Ω → ℝ≥0∞} (hf_rc : ∀ ω, IsRightContinuous (f · ω))
    (hf : ∀ t, Measurable (f t)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  simp_rw [iSup_coe_lt_eq_iSup_denseSet (hf_rc _)]
  exact measurable_iSup_denseSet_lt hf hτ

/-- The supremum over the times `t < τ` of a process with almost surely right-continuous paths and
measurable values is almost everywhere measurable, for a stopping time `τ`. -/
lemma aemeasurable_iSup_lt {P : Measure Ω} {f : ι → Ω → ℝ≥0∞}
    (hf_rc : ∀ᵐ ω ∂P, IsRightContinuous (f · ω)) (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω) P :=
  (measurable_iSup_denseSet_lt hf hτ).aemeasurable.congr <| by
    filter_upwards [hf_rc] with ω hω
    exact (iSup_coe_lt_eq_iSup_denseSet hω _).symm

end SupBefore

end ProbabilityTheory
