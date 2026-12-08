/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Choquet.Debut
public import BrownianMotion.GeneralTheory.AccessibleTime
public import BrownianMotion.StochasticIntegral.LeftLimitProcess
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Exhaustion of the jumps of a càdlàg process

The jumps of a path are taken with the order convention of `Function.jump`: at a time `t` which
covers some `s`, the jump is `f t - f s`; at any other time it is `f t` minus the left limit of `f`
at `t`, and the jump at `⊥` is `0`.

We first prove that the large jumps of a càdlàg path do not accumulate: for `ε > 0`, the set of
times at which the jump has norm at least `ε` has no accumulation point, hence is finite on every
compact set, in particular on every interval `Iic b`.

We then exhaust the jumps of a càdlàg adapted process by stopping times, for a filtration
satisfying the usual conditions. The jump set `{(t, ω) | Δ (X · ω) t ≠ 0}` is the disjoint union of
the sets `Eₖ` of jumps of norm in `((k + 1)⁻¹, k⁻¹]`, and the points of `Eₖ` over each `ω` can be
enumerated in increasing order: the `n`-th of them is the `n`-th début of `Eₖ`, which is a stopping
time by the début theorem.

## Main definitions

* `MeasureTheory.nthDebut E n`: the `n`-th début of a set `E ⊆ ι × Ω`: `nthDebut E 0` is the
  début of `E` and `nthDebut E (n + 1)` is the début of the part of `E` strictly after
  `nthDebut E n`.

## Main statements

* `IsCadlag.finite_setOf_le_norm_jump_inter`: the jumps of norm at least `ε > 0` of a càdlàg path
  are finitely many on every compact set.
* `MeasureTheory.exists_isStoppingTime_iUnion_eq`: a countable union of disjoint progressively
  measurable sets with sections finite on bounded intervals is the disjoint union of the graphs of
  countably many stopping times (`exists_isPredictableTime_iUnion_eq`: predictable version).
* `MeasureTheory.exists_isStoppingTime_jumpSet_eq`: the jump set of a càdlàg adapted process is
  the disjoint union of the graphs of countably many stopping times.
* `MeasureTheory.exists_isStoppingTime_jumpSet_eq_of_accessible`: the stopping times can moreover
  be chosen each accessible or totally inaccessible.
* `MeasureTheory.exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet`: the jump set of a
  càdlàg adapted process is covered by the disjoint graphs of countably many predictable and totally
  inaccessible times, the latter being contained in the jump set (Métivier 7.6).
* `MeasureTheory.exists_isPredictableTime_jumpSet_eq`: for a predictable càdlàg process, the
  stopping times can be chosen predictable.

## Implementation notes

One cannot in general exhaust the jumps of a càdlàg adapted process by predictable and totally
inaccessible times with union of graphs equal to the jump set: if `A ∈ 𝓕 1` does not belong to
`𝓕_{1-}`, the process `1_A 1_{[1, ∞)}` jumps exactly on `{1} × A`, which is the graph of an
accessible time which is not predictable. Exhaustion by predictable times requires a predictable
process. For adapted processes, we either exhaust the jumps by times which are each accessible or
totally inaccessible, or cover them by predictable and totally inaccessible times.

## References

* [M. Métivier, *Semimartingales: a course on stochastic processes*][metivier1982], 7.6
* [J. Jacod and A. Shiryaev, *Limit theorems for stochastic processes*][jacod2003], I.1.32
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open Filter Set Function ProbabilityTheory
open scoped Topology ENNReal

/-! ### Large jumps of a càdlàg path do not accumulate -/

section Pathwise

variable {ι E : Type*} [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SeminormedAddCommGroup E] {f : ι → E} {a s t : ι} {y : E} {δ ε : ℝ}

/-- If `f` has a left limit at `s` and stays `δ`-close to `y` on `[a, s)` with `a < s`, then the
jump of `f` at `s` has norm at most `‖f s - y‖ + δ`. -/
lemma norm_jump_le_of_forall_mem_Ico (has : a < s) (hf : ∃ l, Tendsto f (𝓝[<] s) (𝓝 l))
    (h : ∀ r ∈ Ico a s, ‖f r - y‖ ≤ δ) :
    ‖Δ f s‖ ≤ ‖f s - y‖ + δ := by
  by_cases h_cov : ∃ r, r ⋖ s
  · obtain ⟨r, hr⟩ := h_cov
    rw [jump_of_covBy hr]
    calc ‖f s - f r‖ = ‖(f s - y) - (f r - y)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖f s - y‖ + ‖f r - y‖ := norm_sub_le _ _
      _ ≤ ‖f s - y‖ + δ := by gcongr; exact h r ⟨hr.le_of_lt has, hr.lt⟩
  · push Not at h_cov
    rw [jump_of_not_covBy h_cov]
    have : (𝓝[<] s).NeBot := by
      rw [neBot_iff, ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
      exact ⟨fun h_bot ↦ (h_bot a).not_gt has, h_cov⟩
    have h_lim : ‖leftLim f s - y‖ ≤ δ := by
      refine le_of_tendsto ((tendsto_leftLim_of_tendsto hf).sub_const y).norm ?_
      filter_upwards [Ico_mem_nhdsLT has] with r hr using h r hr
    calc ‖f s - leftLim f s‖ = ‖(f s - y) - (leftLim f s - y)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖f s - y‖ + ‖leftLim f s - y‖ := norm_sub_le _ _
      _ ≤ ‖f s - y‖ + δ := by gcongr

/-- For a path with left limits, the jumps at times close enough to `t` from the left are smaller
than `ε`. -/
lemma eventually_nhdsLT_norm_jump_lt (hf : ∀ s, ∃ l, Tendsto f (𝓝[<] s) (𝓝 l)) (hε : 0 < ε)
    (t : ι) :
    ∀ᶠ s in 𝓝[<] t, ‖Δ f s‖ < ε := by
  rcases eq_or_neBot (𝓝[<] t) with h_bot | h_ne
  · simp [h_bot]
  obtain ⟨l, hl⟩ := hf t
  have h_close : ∀ᶠ r in 𝓝[<] t, ‖f r - l‖ < ε / 2 := by
    have h_tendsto : Tendsto (fun r ↦ ‖f r - l‖) (𝓝[<] t) (𝓝 0) := by
      simpa using (hl.sub_const l).norm
    exact h_tendsto.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨c, hct⟩ : ∃ c, c < t := by
    by_contra! h
    exact h_ne.ne (nhdsLT_eq_bot_iff.2 (.inl fun x ↦ h x))
  obtain ⟨b, hbt, hb⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hct).1 h_close
  -- `t` does not cover `b`, so there is a point strictly between them
  obtain ⟨c, hbc, hct⟩ : ∃ c, b < c ∧ c < t := by
    refine (not_covBy_iff hbt).mp fun h_cov ↦ h_ne.ne ?_
    exact nhdsLT_eq_bot_iff.2 (.inr ⟨b, h_cov⟩)
  filter_upwards [Ioo_mem_nhdsLT hct] with s hs
  calc ‖Δ f s‖ ≤ ‖f s - l‖ + ε / 2 :=
        norm_jump_le_of_forall_mem_Ico hs.1 (hf s)
          fun r hr ↦ (hb ⟨hbc.trans_le hr.1, hr.2.trans hs.2⟩).le
    _ < ε / 2 + ε / 2 := by gcongr; exact hb ⟨hbc.trans hs.1, hs.2⟩
    _ = ε := add_halves ε

/-- For a path with left limits which is right-continuous at `t`, the jumps at times close enough
to `t` from the right are smaller than `ε`. -/
lemma eventually_nhdsGT_norm_jump_lt (hf : ∀ s, ∃ l, Tendsto f (𝓝[<] s) (𝓝 l))
    (hf_right : ContinuousWithinAt f (Ioi t) t) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] t, ‖Δ f s‖ < ε := by
  rcases eq_or_neBot (𝓝[>] t) with h_bot | h_ne
  · simp [h_bot]
  have h_close : ∀ᶠ r in 𝓝[>] t, ‖f r - f t‖ < ε / 2 := by
    have h_tendsto : Tendsto (fun r ↦ ‖f r - f t‖) (𝓝[>] t) (𝓝 0) := by
      simpa using (hf_right.tendsto.sub_const (f t)).norm
    exact h_tendsto.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨u, htu⟩ : ∃ u, t < u := by
    by_contra! h
    exact h_ne.ne (nhdsGT_eq_bot_iff.2 (.inl fun x ↦ h x))
  obtain ⟨c, htc, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htu).1 h_close
  filter_upwards [Ioo_mem_nhdsGT htc] with s hs
  calc ‖Δ f s‖ ≤ ‖f s - f t‖ + ε / 2 := by
        refine norm_jump_le_of_forall_mem_Ico hs.1 (hf s) fun r hr ↦ ?_
        rcases hr.1.eq_or_lt with rfl | htr
        · simpa using (half_pos hε).le
        · exact (hc ⟨htr, hr.2.trans hs.2⟩).le
    _ < ε / 2 + ε / 2 := by gcongr; exact hc hs
    _ = ε := add_halves ε

/-- The jumps of a càdlàg path at times close enough to `t` (and different from `t`) are smaller
than `ε`. -/
lemma IsCadlag.eventually_nhdsNE_norm_jump_lt (hf : IsCadlag f) (hε : 0 < ε) (t : ι) :
    ∀ᶠ s in 𝓝[≠] t, ‖Δ f s‖ < ε := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  exact ⟨eventually_nhdsLT_norm_jump_lt hf.tendsto_nhdsLT hε t,
    eventually_nhdsGT_norm_jump_lt hf.tendsto_nhdsLT (hf.isRightContinuous t) hε⟩

/-- The set of times at which a càdlàg path has a jump of norm at least `ε > 0` has no accumulation
point. -/
lemma IsCadlag.not_accPt_setOf_le_norm_jump (hf : IsCadlag f) (hε : 0 < ε) (t : ι) :
    ¬ AccPt t (𝓟 {s | ε ≤ ‖Δ f s‖}) := by
  rw [accPt_iff_frequently_nhdsNE]
  intro h
  obtain ⟨s, hs1, hs2⟩ := (h.and_eventually (hf.eventually_nhdsNE_norm_jump_lt hε t)).exists
  exact (not_le.2 hs2) hs1

/-- A càdlàg path has only finitely many jumps of norm at least `ε > 0` on a compact set. -/
lemma IsCadlag.finite_setOf_le_norm_jump_inter (hf : IsCadlag f) (hε : 0 < ε) {K : Set ι}
    (hK : IsCompact K) :
    ({s | ε ≤ ‖Δ f s‖} ∩ K).Finite := by
  by_contra h
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hK inter_subset_right
  exact hf.not_accPt_setOf_le_norm_jump hε x (hx.mono (principal_mono.2 inter_subset_left))

/-- A càdlàg path has only finitely many jumps of norm at least `ε > 0` before any time `b`. -/
lemma IsCadlag.finite_setOf_le_norm_jump_inter_Iic {ι : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {f : ι → E}
    (hf : IsCadlag f) (hε : 0 < ε) (b : ι) :
    ({s | ε ≤ ‖Δ f s‖} ∩ Iic b).Finite := by
  rw [← Icc_bot]
  exact hf.finite_setOf_le_norm_jump_inter hε isCompact_Icc

end Pathwise

-- TODO: move to Mathlib
/-- A set of points of a linear order whose intersection with every interval `Iic b` is finite has
a least element as soon as it is nonempty. -/
lemma Set.exists_isLeast_of_finite_inter_Iic {ι : Type*} [LinearOrder ι] {S : Set ι}
    (hS : ∀ b, (S ∩ Iic b).Finite) (hne : S.Nonempty) :
    ∃ t, IsLeast S t := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ⟨htS, hts⟩, ht⟩ := Set.exists_min_image (S ∩ Iic s) id (hS s) ⟨s, hs, le_rfl⟩
  refine ⟨t, htS, fun x hx ↦ ?_⟩
  rcases le_total x s with hxs | hsx
  · exact ht x ⟨hx, hxs⟩
  · exact (mem_Iic.1 hts).trans hsx

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Successive débuts of a set with finite sections on bounded intervals -/

section NthDebut

variable [ConditionallyCompleteLinearOrderBot ι] {E : Set (ι × Ω)} {ω : Ω} {n m : ℕ} {t : ι}

-- TODO: move to `BrownianMotion.Choquet.Debut`
/-- If the section of `E` over `ω` has a least element `t`, then the début of `E` at `ω` is `t`. -/
lemma debut_bot_eq_of_isLeast (h : IsLeast {s | (s, ω) ∈ E} t) : debut E ⊥ ω = t := by
  have h_ex : ∃ s ≥ ⊥, (s, ω) ∈ E := ⟨t, bot_le, h.1⟩
  simp only [debut_eq_ite, h_ex, ↓reduceIte, WithTop.coe_inj]
  convert h.csInf_eq using 2
  simp

/-- If the section of `E` over `ω` has finite intersections with the intervals `Iic b`, then the
début of `E` at `ω` belongs to the section when it is finite. -/
lemma mem_of_debut_bot_eq (hE : ∀ b, ({s | (s, ω) ∈ E} ∩ Iic b).Finite)
    (h : debut E ⊥ ω = t) :
    (t, ω) ∈ E := by
  have h_ne : ({s | (s, ω) ∈ E}).Nonempty := by
    have : debut E ⊥ ω ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
    obtain ⟨s, -, hs⟩ := debut_ne_top_iff.1 this
    exact ⟨s, hs⟩
  obtain ⟨t', ht'⟩ := exists_isLeast_of_finite_inter_Iic hE h_ne
  rw [debut_bot_eq_of_isLeast ht', WithTop.coe_inj] at h
  exact h ▸ ht'.1

/-- The `n`-th début of a set `E ⊆ ι × Ω`: `nthDebut E 0` is the début of `E`, and
`nthDebut E (n + 1)` is the début of the part of `E` lying strictly after `nthDebut E n`.

If the sections of `E` have finite intersections with the intervals `Iic b`, then `nthDebut E n ω`
is the `n`-th point of the section of `E` over `ω` (counting from `0`), or `⊤` if the section has at
most `n` points. -/
noncomputable def nthDebut (E : Set (ι × Ω)) : ℕ → Ω → WithTop ι
  | 0 => debut E ⊥
  | n + 1 => debut (E ∩ stochIoo (nthDebut E n) fun _ ↦ ⊤) ⊥

@[simp]
lemma nthDebut_zero (E : Set (ι × Ω)) : nthDebut E 0 = debut E ⊥ := rfl

lemma nthDebut_succ (E : Set (ι × Ω)) (n : ℕ) :
    nthDebut E (n + 1) = debut (E ∩ stochIoo (nthDebut E n) fun _ ↦ ⊤) ⊥ := rfl

/-- Once a début is infinite, all the next ones are infinite. -/
lemma nthDebut_succ_eq_top (h : nthDebut E n ω = ⊤) : nthDebut E (n + 1) ω = ⊤ := by
  rw [nthDebut_succ, debut_eq_top_iff]
  intro s _ hs
  have hs' := hs.2
  rw [mem_stochIoo, h] at hs'
  exact not_top_lt hs'.1

section Finite

variable (hE : ∀ b, ({s | (s, ω) ∈ E} ∩ Iic b).Finite)
include hE

/-- The `n`-th début of `E` belongs to `E` when it is finite. -/
lemma mem_of_nthDebut_eq (h : nthDebut E n ω = t) : (t, ω) ∈ E := by
  cases n with
  | zero => exact mem_of_debut_bot_eq hE h
  | succ n =>
    refine (mem_of_debut_bot_eq (fun b ↦ (hE b).subset ?_) h).1
    exact inter_subset_inter_left _ fun s hs ↦ hs.1

lemma nthDebut_lt_of_nthDebut_succ_eq (h : nthDebut E (n + 1) ω = t) : nthDebut E n ω < t := by
  have hE' : ∀ b, ({s | (s, ω) ∈ E ∩ stochIoo (nthDebut E n) fun _ ↦ ⊤} ∩ Iic b).Finite :=
    fun b ↦ (hE b).subset (inter_subset_inter_left _ fun s hs ↦ hs.1)
  exact (mem_of_debut_bot_eq hE' h).2.1

lemma nthDebut_lt_succ (h : nthDebut E n ω ≠ ⊤) : nthDebut E n ω < nthDebut E (n + 1) ω := by
  cases h' : nthDebut E (n + 1) ω with
  | top => exact lt_top_iff_ne_top.2 h
  | coe t => exact nthDebut_lt_of_nthDebut_succ_eq hE h'

lemma nthDebut_le_succ : nthDebut E n ω ≤ nthDebut E (n + 1) ω := by
  by_cases h : nthDebut E n ω = ⊤
  · rw [nthDebut_succ_eq_top h]
    exact le_top
  · exact (nthDebut_lt_succ hE h).le

lemma monotone_nthDebut : Monotone (nthDebut E · ω) :=
  monotone_nat_of_le_succ fun _ ↦ nthDebut_le_succ hE

lemma nthDebut_lt_of_lt (hnm : n < m) (h : nthDebut E n ω ≠ ⊤) :
    nthDebut E n ω < nthDebut E m ω :=
  (nthDebut_lt_succ hE h).trans_le (monotone_nthDebut hE hnm)

/-- Every point of the section of `E` over `ω` is one of the débuts `nthDebut E n ω`. -/
lemma exists_nthDebut_eq (ht : (t, ω) ∈ E) : ∃ n, nthDebut E n ω = t := by
  by_contra! h
  -- all the débuts are strictly before `t`
  have h_lt n : nthDebut E n ω < t := by
    induction n with
    | zero => exact lt_of_le_of_ne (debut_le_of_mem bot_le ht) (h 0)
    | succ n ih =>
      exact lt_of_le_of_ne (debut_le_of_mem bot_le ⟨ht, ih, WithTop.coe_lt_top t⟩) (h _)
  -- hence they form an infinite subset of the finite set `{s ≤ t | (s, ω) ∈ E}`
  have h_ne_top n : nthDebut E n ω ≠ ⊤ := (h_lt n).ne_top
  let g : ℕ → ι := fun n ↦ (nthDebut E n ω).untop (h_ne_top n)
  have hg_coe n : (g n : WithTop ι) = nthDebut E n ω := WithTop.coe_untop _ _
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
    rw [← WithTop.coe_lt_coe, hg_coe, hg_coe]
    exact nthDebut_lt_succ hE (h_ne_top n)
  refine (hE t).not_infinite (Set.infinite_of_injective_forall_mem hg_mono.injective fun n ↦ ?_)
  refine ⟨mem_of_nthDebut_eq hE (hg_coe n).symm, ?_⟩
  rw [mem_Iic, ← WithTop.coe_le_coe, hg_coe]
  exact (h_lt n).le

end Finite

variable (hE : ∀ ω b, ({s | (s, ω) ∈ E} ∩ Iic b).Finite)
include hE

/-- The graphs of the successive débuts of `E` are contained in `E`. -/
lemma stochGraph_nthDebut_subset (n : ℕ) : stochGraph (nthDebut E n) ⊆ E :=
  fun p hp ↦ mem_of_nthDebut_eq (hE p.2) hp.symm

/-- The graphs of the successive débuts of `E` are pairwise disjoint. -/
lemma pairwise_disjoint_stochGraph_nthDebut :
    Pairwise fun n m ↦ Disjoint (stochGraph (nthDebut E n)) (stochGraph (nthDebut E m)) := by
  intro n m hnm
  refine disjoint_left.2 fun p hn hm ↦ ?_
  rw [stochGraph, mem_ofPred_eq] at hn hm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact (nthDebut_lt_of_lt (hE p.2) h (hn ▸ WithTop.coe_ne_top)).ne (hn.symm.trans hm)
  · exact (nthDebut_lt_of_lt (hE p.2) h (hm ▸ WithTop.coe_ne_top)).ne (hm.symm.trans hn)

/-- The graphs of the successive débuts of `E` exhaust `E`. -/
lemma iUnion_stochGraph_nthDebut : ⋃ n, stochGraph (nthDebut E n) = E := by
  refine subset_antisymm (iUnion_subset (stochGraph_nthDebut_subset hE)) fun p hp ↦ ?_
  obtain ⟨n, hn⟩ := exists_nthDebut_eq (hE p.2) hp
  exact mem_iUnion.2 ⟨n, hn.symm⟩

end NthDebut

/-! ### Progressively measurable sets -/

section ProgMeasurableSet

variable [Preorder ι] [MeasurableSpace ι] {𝓕 : Filtration ι mΩ} {E F : Set (ι × Ω)}

-- TODO: move to `BrownianMotion.Choquet.Debut`
/-- A set `E ⊆ ι × Ω` is progressively measurable iff for every `t`, its trace on `Iic t × Ω` is
measurable for the product of the σ-algebra of `Iic t` and of `𝓕 t`. -/
lemma progMeasurableSet_iff :
    ProgMeasurableSet E 𝓕 ↔ ∀ t, MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
      {p : Iic t × Ω | ((p.1 : ι), p.2) ∈ E} :=
  ⟨fun h ↦ h.measurableSet_prod, fun h t ↦ stronglyMeasurable_const.indicator (h t)⟩

/-- The intersection of two progressively measurable sets is progressively measurable. -/
lemma ProgMeasurableSet.inter (hE : ProgMeasurableSet E 𝓕) (hF : ProgMeasurableSet F 𝓕) :
    ProgMeasurableSet (E ∩ F) 𝓕 :=
  progMeasurableSet_iff.2 fun t ↦
    (progMeasurableSet_iff.1 hE t).inter (progMeasurableSet_iff.1 hF t)

end ProgMeasurableSet

/-- An optional set is progressively measurable. -/
lemma progMeasurableSet_of_measurableSet_optional [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {𝓕 : Filtration ι mΩ} {E : Set (ι × Ω)} (hE : MeasurableSet[𝓕.optional] E) :
    ProgMeasurableSet E 𝓕 :=
  progMeasurableSet_iff.2 fun t ↦ measurable_inclusion_optional t hE

/-! ### The successive débuts are stopping times -/

section StoppingTime

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [PolishSpace ι] [BorelSpace ι] {𝓕 : Filtration ι mΩ} {E : Set (ι × Ω)}

/-- The successive débuts of a progressively measurable set are stopping times, for a filtration
satisfying the usual conditions. -/
lemma isStoppingTime_nthDebut (P : Measure Ω) [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hE : ProgMeasurableSet E 𝓕) (n : ℕ) :
    IsStoppingTime 𝓕 (nthDebut E n) := by
  induction n with
  | zero => exact isStoppingTime_debut P hE ⊥
  | succ n ih =>
    exact isStoppingTime_debut P (hE.inter (progMeasurableSet_of_measurableSet_optional
      (measurableSet_optional_stochIoo_top ih))) ⊥

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [PolishSpace ι]
  [BorelSpace ι] in
/-- If the sections of `E` are finite on bounded intervals, the graph of the début of `E` is the
set of points of `E` which are not strictly after the début. -/
lemma stochGraph_debut_bot_eq (hE_fin : ∀ ω b, ({s | (s, ω) ∈ E} ∩ Iic b).Finite) :
    stochGraph (debut E ⊥) = E ∩ (stochIoo (debut E ⊥) fun _ ↦ ⊤)ᶜ := by
  ext ⟨t, ω⟩
  simp only [mem_stochGraph, mem_inter_iff, mem_compl_iff, mem_stochIoo, WithTop.coe_lt_top,
    and_true, not_lt]
  exact ⟨fun h ↦ ⟨mem_of_debut_bot_eq (hE_fin ω) h.symm, h.le⟩,
    fun h ↦ le_antisymm h.2 (debut_le_of_mem bot_le h.1)⟩

/-- The début of a predictable set whose sections are finite on bounded intervals is a predictable
time, for a filtration satisfying the usual conditions. -/
lemma isPredictableTime_debut_bot (P : Measure Ω) [SFinite P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hE : MeasurableSet[𝓕.predictable] E)
    (hE_fin : ∀ ω b, ({s | (s, ω) ∈ E} ∩ Iic b).Finite) :
    IsPredictableTime 𝓕 (debut E ⊥) := by
  have hτ := isStoppingTime_debut P
    (progMeasurableSet_of_measurableSet_optional (MeasurableSet.optional_of_predictable hE)) ⊥
  rw [isPredictableTime_iff_measurableSet_stochGraph hτ, stochGraph_debut_bot_eq hE_fin]
  exact hE.inter (measurableSet_predictable_stochIoo_top hτ).compl

/-- The successive débuts of a predictable set whose sections are finite on bounded intervals are
predictable times, for a filtration satisfying the usual conditions. -/
lemma isPredictableTime_nthDebut (P : Measure Ω) [SFinite P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hE : MeasurableSet[𝓕.predictable] E)
    (hE_fin : ∀ ω b, ({s | (s, ω) ∈ E} ∩ Iic b).Finite) (n : ℕ) :
    IsPredictableTime 𝓕 (nthDebut E n) := by
  cases n with
  | zero => exact isPredictableTime_debut_bot P hE hE_fin
  | succ n =>
    have hτ := isStoppingTime_nthDebut P
      (progMeasurableSet_of_measurableSet_optional (MeasurableSet.optional_of_predictable hE)) n
    exact isPredictableTime_debut_bot P (hE.inter (measurableSet_predictable_stochIoo_top hτ))
      fun ω b ↦ (hE_fin ω b).subset (inter_subset_inter_left _ fun s hs ↦ hs.1)

end StoppingTime

/-! ### Exhaustion of a countable union of sets with finite sections -/

section Exhaustion

variable [ConditionallyCompleteLinearOrderBot ι] {E : ℕ → Set (ι × Ω)}

/-- For pairwise disjoint sets `E k` with sections finite on bounded intervals, the graphs of all
the successive débuts of all the `E k` are pairwise disjoint. -/
lemma pairwise_disjoint_stochGraph_nthDebut_prod (hE_disj : Pairwise (Disjoint on E))
    (hE_fin : ∀ k ω b, ({s | (s, ω) ∈ E k} ∩ Iic b).Finite) :
    Pairwise fun p q : ℕ × ℕ ↦
      Disjoint (stochGraph (nthDebut (E p.1) p.2)) (stochGraph (nthDebut (E q.1) q.2)) := by
  rintro ⟨k, n⟩ ⟨k', n'⟩ h
  by_cases hk : k = k'
  · subst hk
    exact pairwise_disjoint_stochGraph_nthDebut (hE_fin k) fun h' ↦ h (Prod.ext rfl h')
  · exact (hE_disj hk).mono (stochGraph_nthDebut_subset (hE_fin k) n)
      (stochGraph_nthDebut_subset (hE_fin k') n')

/-- The graphs of the successive débuts of sets `E k` with sections finite on bounded intervals
exhaust their union. -/
lemma iUnion_stochGraph_nthDebut_prod (hE_fin : ∀ k ω b, ({s | (s, ω) ∈ E k} ∩ Iic b).Finite) :
    ⋃ p : ℕ × ℕ, stochGraph (nthDebut (E p.1) p.2) = ⋃ k, E k := by
  rw [iUnion_prod']
  exact iUnion_congr fun k ↦ iUnion_stochGraph_nthDebut (hE_fin k)

variable [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [PolishSpace ι] [BorelSpace ι]
  {𝓕 : Filtration ι mΩ}

/-- **Exhaustion of a thin set by stopping times.** A countable union of pairwise disjoint
progressively measurable sets whose sections are finite on bounded intervals is the disjoint union
of the graphs of countably many stopping times, for a filtration satisfying the usual
conditions. -/
theorem exists_isStoppingTime_iUnion_eq (P : Measure Ω) [SFinite P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hE : ∀ k, ProgMeasurableSet (E k) 𝓕)
    (hE_disj : Pairwise (Disjoint on E)) (hE_fin : ∀ k ω b, ({s | (s, ω) ∈ E k} ∩ Iic b).Finite) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = ⋃ k, E k := by
  refine ⟨fun n ↦ nthDebut (E (Nat.pairEquiv.symm n).1) (Nat.pairEquiv.symm n).2,
    fun n ↦ isStoppingTime_nthDebut P (hE _) _,
    (pairwise_disjoint_stochGraph_nthDebut_prod hE_disj hE_fin).comp_of_injective
      Nat.pairEquiv.symm.injective, ?_⟩
  rw [← iUnion_stochGraph_nthDebut_prod hE_fin]
  exact Nat.pairEquiv.symm.iSup_comp (g := fun p : ℕ × ℕ ↦ stochGraph (nthDebut (E p.1) p.2))

/-- **Exhaustion of a thin predictable set by predictable times.** A countable union of pairwise
disjoint predictable sets whose sections are finite on bounded intervals is the disjoint union of
the graphs of countably many predictable times, for a filtration satisfying the usual
conditions. -/
theorem exists_isPredictableTime_iUnion_eq (P : Measure Ω) [SFinite P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hE : ∀ k, MeasurableSet[𝓕.predictable] (E k))
    (hE_disj : Pairwise (Disjoint on E)) (hE_fin : ∀ k ω b, ({s | (s, ω) ∈ E k} ∩ Iic b).Finite) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = ⋃ k, E k := by
  refine ⟨fun n ↦ nthDebut (E (Nat.pairEquiv.symm n).1) (Nat.pairEquiv.symm n).2,
    fun n ↦ isPredictableTime_nthDebut P (hE _) (hE_fin _) _,
    (pairwise_disjoint_stochGraph_nthDebut_prod hE_disj hE_fin).comp_of_injective
      Nat.pairEquiv.symm.injective, ?_⟩
  rw [← iUnion_stochGraph_nthDebut_prod hE_fin]
  exact Nat.pairEquiv.symm.iSup_comp (g := fun p : ℕ × ℕ ↦ stochGraph (nthDebut (E p.1) p.2))

end Exhaustion

/-! ### Splitting into accessible and totally inaccessible times -/

section Accessible

/-- The graph of the restriction of `τ` to `A` (equal to `τ` on `A` and to `⊤` elsewhere) is the
part of the graph of `τ` lying over `A`. -/
lemma stochGraph_piecewise_top (τ : Ω → WithTop ι) (A : Set Ω) [DecidablePred (· ∈ A)] :
    stochGraph (A.piecewise τ fun _ ↦ ⊤) = stochGraph τ ∩ Prod.snd ⁻¹' A := by
  ext ⟨t, ω⟩
  by_cases hω : ω ∈ A <;> simp [hω, piecewise]

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P]

/-- Countably many stopping times with pairwise disjoint graphs can be replaced by countably many
stopping times, each accessible or totally inaccessible, with pairwise disjoint graphs and the same
union of graphs. -/
theorem exists_accessible_or_totallyInaccessible_of_pairwise_disjoint
    {T : ℕ → Ω → WithTop ι} (hT : ∀ n, IsStoppingTime 𝓕 (T n))
    (h_disj : Pairwise fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) :
    ∃ T' : ℕ → Ω → WithTop ι,
      (∀ n, IsAccessibleTime 𝓕 (T' n) ∨ IsTotallyInaccessibleTime 𝓕 (T' n) P) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T' n)) (stochGraph (T' m))) ∧
      ⋃ n, stochGraph (T' n) = ⋃ n, stochGraph (T n) := by
  classical
  choose A _ _ hA hAc using fun n ↦
    (hT n).exists_isAccessibleTime_isTotallyInaccessibleTime (P := P)
  let S : ℕ ⊕ ℕ → Ω → WithTop ι := Sum.elim (fun n ↦ (A n).piecewise (T n) fun _ ↦ ⊤)
    (fun n ↦ (A n)ᶜ.piecewise (T n) fun _ ↦ ⊤)
  have hS_sub i : stochGraph (S i) ⊆ stochGraph (T (Sum.elim id id i)) := by
    rcases i with n | n <;>
      simp only [S, Sum.elim_inl, Sum.elim_inr, id, stochGraph_piecewise_top] <;>
      exact inter_subset_left
  have hS_disj : Pairwise fun i j ↦ Disjoint (stochGraph (S i)) (stochGraph (S j)) := by
    intro i j hij
    by_cases h : Sum.elim id id i = Sum.elim id id j
    · -- `i` and `j` are `inl n` and `inr n` in some order
      rcases i with n | n <;> rcases j with m | m <;> simp only [Sum.elim_inl, Sum.elim_inr, id,
        ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true] at h hij ⊢
      · exact absurd h hij
      · subst h
        simp only [S, Sum.elim_inl, Sum.elim_inr, stochGraph_piecewise_top]
        exact (disjoint_compl_right.preimage Prod.snd).mono inter_subset_right inter_subset_right
      · subst h
        simp only [S, Sum.elim_inl, Sum.elim_inr, stochGraph_piecewise_top]
        exact (disjoint_compl_left.preimage Prod.snd).mono inter_subset_right inter_subset_right
      · exact absurd h hij
    · exact (h_disj h).mono (hS_sub i) (hS_sub j)
  refine ⟨S ∘ Equiv.natSumNatEquivNat.symm, fun n ↦ ?_,
    hS_disj.comp_of_injective Equiv.natSumNatEquivNat.symm.injective, ?_⟩
  · rcases h : Equiv.natSumNatEquivNat.symm n with k | k
    · simp only [Function.comp_apply, h, S, Sum.elim_inl]
      exact .inl (hA k)
    · simp only [Function.comp_apply, h, S, Sum.elim_inr]
      exact .inr (hAc k)
  · change ⋃ n, stochGraph (S (Equiv.natSumNatEquivNat.symm n)) = _
    rw [Equiv.natSumNatEquivNat.symm.surjective.iUnion_comp (fun i ↦ stochGraph (S i)), iUnion_sum,
      ← iUnion_union_distrib]
    refine iUnion_congr fun n ↦ ?_
    simp only [S, Sum.elim_inl, Sum.elim_inr, stochGraph_piecewise_top, ← inter_union_distrib_left,
      ← preimage_union, union_compl_self, preimage_univ, inter_univ]

end Accessible

/-! ### Exhaustion of the jumps of a càdlàg process -/

section Jumps

variable {E : Type*} [NormedAddCommGroup E]

/-- The nonzero vectors `x` with `⌊‖x‖⁻¹⌋₊ = k`, that is with norm in `((k + 1)⁻¹, k⁻¹]` (where
`0⁻¹ = ∞`). These sets partition the nonzero vectors. -/
private def normClass (k : ℕ) : Set E := {x | x ≠ 0 ∧ ⌊‖x‖⁻¹⌋₊ = k}

private lemma measurableSet_normClass [MeasurableSpace E] [BorelSpace E] (k : ℕ) :
    MeasurableSet (normClass (E := E) k) :=
  (measurableSet_singleton 0).compl.inter
    (measurable_norm.inv.nat_floor (measurableSet_singleton k))

private lemma pairwise_disjoint_normClass : Pairwise (Disjoint on normClass (E := E)) :=
  fun _ _ h ↦ disjoint_left.2 fun _ hx hx' ↦ h (hx.2.symm.trans hx'.2)

private lemma iUnion_preimage_normClass {α : Type*} (f : α → E) :
    ⋃ k, f ⁻¹' normClass k = {a | f a ≠ 0} := by
  ext a
  simp [normClass]

private lemma inv_lt_norm_of_mem_normClass {k : ℕ} {x : E} (hx : x ∈ normClass k) :
    ((k : ℝ) + 1)⁻¹ < ‖x‖ := by
  have h_lt := Nat.lt_floor_add_one ‖x‖⁻¹
  rw [hx.2] at h_lt
  exact (inv_lt_comm₀ (norm_pos_iff.2 hx.1) (by positivity)).1 h_lt

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

/-- The sections of the set of jumps of a càdlàg process with norm in `((k + 1)⁻¹, k⁻¹]` are finite
on bounded intervals. -/
private lemma finite_jumps_normClass (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (k : ℕ) (ω : Ω) (b : ι) :
    ({s | (s, ω) ∈ {p : ι × Ω | Δ (X · p.2) p.1 ∈ normClass k}} ∩ Iic b).Finite :=
  ((hX_cadlag ω).finite_setOf_le_norm_jump_inter_Iic (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
    b).subset (inter_subset_inter_left _ fun _ hs ↦ (inv_lt_norm_of_mem_normClass hs).le)

section Measurability

variable [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]

/-- The jump process of an adapted càdlàg process is progressively measurable. -/
lemma _root_.MeasureTheory.StronglyAdapted.isStronglyProgressive_jump (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyProgressive 𝓕 fun t ω ↦ Δ (X · ω) t := by
  have h := (hX.isStronglyProgressive_of_rightContinuous
    fun ω ↦ (hX_cadlag ω).isRightContinuous).sub
    (hX.isStronglyPredictable_leftLimProcess_of_isCadlag hX_cadlag).isStronglyProgressive
  convert h using 3 with t ω
  rw [leftLimProcess_apply, sub_sub_cancel]

/-- The jump process of a predictable process whose paths have left limits is predictable. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.isStronglyPredictable_jump
    (hX : IsStronglyPredictable 𝓕 X) (hX_lim : ∀ ω t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    IsStronglyPredictable 𝓕 fun t ω ↦ Δ (X · ω) t := by
  have h : IsStronglyPredictable 𝓕 fun t ω ↦ X t ω - leftLimProcess X t ω :=
    StronglyMeasurable.sub hX (hX.stronglyAdapted.isStronglyPredictable_leftLimProcess hX_lim)
  convert h using 3 with t ω
  rw [leftLimProcess_apply, sub_sub_cancel]

end Measurability

variable [MeasurableSpace ι] [PolishSpace ι] [BorelSpace ι] (P : Measure Ω)

/-- **Exhaustion of the jumps of a càdlàg adapted process.** For a filtration satisfying the usual
conditions, the jump set `{(t, ω) | Δ (X · ω) t ≠ 0}` of a càdlàg adapted process is the disjoint
union of the graphs of countably many stopping times. -/
theorem exists_isStoppingTime_jumpSet_eq [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ι × Ω | Δ (X · p.2) p.1 ≠ 0} := by
  borelize E
  obtain ⟨T, hT, h_disj, h_eq⟩ := exists_isStoppingTime_iUnion_eq P
    (E := fun k ↦ {p : ι × Ω | Δ (X · p.2) p.1 ∈ normClass k})
    (fun k ↦ MeasurableSet.progMeasurableSet_preimage (hX.isStronglyProgressive_jump hX_cadlag)
      (measurableSet_normClass k))
    (fun _ _ h ↦ (pairwise_disjoint_normClass h).preimage _) (finite_jumps_normClass hX_cadlag)
  exact ⟨T, hT, h_disj, h_eq.trans (iUnion_preimage_normClass _)⟩

/-- **Exhaustion of the jumps of a càdlàg adapted process by accessible and totally inaccessible
times.** For a filtration satisfying the usual conditions, the jump set of a càdlàg adapted process
is the disjoint union of the graphs of countably many stopping times, each of which is either
accessible or totally inaccessible. -/
theorem exists_isStoppingTime_jumpSet_eq_of_accessible [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ι,
      (∀ n, IsAccessibleTime 𝓕 (T n) ∨ IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ι × Ω | Δ (X · p.2) p.1 ≠ 0} := by
  obtain ⟨T, hT, h_disj, h_eq⟩ := exists_isStoppingTime_jumpSet_eq P hX hX_cadlag
  obtain ⟨T', hT', h_disj', h_eq'⟩ :=
    exists_accessible_or_totallyInaccessible_of_pairwise_disjoint (P := P) hT h_disj
  exact ⟨T', hT', h_disj', h_eq'.trans h_eq⟩

open scoped Classical in
/-- **Covering of the jumps of a càdlàg adapted process by predictable and totally inaccessible
times** (Métivier, Theorem 7.6). For a filtration satisfying the usual conditions, there are
predictable times `S n` and totally inaccessible times `T n`, all with pairwise disjoint graphs,
such that the jump set of `X` is contained in the union of their graphs, and the graphs of the
`T n` are contained in the jump set.

The jump set is in general not equal to the union of the graphs of the `S n` and `T n` (see the
implementation notes of this file); it is equal to it if `X` is predictable
(`exists_isPredictableTime_jumpSet_eq`). -/
theorem exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet [IsFiniteMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ S T : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      (∀ n, IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m))) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      (∀ n m, Disjoint (stochGraph (S n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) ⊆ {p : ι × Ω | Δ (X · p.2) p.1 ≠ 0} ∧
      {p : ι × Ω | Δ (X · p.2) p.1 ≠ 0} ⊆ (⋃ n, stochGraph (S n)) ∪ ⋃ n, stochGraph (T n) := by
  obtain ⟨T₀, hT₀, h_disj, h_eq⟩ := exists_isStoppingTime_jumpSet_eq P hX hX_cadlag
  choose A _ _ hA hAc using fun n ↦ (hT₀ n).exists_isAccessibleTime_isTotallyInaccessibleTime
    (P := P)
  -- the accessible parts are covered by predictable times, which we make disjoint
  choose σ hσ hσ_sub using fun n ↦ (hA n).stochIco_subset
  obtain ⟨S, hS, hS_disj, hS_eq⟩ := exists_isPredictableTime_pairwise_disjoint_stochGraph
    (σ := fun k ↦ σ (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2) fun k ↦ hσ _ _
  -- the totally inaccessible parts, restricted to the complement of the graphs of the `S k`
  let I n : Ω → WithTop ι := (A n)ᶜ.piecewise (T₀ n) fun _ ↦ ⊤
  let B n : Set Ω := {ω | ∀ k, I n ω ≠ S k ω}
  have hB n : MeasurableSet[(hAc n).isStoppingTime.measurableSpace] (B n) := by
    simp only [B, ofPred_forall]
    exact .iInter fun k ↦
      ((hAc n).isStoppingTime.measurableSet_eq_stopping_time (hS k).isStoppingTime).compl
  have hT_sub n : stochGraph ((B n).piecewise (I n) fun _ ↦ ⊤) ⊆ stochGraph (T₀ n) := by
    rw [stochGraph_piecewise_top, stochGraph_piecewise_top]
    exact inter_subset_left.trans inter_subset_left
  refine ⟨S, fun n ↦ (B n).piecewise (I n) fun _ ↦ ⊤, hS, fun n ↦ ?_, hS_disj,
    fun n m hnm ↦ (h_disj hnm).mono (hT_sub n) (hT_sub m), fun n m ↦ ?_,
    iUnion_subset fun n ↦ (hT_sub n).trans ((subset_iUnion (fun n ↦ stochGraph (T₀ n)) n).trans
      h_eq.subset), ?_⟩
  · refine (hAc n).of_stochGraph_subset
      (isStoppingTime_piecewise_top (hAc n).isStoppingTime (hB n)) ?_
    rw [stochGraph_piecewise_top]
    exact inter_subset_left
  · refine disjoint_left.2 fun ⟨t, ω⟩ hS hT ↦ ?_
    rw [stochGraph_piecewise_top] at hT
    exact hT.2 n (hT.1.symm.trans hS)
  · rw [← h_eq]
    rintro ⟨t, ω⟩ hp
    obtain ⟨n, hn⟩ := mem_iUnion.1 hp
    by_cases hω : ω ∈ A n
    · -- the accessible part
      refine .inl (hS_eq ▸ ?_)
      have h_mem : (t, ω) ∈ stochGraph ((A n).piecewise (T₀ n) fun _ ↦ ⊤) := by
        rw [stochGraph_piecewise_top]
        exact ⟨hn, hω⟩
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hσ_sub n h_mem)
      exact mem_iUnion.2 ⟨Nat.pairEquiv (n, m), by simpa using hm⟩
    · have h_mem : (t, ω) ∈ stochGraph (I n) := by
        rw [stochGraph_piecewise_top]
        exact ⟨hn, hω⟩
      by_cases hωB : ω ∈ B n
      · refine .inr (mem_iUnion.2 ⟨n, ?_⟩)
        rw [stochGraph_piecewise_top]
        exact ⟨h_mem, hωB⟩
      · simp only [B, mem_ofPred_eq, not_forall, not_not] at hωB
        obtain ⟨k, hk⟩ := hωB
        exact .inl (mem_iUnion.2 ⟨k, h_mem.trans hk⟩)

/-- **Exhaustion of the jumps of a càdlàg predictable process by predictable times.** For a
filtration satisfying the usual conditions, the jump set of a càdlàg predictable process is the
disjoint union of the graphs of countably many predictable times. -/
theorem exists_isPredictableTime_jumpSet_eq [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX : IsStronglyPredictable 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ι × Ω | Δ (X · p.2) p.1 ≠ 0} := by
  borelize E
  have h_meas := (hX.isStronglyPredictable_jump fun ω ↦ (hX_cadlag ω).tendsto_nhdsLT).measurable
  obtain ⟨T, hT, h_disj, h_eq⟩ := exists_isPredictableTime_iUnion_eq P
    (E := fun k ↦ {p : ι × Ω | Δ (X · p.2) p.1 ∈ normClass k})
    (fun k ↦ h_meas (measurableSet_normClass k))
    (fun _ _ h ↦ (pairwise_disjoint_normClass h).preimage _) (finite_jumps_normClass hX_cadlag)
  exact ⟨T, hT, h_disj, h_eq.trans (iUnion_preimage_normClass _)⟩

end Jumps

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}

example {f : ℝ≥0 → E} (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) (b : ℝ≥0) :
    ({s | ε ≤ ‖Δ f s‖} ∩ Iic b).Finite :=
  hf.finite_setOf_le_norm_jump_inter_Iic hε b

example {f : ℕ → E} {ε : ℝ} (hε : 0 < ε) (b : ℕ) :
    ({s | ε ≤ ‖Δ f s‖} ∩ Iic b).Finite :=
  continuous_of_discreteTopology.isCadlag.finite_setOf_le_norm_jump_inter_Iic hε b

example {𝓕 : Filtration ℕ mΩ} [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℕ → Ω → E} (hX : StronglyAdapted 𝓕 X) :
    ∃ T : ℕ → Ω → WithTop ℕ, (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ℕ × Ω | Δ (X · p.2) p.1 ≠ 0} :=
  exists_isStoppingTime_jumpSet_eq P hX fun _ ↦ continuous_of_discreteTopology.isCadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ℝ≥0 × Ω | Δ (X · p.2) p.1 ≠ 0} :=
  exists_isStoppingTime_jumpSet_eq P hX hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℕ → Ω → E} (hX : StronglyAdapted 𝓕 X) :
    ∃ T : ℕ → Ω → WithTop ℕ,
      (∀ n, IsAccessibleTime 𝓕 (T n) ∨ IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ℕ × Ω | Δ (X · p.2) p.1 ≠ 0} :=
  exists_isStoppingTime_jumpSet_eq_of_accessible P hX fun _ ↦
    continuous_of_discreteTopology.isCadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsAccessibleTime 𝓕 (T n) ∨ IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ℝ≥0 × Ω | Δ (X · p.2) p.1 ≠ 0} :=
  exists_isStoppingTime_jumpSet_eq_of_accessible P hX hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℕ → Ω → E} (hX : StronglyAdapted 𝓕 X) :
    ∃ S T : ℕ → Ω → WithTop ℕ, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      (∀ n, IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m))) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      (∀ n m, Disjoint (stochGraph (S n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) ⊆ {p : ℕ × Ω | Δ (X · p.2) p.1 ≠ 0} ∧
      {p : ℕ × Ω | Δ (X · p.2) p.1 ≠ 0} ⊆ (⋃ n, stochGraph (S n)) ∪ ⋃ n, stochGraph (T n) :=
  exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet P hX fun _ ↦
    continuous_of_discreteTopology.isCadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ S T : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      (∀ n, IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m))) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      (∀ n m, Disjoint (stochGraph (S n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) ⊆ {p : ℝ≥0 × Ω | Δ (X · p.2) p.1 ≠ 0} ∧
      {p : ℝ≥0 × Ω | Δ (X · p.2) p.1 ≠ 0} ⊆ (⋃ n, stochGraph (S n)) ∪ ⋃ n, stochGraph (T n) :=
  exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet P hX hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℕ → Ω → E} (hX : IsStronglyPredictable 𝓕 X) :
    ∃ T : ℕ → Ω → WithTop ℕ, (∀ n, IsPredictableTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ℕ × Ω | Δ (X · p.2) p.1 ≠ 0} :=
  exists_isPredictableTime_jumpSet_eq P hX fun _ ↦ continuous_of_discreteTopology.isCadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → E} (hX : IsStronglyPredictable 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∃ T : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 (T n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) ∧
      ⋃ n, stochGraph (T n) = {p : ℝ≥0 × Ω | Δ (X · p.2) p.1 ≠ 0} :=
  exists_isPredictableTime_jumpSet_eq P hX hX_cadlag

end Examples

end MeasureTheory
