/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.SimpleProcess

/-!
# Simple processes on a finite grid

For a finite set of times `G`, `gridNext G s` is the least element of `G` larger than `s` (or `s`
itself if there is none). The intervals `(s, gridNext G s]` for `s ∈ G` partition the interval
between the least and the largest element of `G`.

A simple process whose intervals have their endpoints in `G` is constant on each of these intervals,
and its elementary integral is a sum over `G` of the increments of the integrator on them
(`SimpleProcess.integral_apply_eq_sum_gridNext`). Conversely, `SimpleProcess.ofGrid G c` is the
simple process equal to `c s` on `(s, gridNext G s]`.

These are the discrete objects of the proof of the Bichteler–Dellacherie theorem by Beiglböck and
Siorpaes.

## Main definitions

* `gridNext G s`: the successor of `s` in the finite set `G`.
* `SimpleProcess.ofGrid G c`: the simple process `∑_{s ∈ G} c s 1_{(s, gridNext G s]}`.

## Main statements

* `sum_gridNext_sub`: telescoping along a finite grid.
* `SimpleProcess.integral_apply_eq_sum_gridNext`: the elementary integral of a simple process with
  endpoints in `G` as a sum over `G`.
* `SimpleProcess.integral_ofGrid_apply`: the elementary integral of `ofGrid G c`.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

section GridNext

variable {ι : Type*} [LinearOrder ι] {G : Finset ι} {s u : ι}

/-- The successor of `s` in the finite set `G`: the least element of `G` larger than `s`, or `s`
itself if there is none. -/
noncomputable def gridNext (G : Finset ι) (s : ι) : ι :=
  if h : {u ∈ G | s < u}.Nonempty then {u ∈ G | s < u}.min' h else s

lemma le_gridNext : s ≤ gridNext G s := by
  unfold gridNext
  split_ifs with h
  · exact (Finset.mem_filter.1 ({u ∈ G | s < u}.min'_mem h)).2.le
  · exact le_rfl

lemma gridNext_le (hu : u ∈ G) (hsu : s < u) : gridNext G s ≤ u := by
  have h : {u ∈ G | s < u}.Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, hsu⟩⟩
  rw [gridNext, dite_eq_left h]
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hu, hsu⟩)

lemma gridNext_mem (h : s < gridNext G s) : gridNext G s ∈ G := by
  unfold gridNext at h ⊢
  split_ifs with h'
  · exact (Finset.mem_filter.1 ({u ∈ G | s < u}.min'_mem h')).1
  · rw [dite_eq_right h'] at h
    exact absurd h (lt_irrefl s)

lemma lt_gridNext (hu : u ∈ G) (hsu : s < u) : s < gridNext G s := by
  have h : {u ∈ G | s < u}.Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, hsu⟩⟩
  rw [gridNext, dite_eq_left h]
  exact (Finset.mem_filter.1 ({u ∈ G | s < u}.min'_mem h)).2

lemma gridNext_eq_self (h : ∀ u ∈ G, u ≤ s) : gridNext G s = s := by
  have h' : ¬ {u ∈ G | s < u}.Nonempty := by
    rintro ⟨u, hu⟩
    rw [Finset.mem_filter] at hu
    exact absurd (h u hu.1) (not_le.2 hu.2)
  rw [gridNext, dite_eq_right h']

/-- There is no element of `G` strictly between `s` and its successor. -/
lemma le_of_lt_gridNext (hu : u ∈ G) (h : u < gridNext G s) : u ≤ s :=
  not_lt.1 fun hsu ↦ absurd (gridNext_le hu hsu) (not_le.2 h)

lemma gridNext_le_iff (hu : u ∈ G) (hs : s < gridNext G s) : gridNext G s ≤ u ↔ s < u :=
  ⟨fun h ↦ hs.trans_le h, gridNext_le hu⟩

/-- Two distinct points of `G` have disjoint intervals `(s, gridNext G s)`. -/
lemma gridNext_le_of_lt {s' : ι} (hs' : s' ∈ G) (h : s < s') : gridNext G s ≤ s' :=
  gridNext_le hs' h

/-- **Telescoping along a finite grid.** -/
lemma sum_gridNext_sub {M : Type*} [AddCommGroup M] (f : ι → M) {a b : ι} (ha : a ∈ G)
    (hb : b ∈ G) (hab : a ≤ b) :
    ∑ s ∈ G with a ≤ s ∧ s < b, (f (gridNext G s) - f s) = f b - f a := by
  induction h : #{s ∈ G | a ≤ s ∧ s < b} using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  rcases hab.eq_or_lt with rfl | hab
  · have : {s ∈ G | a ≤ s ∧ s < a} = ∅ :=
      Finset.filter_eq_empty_iff.2 fun s _ h ↦ absurd (h.1.trans_lt h.2) (lt_irrefl a)
    simp [this]
  have ha' : a < gridNext G a := lt_gridNext hb hab
  have hmem : gridNext G a ∈ G := gridNext_mem ha'
  have hle : gridNext G a ≤ b := gridNext_le hb hab
  have h_eq : {s ∈ G | a ≤ s ∧ s < b} = insert a {s ∈ G | gridNext G a ≤ s ∧ s < b} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hs, has, hsb⟩
      rcases has.eq_or_lt with rfl | has
      · exact Or.inl rfl
      · exact Or.inr ⟨hs, gridNext_le hs has, hsb⟩
    · rintro (rfl | ⟨hs, h1, h2⟩)
      · exact ⟨ha, le_rfl, hab⟩
      · exact ⟨hs, le_gridNext.trans h1, h2⟩
  have ha_not : a ∉ {s ∈ G | gridNext G a ≤ s ∧ s < b} := by
    simp only [Finset.mem_filter, not_and, not_lt]
    exact fun _ h ↦ absurd h (not_le.2 ha')
  have h_card : #{s ∈ G | gridNext G a ≤ s ∧ s < b} < n := by
    rw [← h, h_eq, Finset.card_insert_of_notMem ha_not]
    exact Nat.lt_succ_self _
  rw [h_eq, Finset.sum_insert ha_not, ih _ h_card hmem hle rfl]
  abel

end GridNext

namespace SimpleProcess

variable {ι Ω E F G' : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G'} {G : Finset ι} {s : ι}

/-- A simple process whose intervals have their endpoints in `G` takes, on `(s, gridNext G s]`, the
sum of its values on the intervals containing `(s, gridNext G s]`. -/
lemma apply_gridNext (V : SimpleProcess E 𝓕) (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G)
    (hs : s < gridNext G s) (ω : Ω) :
    V (gridNext G s) ω = ∑ p ∈ V.value.support with p.1 ≤ s ∧ s < p.2, V.value p ω := by
  have h_ne : gridNext G s ≠ ⊥ := (bot_le.trans_lt hs).ne'
  rw [apply_eq, Set.indicator_of_notMem (by simpa using h_ne), zero_add, Finsupp.sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h_iff : gridNext G s ∈ Set.Ioc p.1 p.2 ↔ p.1 ≤ s ∧ s < p.2 := by
    rw [Set.mem_Ioc, gridNext_le_iff (hG p hp).2 hs]
    exact and_congr_left fun _ ↦ ⟨le_of_lt_gridNext (hG p hp).1, fun h ↦ h.trans_lt hs⟩
  by_cases h : p.1 ≤ s ∧ s < p.2
  · rw [ite_eq_left h, Set.indicator_of_mem (h_iff.2 h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (mt h_iff.1 h)]

/-- A simple process whose intervals have their endpoints in `G` is constant on
`(s, gridNext G s]`. -/
lemma apply_of_mem_Ioc_gridNext (V : SimpleProcess E 𝓕)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) {u : ι} (hsu : s < u)
    (hus : u ≤ gridNext G s) (ω : Ω) :
    V u ω = V (gridNext G s) ω := by
  have hs : s < gridNext G s := hsu.trans_le hus
  have h_ne : u ≠ ⊥ := (bot_le.trans_lt hsu).ne'
  rw [V.apply_gridNext hG hs, apply_eq, Set.indicator_of_notMem (by simpa using h_ne), zero_add,
    Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h_iff : u ∈ Set.Ioc p.1 p.2 ↔ p.1 ≤ s ∧ s < p.2 := by
    rw [Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_lt_gridNext (hG p hp).1 (h1.trans_le hus), hsu.trans_le h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans_lt hsu, hus.trans (gridNext_le (hG p hp).2 h2)⟩
  by_cases h : p.1 ≤ s ∧ s < p.2
  · rw [ite_eq_left h, Set.indicator_of_mem (h_iff.2 h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (mt h_iff.1 h)]

/-- The value of a simple process with endpoints in `G` on `(s, gridNext G s]` is
`𝓕 s`-measurable. -/
lemma stronglyMeasurable_apply_gridNext (V : SimpleProcess E 𝓕)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) :
    StronglyMeasurable[𝓕 s] (V (gridNext G s)) := by
  rcases (le_gridNext (G := G) (s := s)).lt_or_eq with hs | hs
  · have h_eq : V (gridNext G s) = fun ω ↦
        ∑ p ∈ V.value.support with p.1 ≤ s ∧ s < p.2, V.value p ω := by
      ext ω
      exact V.apply_gridNext hG hs ω
    rw [h_eq]
    refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
    exact (V.stronglyMeasurable_value p).mono (𝓕.mono (Finset.mem_filter.1 hp).2.1)
  · rw [← hs]
    have h_eq : V s = fun ω ↦ ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) s
        + ∑ p ∈ V.value.support with p.1 < s ∧ s ≤ p.2, V.value p ω := by
      ext ω
      rw [apply_eq, Finsupp.sum, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : p.1 < s ∧ s ≤ p.2
      · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Ioc.2 h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (by rwa [Set.mem_Ioc])]
    rw [h_eq]
    refine StronglyMeasurable.add ?_ (Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_)
    · by_cases hs_bot : s = ⊥
      · simp only [hs_bot, Set.mem_singleton_iff, Set.indicator_of_mem]
        exact V.stronglyMeasurable_valueBot.mono (𝓕.mono bot_le)
      · simp only [Set.mem_singleton_iff, hs_bot, not_false_eq_true, Set.indicator_of_notMem]
        exact stronglyMeasurable_const
    · exact (V.stronglyMeasurable_value p).mono (𝓕.mono (Finset.mem_filter.1 hp).2.1.le)

/-- **The elementary integral on a grid**: for a simple process `V` whose intervals have their
endpoints in the finite set `G`, `(V ● X)_t = ∑_{s ∈ G} V_{s⁺} (X_{s⁺ ∧ t} - X_{s ∧ t})`, where `s⁺`
is the successor of `s` in `G`. -/
lemma integral_apply_eq_sum_gridNext (V : SimpleProcess E 𝓕)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (V ●[B] X) t ω = ∑ s ∈ G,
      B (V (gridNext G s) ω) (X (min (gridNext G s) t) ω - X (min s t) ω) := by
  set f : ι → F := fun u ↦ X (min u t) ω
  have h_tele (p : ι × ι) (hp : p ∈ V.value.support) :
      X (min p.2 t) ω - X (min p.1 t) ω
        = ∑ s ∈ G, if p.1 ≤ s ∧ s < p.2 then f (gridNext G s) - f s else 0 := by
    rw [← Finset.sum_filter, sum_gridNext_sub f (hG p hp).1 (hG p hp).2
      (V.le_of_mem_support_value p hp)]
  rw [integral_apply_eq_sum, Finset.sum_congr rfl fun p hp ↦ by rw [h_tele p hp], ]
  simp_rw [map_sum, Finset.sum_comm (s := V.value.support)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases (le_gridNext (G := G) (s := s)).lt_or_eq with hs | hs
  · rw [V.apply_gridNext hG hs, map_sum, sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [f]
  · simp [f, ← hs]

/-- On a finite grid `G`, the simple process equal to `c s` on `(s, gridNext G s]` for `s ∈ G`. -/
noncomputable def ofGrid (G : Finset ι) (c : ι → Ω → E)
    (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s)) (hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) :
    SimpleProcess E 𝓕 where
  valueBot := 0
  value := Finsupp.onFinset ({s ∈ G | s < gridNext G s}.image fun s ↦ (s, gridNext G s))
    (fun p ↦ if p.1 ∈ G ∧ p.1 < p.2 ∧ p.2 = gridNext G p.1 then c p.1 else 0)
    (fun p hp ↦ by
      rw [Finset.mem_image]
      refine ⟨p.1, ?_, ?_⟩
      · by_cases h : p.1 ∈ G ∧ p.1 < p.2 ∧ p.2 = gridNext G p.1
        · exact Finset.mem_filter.2 ⟨h.1, h.2.2 ▸ h.2.1⟩
        · exact absurd (ite_eq_right h) hp
      · by_cases h : p.1 ∈ G ∧ p.1 < p.2 ∧ p.2 = gridNext G p.1
        · exact Prod.ext rfl h.2.2.symm
        · exact absurd (ite_eq_right h) hp)
  le_of_mem_support_value p hp := by
    rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hp
    by_cases h : p.1 ∈ G ∧ p.1 < p.2 ∧ p.2 = gridNext G p.1
    · exact h.2.1.le
    · exact absurd (ite_eq_right h) hp
  stronglyMeasurable_valueBot := stronglyMeasurable_const
  stronglyMeasurable_value' p hp := by
    simp only [Finsupp.onFinset_apply]
    split_ifs with h
    · exact hc p.1 h.1
    · exact stronglyMeasurable_const
  bounded_valueBot := ⟨0, fun _ ↦ by simp⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := hc_bdd
    refine ⟨max C 0, fun p _ ω ↦ ?_⟩
    simp only [Finsupp.onFinset_apply]
    split_ifs with h
    · exact (hC p.1 h.1 ω).trans (le_max_left _ _)
    · simp

/-- The elementary integral of `ofGrid G c`: `∑_{s ∈ G} c s (X_{s⁺ ∧ t} - X_{s ∧ t})`. -/
lemma integral_ofGrid_apply (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (ofGrid G c hc hc_bdd ●[B] X) t ω
      = ∑ s ∈ G, B (c s ω) (X (min (gridNext G s) t) ω - X (min s t) ω) := by
  rw [integral, ofGrid]
  dsimp only
  rw [Finsupp.onFinset_sum _ (fun p ↦ by simp),
    Finset.sum_image (fun s _ s' _ h ↦ (Prod.ext_iff.1 h).1),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  by_cases h : s < gridNext G s
  · simp [h, hs]
  · rw [ite_eq_right h, ← le_antisymm le_gridNext (not_lt.1 h), sub_self, map_zero]

/-- The endpoints of the intervals of `ofGrid G c` are in `G`. -/
lemma mem_of_mem_support_ofGrid (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) {p : ι × ι}
    (hp : p ∈ (ofGrid G c hc hc_bdd).value.support) :
    p.1 ∈ G ∧ p.2 ∈ G := by
  simp only [ofGrid, Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hp
  by_cases h : p.1 ∈ G ∧ p.1 < p.2 ∧ p.2 = gridNext G p.1
  · exact ⟨h.1, h.2.2 ▸ gridNext_mem (h.2.2 ▸ h.2.1)⟩
  · exact absurd (ite_eq_right h) hp

/-- The value of `ofGrid G c` on `(s, gridNext G s]`. -/
lemma ofGrid_apply_gridNext (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) (hsG : s ∈ G) (hs : s < gridNext G s) (ω : Ω) :
    ofGrid G c hc hc_bdd (gridNext G s) ω = c s ω := by
  rw [apply_gridNext _ (fun p hp ↦ mem_of_mem_support_ofGrid c hc hc_bdd hp) hs]
  rw [Finset.sum_eq_single (s, gridNext G s)]
  · simp [ofGrid, hsG, hs]
  · intro p hp hps
    obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.1 hp).2
    have hp' := mem_of_mem_support_ofGrid c hc hc_bdd (Finset.mem_filter.1 hp).1
    simp only [ofGrid, Finsupp.onFinset_apply] at hp ⊢
    by_cases h : p.1 ∈ G ∧ p.1 < p.2 ∧ p.2 = gridNext G p.1
    · exfalso
      -- `p = (p.1, p.1⁺)` with `p.1 ≤ s < p.1⁺`, so `p.1 = s`
      have h1 : p.1 = s := le_antisymm hp1 (le_of_lt_gridNext hsG (h.2.2 ▸ hp2))
      exact hps (Prod.ext h1 (by rw [h.2.2, h1]))
    · rw [ite_eq_right h]
      rfl
  · intro h
    by_cases hmem : (s, gridNext G s) ∈ (ofGrid G c hc hc_bdd).value.support
    · exact absurd (Finset.mem_filter.2 ⟨hmem, le_rfl, hs⟩) h
    · rw [Finsupp.notMem_support_iff.1 hmem]
      rfl

/-- On the interval `(s, gridNext G s]`, for `s ∈ G`, the simple process `ofGrid G c` is `c s`. -/
lemma ofGrid_apply_of_mem_Ioc (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) (hsG : s ∈ G) {u : ι} (hsu : s < u)
    (hus : u ≤ gridNext G s) (ω : Ω) :
    ofGrid G c hc hc_bdd u ω = c s ω := by
  rw [apply_of_mem_Ioc_gridNext _ (fun p hp ↦ mem_of_mem_support_ofGrid c hc hc_bdd hp) hsu hus,
    ofGrid_apply_gridNext c hc hc_bdd hsG (hsu.trans_le hus)]

/-- Outside of the intervals `(s, gridNext G s]` for `s ∈ G`, the simple process `ofGrid G c`
vanishes. -/
lemma ofGrid_apply_eq_zero (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) {u : ι}
    (hu : ∀ s ∈ G, s < u → gridNext G s < u) (ω : Ω) :
    ofGrid G c hc hc_bdd u ω = 0 := by
  rw [apply_eq]
  simp only [ofGrid, Set.indicator, Set.mem_singleton_iff, Pi.zero_apply, ite_self, zero_add]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hp
  dsimp only
  by_cases h : p.1 ∈ G ∧ p.1 < p.2 ∧ p.2 = gridNext G p.1
  · rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact absurd (h.2.2 ▸ h2) (not_le.2 (hu p.1 h.1 h1))
  · exact absurd (ite_eq_right h) hp

/-- The simple process `ofGrid G c` is bounded by any bound of the `c s` for `s ∈ G`. -/
lemma norm_ofGrid_apply_le (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) (u : ι) (ω : Ω) :
    ‖ofGrid G c hc hc_bdd u ω‖ ≤ C := by
  by_cases hu : ∃ s ∈ G, s < u ∧ u ≤ gridNext G s
  · obtain ⟨s, hsG, hsu, hus⟩ := hu
    rw [ofGrid_apply_of_mem_Ioc c hc hc_bdd hsG hsu hus]
    exact hC s hsG ω
  · push Not at hu
    rw [ofGrid_apply_eq_zero c hc hc_bdd hu, norm_zero]
    exact hC₀

end SimpleProcess

end ProbabilityTheory
