/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.Quasimartingale.Basic

/-! # Rao's decomposition of quasimartingales

A real quasimartingale `X` stopped at a time `T` is the difference of two nonnegative
supermartingales (Rao's theorem).

For `t ≤ T`, the content `λ((s, u] × G) = E[1_G (X u - X s)]` of `X` is bounded from above on the
finite unions of disjoint predictable rectangles `(s, u] × G` with `t ≤ s ≤ u ≤ T`, `G ∈ 𝓕 s`,
by the definition of a quasimartingale. Its positive variation
`λ⁺((t, T] × F) = sup {λ(R) | R ⊆ (t, T] × F}`, for `F ∈ 𝓕 t`, is a finite measure in `F`,
absolutely continuous with respect to `P`. Its Radon-Nikodym derivative `Y t` is a nonnegative
supermartingale in `t`, and so is `Z t = Y t - E[X T - X t | 𝓕 t]`, whose integrals are the
values of the negative variation `λ⁻((t, T] × F)`. Then
`X t = E[X T⁺ | 𝓕 t] + Z t - (E[X T⁻ | 𝓕 t] + Y t)` for `t ≤ T`.

## Main statements

* `ProbabilityTheory.IsRealQuasimartingale.exists_supermartingale_sub`: Rao's decomposition of a
  real quasimartingale stopped at a time `T`.

## Implementation notes

The decomposition is not regularized here: the supermartingales are not shown to have càdlàg
paths. For a càdlàg quasimartingale and a filtration satisfying the usual conditions, the càdlàg
regularizations of the supermartingales along a countable dense set of times
(`ProbabilityTheory.cadlagModifReal`) are supermartingales, and give a decomposition into càdlàg
supermartingales: this is done in `BrownianMotion.Semimartingale.QuasimartingaleSemimartingale`,
which proves that a càdlàg quasimartingale is a semimartingale. That it is a special
semimartingale is `IsRealQuasimartingale.isSpecialSemimartingale`, in
`BrownianMotion.HilbertSemimartingale.RealQuasimartingale`, through quasimartingales with values in
a Hilbert space.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §2.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 8.5 and Exercise E.1.3.
* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969).
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

section Rao

variable {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {X : ι → Ω → ℝ} {t T : ι} {F : Set Ω}
  {I : Finset (ι × ι)} {G : ι × ι → Set Ω}

/-- A finite family of disjoint predictable rectangles `(a, b] × G (a, b)`, indexed by the pairs
`(a, b) ∈ I`, with `t ≤ a ≤ b ≤ T`, `G (a, b) ⊆ F` and `G (a, b) ∈ 𝓕 a`. -/
private def IsRaoFamily (𝓕 : Filtration ι mΩ) (t T : ι) (F : Set Ω) (I : Finset (ι × ι))
    (G : ι × ι → Set Ω) : Prop :=
  (∀ p ∈ I, t ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T ∧ G p ⊆ F ∧ MeasurableSet[𝓕 p.1] (G p)) ∧
    Set.PairwiseDisjoint (I : Set (ι × ι)) (fun p ↦ Ioc p.1 p.2 ×ˢ G p)

/-- The content `∑ E[1_{G (a, b)} (X b - X a)]` of a family of rectangles. -/
private noncomputable def raoSum (X : ι → Ω → ℝ) (P : Measure Ω) (I : Finset (ι × ι))
    (G : ι × ι → Set Ω) : ℝ :=
  ∑ p ∈ I, ∫ ω in G p, (X p.2 ω - X p.1 ω) ∂P

/-- The positive variation on `(t, T] × F` of the content associated with `X`. -/
private noncomputable def raoPos (X : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    (t T : ι) (F : Set Ω) : ℝ≥0∞ :=
  ⨆ D : {D : Finset (ι × ι) × (ι × ι → Set Ω) // IsRaoFamily 𝓕 t T F D.fst D.snd},
    ENNReal.ofReal (raoSum X P D.val.fst D.val.snd)

private lemma isRaoFamily_empty : IsRaoFamily 𝓕 t T F ∅ G :=
  ⟨by simp, by simp⟩

private instance : Nonempty
    {D : Finset (ι × ι) × (ι × ι → Set Ω) // IsRaoFamily 𝓕 t T F D.fst D.snd} :=
  ⟨⟨(∅, fun _ ↦ ∅), isRaoFamily_empty⟩⟩

private lemma IsRaoFamily.mono_set (h : IsRaoFamily 𝓕 t T F I G) {F' : Set Ω} (hF : F ⊆ F') :
    IsRaoFamily 𝓕 t T F' I G :=
  ⟨fun p hp ↦ ⟨(h.1 p hp).1, (h.1 p hp).2.1, (h.1 p hp).2.2.1, (h.1 p hp).2.2.2.1.trans hF,
    (h.1 p hp).2.2.2.2⟩, h.2⟩

private lemma IsRaoFamily.anti_time (h : IsRaoFamily 𝓕 t T F I G) {s : ι} (hst : s ≤ t) :
    IsRaoFamily 𝓕 s T F I G :=
  ⟨fun p hp ↦ ⟨hst.trans (h.1 p hp).1, (h.1 p hp).2⟩, h.2⟩

private lemma IsRaoFamily.inter (h : IsRaoFamily 𝓕 t T F I G) {F' : Set Ω}
    (hF' : MeasurableSet[𝓕 t] F') :
    IsRaoFamily 𝓕 t T (F ∩ F') I (fun p ↦ G p ∩ F') :=
  ⟨fun p hp ↦ ⟨(h.1 p hp).1, (h.1 p hp).2.1, (h.1 p hp).2.2.1,
    inter_subset_inter_left _ (h.1 p hp).2.2.2.1,
    (h.1 p hp).2.2.2.2.inter (𝓕.mono (h.1 p hp).1 _ hF')⟩,
    h.2.mono fun _ ↦ prod_mono le_rfl inter_subset_left⟩

private lemma raoPos_mono_set {F' : Set Ω} (hF : F ⊆ F') :
    raoPos X 𝓕 P t T F ≤ raoPos X 𝓕 P t T F' :=
  iSup_le fun D ↦ le_iSup_of_le ⟨D.val, D.property.mono_set hF⟩ le_rfl

private lemma raoPos_anti_time {s : ι} (hst : s ≤ t) :
    raoPos X 𝓕 P t T F ≤ raoPos X 𝓕 P s T F :=
  iSup_le fun D ↦ le_iSup_of_le ⟨D.val, D.property.anti_time hst⟩ le_rfl

private lemma raoSum_eq_zero_of_subset_empty (h : IsRaoFamily 𝓕 t T ∅ I G) :
    raoSum X P I G = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by simp [subset_empty_iff.1 (h.1 p hp).2.2.2.1]

private lemma raoPos_empty : raoPos X 𝓕 P t T ∅ = 0 := by
  refine le_antisymm (iSup_le fun D ↦ ?_) bot_le
  rw [raoSum_eq_zero_of_subset_empty D.property, ENNReal.ofReal_zero]

/-- The content of a family of rectangles is bounded by the variation bound of a
quasimartingale. -/
private lemma raoSum_le_variationBound [OrderBot ι] (hX : IsRealQuasimartingale 𝓕 X P)
    (h : IsRaoFamily 𝓕 t T F I G) :
    raoSum X P I G ≤ variationBound X 𝓕 P T := by
  let S : ElementaryPredictableSet 𝓕 :=
    { setBot := ∅
      I := I
      set := G
      le_of_mem_I := fun p hp ↦ (h.1 p hp).2.1
      measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
      measurableSet_set := fun p hp ↦ (h.1 p hp).2.2.2.2
      pairwiseDisjoint := h.2 }
  have h_le := hX.integral_indicator_le_variationBound T S
  rw [ElementaryPredictableSet.integral_integral_indicator_one hX.integrable] at h_le
  refine le_of_eq_of_le (Finset.sum_congr rfl fun p hp ↦ ?_) h_le
  rw [min_eq_left (h.1 p hp).2.2.1, min_eq_left ((h.1 p hp).2.1.trans (h.1 p hp).2.2.1)]

private lemma raoPos_le_variationBound [OrderBot ι] (hX : IsRealQuasimartingale 𝓕 X P) :
    raoPos X 𝓕 P t T F ≤ ENNReal.ofReal (variationBound X 𝓕 P T) :=
  iSup_le fun D ↦ ENNReal.ofReal_le_ofReal (raoSum_le_variationBound hX D.property)

/-- Splitting a family of rectangles along a countable measurable partition. -/
private lemma hasSum_raoSum_inter (hX_int : ∀ t, Integrable (X t) P)
    (h : IsRaoFamily 𝓕 t T F I G) {F' : ℕ → Set Ω} (hF' : ∀ i, MeasurableSet (F' i))
    (hF'_disj : Pairwise (Disjoint on F')) (hF : F ⊆ ⋃ i, F' i) :
    HasSum (fun i ↦ raoSum X P I (fun p ↦ G p ∩ F' i)) (raoSum X P I G) := by
  refine hasSum_sum fun p hp ↦ ?_
  have hG : ⋃ i, G p ∩ F' i = G p := by
    rw [← inter_iUnion, inter_eq_left.2 ((h.1 p hp).2.2.2.1.trans hF)]
  have hGm : MeasurableSet (G p) := 𝓕.le p.1 _ (h.1 p hp).2.2.2.2
  have h_sum := hasSum_integral_iUnion (fun i ↦ hGm.inter (hF' i))
    (fun i j hij ↦ (hF'_disj hij).mono inter_subset_right inter_subset_right)
    (((hX_int p.2).sub (hX_int p.1)).integrableOn (s := ⋃ i, G p ∩ F' i))
  rwa [hG] at h_sum

/-- The extension by `∅` of a family of sets outside of a finite set of indices. -/
private def extendEmpty (I : Finset (ι × ι)) (G : ι × ι → Set Ω) : ι × ι → Set Ω :=
  fun p ↦ {ω | p ∈ I ∧ ω ∈ G p}

omit [LinearOrder ι] in
private lemma extendEmpty_of_mem {p : ι × ι} (hp : p ∈ I) : extendEmpty I G p = G p := by
  ext ω
  simp [extendEmpty, hp]

omit [LinearOrder ι] in
private lemma extendEmpty_of_notMem {p : ι × ι} (hp : p ∉ I) : extendEmpty I G p = ∅ := by
  ext ω
  simp [extendEmpty, hp]

private lemma IsRaoFamily.extendEmpty_subset (h : IsRaoFamily 𝓕 t T F I G) (p : ι × ι) :
    extendEmpty I G p ⊆ F := fun _ hω ↦ (h.1 p hω.1).2.2.2.1 hω.2

private lemma IsRaoFamily.measurableSet_extendEmpty (h : IsRaoFamily 𝓕 t T F I G) (p : ι × ι) :
    MeasurableSet (extendEmpty I G p) := by
  by_cases hp : p ∈ I
  · rw [extendEmpty_of_mem hp]
    exact 𝓕.le p.1 _ (h.1 p hp).2.2.2.2
  · rw [extendEmpty_of_notMem hp]
    exact MeasurableSet.empty

omit [LinearOrder ι] in
private lemma raoSum_extendEmpty_of_subset {I' : Finset (ι × ι)} (hI : I ⊆ I') :
    raoSum X P I' (extendEmpty I G) = raoSum X P I G := by
  simp only [raoSum]
  rw [← Finset.sum_subset hI fun p _ hp ↦ by
    rw [extendEmpty_of_notMem hp, Measure.restrict_empty, integral_zero_measure]]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [extendEmpty_of_mem hp]

/-- Merging two families of rectangles above disjoint sets. -/
private lemma exists_isRaoFamily_union (hX_int : ∀ t, Integrable (X t) P) {F₁ F₂ : Set Ω}
    (hF : Disjoint F₁ F₂) {I₁ I₂ : Finset (ι × ι)} {G₁ G₂ : ι × ι → Set Ω}
    (h₁ : IsRaoFamily 𝓕 t T F₁ I₁ G₁) (h₂ : IsRaoFamily 𝓕 t T F₂ I₂ G₂) :
    ∃ I G, IsRaoFamily 𝓕 t T (F₁ ∪ F₂) I G ∧
      raoSum X P I G = raoSum X P I₁ G₁ + raoSum X P I₂ G₂ := by
  classical
  set G : ι × ι → Set Ω := fun p ↦ extendEmpty I₁ G₁ p ∪ extendEmpty I₂ G₂ p with hG_def
  have h_mem₁ {p : ι × ι} {ω : Ω} (h : ω ∈ extendEmpty I₁ G₁ p) : p ∈ I₁ ∧ ω ∈ G₁ p := h
  have h_mem₂ {p : ι × ι} {ω : Ω} (h : ω ∈ extendEmpty I₂ G₂ p) : p ∈ I₂ ∧ ω ∈ G₂ p := h
  refine ⟨I₁ ∪ I₂, G, ⟨fun p hp ↦ ?_, ?_⟩, ?_⟩
  · have hp' : t ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T := by
      rcases Finset.mem_union.1 hp with hp | hp
      exacts [⟨(h₁.1 p hp).1, (h₁.1 p hp).2.1, (h₁.1 p hp).2.2.1⟩,
        ⟨(h₂.1 p hp).1, (h₂.1 p hp).2.1, (h₂.1 p hp).2.2.1⟩]
    refine ⟨hp'.1, hp'.2.1, hp'.2.2,
      union_subset_union (h₁.extendEmpty_subset p) (h₂.extendEmpty_subset p), ?_⟩
    refine MeasurableSet.union ?_ ?_
    · by_cases hp₁ : p ∈ I₁
      · rw [extendEmpty_of_mem hp₁]
        exact (h₁.1 p hp₁).2.2.2.2
      · rw [extendEmpty_of_notMem hp₁]
        exact @MeasurableSet.empty _ (𝓕 p.1)
    · by_cases hp₂ : p ∈ I₂
      · rw [extendEmpty_of_mem hp₂]
        exact (h₂.1 p hp₂).2.2.2.2
      · rw [extendEmpty_of_notMem hp₂]
        exact @MeasurableSet.empty _ (𝓕 p.1)
  · intro p _ q _ hpq
    refine Set.disjoint_left.2 fun x hxp hxq ↦ ?_
    rcases hxp.2 with hp₁ | hp₂ <;> rcases hxq.2 with hq₁ | hq₂
    · exact Set.disjoint_left.1 (h₁.2 (h_mem₁ hp₁).1 (h_mem₁ hq₁).1 hpq)
        ⟨hxp.1, (h_mem₁ hp₁).2⟩ ⟨hxq.1, (h_mem₁ hq₁).2⟩
    · exact Set.disjoint_left.1 hF (h₁.extendEmpty_subset p hp₁) (h₂.extendEmpty_subset q hq₂)
    · exact Set.disjoint_left.1 hF (h₁.extendEmpty_subset q hq₁) (h₂.extendEmpty_subset p hp₂)
    · exact Set.disjoint_left.1 (h₂.2 (h_mem₂ hp₂).1 (h_mem₂ hq₂).1 hpq)
        ⟨hxp.1, (h_mem₂ hp₂).2⟩ ⟨hxq.1, (h_mem₂ hq₂).2⟩
  · have h_split : raoSum X P (I₁ ∪ I₂) G
        = raoSum X P (I₁ ∪ I₂) (extendEmpty I₁ G₁) + raoSum X P (I₁ ∪ I₂) (extendEmpty I₂ G₂) := by
      simp only [raoSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ setIntegral_union
        (hF.mono (h₁.extendEmpty_subset p) (h₂.extendEmpty_subset p))
        (h₂.measurableSet_extendEmpty p) ((hX_int p.2).sub (hX_int p.1)).integrableOn
        ((hX_int p.2).sub (hX_int p.1)).integrableOn
    rw [h_split, raoSum_extendEmpty_of_subset Finset.subset_union_left,
      raoSum_extendEmpty_of_subset Finset.subset_union_right]

private lemma raoPos_add_le (hX_int : ∀ t, Integrable (X t) P) {F₁ F₂ : Set Ω}
    (hF : Disjoint F₁ F₂) :
    raoPos X 𝓕 P t T F₁ + raoPos X 𝓕 P t T F₂ ≤ raoPos X 𝓕 P t T (F₁ ∪ F₂) := by
  refine ENNReal.iSup_add_iSup_le fun D₁ D₂ ↦ ?_
  rcases le_or_gt 0 (raoSum X P D₁.val.fst D₁.val.snd) with h₁ | h₁
  · rcases le_or_gt 0 (raoSum X P D₂.val.fst D₂.val.snd) with h₂ | h₂
    · obtain ⟨I, G, h, h_eq⟩ :=
        exists_isRaoFamily_union (X := X) (P := P) hX_int hF D₁.property D₂.property
      rw [← ENNReal.ofReal_add h₁ h₂, ← h_eq]
      exact le_iSup_of_le (⟨(I, G), h⟩ : {D : Finset (ι × ι) × (ι × ι → Set Ω) //
        IsRaoFamily 𝓕 t T (F₁ ∪ F₂) D.fst D.snd}) le_rfl
    · rw [ENNReal.ofReal_of_nonpos h₂.le, add_zero]
      exact le_iSup_of_le ⟨D₁.val, D₁.property.mono_set subset_union_left⟩ le_rfl
  · rw [ENNReal.ofReal_of_nonpos h₁.le, zero_add]
    exact le_iSup_of_le ⟨D₂.val, D₂.property.mono_set subset_union_right⟩ le_rfl

private lemma ofReal_le_tsum_ofReal {a : ℕ → ℝ} {s : ℝ} (h : HasSum a s) :
    ENNReal.ofReal s ≤ ∑' i, ENNReal.ofReal (a i) := by
  have h_le (n : ℕ) : ENNReal.ofReal (∑ i ∈ Finset.range n, a i)
      ≤ ∑' i, ENNReal.ofReal (a i) := by
    refine le_trans ?_ (sum_le_tsum (Finset.range n))
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ENNReal.ofReal_add_le.trans (add_le_add_left ih _)
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto s).comp h.tendsto_sum_nat) h_le

/-- Countable additivity of the positive variation. -/
private lemma raoPos_iUnion (hX_int : ∀ t, Integrable (X t) P) {F : ℕ → Set Ω}
    (hF : ∀ i, MeasurableSet[𝓕 t] (F i)) (hF_disj : Pairwise (Disjoint on F)) :
    raoPos X 𝓕 P t T (⋃ i, F i) = ∑' i, raoPos X 𝓕 P t T (F i) := by
  refine le_antisymm (iSup_le fun D ↦ ?_) ?_
  · have h_sum := hasSum_raoSum_inter (X := X) (P := P) hX_int D.property
      (fun i ↦ 𝓕.le t _ (hF i)) hF_disj subset_rfl
    refine (ofReal_le_tsum_ofReal h_sum).trans (tsum_le_tsum fun i ↦ ?_)
    have h_fam := D.property.inter (hF i)
    rw [inter_eq_right.2 (subset_iUnion F i)] at h_fam
    exact le_iSup_of_le (⟨(D.val.fst, fun p ↦ D.val.snd p ∩ F i), h_fam⟩ :
      {D : Finset (ι × ι) × (ι × ι → Set Ω) // IsRaoFamily 𝓕 t T (F i) D.fst D.snd}) le_rfl
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n ↦ ?_
    have h_le : ∑ i ∈ Finset.range n, raoPos X 𝓕 P t T (F i)
        ≤ raoPos X 𝓕 P t T (⋃ i ∈ Finset.range n, F i) := by
      induction n with
      | zero => simp [raoPos_empty]
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
        refine (add_le_add_left ih _).trans (raoPos_add_le hX_int ?_)
        refine Set.disjoint_iUnion₂_left.2 fun i hi ↦ hF_disj (Finset.mem_range.1 hi).ne
    exact h_le.trans (raoPos_mono_set (iUnion₂_subset fun i _ ↦ subset_iUnion F i))

/-- The positive variation of the content of `X` on `(t, T] × ·`, as a measure on `𝓕 t`. -/
private noncomputable def raoMeasure (𝓕 : Filtration ι mΩ) (hX_int : ∀ t, Integrable (X t) P)
    (t T : ι) : @Measure Ω (𝓕 t) :=
  @Measure.ofMeasurable Ω (𝓕 t) (fun F _ ↦ raoPos X 𝓕 P t T F) raoPos_empty
    fun _ hF hF_disj ↦ raoPos_iUnion hX_int hF hF_disj

private lemma raoMeasure_apply (hX_int : ∀ t, Integrable (X t) P)
    (hF : MeasurableSet[𝓕 t] F) :
    raoMeasure 𝓕 hX_int t T F = raoPos X 𝓕 P t T F :=
  @Measure.ofMeasurable_apply Ω (𝓕 t) _ _ _ F hF

private lemma raoMeasure_absolutelyContinuous (hX_int : ∀ t, Integrable (X t) P) :
    raoMeasure 𝓕 hX_int t T ≪ P.trim (𝓕.le t) := by
  refine @Measure.AbsolutelyContinuous.mk Ω (𝓕 t) _ _ fun F hF hPF ↦ ?_
  rw [trim_measurableSet_eq _ hF] at hPF
  rw [raoMeasure_apply hX_int hF]
  refine le_antisymm (iSup_le fun D ↦ ?_) bot_le
  have h0 : raoSum X P D.val.fst D.val.snd = 0 := Finset.sum_eq_zero fun p hp ↦
    setIntegral_measure_zero _ (measure_mono_null (D.property.1 p hp).2.2.2.1 hPF)
  rw [h0, ENNReal.ofReal_zero]

private lemma isFiniteMeasure_raoMeasure [OrderBot ι] (hX : IsRealQuasimartingale 𝓕 X P) :
    IsFiniteMeasure (raoMeasure 𝓕 hX.integrable t T) := by
  refine @IsFiniteMeasure.mk Ω (𝓕 t) _ ?_
  rw [raoMeasure_apply hX.integrable (@MeasurableSet.univ Ω (𝓕 t))]
  exact (raoPos_le_variationBound hX).trans_lt ENNReal.ofReal_lt_top

/-- The single rectangle `(t, T] × F`. -/
private lemma isRaoFamily_singleton (htT : t ≤ T) (hF : MeasurableSet[𝓕 t] F) :
    IsRaoFamily 𝓕 t T F {(t, T)} (fun _ ↦ F) :=
  ⟨fun p hp ↦ by
    rw [Finset.mem_singleton.1 hp]
    exact ⟨le_rfl, htT, le_rfl, subset_rfl, hF⟩, by simp⟩

private lemma ofReal_setIntegral_sub_le_raoPos (htT : t ≤ T) (hF : MeasurableSet[𝓕 t] F) :
    ENNReal.ofReal (∫ ω in F, (X T ω - X t ω) ∂P) ≤ raoPos X 𝓕 P t T F := by
  refine le_iSup_of_le (⟨({(t, T)}, fun _ ↦ F), isRaoFamily_singleton htT hF⟩ :
    {D : Finset (ι × ι) × (ι × ι → Set Ω) // IsRaoFamily 𝓕 t T F D.fst D.snd}) ?_
  simp [raoSum]

open Classical in
/-- Adding the rectangle `(s, t] × F` to a family of rectangles in `(t, T] × F`. -/
private lemma exists_isRaoFamily_insert {s : ι} (hst : s ≤ t) (htT : t ≤ T)
    (hF : MeasurableSet[𝓕 s] F) (h : IsRaoFamily 𝓕 t T F I G) :
    ∃ I' G', IsRaoFamily 𝓕 s T F I' G' ∧
      raoSum X P I' G' = raoSum X P I G + ∫ ω in F, (X t ω - X s ω) ∂P := by
  rcases eq_or_lt_of_le hst with rfl | hst
  · exact ⟨I, G, h, by simp⟩
  have h_notMem : (s, t) ∉ I := fun hmem ↦ (h.1 _ hmem).1.not_gt hst
  have hne {p : ι × ι} (hp : p ∈ I) : p ≠ (s, t) := fun h' ↦ h_notMem (h' ▸ hp)
  set G' : ι × ι → Set Ω := fun p ↦ if p = (s, t) then F else G p with hG'
  refine ⟨insert (s, t) I, G', ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simp only [hG', ite_eq_left rfl]
      exact ⟨le_rfl, hst.le, htT, subset_rfl, hF⟩
    · simp only [hG', ite_eq_right (hne hp)]
      exact ⟨hst.le.trans (h.1 p hp).1, (h.1 p hp).2⟩
  · have h_new {q : ι × ι} (hq : q ∈ I) :
        Disjoint (Ioc s t ×ˢ F) (Ioc q.1 q.2 ×ˢ G q) :=
      disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le (h.1 q hq).1))
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hp) with rfl | hp <;>
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hq) with rfl | hq
    · exact absurd rfl hpq
    · simp only [Function.onFun, hG', ite_eq_left rfl, ite_eq_right (hne hq)]
      exact h_new hq
    · simp only [Function.onFun, hG', ite_eq_left rfl, ite_eq_right (hne hp)]
      exact (h_new hp).symm
    · simp only [Function.onFun, hG', ite_eq_right (hne hp), ite_eq_right (hne hq)]
      exact h.2 hp hq hpq
  · rw [raoSum, Finset.sum_insert h_notMem, add_comm]
    simp only [hG', ite_eq_left rfl]
    congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_right (hne hp)]

variable [OrderBot ι]

private lemma raoPos_ne_top (hX : IsRealQuasimartingale 𝓕 X P) : raoPos X 𝓕 P t T F ≠ ∞ :=
  ((raoPos_le_variationBound hX).trans_lt ENNReal.ofReal_lt_top).ne

private lemma toReal_raoPos_add_le (hX : IsRealQuasimartingale 𝓕 X P) {s : ι} (hst : s ≤ t)
    (htT : t ≤ T) (hF : MeasurableSet[𝓕 s] F) :
    (raoPos X 𝓕 P t T F).toReal + ∫ ω in F, (X t ω - X s ω) ∂P
      ≤ (raoPos X 𝓕 P s T F).toReal := by
  set c := ∫ ω in F, (X t ω - X s ω) ∂P
  have h_le (D : {D : Finset (ι × ι) × (ι × ι → Set Ω) //
      IsRaoFamily 𝓕 t T F D.fst D.snd}) :
      raoSum X P D.val.fst D.val.snd + c ≤ (raoPos X 𝓕 P s T F).toReal := by
    obtain ⟨I', G', h', h_eq⟩ :=
      exists_isRaoFamily_insert (X := X) (P := P) hst htT hF D.property
    rw [← h_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal (raoPos_ne_top hX)).1
      (le_iSup_of_le (⟨(I', G'), h'⟩ :
        {D : Finset (ι × ι) × (ι × ι → Set Ω) // IsRaoFamily 𝓕 s T F D.fst D.snd}) le_rfl)
  have h_empty := h_le ⟨(∅, fun _ ↦ ∅), isRaoFamily_empty⟩
  simp only [raoSum, Finset.sum_empty, zero_add] at h_empty
  have h_sup : raoPos X 𝓕 P t T F ≤ ENNReal.ofReal ((raoPos X 𝓕 P s T F).toReal - c) :=
    iSup_le fun D ↦ ENNReal.ofReal_le_ofReal (by linarith [h_le D])
  have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_sup
  rw [ENNReal.toReal_ofReal (by linarith)] at h_toReal
  linarith

/-- The first supermartingale of Rao's decomposition, with `E[1_F Y t] = λ⁺((t, T] × F)` for
`t ≤ T` and `F ∈ 𝓕 t`, where `λ⁺` is the positive variation of the content of `X`. -/
private noncomputable def raoY (hX : IsRealQuasimartingale 𝓕 X P) (T t : ι) : Ω → ℝ :=
  if t ≤ T then
    fun ω ↦ (@Measure.rnDeriv Ω (𝓕 t) (raoMeasure 𝓕 hX.integrable t T) (P.trim (𝓕.le t)) ω).toReal
  else 0

private lemma raoY_nonneg (hX : IsRealQuasimartingale 𝓕 X P) (t : ι) (ω : Ω) :
    0 ≤ raoY hX T t ω := by
  rw [raoY]
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

private lemma stronglyMeasurable_raoY (hX : IsRealQuasimartingale 𝓕 X P) (t : ι) :
    StronglyMeasurable[𝓕 t] (raoY hX T t) := by
  rw [raoY]
  split_ifs
  · exact (@Measure.measurable_rnDeriv Ω (𝓕 t) _ _).ennreal_toReal.stronglyMeasurable
  · exact stronglyMeasurable_const

private lemma integrable_raoY (hX : IsRealQuasimartingale 𝓕 X P) (t : ι) :
    Integrable (raoY hX T t) P := by
  rw [raoY]
  split_ifs
  · have := isFiniteMeasure_raoMeasure (t := t) (T := T) hX
    exact integrable_of_integrable_trim (𝓕.le t) (integrable_toReal_of_lintegral_ne_top
      (@Measure.measurable_rnDeriv Ω (𝓕 t) _ _).aemeasurable
      (@Measure.lintegral_rnDeriv_lt_top Ω (𝓕 t) _ _ _).ne)
  · exact integrable_zero _ _ _

variable [IsFiniteMeasure P]

private lemma setIntegral_raoY (hX : IsRealQuasimartingale 𝓕 X P) (htT : t ≤ T)
    (hF : MeasurableSet[𝓕 t] F) :
    ∫ ω in F, raoY hX T t ω ∂P = (raoPos X 𝓕 P t T F).toReal := by
  have := isFiniteMeasure_raoMeasure (t := t) (T := T) hX
  rw [setIntegral_trim (𝓕.le t) (stronglyMeasurable_raoY hX t) hF, raoY, ite_eq_left htT,
    Measure.setIntegral_toReal_rnDeriv (raoMeasure_absolutelyContinuous hX.integrable) F,
    measureReal_def, raoMeasure_apply hX.integrable hF]

private lemma supermartingale_raoY (hX : IsRealQuasimartingale 𝓕 X P) :
    Supermartingale (raoY hX T) 𝓕 P := by
  have h := submartingale_of_setIntegral_le (f := -raoY hX T)
    (fun t ↦ (stronglyMeasurable_raoY hX t).neg) (fun t ↦ (integrable_raoY hX t).neg)
    fun s t hst F hF ↦ ?_
  · simpa using h.neg
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
  by_cases htT : t ≤ T
  · rw [setIntegral_raoY hX htT (𝓕.mono hst _ hF), setIntegral_raoY hX (hst.trans htT) hF]
    exact ENNReal.toReal_mono (raoPos_ne_top hX) (raoPos_anti_time hst)
  · rw [raoY, ite_eq_right htT]
    simp only [Pi.zero_apply, integral_zero]
    exact setIntegral_nonneg (𝓕.le s _ hF) fun ω _ ↦ raoY_nonneg hX s ω

/-- The second supermartingale of Rao's decomposition, with `E[1_F Z t] = λ⁻((t, T] × F)`. -/
private noncomputable def raoZ (hX : IsRealQuasimartingale 𝓕 X P) (T t : ι) : Ω → ℝ :=
  if t ≤ T then fun ω ↦ raoY hX T t ω - P[X T | 𝓕 t] ω + X t ω else 0

omit [IsFiniteMeasure P] in
private lemma stronglyMeasurable_raoZ (hX : IsRealQuasimartingale 𝓕 X P) (t : ι) :
    StronglyMeasurable[𝓕 t] (raoZ hX T t) := by
  rw [raoZ]
  split_ifs
  · exact ((stronglyMeasurable_raoY hX t).sub stronglyMeasurable_condExp).add
      (hX.stronglyAdapted t)
  · exact stronglyMeasurable_const

omit [IsFiniteMeasure P] in
private lemma integrable_raoZ (hX : IsRealQuasimartingale 𝓕 X P) (t : ι) :
    Integrable (raoZ hX T t) P := by
  rw [raoZ]
  split_ifs
  · exact ((integrable_raoY hX t).sub integrable_condExp).add (hX.integrable t)
  · exact integrable_zero _ _ _

private lemma setIntegral_raoZ (hX : IsRealQuasimartingale 𝓕 X P) (htT : t ≤ T)
    (hF : MeasurableSet[𝓕 t] F) :
    ∫ ω in F, raoZ hX T t ω ∂P
      = (raoPos X 𝓕 P t T F).toReal - ∫ ω in F, (X T ω - X t ω) ∂P := by
  have h₁ : IntegrableOn (fun ω ↦ raoY hX T t ω - P[X T | 𝓕 t] ω) F P :=
    ((integrable_raoY hX t).sub integrable_condExp).integrableOn
  rw [raoZ, ite_eq_left htT, integral_add h₁ (hX.integrable t).integrableOn,
    integral_sub (integrable_raoY hX t).integrableOn integrable_condExp.integrableOn,
    setIntegral_raoY hX htT hF, setIntegral_condExp (𝓕.le t) (hX.integrable T) hF,
    integral_sub (hX.integrable T).integrableOn (hX.integrable t).integrableOn]
  ring

private lemma setIntegral_raoZ_nonneg (hX : IsRealQuasimartingale 𝓕 X P)
    (hF : MeasurableSet[𝓕 t] F) :
    0 ≤ ∫ ω in F, raoZ hX T t ω ∂P := by
  by_cases htT : t ≤ T
  · rw [setIntegral_raoZ hX htT hF, sub_nonneg]
    exact (ENNReal.ofReal_le_iff_le_toReal (raoPos_ne_top hX)).1
      (ofReal_setIntegral_sub_le_raoPos htT hF)
  · rw [raoZ, ite_eq_right htT]
    simp

private lemma raoZ_nonneg (hX : IsRealQuasimartingale 𝓕 X P) (t : ι) :
    0 ≤ᵐ[P] raoZ hX T t := by
  refine ae_of_ae_trim (𝓕.le t) (ae_nonneg_of_forall_setIntegral_nonneg
    ((integrable_raoZ hX t).trim (𝓕.le t) (stronglyMeasurable_raoZ hX t)) fun F hF _ ↦ ?_)
  rw [← setIntegral_trim (𝓕.le t) (stronglyMeasurable_raoZ hX t) hF]
  exact setIntegral_raoZ_nonneg hX hF

private lemma supermartingale_raoZ (hX : IsRealQuasimartingale 𝓕 X P) :
    Supermartingale (raoZ hX T) 𝓕 P := by
  have h := submartingale_of_setIntegral_le (f := -raoZ hX T)
    (fun t ↦ (stronglyMeasurable_raoZ hX t).neg) (fun t ↦ (integrable_raoZ hX t).neg)
    fun s t hst F hF ↦ ?_
  · simpa using h.neg
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
  by_cases htT : t ≤ T
  · rw [setIntegral_raoZ hX htT (𝓕.mono hst _ hF), setIntegral_raoZ hX (hst.trans htT) hF]
    have h_le := toReal_raoPos_add_le hX hst htT hF
    rw [integral_sub (hX.integrable T).integrableOn (hX.integrable t).integrableOn,
      integral_sub (hX.integrable T).integrableOn (hX.integrable s).integrableOn]
    rw [integral_sub (hX.integrable t).integrableOn (hX.integrable s).integrableOn] at h_le
    linarith
  · rw [raoZ, ite_eq_right htT]
    simp only [Pi.zero_apply, integral_zero]
    exact setIntegral_raoZ_nonneg hX hF

/-- **Rao's decomposition** of a real quasimartingale (He-Wang-Yan 8.13): for every time `T`, the
quasimartingale `X` stopped at `T` is the difference of two nonnegative supermartingales. The
supermartingales vanish after `T`, up to the martingale `E[X_T^± | 𝓕 t]`. -/
theorem IsRealQuasimartingale.exists_supermartingale_sub
    (hX : IsRealQuasimartingale 𝓕 X P) (T : ι) :
    ∃ Y Z : ι → Ω → ℝ, Supermartingale Y 𝓕 P ∧ Supermartingale Z 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧ ∀ t, X (min t T) =ᵐ[P] Y t - Z t := by
  set Xp : Ω → ℝ := fun ω ↦ max (X T ω) 0 with hXp
  set Xn : Ω → ℝ := fun ω ↦ max (-X T ω) 0 with hXn
  have hXpn : Xp - Xn = X T := funext fun ω ↦ max_zero_sub_max_neg_zero_eq_self (X T ω)
  refine ⟨raoZ hX T + fun t ↦ P[Xp | 𝓕 t], raoY hX T + fun t ↦ P[Xn | 𝓕 t],
    (supermartingale_raoZ hX).add_martingale (martingale_condExp _ _ _),
    (supermartingale_raoY hX).add_martingale (martingale_condExp _ _ _), fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · filter_upwards [raoZ_nonneg hX t, condExp_nonneg (m := 𝓕 t) (μ := P) (f := Xp)
      (ae_of_all _ fun ω ↦ le_max_right _ 0)] with ω h₁ h₂
    exact add_nonneg h₁ h₂
  · filter_upwards [condExp_nonneg (m := 𝓕 t) (μ := P) (f := Xn)
      (ae_of_all _ fun ω ↦ le_max_right _ 0)] with ω h₂
    exact add_nonneg (raoY_nonneg hX t ω) h₂
  have h_sub : P[Xp | 𝓕 t] - P[Xn | 𝓕 t] =ᵐ[P] P[X T | 𝓕 t] := by
    rw [← hXpn]
    exact (condExp_sub (hX.integrable T).pos_part (hX.integrable T).neg_part _).symm
  by_cases htT : t ≤ T
  · filter_upwards [h_sub] with ω hω
    simp only [Pi.add_apply, Pi.sub_apply] at hω ⊢
    rw [raoZ, ite_eq_left htT, min_eq_left htT]
    linarith
  · have h_cond : P[X T | 𝓕 t] = X T := condExp_of_stronglyMeasurable (𝓕.le t)
      ((hX.stronglyAdapted T).mono (𝓕.mono (le_of_not_ge htT))) (hX.integrable T)
    filter_upwards [h_sub] with ω hω
    rw [h_cond] at hω
    simp only [Pi.add_apply, Pi.sub_apply] at hω ⊢
    rw [raoZ, ite_eq_right htT, raoY, ite_eq_right htT, min_eq_right (le_of_not_ge htT)]
    simp only [Pi.zero_apply, zero_add]
    linarith

end Rao

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : IsRealQuasimartingale 𝓕 X P) (T : ℕ) :
    ∃ Y Z : ℕ → Ω → ℝ, Supermartingale Y 𝓕 P ∧ Supermartingale Z 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧ ∀ t, X (min t T) =ᵐ[P] Y t - Z t :=
  hX.exists_supermartingale_sub T

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsRealQuasimartingale 𝓕 X P)
    (T : ℝ≥0) :
    ∃ Y Z : ℝ≥0 → Ω → ℝ, Supermartingale Y 𝓕 P ∧ Supermartingale Z 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧ ∀ t, X (min t T) =ᵐ[P] Y t - Z t :=
  hX.exists_supermartingale_sub T

end Examples
