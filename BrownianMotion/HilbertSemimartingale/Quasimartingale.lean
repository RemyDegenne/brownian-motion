/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Approximation
public import BrownianMotion.BichtelerDellacherie.MeanVariation
public import BrownianMotion.StochasticIntegral.Quasimartingale.Basic

/-!
# Rao's decomposition of quasimartingales

Let `X` be a quasimartingale with values in a normed space `F` (`IsQuasimartingale`). The variation
of the content of `X` gives a nonnegative supermartingale `U` which dominates the drifts of all the
real processes `φ ∘ X` for `‖φ‖ ≤ 1`: `U + φ ∘ X^T` is a supermartingale
(`IsQuasimartingale.exists_supermartingale_add`). This is the first step of the proof that
Hilbert-valued quasimartingales are semimartingales. For a real quasimartingale, `φ = id` gives
Rao's decomposition of `X^T` as the difference of two nonnegative supermartingales
(`IsQuasimartingale.exists_supermartingale_sub`).

For `t ≤ T`, the content `λ((s, u] × G, v) = E[1_G v (X u - X s)]` of `X`, for `G ∈ 𝓕 s` and an
`𝓕 s`-measurable `v` with `‖v‖ ≤ 1`, is bounded from above on the finite families of disjoint
predictable rectangles in `(t, T] × S`. Its variation `λ_t(S)`, the supremum of these contents,
is a finite measure in `S ∈ 𝓕 t`, absolutely continuous with respect to `P`, and `U t` is its
Radon-Nikodym derivative.

## Main statements

* `IsQuasimartingale.exists_supermartingale_add`: a nonnegative supermartingale `U` such that
  `U + φ ∘ X^T` is a supermartingale for every `φ ∈ F*` with `‖φ‖ ≤ 1`.
* `IsQuasimartingale.exists_supermartingale_sub`: Rao's decomposition of a real quasimartingale.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §2.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §9 and 10.
* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969).
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

variable {ι Ω F : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Rao

variable {𝓕 : Filtration ι mΩ} {P : Measure Ω} {X : ι → Ω → F} {t T : ι} {S : Set Ω}
  {I : Finset (ι × ι)} {G : ι × ι → Set Ω} {v : ι × ι → Ω → F →L[ℝ] ℝ}

/-- A finite family of disjoint predictable rectangles `(a, b] × G (a, b)` in `(t, T] × S`, with
`𝓕 a`-measurable coefficients `v (a, b)` in the unit ball of `F*`. -/
private def IsDualRaoFamily (𝓕 : Filtration ι mΩ) (t T : ι) (S : Set Ω) (I : Finset (ι × ι))
    (G : ι × ι → Set Ω) (v : ι × ι → Ω → F →L[ℝ] ℝ) : Prop :=
  (∀ p ∈ I, t ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T ∧ G p ⊆ S ∧ MeasurableSet[𝓕 p.1] (G p) ∧
    StronglyMeasurable[𝓕 p.1] (v p) ∧ ∀ ω, ‖v p ω‖ ≤ 1) ∧
    Set.PairwiseDisjoint (I : Set (ι × ι)) (fun p ↦ Ioc p.1 p.2 ×ˢ G p)

/-- The content `∑ E[1_{G (a, b)} v (a, b) (X b - X a)]` of a family of rectangles. -/
private noncomputable def dualRaoSum (X : ι → Ω → F) (P : Measure Ω) (I : Finset (ι × ι))
    (G : ι × ι → Set Ω) (v : ι × ι → Ω → F →L[ℝ] ℝ) : ℝ :=
  ∑ p ∈ I, ∫ ω in G p, v p ω (X p.2 ω - X p.1 ω) ∂P

/-- The type of the families of rectangles in `(t, T] × S`. -/
private abbrev DualRaoFamily (𝓕 : Filtration ι mΩ) (t T : ι) (S : Set Ω) :=
  {D : Finset (ι × ι) × (ι × ι → Set Ω) × (ι × ι → Ω → F →L[ℝ] ℝ) //
    IsDualRaoFamily 𝓕 t T S D.1 D.2.1 D.2.2}

/-- The variation on `(t, T] × S` of the content associated with `X`. -/
private noncomputable def dualRaoPos (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    (t T : ι) (S : Set Ω) : ℝ≥0∞ :=
  ⨆ D : DualRaoFamily (F := F) 𝓕 t T S, ENNReal.ofReal (dualRaoSum X P D.val.1 D.val.2.1 D.val.2.2)

private lemma isDualRaoFamily_empty : IsDualRaoFamily 𝓕 t T S ∅ G v :=
  ⟨by simp, by simp⟩

private instance : Nonempty (DualRaoFamily (F := F) 𝓕 t T S) :=
  ⟨⟨(∅, fun _ ↦ ∅, fun _ _ ↦ 0), isDualRaoFamily_empty⟩⟩

private lemma IsDualRaoFamily.mono_set (h : IsDualRaoFamily 𝓕 t T S I G v) {S' : Set Ω}
    (hS : S ⊆ S') :
    IsDualRaoFamily 𝓕 t T S' I G v :=
  ⟨fun p hp ↦ ⟨(h.1 p hp).1, (h.1 p hp).2.1, (h.1 p hp).2.2.1, (h.1 p hp).2.2.2.1.trans hS,
    (h.1 p hp).2.2.2.2⟩, h.2⟩

private lemma IsDualRaoFamily.anti_time (h : IsDualRaoFamily 𝓕 t T S I G v) {s : ι} (hst : s ≤ t) :
    IsDualRaoFamily 𝓕 s T S I G v :=
  ⟨fun p hp ↦ ⟨hst.trans (h.1 p hp).1, (h.1 p hp).2⟩, h.2⟩

private lemma IsDualRaoFamily.inter (h : IsDualRaoFamily 𝓕 t T S I G v) {S' : Set Ω}
    (hS' : MeasurableSet[𝓕 t] S') :
    IsDualRaoFamily 𝓕 t T (S ∩ S') I (fun p ↦ G p ∩ S') v :=
  ⟨fun p hp ↦ ⟨(h.1 p hp).1, (h.1 p hp).2.1, (h.1 p hp).2.2.1,
    inter_subset_inter_left _ (h.1 p hp).2.2.2.1,
    (h.1 p hp).2.2.2.2.1.inter (𝓕.mono (h.1 p hp).1 _ hS'), (h.1 p hp).2.2.2.2.2⟩,
    h.2.mono fun _ ↦ prod_mono le_rfl inter_subset_left⟩

private lemma dualRaoPos_mono_set {S' : Set Ω} (hS : S ⊆ S') :
    dualRaoPos X 𝓕 P t T S ≤ dualRaoPos X 𝓕 P t T S' :=
  iSup_le fun D ↦ le_iSup_of_le (⟨D.val, D.property.mono_set hS⟩ : DualRaoFamily 𝓕 t T S')
    le_rfl

private lemma dualRaoPos_anti_time {s : ι} (hst : s ≤ t) :
    dualRaoPos X 𝓕 P t T S ≤ dualRaoPos X 𝓕 P s T S :=
  iSup_le fun D ↦ le_iSup_of_le (⟨D.val, D.property.anti_time hst⟩ : DualRaoFamily 𝓕 s T S)
    le_rfl

private lemma dualRaoSum_eq_zero_of_subset_empty (h : IsDualRaoFamily 𝓕 t T ∅ I G v) :
    dualRaoSum X P I G v = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by simp [subset_empty_iff.1 (h.1 p hp).2.2.2.1]

private lemma dualRaoPos_empty : dualRaoPos X 𝓕 P t T ∅ = 0 := by
  refine le_antisymm (iSup_le fun D ↦ ?_) bot_le
  rw [dualRaoSum_eq_zero_of_subset_empty D.property, ENNReal.ofReal_zero]

private lemma integrableOn_apply_sub (hX_int : ∀ t, Integrable (X t) P)
    (h : IsDualRaoFamily 𝓕 t T S I G v) {p : ι × ι} (hp : p ∈ I) (A : Set Ω) :
    IntegrableOn (fun ω ↦ v p ω (X p.2 ω - X p.1 ω)) A P :=
  (integrable_apply_of_norm_le_one ((h.1 p hp).2.2.2.2.2.1.mono (𝓕.le _)) (h.1 p hp).2.2.2.2.2.2
    ((hX_int p.2).sub (hX_int p.1))).integrableOn

/-- Splitting a family of rectangles along a countable measurable partition. -/
private lemma hasSum_dualRaoSum_inter (hX_int : ∀ t, Integrable (X t) P)
    (h : IsDualRaoFamily 𝓕 t T S I G v) {S' : ℕ → Set Ω} (hS' : ∀ i, MeasurableSet (S' i))
    (hS'_disj : Pairwise (Disjoint on S')) (hS : S ⊆ ⋃ i, S' i) :
    HasSum (fun i ↦ dualRaoSum X P I (fun p ↦ G p ∩ S' i) v) (dualRaoSum X P I G v) := by
  refine hasSum_sum fun p hp ↦ ?_
  have hG : ⋃ i, G p ∩ S' i = G p := by
    rw [← inter_iUnion, inter_eq_left.2 ((h.1 p hp).2.2.2.1.trans hS)]
  have hGm : MeasurableSet (G p) := 𝓕.le p.1 _ (h.1 p hp).2.2.2.2.1
  have h_sum := hasSum_integral_iUnion (fun i ↦ hGm.inter (hS' i))
    (fun i j hij ↦ (hS'_disj hij).mono inter_subset_right inter_subset_right)
    (integrableOn_apply_sub hX_int h hp (⋃ i, G p ∩ S' i))
  rwa [hG] at h_sum

/-- The extension by `∅` of a family of sets outside of a finite set of indices. -/
private def dualExtendEmpty (I : Finset (ι × ι)) (G : ι × ι → Set Ω) : ι × ι → Set Ω :=
  fun p ↦ {ω | p ∈ I ∧ ω ∈ G p}

open Classical in
/-- The extension by `0` of a family of coefficients outside of a finite set of indices. -/
private noncomputable def dualExtendZero (I : Finset (ι × ι)) (v : ι × ι → Ω → F →L[ℝ] ℝ) :
    ι × ι → Ω → F →L[ℝ] ℝ :=
  fun p ↦ if p ∈ I then v p else 0

omit [LinearOrder ι] in
private lemma dualExtendEmpty_of_mem {p : ι × ι} (hp : p ∈ I) : dualExtendEmpty I G p = G p := by
  ext ω
  simp [dualExtendEmpty, hp]

omit [LinearOrder ι] in
private lemma dualExtendEmpty_of_notMem {p : ι × ι} (hp : p ∉ I) : dualExtendEmpty I G p = ∅ := by
  ext ω
  simp [dualExtendEmpty, hp]

private lemma IsDualRaoFamily.extendEmpty_subset (h : IsDualRaoFamily 𝓕 t T S I G v)
    (p : ι × ι) : dualExtendEmpty I G p ⊆ S :=
  fun _ hω ↦ (h.1 p hω.1).2.2.2.1 hω.2

private lemma IsDualRaoFamily.measurableSet_extendEmpty (h : IsDualRaoFamily 𝓕 t T S I G v)
    (p : ι × ι) : MeasurableSet[𝓕 p.1] (dualExtendEmpty I G p) := by
  by_cases hp : p ∈ I
  · rw [dualExtendEmpty_of_mem hp]
    exact (h.1 p hp).2.2.2.2.1
  · rw [dualExtendEmpty_of_notMem hp]
    exact @MeasurableSet.empty _ (𝓕 p.1)

private lemma IsDualRaoFamily.stronglyMeasurable_extendZero (h : IsDualRaoFamily 𝓕 t T S I G v)
    (p : ι × ι) : StronglyMeasurable[𝓕 p.1] (dualExtendZero I v p) := by
  unfold dualExtendZero
  split_ifs with hp
  · exact (h.1 p hp).2.2.2.2.2.1
  · exact stronglyMeasurable_const

private lemma IsDualRaoFamily.norm_extendZero_le (h : IsDualRaoFamily 𝓕 t T S I G v)
    (p : ι × ι) (ω : Ω) : ‖dualExtendZero I v p ω‖ ≤ 1 := by
  unfold dualExtendZero
  split_ifs with hp
  · exact (h.1 p hp).2.2.2.2.2.2 ω
  · simp

omit [LinearOrder ι] in
private lemma dualRaoSum_extendEmpty_of_subset {I' : Finset (ι × ι)} (hI : I ⊆ I')
    {w : ι × ι → Ω → F →L[ℝ] ℝ} (hw : ∀ p ∈ I, w p = v p) :
    dualRaoSum X P I' (dualExtendEmpty I G) w = dualRaoSum X P I G v := by
  classical
  rw [dualRaoSum, dualRaoSum, ← Finset.sum_subset hI fun p _ hp ↦ by
    rw [dualExtendEmpty_of_notMem hp, Measure.restrict_empty, integral_zero_measure]]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [dualExtendEmpty_of_mem hp, hw p hp]

/-- Merging two families of rectangles above disjoint sets. -/
private lemma exists_isDualRaoFamily_union (hX_int : ∀ t, Integrable (X t) P) {S₁ S₂ : Set Ω}
    (hS : Disjoint S₁ S₂) {I₁ I₂ : Finset (ι × ι)} {G₁ G₂ : ι × ι → Set Ω}
    {v₁ v₂ : ι × ι → Ω → F →L[ℝ] ℝ}
    (h₁ : IsDualRaoFamily 𝓕 t T S₁ I₁ G₁ v₁) (h₂ : IsDualRaoFamily 𝓕 t T S₂ I₂ G₂ v₂) :
    ∃ I G v, IsDualRaoFamily 𝓕 t T (S₁ ∪ S₂) I G v ∧
      dualRaoSum X P I G v = dualRaoSum X P I₁ G₁ v₁ + dualRaoSum X P I₂ G₂ v₂ := by
  classical
  set E₁ := dualExtendEmpty I₁ G₁
  set E₂ := dualExtendEmpty I₂ G₂
  set w₁ := dualExtendZero I₁ v₁
  set w₂ := dualExtendZero I₂ v₂
  set G : ι × ι → Set Ω := fun p ↦ E₁ p ∪ E₂ p
  set v : ι × ι → Ω → F →L[ℝ] ℝ := fun p ↦ (E₁ p).piecewise (w₁ p) (w₂ p)
  have h_mem₁ {p : ι × ι} {ω : Ω} (h : ω ∈ E₁ p) : p ∈ I₁ ∧ ω ∈ G₁ p := h
  have h_mem₂ {p : ι × ι} {ω : Ω} (h : ω ∈ E₂ p) : p ∈ I₂ ∧ ω ∈ G₂ p := h
  have hE_disj (p : ι × ι) : Disjoint (E₁ p) (E₂ p) :=
    hS.mono (h₁.extendEmpty_subset p) (h₂.extendEmpty_subset p)
  have hfam : IsDualRaoFamily 𝓕 t T (S₁ ∪ S₂) (I₁ ∪ I₂) G v := by
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · have hp' : t ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T := by
        rcases Finset.mem_union.1 hp with hp | hp
        exacts [⟨(h₁.1 p hp).1, (h₁.1 p hp).2.1, (h₁.1 p hp).2.2.1⟩,
          ⟨(h₂.1 p hp).1, (h₂.1 p hp).2.1, (h₂.1 p hp).2.2.1⟩]
      refine ⟨hp'.1, hp'.2.1, hp'.2.2,
        union_subset_union (h₁.extendEmpty_subset p) (h₂.extendEmpty_subset p),
        (h₁.measurableSet_extendEmpty p).union (h₂.measurableSet_extendEmpty p),
        (h₁.stronglyMeasurable_extendZero p).piecewise (h₁.measurableSet_extendEmpty p)
          (h₂.stronglyMeasurable_extendZero p), fun ω ↦ ?_⟩
      simp only [v, Set.piecewise]
      split_ifs
      exacts [h₁.norm_extendZero_le p ω, h₂.norm_extendZero_le p ω]
    · intro p _ q _ hpq
      refine Set.disjoint_left.2 fun x hxp hxq ↦ ?_
      rcases hxp.2 with hp₁ | hp₂ <;> rcases hxq.2 with hq₁ | hq₂
      · exact Set.disjoint_left.1 (h₁.2 (h_mem₁ hp₁).1 (h_mem₁ hq₁).1 hpq)
          ⟨hxp.1, (h_mem₁ hp₁).2⟩ ⟨hxq.1, (h_mem₁ hq₁).2⟩
      · exact Set.disjoint_left.1 hS (h₁.extendEmpty_subset p hp₁) (h₂.extendEmpty_subset q hq₂)
      · exact Set.disjoint_left.1 hS (h₁.extendEmpty_subset q hq₁) (h₂.extendEmpty_subset p hp₂)
      · exact Set.disjoint_left.1 (h₂.2 (h_mem₂ hp₂).1 (h_mem₂ hq₂).1 hpq)
          ⟨hxp.1, (h_mem₂ hp₂).2⟩ ⟨hxq.1, (h_mem₂ hq₂).2⟩
  refine ⟨I₁ ∪ I₂, G, v, hfam, ?_⟩
  have h_split : dualRaoSum X P (I₁ ∪ I₂) G v
      = dualRaoSum X P (I₁ ∪ I₂) E₁ w₁ + dualRaoSum X P (I₁ ∪ I₂) E₂ w₂ := by
    simp only [dualRaoSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h_int := integrableOn_apply_sub hX_int hfam hp
    rw [setIntegral_union (hE_disj p) ((𝓕.le _) _ (h₂.measurableSet_extendEmpty p))
      (h_int _) (h_int _)]
    congr 1
    · refine setIntegral_congr_fun ((𝓕.le _) _ (h₁.measurableSet_extendEmpty p))
        fun ω hω ↦ ?_
      simp only [v, Set.piecewise, hω, ite_true]
    · refine setIntegral_congr_fun ((𝓕.le _) _ (h₂.measurableSet_extendEmpty p))
        fun ω hω ↦ ?_
      simp only [v, Set.piecewise, Set.disjoint_right.1 (hE_disj p) hω, ite_false]
  rw [h_split, dualRaoSum_extendEmpty_of_subset (v := v₁) Finset.subset_union_left
      fun p hp ↦ by simp [w₁, dualExtendZero, hp],
    dualRaoSum_extendEmpty_of_subset (v := v₂) Finset.subset_union_right
      fun p hp ↦ by simp [w₂, dualExtendZero, hp]]


private lemma dualRaoPos_add_le (hX_int : ∀ t, Integrable (X t) P) {S₁ S₂ : Set Ω}
    (hS : Disjoint S₁ S₂) :
    dualRaoPos X 𝓕 P t T S₁ + dualRaoPos X 𝓕 P t T S₂ ≤ dualRaoPos X 𝓕 P t T (S₁ ∪ S₂) := by
  refine ENNReal.iSup_add_iSup_le fun D₁ D₂ ↦ ?_
  rcases le_or_gt 0 (dualRaoSum X P D₁.val.1 D₁.val.2.1 D₁.val.2.2) with h₁ | h₁
  · rcases le_or_gt 0 (dualRaoSum X P D₂.val.1 D₂.val.2.1 D₂.val.2.2) with h₂ | h₂
    · obtain ⟨I, G, v, h, h_eq⟩ :=
        exists_isDualRaoFamily_union (X := X) (P := P) hX_int hS D₁.property D₂.property
      rw [← ENNReal.ofReal_add h₁ h₂, ← h_eq]
      exact le_iSup_of_le (⟨(I, G, v), h⟩ : DualRaoFamily 𝓕 t T (S₁ ∪ S₂)) le_rfl
    · rw [ENNReal.ofReal_of_nonpos h₂.le, add_zero]
      exact le_iSup_of_le (⟨D₁.val, D₁.property.mono_set subset_union_left⟩ :
        DualRaoFamily 𝓕 t T (S₁ ∪ S₂)) le_rfl
  · rw [ENNReal.ofReal_of_nonpos h₁.le, zero_add]
    exact le_iSup_of_le (⟨D₂.val, D₂.property.mono_set subset_union_right⟩ :
      DualRaoFamily 𝓕 t T (S₁ ∪ S₂)) le_rfl

omit [LinearOrder ι] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma ofReal_le_tsum_ofReal' {a : ℕ → ℝ} {s : ℝ} (h : HasSum a s) :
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

/-- Countable additivity of the variation. -/
private lemma dualRaoPos_iUnion (hX_int : ∀ t, Integrable (X t) P) {S : ℕ → Set Ω}
    (hS : ∀ i, MeasurableSet[𝓕 t] (S i)) (hS_disj : Pairwise (Disjoint on S)) :
    dualRaoPos X 𝓕 P t T (⋃ i, S i) = ∑' i, dualRaoPos X 𝓕 P t T (S i) := by
  refine le_antisymm (iSup_le fun D ↦ ?_) ?_
  · have h_sum := hasSum_dualRaoSum_inter (X := X) (P := P) hX_int D.property
      (fun i ↦ 𝓕.le t _ (hS i)) hS_disj subset_rfl
    refine (ofReal_le_tsum_ofReal' h_sum).trans (tsum_le_tsum fun i ↦ ?_)
    have h_fam := D.property.inter (hS i)
    rw [inter_eq_right.2 (subset_iUnion S i)] at h_fam
    exact le_iSup_of_le (⟨(D.val.1, fun p ↦ D.val.2.1 p ∩ S i, D.val.2.2), h_fam⟩ :
      DualRaoFamily 𝓕 t T (S i)) le_rfl
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n ↦ ?_
    have h_le : ∑ i ∈ Finset.range n, dualRaoPos X 𝓕 P t T (S i)
        ≤ dualRaoPos X 𝓕 P t T (⋃ i ∈ Finset.range n, S i) := by
      induction n with
      | zero => simp [dualRaoPos_empty]
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
        refine (add_le_add_left ih _).trans (dualRaoPos_add_le hX_int ?_)
        exact Set.disjoint_iUnion₂_left.2 fun i hi ↦ hS_disj (Finset.mem_range.1 hi).ne
    exact h_le.trans (dualRaoPos_mono_set (iUnion₂_subset fun i _ ↦ subset_iUnion S i))

/-- The variation of the content of `X` on `(t, T] × ·`, as a measure on `𝓕 t`. -/
private noncomputable def dualRaoMeasure (𝓕 : Filtration ι mΩ) (hX_int : ∀ t, Integrable (X t) P)
    (t T : ι) : @Measure Ω (𝓕 t) :=
  @Measure.ofMeasurable Ω (𝓕 t) (fun S _ ↦ dualRaoPos X 𝓕 P t T S) dualRaoPos_empty
    fun _ hS hS_disj ↦ dualRaoPos_iUnion hX_int hS hS_disj

private lemma dualRaoMeasure_apply (hX_int : ∀ t, Integrable (X t) P)
    (hS : MeasurableSet[𝓕 t] S) :
    dualRaoMeasure 𝓕 hX_int t T S = dualRaoPos X 𝓕 P t T S :=
  @Measure.ofMeasurable_apply Ω (𝓕 t) _ _ _ S hS

private lemma dualRaoMeasure_absolutelyContinuous (hX_int : ∀ t, Integrable (X t) P) :
    dualRaoMeasure 𝓕 hX_int t T ≪ P.trim (𝓕.le t) := by
  refine @Measure.AbsolutelyContinuous.mk Ω (𝓕 t) _ _ fun S hS hPS ↦ ?_
  rw [trim_measurableSet_eq _ hS] at hPS
  rw [dualRaoMeasure_apply hX_int hS]
  refine le_antisymm (iSup_le fun D ↦ ?_) bot_le
  have h0 : dualRaoSum X P D.val.1 D.val.2.1 D.val.2.2 = 0 := Finset.sum_eq_zero fun p hp ↦
    setIntegral_measure_zero _ (measure_mono_null (D.property.1 p hp).2.2.2.1 hPS)
  rw [h0, ENNReal.ofReal_zero]

open Classical in
/-- Adding the rectangle `(s, t] × S` with the coefficient `φ` to a family of rectangles in
`(t, T] × S`. -/
private lemma exists_isDualRaoFamily_insert {s : ι} (hst : s ≤ t) (htT : t ≤ T)
    (hS : MeasurableSet[𝓕 s] S) {φ : F →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1)
    (h : IsDualRaoFamily 𝓕 t T S I G v) :
    ∃ I' G' v', IsDualRaoFamily 𝓕 s T S I' G' v' ∧
      dualRaoSum X P I' G' v' = dualRaoSum X P I G v + ∫ ω in S, φ (X t ω - X s ω) ∂P := by
  rcases eq_or_lt_of_le hst with rfl | hst
  · exact ⟨I, G, v, h, by simp⟩
  have h_notMem : (s, t) ∉ I := fun hmem ↦ (h.1 _ hmem).1.not_gt hst
  have hne {p : ι × ι} (hp : p ∈ I) : p ≠ (s, t) := fun h' ↦ h_notMem (h' ▸ hp)
  set G' : ι × ι → Set Ω := fun p ↦ if p = (s, t) then S else G p with hG'
  set v' : ι × ι → Ω → F →L[ℝ] ℝ := fun p ↦ if p = (s, t) then fun _ ↦ φ else v p with hv'
  refine ⟨insert (s, t) I, G', v', ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simp only [hG', hv', ite_eq_left rfl]
      exact ⟨le_rfl, hst.le, htT, subset_rfl, hS, stronglyMeasurable_const, fun _ ↦ hφ⟩
    · simp only [hG', hv', ite_eq_right (hne hp)]
      exact ⟨hst.le.trans (h.1 p hp).1, (h.1 p hp).2⟩
  · have h_new {q : ι × ι} (hq : q ∈ I) :
        Disjoint (Ioc s t ×ˢ S) (Ioc q.1 q.2 ×ˢ G q) :=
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
  · rw [dualRaoSum, Finset.sum_insert h_notMem, add_comm]
    simp only [hG', hv', ite_eq_left rfl]
    congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by rw [ite_eq_right (hne hp), ite_eq_right (hne hp)]

variable [OrderBot ι]

/-- The content of a family of rectangles is bounded by the variation bound of a
quasimartingale. -/
private lemma dualRaoSum_le (hX : IsQuasimartingale 𝓕 X P) {C : ℝ}
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → P[(V ●L X) T] ≤ C)
    (h : IsDualRaoFamily 𝓕 t T S I G v) :
    dualRaoSum X P I G v ≤ C := by
  classical
  -- the simple process `∑ 1_{G p} v p 1_{(p.1, p.2]}`
  have hc_meas (p : ι × ι) (hp : p ∈ I) :
      StronglyMeasurable[𝓕 p.1] ((G p).indicator (v p)) :=
    (h.1 p hp).2.2.2.2.2.1.indicator (h.1 p hp).2.2.2.2.1
  have hc_le (p : ι × ι) (ω : Ω) (hp : p ∈ I) : ‖(G p).indicator (v p) ω‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans ((h.1 p hp).2.2.2.2.2.2 ω)
  set V := SimpleProcess.ofFamily I Prod.fst Prod.snd (fun p hp ↦ (h.1 p hp).2.1)
    (fun p ↦ (G p).indicator (v p)) hc_meas ⟨1, fun p hp ω ↦ hc_le p ω hp⟩
  have hV (u : ι) (ω : Ω) : ‖V u ω‖ ≤ 1 := by
    rw [SimpleProcess.ofFamily_apply]
    by_cases hex : ∃ p ∈ I, (Ioc p.1 p.2).indicator (fun _ ↦ (G p).indicator (v p) ω) u ≠ 0
    · obtain ⟨p, hp, hp0⟩ := hex
      rw [Finset.sum_eq_single p (fun q hq hqp ↦ ?_) (fun h' ↦ absurd hp h')]
      · exact (norm_indicator_le_norm_self _ _).trans (hc_le p ω hp)
      by_contra hq0
      have h_mem (r : ι × ι) (hr : (Ioc r.1 r.2).indicator
          (fun _ ↦ (G r).indicator (v r) ω) u ≠ 0) : (u, ω) ∈ Ioc r.1 r.2 ×ˢ G r := by
        rw [Set.indicator_apply_ne_zero] at hr
        exact ⟨hr.1, Set.mem_of_indicator_ne_zero hr.2⟩
      exact Set.disjoint_left.1 (h.2 hq hp hqp) (h_mem q hq0) (h_mem p hp0)
    · push Not at hex
      rw [Finset.sum_eq_zero hex, norm_zero]
      exact zero_le_one
  refine le_of_eq_of_le ?_ (hC V hV)
  rw [show (V ●L X) = (V ●[ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)] X) from rfl]
  simp only [V, SimpleProcess.integral_ofFamily_apply, ContinuousLinearMap.id_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [min_eq_left (h.1 p hp).2.2.1, min_eq_left ((h.1 p hp).2.1.trans (h.1 p hp).2.2.1),
      ← integral_indicator ((𝓕.le _) _ (h.1 p hp).2.2.2.2.1)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ G p <;> simp [hω]
  · intro p hp
    refine ((integrableOn_apply_sub hX.integrable h hp (G p)).integrable_indicator
      ((𝓕.le _) _ (h.1 p hp).2.2.2.2.1)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [min_eq_left (h.1 p hp).2.2.1,
      min_eq_left ((h.1 p hp).2.1.trans (h.1 p hp).2.2.1)]
    by_cases hω : ω ∈ G p <;> simp [hω]

private lemma dualRaoPos_le (hX : IsQuasimartingale 𝓕 X P) {C : ℝ}
    (hC : ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → P[(V ●L X) T] ≤ C) :
    dualRaoPos X 𝓕 P t T S ≤ ENNReal.ofReal C :=
  iSup_le fun D ↦ ENNReal.ofReal_le_ofReal (dualRaoSum_le hX hC D.property)

private lemma dualRaoPos_ne_top (hX : IsQuasimartingale 𝓕 X P) :
    dualRaoPos X 𝓕 P t T S ≠ ∞ := by
  obtain ⟨C, hC⟩ := hX.boundedVariation T
  exact ((dualRaoPos_le hX hC).trans_lt ENNReal.ofReal_lt_top).ne

private lemma isFiniteMeasure_dualRaoMeasure (hX : IsQuasimartingale 𝓕 X P) :
    IsFiniteMeasure (dualRaoMeasure 𝓕 hX.integrable t T) := by
  refine @IsFiniteMeasure.mk Ω (𝓕 t) _ ?_
  rw [dualRaoMeasure_apply hX.integrable (@MeasurableSet.univ Ω (𝓕 t))]
  exact (dualRaoPos_ne_top hX).lt_top

private lemma toReal_dualRaoPos_add_le (hX : IsQuasimartingale 𝓕 X P) {s : ι} (hst : s ≤ t)
    (htT : t ≤ T) (hS : MeasurableSet[𝓕 s] S) {φ : F →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) :
    (dualRaoPos X 𝓕 P t T S).toReal + ∫ ω in S, φ (X t ω - X s ω) ∂P
      ≤ (dualRaoPos X 𝓕 P s T S).toReal := by
  set c := ∫ ω in S, φ (X t ω - X s ω) ∂P
  have h_le (D : DualRaoFamily 𝓕 t T S) :
      dualRaoSum X P D.val.1 D.val.2.1 D.val.2.2 + c ≤ (dualRaoPos X 𝓕 P s T S).toReal := by
    obtain ⟨I', G', v', h', h_eq⟩ :=
      exists_isDualRaoFamily_insert (X := X) (P := P) hst htT hS hφ D.property
    rw [← h_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal (dualRaoPos_ne_top hX)).1
      (le_iSup_of_le (⟨(I', G', v'), h'⟩ : DualRaoFamily 𝓕 s T S) le_rfl)
  have h_empty := h_le ⟨(∅, fun _ ↦ ∅, fun _ _ ↦ 0), isDualRaoFamily_empty⟩
  simp only [dualRaoSum, Finset.sum_empty, zero_add] at h_empty
  have h_sup : dualRaoPos X 𝓕 P t T S ≤ ENNReal.ofReal ((dualRaoPos X 𝓕 P s T S).toReal - c) :=
    iSup_le fun D ↦ ENNReal.ofReal_le_ofReal (by linarith [h_le D])
  have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_sup
  rw [ENNReal.toReal_ofReal (by linarith)] at h_toReal
  linarith

/-- The dominating supermartingale, with `E[1_S U t] = λ_t(S)` for `t ≤ T` and `S ∈ 𝓕 t`, where
`λ_t` is the variation of the content of `X` on `(t, T] × ·`. -/
private noncomputable def dualRaoU (hX : IsQuasimartingale 𝓕 X P) (T t : ι) : Ω → ℝ :=
  if t ≤ T then fun ω ↦
    (@Measure.rnDeriv Ω (𝓕 t) (dualRaoMeasure 𝓕 hX.integrable t T) (P.trim (𝓕.le t)) ω).toReal
  else 0

private lemma dualRaoU_nonneg (hX : IsQuasimartingale 𝓕 X P) (t : ι) (ω : Ω) :
    0 ≤ dualRaoU hX T t ω := by
  rw [dualRaoU]
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

private lemma stronglyMeasurable_dualRaoU (hX : IsQuasimartingale 𝓕 X P) (t : ι) :
    StronglyMeasurable[𝓕 t] (dualRaoU hX T t) := by
  rw [dualRaoU]
  split_ifs
  · exact (@Measure.measurable_rnDeriv Ω (𝓕 t) _ _).ennreal_toReal.stronglyMeasurable
  · exact stronglyMeasurable_const

private lemma integrable_dualRaoU (hX : IsQuasimartingale 𝓕 X P) (t : ι) :
    Integrable (dualRaoU hX T t) P := by
  rw [dualRaoU]
  split_ifs
  · have := isFiniteMeasure_dualRaoMeasure (t := t) (T := T) hX
    exact integrable_of_integrable_trim (𝓕.le t) (integrable_toReal_of_lintegral_ne_top
      (@Measure.measurable_rnDeriv Ω (𝓕 t) _ _).aemeasurable
      (@Measure.lintegral_rnDeriv_lt_top Ω (𝓕 t) _ _ _).ne)
  · exact integrable_zero _ _ _

variable [IsFiniteMeasure P]

private lemma setIntegral_dualRaoU (hX : IsQuasimartingale 𝓕 X P) (htT : t ≤ T)
    (hS : MeasurableSet[𝓕 t] S) :
    ∫ ω in S, dualRaoU hX T t ω ∂P = (dualRaoPos X 𝓕 P t T S).toReal := by
  have := isFiniteMeasure_dualRaoMeasure (t := t) (T := T) hX
  rw [setIntegral_trim (𝓕.le t) (stronglyMeasurable_dualRaoU hX t) hS, dualRaoU, ite_eq_left htT,
    Measure.setIntegral_toReal_rnDeriv (dualRaoMeasure_absolutelyContinuous hX.integrable) S,
    measureReal_def, dualRaoMeasure_apply hX.integrable hS]

/-- **The dominating supermartingale of a quasimartingale**: for a quasimartingale `X` with values
in a normed space `F` and a time `T`, there is a nonnegative supermartingale `U` such that
`U + φ ∘ X^T` is a supermartingale for every `φ ∈ F*` with `‖φ‖ ≤ 1`. -/
theorem IsQuasimartingale.exists_supermartingale_add (hX : IsQuasimartingale 𝓕 X P) (T : ι) :
    ∃ U : ι → Ω → ℝ, (∀ t ω, 0 ≤ U t ω) ∧ Supermartingale U 𝓕 P ∧
      ∀ φ : F →L[ℝ] ℝ, ‖φ‖ ≤ 1 →
        Supermartingale (fun t ω ↦ U t ω + φ (X (min t T) ω)) 𝓕 P := by
  have hφX_int (φ : F →L[ℝ] ℝ) (t : ι) : Integrable (fun ω ↦ φ (X t ω)) P :=
    φ.integrable_comp (hX.integrable t)
  -- `E[1_S (U t + φ (X t))]` is nonincreasing in `t`, with the convention `U t = 0` after `T`
  have h_key (φ : F →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) {s t : ι} (hst : s ≤ t) {S : Set Ω}
      (hS : MeasurableSet[𝓕 s] S) :
      ∫ ω in S, (dualRaoU hX T t ω + φ (X (min t T) ω)) ∂P
        ≤ ∫ ω in S, (dualRaoU hX T s ω + φ (X (min s T) ω)) ∂P := by
    have hS' : MeasurableSet S := 𝓕.le s _ hS
    rw [integral_add (integrable_dualRaoU hX t).integrableOn (hφX_int φ _).integrableOn,
      integral_add (integrable_dualRaoU hX s).integrableOn (hφX_int φ _).integrableOn]
    by_cases hsT : s ≤ T
    · have h_inc (u : ι) (hsu : s ≤ u) (huT : u ≤ T) :
          (dualRaoPos X 𝓕 P u T S).toReal + (∫ ω in S, φ (X u ω) ∂P - ∫ ω in S, φ (X s ω) ∂P)
            ≤ (dualRaoPos X 𝓕 P s T S).toReal := by
        have h := toReal_dualRaoPos_add_le hX hsu huT hS hφ
        simp_rw [map_sub] at h
        rwa [integral_sub (hφX_int φ u).integrableOn (hφX_int φ s).integrableOn] at h
      rw [setIntegral_dualRaoU hX hsT hS, min_eq_left hsT]
      by_cases htT : t ≤ T
      · rw [setIntegral_dualRaoU hX htT (𝓕.mono hst _ hS), min_eq_left htT]
        linarith [h_inc t hst htT]
      · rw [dualRaoU, ite_eq_right htT, min_eq_right (le_of_not_ge htT)]
        simp only [Pi.zero_apply, integral_zero, zero_add]
        linarith [h_inc T hsT le_rfl, ENNReal.toReal_nonneg (a := dualRaoPos X 𝓕 P T T S)]
    · have htT : ¬ t ≤ T := fun h ↦ hsT (hst.trans h)
      rw [dualRaoU, ite_eq_right htT, dualRaoU, ite_eq_right hsT,
        min_eq_right (le_of_not_ge htT), min_eq_right (le_of_not_ge hsT)]
  refine ⟨dualRaoU hX T, dualRaoU_nonneg hX, ?_, fun φ hφ ↦ ?_⟩
  · -- the case `φ = 0`
    have h := submartingale_of_setIntegral_le (f := -dualRaoU hX T)
      (fun t ↦ (stronglyMeasurable_dualRaoU hX t).neg) (fun t ↦ (integrable_dualRaoU hX t).neg)
      fun s t hst S hS ↦ ?_
    · simpa using h.neg
    have h0 := h_key 0 (by simp) hst hS
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
    simpa using h0
  · have h := submartingale_of_setIntegral_le
      (f := fun t ω ↦ -(dualRaoU hX T t ω + φ (X (min t T) ω)))
      (fun t ↦ ((stronglyMeasurable_dualRaoU hX t).add (φ.continuous.comp_stronglyMeasurable
        ((hX.stronglyAdapted (min t T)).mono (𝓕.mono (min_le_left _ _))))).neg)
      (fun t ↦ ((integrable_dualRaoU hX t).add (hφX_int φ _)).neg)
      fun s t hst S hS ↦ ?_
    · convert h.neg using 1
      ext t ω
      simp
    simp only [integral_neg, neg_le_neg_iff]
    exact h_key φ hφ hst hS

/-- **Rao's decomposition** of a real quasimartingale (He-Wang-Yan 8.13): for every time `T`, the
quasimartingale `X` stopped at `T` is the difference of two nonnegative supermartingales. With the
supermartingale `U` of `IsQuasimartingale.exists_supermartingale_add` and `M t = E[X_T⁻ | 𝓕 t]`,
`X^T = (U + X^T + M) - (U + M)`. -/
theorem IsQuasimartingale.exists_supermartingale_sub {X : ι → Ω → ℝ}
    (hX : IsQuasimartingale 𝓕 X P) (T : ι) :
    ∃ Y Z : ι → Ω → ℝ, Supermartingale Y 𝓕 P ∧ Supermartingale Z 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧ ∀ t, X (min t T) =ᵐ[P] Y t - Z t := by
  obtain ⟨U, hU_nonneg, hU, hUX⟩ := hX.exists_supermartingale_add T
  have hUX' : Supermartingale (fun t ω ↦ U t ω + X (min t T) ω) 𝓕 P := by
    simpa using hUX (ContinuousLinearMap.id ℝ ℝ) ContinuousLinearMap.norm_id_le
  set Xn : Ω → ℝ := fun ω ↦ max (-X T ω) 0
  set M : ι → Ω → ℝ := fun t ↦ P[Xn | 𝓕 t]
  have hM : Martingale M 𝓕 P := martingale_condExp Xn 𝓕 P
  have hM_nonneg (t : ι) : 0 ≤ᵐ[P] M t :=
    condExp_nonneg (ae_of_all _ fun ω ↦ le_max_right _ 0)
  set Y : ι → Ω → ℝ := (fun t ω ↦ U t ω + X (min t T) ω) + M
  have hY : Supermartingale Y 𝓕 P := hUX'.add_martingale hM
  refine ⟨Y, U + M, hY, hU.add_martingale hM, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ae_of_all _ fun ω ↦ ?_⟩
  · -- `Y` is nonnegative at `max t T`, where `M = X_T⁻`, hence at `t` as a supermartingale
    have hTu : T ≤ max t T := le_max_right t T
    have hM_eq : M (max t T) = Xn := condExp_of_stronglyMeasurable (𝓕.le _)
      ((((hX.stronglyAdapted T).measurable.neg.max measurable_const).stronglyMeasurable).mono
        (𝓕.mono hTu)) (hX.integrable T).neg_part
    have hYu : 0 ≤ᵐ[P] Y (max t T) := ae_of_all _ fun ω ↦ by
      have h_eq : Y (max t T) ω = U (max t T) ω + X T ω + max (-X T ω) 0 := by
        change U (max t T) ω + X (min (max t T) T) ω + M (max t T) ω = _
        rw [min_eq_right hTu, hM_eq]
      rw [h_eq, Pi.zero_apply]
      linarith [hU_nonneg (max t T) ω, le_max_left (-X T ω) 0]
    filter_upwards [hY.condExp_ae_le (le_max_left t T), condExp_nonneg (m := 𝓕 t) hYu] with ω h₁ h₂
    exact h₂.trans h₁
  · filter_upwards [hM_nonneg t] with ω h
    exact add_nonneg (hU_nonneg t ω) h
  · simp [Y]

end Rao

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : IsQuasimartingale 𝓕 X P) (T : ℕ) :
    ∃ Y Z : ℕ → Ω → ℝ, Supermartingale Y 𝓕 P ∧ Supermartingale Z 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧ ∀ t, X (min t T) =ᵐ[P] Y t - Z t :=
  hX.exists_supermartingale_sub T

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsQuasimartingale 𝓕 X P)
    (T : ℝ≥0) :
    ∃ Y Z : ℝ≥0 → Ω → ℝ, Supermartingale Y 𝓕 P ∧ Supermartingale Z 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t, 0 ≤ᵐ[P] Z t) ∧ ∀ t, X (min t T) =ᵐ[P] Y t - Z t :=
  hX.exists_supermartingale_sub T

end Examples
