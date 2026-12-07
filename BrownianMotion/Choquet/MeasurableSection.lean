/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Choquet.Debut

/-!
# Measurable section theorems

Let `s` be a subset of `ℝ≥0 × Ω` that is analytic for the paving of measurable sets (for example a
measurable set) and let `μ` be an s-finite measure on `Ω`. We prove that there is a measurable
`τ : Ω → WithTop ℝ≥0` whose graph is contained in `s` where `τ ≠ ⊤`, and such that `τ ω ≠ ⊤` for
`μ`-almost every `ω` in the projection of `s` on `Ω`.

For a subset `s` of `𝓨 × Ω` with `𝓨` a nonempty standard Borel space, we obtain a measurable
`τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of `s`, such that
`(τ ω, ω) ∈ s` for `ω ∈ A`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left_nnreal`: measurable section
  theorem for an analytic subset of `ℝ≥0 × Ω`.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right_nnreal`: the same for an analytic
  subset of `Ω × ℝ≥0`.
* `MeasurableSet.exists_measurable_section_left_nnreal`,
  `MeasurableSet.exists_measurable_section_right_nnreal`: the same for measurable sets.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left`,
  `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right`,
  `MeasurableSet.exists_measurable_section_left`, `MeasurableSet.exists_measurable_section_right`:
  measurable section theorems for subsets of `𝓨 × Ω` and `Ω × 𝓨`, with `𝓨` a nonempty standard
  Borel space.

## Implementation notes

The section is obtained as the infimum of a sequence of measurable sections: at each step, we use
Choquet's capacitability theorem to get a measurable section of the part of `s` above the set where
the previous sections are `⊤`, defined on a set of at least half the measure of the projection of
that part.

For a standard Borel space `𝓨`, we embed `𝓨` in `ℝ≥0` and use the result for `ℝ≥0`. The section
is a function `Ω → 𝓨` together with the measurable set on which it is a section, rather than a
function `Ω → Option 𝓨`, since `Option 𝓨` has no measurable space structure in Mathlib.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}

namespace MeasureTheory

private lemma setOf_debut_zero_ne_top_eq (s : Set (ℝ≥0 × Ω)) :
    {ω | debut s 0 ω ≠ ⊤} = Prod.snd '' s :=
  setOf_debut_ne_top_eq_of_isBot fun _ ↦ zero_le

/-- Let `s` be an analytic subset of `ℝ≥0 × Ω` and `μ` a finite measure. For every `a` smaller than
the measure of the projection of `s`, there is a null-measurable `τ : Ω → WithTop ℝ≥0` with graph
contained in `s` (where `τ ≠ ⊤`), such that `a ≤ μ {ω | τ ω ≠ ⊤}` and `debut s 0 ≤ τ`. -/
lemma exists_nullMeasurable_section_measure_ge (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (a : ℝ≥0∞) (ha : a < μ (Prod.snd '' s)) :
    ∃ τ : Ω → WithTop ℝ≥0, NullMeasurable τ μ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      a ≤ μ {ω | τ ω ≠ ⊤} ∧ debut s 0 ≤ τ := by
  let I : Capacity (supClosure
      (Set.image2 (· ×ˢ ·) {t | MeasurableSet t} (insert ∅ {t | ∃ a b, Set.Icc a b = t}))) :=
    μ.capacity.compFst MeasurableSet.empty supClosed_measurableSet
      (isCompactSystem_insert_empty_Icc ℝ≥0)
  have I_apply (t : Set (Ω × ℝ≥0)) : I t = μ (Prod.fst '' t) := rfl
  have I_apply_eq_debut (t : Set (Ω × ℝ≥0)) : I t = μ {ω | debut (Prod.swap '' t) 0 ω ≠ ⊤} := by
    rw [I_apply, setOf_debut_zero_ne_top_eq, Set.image_image]
    rfl
  have I_apply_swap (t : Set (ℝ≥0 × Ω)) : I (Prod.swap '' t) = μ (Prod.snd '' t) := by
    rw [I_apply, Set.image_image]
    rfl
  have hs_capa : IsCapacitable I (Prod.swap '' s) := by
    apply IsPavingAnalytic.isCapacitable
    · refine subset_supClosure ?_
      exact ⟨∅, MeasurableSet.empty, ∅, by simp, by simp⟩
    · refine InfClosed.supClosure (InfClosed.image2_prod ?_ ?_)
      · exact infClosed_measurableSet
      · exact infClosed_insert_empty_Icc
    · exact supClosed_supClosure
    have hs' : IsPavingAnalytic {t | MeasurableSet t} (Prod.swap '' s) := hs.image_swap
    rw [← isPavingAnalytic_image2_prod_measurableSet_Icc_iff] at hs'
    exact IsPavingAnalytic.mono subset_supClosure hs'
  choose B hB_mem hB_subset hB_le using hs_capa
  have hB_compact a ha ω : IsCompact {t | (ω, t) ∈ B a ha} := by
    specialize hB_mem a ha
    rw [mem_countableInfClosure_iff_iInf] at hB_mem
    obtain ⟨A, hA, hB_eq⟩ := hB_mem
    simp only [← hB_eq, Set.iInf_eq_iInter, Set.mem_iInter]
    suffices ∀ n, IsCompact {t | (ω, t) ∈ A n} by
      refine IsCompact.of_isClosed_subset (s := {t | (ω, t) ∈ A 0}) (this 0) ?_ fun x ↦ by grind
      suffices IsClosed (⋂ n, {t | (ω, t) ∈ A n}) by convert this; simp
      exact isClosed_iInter fun n ↦ (this n).isClosed
    intro n
    specialize hA n
    rw [mem_supClosure_set_iff'] at hA
    choose t _ C hC hA_eq using hA
    simp only [hA_eq, Set.mem_iUnion, exists_prop]
    suffices IsCompact (⋃ i ∈ t, {u | (ω, u) ∈ C i}) by convert this; simp
    refine Finset.isCompact_biUnion _ fun i hi ↦ ?_
    obtain ⟨D, hD, E, hE, hC_eq⟩ := hC i hi
    simp only [← hC_eq, Set.mem_prod]
    by_cases hωD : ω ∈ D
    · simp only [hωD, true_and]
      cases hE with
      | inl hE => simp [hE]
      | inr hE =>
        obtain ⟨a, b, rfl⟩ := hE
        exact isCompact_Icc
    · simp [hωD]
  rw [← I_apply_swap] at ha
  refine ⟨debut (Prod.swap '' B a ha) 0, ?_, ?_, ?_, ?_⟩
  · refine IsPavingAnalytic.nullMeasurable_debut ?_ _
    rw [Set.image_swap_eq_preimage_swap]
    refine isPavingAnalytic_of_mem ?_
    simp only [Set.mem_ofPred_eq]
    refine MeasurableSet.preimage ?_ (by fun_prop)
    specialize hB_mem a ha
    refine MeasurableSet.of_mem_countableInfClosure hB_mem fun s hs ↦ ?_
    refine MeasurableSet.of_mem_supClosure hs fun s hs ↦ ?_
    refine MeasurableSet.of_mem_image2_prod hs (fun _ ht ↦ ht) (fun t ht ↦ ?_)
    cases ht with
    | inl ht => simp [ht]
    | inr ht => obtain ⟨a, b, rfl⟩ := ht; exact measurableSet_Icc
  · intro ω hω
    suffices ((debut (Prod.swap '' B a ha) 0 ω).untopA, ω) ∈ Prod.swap '' B a ha by grind
    refine debut_mem_of_isClosed ?_ hω
    convert (hB_compact a ha ω).isClosed with t
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, ↓existsAndEq,
      true_and, exists_eq_right, and_iff_right_iff_imp]
    exact fun _ ↦ zero_le
  · specialize hB_le a ha
    rwa [I_apply_eq_debut] at hB_le
  · refine debut_anti 0 ?_
    simp only [Set.image_subset_iff]
    convert hB_subset _ _
    rw [Set.image_swap_eq_preimage_swap]

/-- Let `s` be an analytic subset of `ℝ≥0 × Ω` and `μ` a finite measure. For every `a` smaller than
the measure of the projection of `s`, there is a measurable `τ : Ω → WithTop ℝ≥0` with graph
contained in `s` (where `τ ≠ ⊤`), such that `a ≤ μ {ω | τ ω ≠ ⊤}` and `debut s 0 ≤ τ`. -/
lemma exists_measurable_section_measure_ge (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (a : ℝ≥0∞) (ha : a < μ (Prod.snd '' s)) :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      a ≤ μ {ω | τ ω ≠ ⊤} ∧ debut s 0 ≤ τ := by
  obtain ⟨τ, hτ_null, hτ_mem, hτ_le, hτ_ge⟩ := exists_nullMeasurable_section_measure_ge hs a ha
  let τ' := hτ_null.aemeasurable.mk
  let N := toMeasurable μ {ω | τ ω ≠ τ' ω}
  have hN_meas : MeasurableSet N := by simp [N]
  have hμN : μ N = 0 := by
    simp only [N]
    rw [measure_toMeasurable, ← ae_iff]
    exact hτ_null.aemeasurable.ae_eq_mk
  have h_not_mem ω (hω : ω ∉ N) : τ ω = τ' ω := by
    have : ω ∉ {ω | τ ω ≠ τ' ω} := fun h_subset ↦ hω (subset_toMeasurable _ _ h_subset)
    simpa
  classical
  let τ'' := fun ω ↦ if ω ∈ N then ⊤ else τ' ω
  refine ⟨τ'', ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite hN_meas (by fun_prop) hτ_null.aemeasurable.measurable_mk
  · simp only [τ'']
    intro ω
    split_ifs with hω
    · simp
    · simpa [← h_not_mem ω hω] using hτ_mem ω
  · simp only [ne_eq, ite_eq_left_iff, Classical.not_imp, τ'']
    refine hτ_le.trans_eq ?_
    calc μ {ω | τ ω ≠ ⊤}
    _ = μ {ω | ω ∉ N ∧ τ ω ≠ ⊤} := by
      symm
      rw [Set.ofPred_and]
      exact Measure.measure_inter_eq_of_ae (measure_eq_zero_iff_ae_notMem.mp hμN)
    _ = μ {ω | ω ∉ N ∧ τ' ω ≠ ⊤} := by
      congr with ω
      simp only [ne_eq, and_congr_right_iff]
      intro hω
      simp only [← h_not_mem ω hω]
  · intro ω
    by_cases hωN : ω ∈ N
    · simp [τ'', hωN]
    · simp only [hωN, ↓reduceIte, ← h_not_mem ω hωN, τ'']
      exact hτ_ge ω

lemma isPavingAnalytic_section_eq_top {τ : Ω → WithTop ℝ≥0} (hτ_meas : Measurable τ) :
    IsPavingAnalytic {t | MeasurableSet t} {((_, ω) : ℝ≥0 × Ω) | τ ω = ⊤} :=
  isPavingAnalytic_of_mem ((measurableSet_singleton ⊤).preimage (hτ_meas.comp measurable_snd))

/-- A step in the construction of a measurable section: a measurable section of the part of `s`
above `{τn = ⊤}`, defined on a set of at least half the measure of the projection of that part. -/
private lemma exists_step (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}) :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      μ {ω | debut (s ∩ {(_, ω) | τn.val ω = ⊤}) 0 ω ≠ ⊤} / 2 ≤ μ {ω | τ ω ≠ ⊤} ∧
      debut (s ∩ {(_, ω) | τn.val ω = ⊤}) 0 ≤ τ := by
  set A := s ∩ {(_, ω) | τn.val ω = ⊤}
  by_cases h0 : μ {ω | debut A 0 ω ≠ ⊤} = 0
  · exact ⟨fun _ ↦ ⊤, measurable_const, by simp, by simp [h0], fun _ ↦ le_top⟩
  obtain ⟨τ, hτ, hτ_mem, hτ_le, hτ_ge⟩ := exists_measurable_section_measure_ge
    (hs.inter (isPavingAnalytic_section_eq_top τn.property)) (μ {ω | debut A 0 ω ≠ ⊤} / 2)
    (by rw [← setOf_debut_zero_ne_top_eq]; exact ENNReal.half_lt_self h0 (by simp))
  exact ⟨τ, hτ, fun ω hω ↦ (hτ_mem ω hω).1, hτ_le, hτ_ge⟩

variable (μ) in
/-- A step in the construction of a measurable section. -/
private noncomputable
def step (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}) :
    {τ : Ω → WithTop ℝ≥0 // Measurable τ} :=
  ⟨(exists_step (μ := μ) hs τn).choose, (exists_step (μ := μ) hs τn).choose_spec.1⟩

@[fun_prop]
private lemma measurable_step {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    (τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}) :
    Measurable (step μ hs τn).val :=
  (step μ hs τn).property

private lemma step_mem {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} {ω : Ω} (hω : (step μ hs τn).val ω ≠ ⊤) :
    (((step μ hs τn).val ω).untopA, ω) ∈ s :=
  (exists_step (μ := μ) hs τn).choose_spec.2.1 ω hω

private lemma measure_step_ne_top_ge {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} :
    μ {ω | debut (s ∩ {(_, ω) | τn.val ω = ⊤}) 0 ω ≠ ⊤} / 2 ≤ μ {ω | (step μ hs τn).val ω ≠ ⊤} :=
  (exists_step (μ := μ) hs τn).choose_spec.2.2.1

private lemma debut_le_step {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} {ω : Ω} :
    debut (s ∩ {(_, ω) | τn.val ω = ⊤}) 0 ω ≤ (step μ hs τn).val ω :=
  (exists_step (μ := μ) hs τn).choose_spec.2.2.2 ω

private lemma step_eq_top_of_ne_top {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} {ω : Ω} (hω : τn.val ω ≠ ⊤) :
    (step μ hs τn).val ω = ⊤ := by
  refine le_antisymm le_top ?_
  refine le_trans ?_ debut_le_step
  simp only [top_le_iff]
  rw [debut_eq_top_iff]
  simp [hω]

variable (μ) in
/-- A sequence of auxiliary measurable sections constructed iteratively. -/
private noncomputable
def sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    ℕ → {τ : Ω → WithTop ℝ≥0 // Measurable τ}
| 0 => ⟨fun _ ↦ ⊤, measurable_const⟩
| n + 1 => ⟨(sectionSeq hs n).val ⊓ (step μ hs (sectionSeq hs n)).val,
    (sectionSeq hs n).property.inf (step μ hs (sectionSeq hs n)).property⟩

private lemma sectionSeq_add_one (hs : IsPavingAnalytic {t | MeasurableSet t} s) (n : ℕ) :
    (sectionSeq μ hs (n + 1)).val =
      (sectionSeq μ hs n).val ⊓ (step μ hs (sectionSeq μ hs n)).val := rfl

@[fun_prop]
private lemma measurable_sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) (n : ℕ) :
    Measurable (sectionSeq μ hs n).val := by
  induction n with
  | zero => simp [sectionSeq]
  | succ n ih =>
    simp only [sectionSeq_add_one]
    exact ih.inf (measurable_step (sectionSeq μ hs n))

private lemma antitone_sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    Antitone (sectionSeq μ hs) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [← Subtype.coe_le_coe]
  exact inf_le_left

private lemma sectionSeq_add_one_eq_of_ne_top (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    {n : ℕ} {ω : Ω} (hω : (sectionSeq μ hs n).val ω ≠ ⊤) :
    (sectionSeq μ hs (n + 1)).val ω = (sectionSeq μ hs n).val ω := by
  rw [sectionSeq_add_one]
  simp [step_eq_top_of_ne_top hω]

private lemma sectionSeq_eq_of_ne_top_of_ge (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    {n m : ℕ} {ω : Ω} (hω : (sectionSeq μ hs n).val ω ≠ ⊤) (hm : n ≤ m) :
    (sectionSeq μ hs m).val ω = (sectionSeq μ hs n).val ω := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hmn h_eq => rw [sectionSeq_add_one_eq_of_ne_top, h_eq]; rwa [h_eq]

private lemma measure_sectionSeq_add_one_ne_top (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (n : ℕ) :
    μ {ω | (sectionSeq μ hs (n + 1)).val ω ≠ ⊤} =
      μ {ω | (sectionSeq μ hs n).val ω ≠ ⊤} +
        μ {ω | (step μ hs (sectionSeq μ hs n)).val ω ≠ ⊤} := by
  rw [← measure_union]
  · congr 1
    ext ω
    rw [sectionSeq_add_one]
    simp only [Pi.inf_apply, ne_eq, inf_eq_top_iff, not_and]
    grind
  · rw [Set.disjoint_iff_inter_eq_empty]
    ext ω
    simp only [ne_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, Decidable.not_not]
    exact step_eq_top_of_ne_top
  · exact ((measurableSet_singleton _).preimage (by fun_prop)).compl

private lemma measure_sectionSeq_add_one_ne_top_ge (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (n : ℕ) :
    μ {ω | (sectionSeq μ hs n).val ω ≠ ⊤} +
        μ {ω | debut s 0 ω ≠ ⊤ ∧ (sectionSeq μ hs n).val ω = ⊤} / 2 ≤
      μ {ω | (sectionSeq μ hs (n + 1)).val ω ≠ ⊤} := by
  rw [measure_sectionSeq_add_one_ne_top]
  gcongr
  convert measure_step_ne_top_ge with ω
  simp [debut_ne_top_iff]

private lemma measure_inter_eq_zero (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    μ {ω | debut s 0 ω ≠ ⊤ ∧ ⨅ n, (sectionSeq μ hs n).val ω = ⊤} = 0 := by
  suffices μ {ω | ⨅ n, (sectionSeq μ hs n).val ω ≠ ⊤} +
        μ {ω | debut s 0 ω ≠ ⊤ ∧ ⨅ n, (sectionSeq μ hs n).val ω = ⊤} / 2 ≤
      μ {ω | ⨅ n, (sectionSeq μ hs n).val ω ≠ ⊤} by
    conv_rhs at this => rw [← add_zero (μ {ω | ⨅ n, (sectionSeq μ hs n).val ω ≠ ⊤})]
    rw [ENNReal.add_le_add_iff_left (by simp)] at this
    simpa using this
  have h_mono : Monotone fun n ↦ {ω | (sectionSeq μ hs n).val ω ≠ ⊤} := by
    intro n m hnm
    simp only [Set.ofPred_subset_ofPred]
    intro ω hω
    refine ne_of_lt (lt_of_le_of_lt ?_ (Ne.lt_top hω))
    exact antitone_sectionSeq hs hnm ω
  refine le_of_tendsto_of_tendsto ?_ ?_
    (.of_forall (measure_sectionSeq_add_one_ne_top_ge hs (μ := μ))) (b := atTop)
  · refine Tendsto.add ?_ ?_
    · convert tendsto_measure_iUnion_atTop h_mono
      · rfl
      simp
    · refine ENNReal.Tendsto.div_const ?_ (by simp)
      convert tendsto_measure_iInter_atTop ?_ ?_ ?_
      · rfl
      · simp only [ne_eq, iInf_eq_top, Set.mem_eq_mem, Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun ⟨hd, h_seq⟩ i ↦ ⟨hd, h_seq i⟩, fun h ↦ ⟨(h 0).1, fun i ↦ (h i).2⟩⟩
      · infer_instance
      · intro n
        simp only [Set.ofPred_and]
        refine NullMeasurableSet.inter ?_ ?_
        · exact (hs.nullMeasurable_debut (P := μ) 0 (measurableSet_singleton _)).compl
        · refine MeasurableSet.nullMeasurableSet ?_
          exact (measurableSet_singleton _).preimage (by fun_prop)
      · intro n m hnm
        simp only [ne_eq, Set.ofPred_subset_ofPred, and_imp]
        intro ω hω h_top
        refine ⟨hω, ?_⟩
        refine le_antisymm le_top ?_
        rw [← h_top]
        exact antitone_sectionSeq hs hnm ω
      · exact ⟨0, by simp⟩
  · simp only [ne_eq, iInf_eq_top, not_forall]
    convert tendsto_measure_iUnion_atTop ?_
    · rfl
    · rename_i ω
      simp only [Set.mem_eq_mem, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun ⟨n, hω⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hω⟩ ↦ ⟨n + 1, hω⟩⟩
      refine ne_of_lt (lt_of_le_of_lt ?_ (Ne.lt_top hω))
      exact antitone_sectionSeq hs (by grind) ω
    · infer_instance
    · exact fun _ _ h ↦ h_mono (by grind)

private lemma iInf_sectionSeq_ne_top_of_debut_ne_top_ae
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    ∀ᵐ ω ∂μ, debut s 0 ω ≠ ⊤ → ⨅ n, (sectionSeq μ hs n).val ω ≠ ⊤ := by
  rw [ae_iff]
  rw [← measure_inter_eq_zero hs (μ := μ)]
  congr with ω
  simp

private lemma debut_le_sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) (n : ℕ) :
    debut s 0 ω ≤ (sectionSeq μ hs n).val ω := by
  induction n with
  | zero => simp [sectionSeq]
  | succ n ih =>
    rw [sectionSeq_add_one]
    simp only [Pi.inf_apply, le_inf_iff, ih, true_and]
    refine le_trans ?_ debut_le_step
    exact debut_anti 0 Set.inter_subset_left ω

private lemma debut_ne_top_of_iInf_sectionSeq_ne_top (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (hω : ⨅ n, (sectionSeq μ hs n).val ω ≠ ⊤) :
    debut s 0 ω ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ hω.lt_top)
  simp only [le_iInf_iff]
  exact debut_le_sectionSeq hs

private lemma debut_ne_top_iff_ae (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    ∀ᵐ ω ∂μ, debut s 0 ω ≠ ⊤ ↔ ⨅ n, (sectionSeq μ hs n).val ω ≠ ⊤ := by
  filter_upwards [iInf_sectionSeq_ne_top_of_debut_ne_top_ae hs (μ := μ)] with ω hω using
    ⟨fun h_debut ↦ hω h_debut, fun h_iInf ↦ debut_ne_top_of_iInf_sectionSeq_ne_top hs h_iInf⟩

private lemma sectionSeq_mem (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    {n : ℕ} (hω : (sectionSeq μ hs n).val ω ≠ ⊤) :
    (((sectionSeq μ hs n).val ω).untopA, ω) ∈ s := by
  induction n with
  | zero => simp [sectionSeq] at hω
  | succ n ih =>
    by_cases hωn : (sectionSeq μ hs n).val ω = ⊤
    · simp only [sectionSeq_add_one, Pi.inf_apply, hωn, le_top, inf_of_le_right] at hω ⊢
      exact step_mem hω
    · rw [sectionSeq_add_one_eq_of_ne_top hs hωn]
      exact ih hωn

/-- **Measurable section theorem**: let `s` be an analytic subset of `ℝ≥0 × Ω` and `μ` an s-finite
measure. There is a measurable `τ : Ω → WithTop ℝ≥0` with graph contained in `s` where `τ ≠ ⊤`,
and such that `τ ω ≠ ⊤` for `μ`-almost every `ω` in the projection of `s`. -/
lemma IsPavingAnalytic.exists_measurable_section_left_nnreal
    (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.snd '' s ↔ τ ω ≠ ⊤ := by
  -- reduce to the finite measure `μ.toFinite`, which has the same null sets as `μ`
  rw [← ae_toFinite]
  refine ⟨fun ω ↦ ⨅ n, (sectionSeq μ.toFinite hs n).val ω, ?_, ?_, ?_⟩
  · exact Measurable.iInf fun n ↦ (sectionSeq μ.toFinite hs n).property
  · intro ω hω
    rw [← lt_top_iff_ne_top] at hω
    simp only [iInf_lt_top] at hω ⊢
    obtain ⟨n, hn⟩ := hω
    have : ⨅ n, (sectionSeq μ.toFinite hs n).val ω = (sectionSeq μ.toFinite hs n).val ω := by
      have h_eq m (hm : n ≤ m) := sectionSeq_eq_of_ne_top_of_ge hs hn.ne hm
      refine tendsto_nhds_unique (f := fun n ↦ (sectionSeq μ.toFinite hs n).val ω)
        (l := atTop) ?_ ?_
      · exact tendsto_atTop_iInf fun n m hnm ↦ antitone_sectionSeq hs hnm ω
      · refine tendsto_nhds_of_eventually_eq ?_
        simp only [eventually_atTop]
        exact ⟨n, h_eq⟩
    rw [this]
    exact sectionSeq_mem hs hn.ne
  · simpa only [← setOf_debut_zero_ne_top_eq, Set.mem_ofPred_eq] using debut_ne_top_iff_ae hs

/-- **Measurable section theorem**: let `s` be an analytic subset of `Ω × ℝ≥0` and `μ` an s-finite
measure. There is a measurable `τ : Ω → WithTop ℝ≥0` with graph contained in `s` where `τ ≠ ⊤`,
and such that `τ ω ≠ ⊤` for `μ`-almost every `ω` in the projection of `s`. -/
lemma IsPavingAnalytic.exists_measurable_section_right_nnreal
    {s : Set (Ω × ℝ≥0)} (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → (ω, (τ ω).untopA) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' s ↔ τ ω ≠ ⊤ := by
  obtain ⟨τ, hτ_meas, hτ_mem, hτ_eq⟩ :=
    hs.image_swap.exists_measurable_section_left_nnreal μ
  rw [Set.image_image] at hτ_eq
  exact ⟨τ, hτ_meas, fun ω hω ↦ by grind, hτ_eq⟩

/-- **Measurable section theorem** for a measurably analytic subset of `ℝ≥0 × Ω`. -/
lemma IsMeasurableAnalytic.exists_measurable_section_left_nnreal (hs : IsMeasurableAnalytic s)
    (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.snd '' s ↔ τ ω ≠ ⊤ :=
  hs.isPavingAnalytic.exists_measurable_section_left_nnreal μ

/-- **Measurable section theorem** for a measurably analytic subset of `Ω × ℝ≥0`. -/
lemma IsMeasurableAnalytic.exists_measurable_section_right_nnreal
    {s : Set (Ω × ℝ≥0)} (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → (ω, (τ ω).untopA) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' s ↔ τ ω ≠ ⊤ :=
  hs.isPavingAnalytic.exists_measurable_section_right_nnreal μ

/-- **Measurable section theorem** for a measurable subset of `ℝ≥0 × Ω`. -/
lemma _root_.MeasurableSet.exists_measurable_section_left_nnreal (hs : MeasurableSet s)
    (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.snd '' s ↔ τ ω ≠ ⊤ :=
  hs.isMeasurableAnalytic.exists_measurable_section_left_nnreal μ

/-- **Measurable section theorem** for a measurable subset of `Ω × ℝ≥0`. -/
lemma _root_.MeasurableSet.exists_measurable_section_right_nnreal
    {s : Set (Ω × ℝ≥0)} (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → (ω, (τ ω).untopA) ∈ s) ∧
      ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' s ↔ τ ω ≠ ⊤ :=
  hs.isMeasurableAnalytic.exists_measurable_section_right_nnreal μ

/-! ### Measurable section theorem for a standard Borel space -/

/-- A standard Borel space admits a measurable embedding into `ℝ≥0`. -/
lemma exists_measurableEmbedding_nnreal (𝓨 : Type*) [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] :
    ∃ e : 𝓨 → ℝ≥0, MeasurableEmbedding e := by
  let g : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp x, (Real.exp_pos x).le⟩
  have hg : MeasurableEmbedding g := (Real.continuous_exp.subtype_mk _).measurableEmbedding
    fun x y h ↦ Real.exp_injective (congrArg Subtype.val h)
  exact ⟨g ∘ embeddingReal 𝓨, hg.comp (measurableEmbedding_embeddingReal 𝓨)⟩

/-- **Measurable section theorem**: let `s` be an analytic subset of `𝓨 × Ω`, with `𝓨` a nonempty
standard Borel space, and let `μ` be an s-finite measure. There is a measurable `τ : Ω → 𝓨` and a
measurable set `A` such that `(τ ω, ω) ∈ s` for `ω ∈ A`, and `A` is `μ`-almost everywhere equal to
the projection of `s`. -/
theorem IsPavingAnalytic.exists_measurable_section_left {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (𝓨 × Ω)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (τ ω, ω) ∈ s) ∧
      A =ᵐ[μ] Prod.snd '' s := by
  -- embed `𝓨` in `ℝ≥0`, use the measurable section theorem for `ℝ≥0` and come back to `𝓨` with
  -- a measurable left inverse `g` of the embedding
  obtain ⟨e, he⟩ := exists_measurableEmbedding_nnreal 𝓨
  obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend measurable_id fun _ ↦ inferInstance
  obtain ⟨τ, hτ, hτ_mem, hτ_ae⟩ :=
    (hs.image_measurableEmbedding (he.prodMap .id)).exists_measurable_section_left_nnreal μ
  refine ⟨fun ω ↦ g (τ ω).untopA, {ω | τ ω ≠ ⊤}, hg.comp hτ.untopA,
    ((measurableSet_singleton ⊤).preimage hτ).compl, fun ω hω ↦ ?_, ?_⟩
  · obtain ⟨⟨y, ω'⟩, hy, h_eq⟩ := hτ_mem ω hω
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h_eq
    obtain ⟨h_eq, rfl⟩ := h_eq
    beta_reduce
    rwa [← h_eq, show g (e y) = y from congrFun hge y]
  · have h_snd : Prod.snd '' (Prod.map e id '' s) = Prod.snd '' s := by rw [Set.image_image]; rfl
    rw [h_snd] at hτ_ae
    filter_upwards [hτ_ae] with ω hω using hω.symm

/-- **Measurable section theorem**: let `s` be an analytic subset of `Ω × 𝓨`, with `𝓨` a nonempty
standard Borel space, and let `μ` be an s-finite measure. There is a measurable `τ : Ω → 𝓨` and a
measurable set `A` such that `(ω, τ ω) ∈ s` for `ω ∈ A`, and `A` is `μ`-almost everywhere equal to
the projection of `s`. -/
theorem IsPavingAnalytic.exists_measurable_section_right {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (Ω × 𝓨)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (ω, τ ω) ∈ s) ∧
      A =ᵐ[μ] Prod.fst '' s := by
  obtain ⟨τ, A, hτ, hA, hτ_mem, hA_eq⟩ := hs.image_swap.exists_measurable_section_left μ
  rw [Set.image_image] at hA_eq
  exact ⟨τ, A, hτ, hA, fun ω hω ↦ by simpa using hτ_mem ω hω, hA_eq⟩

/-- **Measurable section theorem** for a measurably analytic subset of `𝓨 × Ω`, with `𝓨` a nonempty
standard Borel space. -/
theorem IsMeasurableAnalytic.exists_measurable_section_left {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (𝓨 × Ω)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (τ ω, ω) ∈ s) ∧
      A =ᵐ[μ] Prod.snd '' s :=
  hs.isPavingAnalytic.exists_measurable_section_left μ

/-- **Measurable section theorem** for a measurably analytic subset of `Ω × 𝓨`, with `𝓨` a nonempty
standard Borel space. -/
theorem IsMeasurableAnalytic.exists_measurable_section_right {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (Ω × 𝓨)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (ω, τ ω) ∈ s) ∧
      A =ᵐ[μ] Prod.fst '' s :=
  hs.isPavingAnalytic.exists_measurable_section_right μ

/-- **Measurable section theorem** for a measurable subset of `𝓨 × Ω`, with `𝓨` a nonempty standard
Borel space. -/
theorem _root_.MeasurableSet.exists_measurable_section_left {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (𝓨 × Ω)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (τ ω, ω) ∈ s) ∧
      A =ᵐ[μ] Prod.snd '' s :=
  hs.isMeasurableAnalytic.exists_measurable_section_left μ

/-- **Measurable section theorem** for a measurable subset of `Ω × 𝓨`, with `𝓨` a nonempty standard
Borel space. -/
theorem _root_.MeasurableSet.exists_measurable_section_right {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (Ω × 𝓨)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (ω, τ ω) ∈ s) ∧
      A =ᵐ[μ] Prod.fst '' s :=
  hs.isMeasurableAnalytic.exists_measurable_section_right μ

end MeasureTheory
