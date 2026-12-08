/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.GeneralTheory.LeftSigmaAlgebra

/-!
# Accessible and totally inaccessible stopping times

A stopping time is accessible if its graph is contained in the union of the graphs of countably
many predictable times, and totally inaccessible if it meets the graph of every predictable time
on a null set (`IsAccessibleTime` and `IsTotallyInaccessibleTime`, defined in
`BrownianMotion.StochasticIntegral.PredictableTime`, together with the existence of the
decomposition of a stopping time into an accessible part and a totally inaccessible part).

We prove that the graphs of countably many predictable times can be made pairwise disjoint without
changing their union, and that the decomposition of a stopping time into an accessible and a
totally inaccessible part is unique up to a null set.

## Main statements

* `MeasureTheory.exists_isPredictableTime_pairwise_disjoint_stochGraph`: a sequence of predictable
  times can be replaced by a sequence of predictable times with pairwise disjoint graphs and the
  same union of graphs.
* `MeasureTheory.IsAccessibleTime.exists_pairwise_disjoint`: the graph of an accessible time is
  contained in the union of the pairwise disjoint graphs of a sequence of predictable times.
* `MeasureTheory.IsTotallyInaccessibleTime.measure_snd_image_inter_eq_zero`: the graph of a totally
  inaccessible time meets the graph of an accessible time on an evanescent set.
* `MeasureTheory.IsTotallyInaccessibleTime.of_stochGraph_subset`: a stopping time whose graph is
  contained in the graph of a totally inaccessible time is totally inaccessible.
* `MeasureTheory.measure_symmDiff_inter_eq_zero_of_isAccessibleTime`: uniqueness of the
  decomposition of a stopping time into accessible and totally inaccessible parts.

## References

* [M. Métivier, *Semimartingales: a course on stochastic processes*][metivier1982]
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open Filter Set ProbabilityTheory
open scoped symmDiff

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {τ σ : Ω → WithTop ι} {P : Measure Ω}

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- For a predictable time `σ` and a random time `τ`, `{σ = τ} ∈ 𝓕_{τ-}`. -/
lemma IsPredictableTime.measurableSet_leftMeasurableSpace_eq (hσ : IsPredictableTime 𝓕 σ) :
    MeasurableSet[leftMeasurableSpace 𝓕 τ] {ω | σ ω = τ ω} := by
  have : {ω | σ ω = τ ω} = {ω | σ ω ≤ τ ω} \ {ω | σ ω < τ ω} := by
    ext ω
    simp [le_antisymm_iff, not_lt]
  rw [this]
  exact hσ.measurableSet_leftMeasurableSpace_le.diff
    hσ.isStoppingTime.measurableSet_leftMeasurableSpace_lt

/-- A sequence of predictable times can be replaced by a sequence of predictable times with
pairwise disjoint graphs and the same union of graphs: the `n`-th time is restricted to the event
where it differs from all the previous ones. -/
lemma exists_isPredictableTime_pairwise_disjoint_stochGraph {σ : ℕ → Ω → WithTop ι}
    (hσ : ∀ n, IsPredictableTime 𝓕 (σ n)) :
    ∃ σ' : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ' n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (σ' n)) (stochGraph (σ' m))) ∧
      ⋃ n, stochGraph (σ' n) = ⋃ n, stochGraph (σ n) := by
  classical
  let A : ℕ → Set Ω := fun n ↦ ⋂ m ∈ Iio n, {ω | σ m ω = σ n ω}ᶜ
  have hA n : MeasurableSet[leftMeasurableSpace 𝓕 (σ n)] (A n) :=
    .biInter (to_countable _) fun m _ ↦ (hσ m).measurableSet_leftMeasurableSpace_eq.compl
  have h_mem {n : ℕ} {ω : Ω} {t : ι} (h : (A n).piecewise (σ n) (fun _ ↦ ⊤) ω = t) :
      ω ∈ A n ∧ σ n ω = t := by
    by_cases hω : ω ∈ A n
    · rw [piecewise_eq_of_mem _ _ _ hω] at h
      exact ⟨hω, h⟩
    · rw [piecewise_eq_of_notMem _ _ _ hω] at h
      exact absurd h WithTop.top_ne_coe
  refine ⟨fun n ↦ (A n).piecewise (σ n) (fun _ ↦ ⊤), fun n ↦ (hσ n).piecewise_top (hA n), ?_, ?_⟩
  · intro n m hnm
    refine disjoint_left.2 fun ⟨t, ω⟩ hn hm ↦ ?_
    rw [mem_stochGraph] at hn hm
    obtain ⟨hAn, hn⟩ := h_mem hn.symm
    obtain ⟨hAm, hm⟩ := h_mem hm.symm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact (mem_iInter₂.1 hAm n h) (hn.trans hm.symm)
    · exact (mem_iInter₂.1 hAn m h) (hm.trans hn.symm)
  · ext ⟨t, ω⟩
    simp only [mem_iUnion, mem_stochGraph]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, (h_mem hn.symm).2.symm⟩, fun h ↦ ?_⟩
    let n := Nat.find h
    have hn : (t : WithTop ι) = σ n ω := Nat.find_spec h
    have hAn : ω ∈ A n := by
      refine mem_iInter₂.2 fun m hm h_eq ↦ ?_
      exact Nat.find_min h hm (h_eq.trans hn.symm).symm
    exact ⟨n, by rw [piecewise_eq_of_mem _ _ _ hAn, hn]⟩

/-- The graph of an accessible time is contained in the union of the pairwise disjoint graphs of
a sequence of predictable times. -/
lemma IsAccessibleTime.exists_pairwise_disjoint (hτ : IsAccessibleTime 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsPredictableTime 𝓕 (σ n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (σ n)) (stochGraph (σ m))) ∧
      stochGraph τ ⊆ ⋃ n, stochGraph (σ n) := by
  obtain ⟨σ, hσ, hτσ⟩ := hτ.stochIco_subset
  obtain ⟨σ', hσ', h_disj, h_eq⟩ := exists_isPredictableTime_pairwise_disjoint_stochGraph hσ
  exact ⟨σ', hσ', h_disj, h_eq ▸ hτσ⟩

end LinearOrder

section TotallyInaccessible

variable [Preorder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

/-- A predictable time is accessible. -/
lemma IsPredictableTime.isAccessibleTime (hτ : IsPredictableTime 𝓕 τ) :
    IsAccessibleTime 𝓕 τ :=
  ⟨hτ.isStoppingTime, fun _ ↦ τ, fun _ ↦ hτ, subset_iUnion (fun _ : ℕ ↦ stochGraph τ) 0⟩


/-- The graph of a totally inaccessible time meets the graph of a predictable time on an evanescent
set. -/
lemma IsTotallyInaccessibleTime.measure_snd_image_inter_stochGraph_eq_zero
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsPredictableTime 𝓕 σ) :
    P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  rw [snd_image_stochGraph_inter_stochGraph]
  refine measure_mono_null (fun ω hω ↦ ?_) (hτ.measure_eq_lt_top_eq_zero σ hσ)
  exact ⟨hω.1, WithTop.lt_top_iff_ne_top.2 hω.2⟩

/-- The graph of a totally inaccessible time meets the graph of an accessible time on an
evanescent set. -/
lemma IsTotallyInaccessibleTime.measure_snd_image_inter_eq_zero
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsAccessibleTime 𝓕 σ) :
    P (Prod.snd '' (stochGraph τ ∩ stochGraph σ)) = 0 := by
  obtain ⟨ρ, hρ, hσρ⟩ := hσ.stochIco_subset
  refine measure_mono_null ?_ (measure_iUnion_null fun n ↦
    hτ.measure_snd_image_inter_stochGraph_eq_zero (hρ n))
  rintro - ⟨p, ⟨hpτ, hpσ⟩, rfl⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hσρ hpσ)
  exact mem_iUnion.2 ⟨n, p, ⟨hpτ, hn⟩, rfl⟩

/-- A stopping time which is both accessible and totally inaccessible is almost surely infinite. -/
lemma IsTotallyInaccessibleTime.measure_ne_top_eq_zero_of_isAccessibleTime
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hτ' : IsAccessibleTime 𝓕 τ) :
    P {ω | τ ω ≠ ⊤} = 0 := by
  have h := hτ.measure_snd_image_inter_eq_zero hτ'
  rw [snd_image_stochGraph_inter_stochGraph] at h
  simpa using h

/-- A stopping time whose graph is contained in the graph of a totally inaccessible time is totally
inaccessible. -/
lemma IsTotallyInaccessibleTime.of_stochGraph_subset
    (hτ : IsTotallyInaccessibleTime 𝓕 τ P) (hσ : IsStoppingTime 𝓕 σ)
    (h : stochGraph σ ⊆ stochGraph τ) :
    IsTotallyInaccessibleTime 𝓕 σ P := by
  refine ⟨hσ, fun π hπ ↦ measure_mono_null (fun ω hω ↦ ?_) (hτ.measure_eq_lt_top_eq_zero π hπ)⟩
  obtain ⟨h_eq, h_lt⟩ := hω
  refine ⟨?_, h_lt⟩
  rw [← h_eq] at h_lt ⊢
  lift σ ω to ι using h_lt.ne with t ht
  exact (h (show (t, ω) ∈ stochGraph σ from ht)).symm

open scoped Classical in
/-- **Uniqueness of the decomposition** of a stopping time into an accessible part and a totally
inaccessible part: if `τ_A` and `τ_B` are accessible and `τ_Aᶜ` and `τ_Bᶜ` are totally inaccessible,
then `A` and `B` coincide almost surely on `{τ < ∞}`. Here `τ_A` is equal to `τ` on `A` and to `∞`
elsewhere. -/
lemma measure_symmDiff_inter_eq_zero_of_isAccessibleTime {A B : Set Ω}
    (hA : IsAccessibleTime 𝓕 (A.piecewise τ fun _ ↦ ⊤))
    (hAc : IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ fun _ ↦ ⊤) P)
    (hB : IsAccessibleTime 𝓕 (B.piecewise τ fun _ ↦ ⊤))
    (hBc : IsTotallyInaccessibleTime 𝓕 (Bᶜ.piecewise τ fun _ ↦ ⊤) P) :
    P ((A ∆ B) ∩ {ω | τ ω ≠ ⊤}) = 0 := by
  -- `A \ B` is contained in the projection of the intersection of the graphs of `τ_A` and `τ_Bᶜ`
  have h_sub (A B : Set Ω) : (A \ B) ∩ {ω | τ ω ≠ ⊤} ⊆
      Prod.snd '' (stochGraph (Bᶜ.piecewise τ fun _ ↦ ⊤) ∩
        stochGraph (A.piecewise τ fun _ ↦ ⊤)) := by
    rintro ω ⟨⟨hωA, hωB⟩, hω⟩
    rw [snd_image_stochGraph_inter_stochGraph, mem_ofPred_eq, piecewise_eq_of_mem _ _ _ hωA,
      piecewise_eq_of_mem _ _ _ (show ω ∈ Bᶜ from hωB)]
    exact ⟨rfl, hω⟩
  rw [symmDiff_def, union_inter_distrib_right]
  refine measure_union_null ?_ ?_
  · exact measure_mono_null (h_sub A B) (hBc.measure_snd_image_inter_eq_zero hA)
  · exact measure_mono_null (h_sub B A) (hAc.measure_snd_image_inter_eq_zero hB)

end TotallyInaccessible

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

example {𝓕 : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsAccessibleTime 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ℕ, (∀ n, IsPredictableTime 𝓕 (σ n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (σ n)) (stochGraph (σ m))) ∧
      stochGraph τ ⊆ ⋃ n, stochGraph (σ n) :=
  hτ.exists_pairwise_disjoint

example {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsAccessibleTime 𝓕 τ) :
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 (σ n)) ∧
      Pairwise (fun n m ↦ Disjoint (stochGraph (σ n)) (stochGraph (σ m))) ∧
      stochGraph τ ⊆ ⋃ n, stochGraph (σ n) :=
  hτ.exists_pairwise_disjoint

open scoped Classical in
example {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∃ A, MeasurableSet[hτ.measurableSpace] A ∧ A ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 (A.piecewise τ (fun _ ↦ ⊤)) ∧
      IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ (fun _ ↦ ⊤)) P :=
  hτ.exists_isAccessibleTime_isTotallyInaccessibleTime

open scoped Classical in
example {𝓕 : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∃ A, MeasurableSet[hτ.measurableSpace] A ∧ A ⊆ {ω | τ ω < ⊤} ∧
      IsAccessibleTime 𝓕 (A.piecewise τ (fun _ ↦ ⊤)) ∧
      IsTotallyInaccessibleTime 𝓕 (Aᶜ.piecewise τ (fun _ ↦ ⊤)) P :=
  hτ.exists_isAccessibleTime_isTotallyInaccessibleTime

end Examples

end MeasureTheory
