/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.MeanVariation

/-!
# Good integrators

A process `X` is a *good integrator* for a bilinear map `B` if, at every time `t`, the elementary
integrals `(V ●[B] X)_t` of the simple processes bounded by `1` are bounded in probability: the
elementary integral is continuous from the simple processes with the uniform norm to the random
variables with the convergence in probability. For real processes, `B` is the multiplication. For
processes with values in a normed space `F`, `B` is the evaluation of the simple processes with
values in the dual of `F`.

The Bichteler–Dellacherie theorem states that the good integrators are the semimartingales. This
file contains the first step of the proof of Beiglböck and Siorpaes: for a bounded good integrator
`Y` with values in a Hilbert space and a finite grid `G`, the first time at which the integral of
the directions of the conditional increments of `Y` along `G` exceeds a large constant is a stopping
time, which is infinite with high probability and before which the mean variation of `Y` along `G`
is bounded (`exists_isStoppingTime_stoppedMeanVariation_le`, Lemma 4.1 of Beiglböck–Siorpaes).

## Main definitions

* `SimpleProcess.map L V`: the image of a simple process under a continuous linear map.
* `IsGoodIntegrator B X 𝓕 P`: the elementary integrals against `X` of the simple processes bounded
  by `1` are bounded in probability at each time.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

open scoped SimpleProcess

namespace SimpleProcess

variable {ι Ω E E' F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The image of a simple process under a continuous linear map. -/
noncomputable def map (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕) : SimpleProcess E' 𝓕 where
  valueBot ω := L (V.valueBot ω)
  value := V.value.mapRange (fun f ω ↦ L (f ω)) (by funext ω; simp)
  le_of_mem_support_value p hp := V.le_of_mem_support_value p (Finsupp.support_mapRange hp)
  stronglyMeasurable_valueBot := L.continuous.comp_stronglyMeasurable V.stronglyMeasurable_valueBot
  stronglyMeasurable_value' p _ := by
    rw [Finsupp.mapRange_apply]
    exact L.continuous.comp_stronglyMeasurable (V.stronglyMeasurable_value p)
  bounded_valueBot := by
    obtain ⟨C, hC⟩ := V.bounded_valueBot
    exact ⟨‖L‖ * C, fun ω ↦ (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _))⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := V.bounded_value
    refine ⟨‖L‖ * C, fun p hp ω ↦ ?_⟩
    rw [Finsupp.mapRange_apply]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hC p (Finsupp.support_mapRange hp) ω) (norm_nonneg _))

lemma coe_map (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕) :
    ⇑(V.map L) = fun t ω ↦ L (V t ω) := by
  ext t ω
  rw [apply_eq, apply_eq, map_add]
  simp only [map]
  rw [Finsupp.sum_mapRange_index (fun p ↦ by simp)]
  congr 1
  · by_cases h : t ∈ ({⊥} : Set ι) <;> simp [h]
  · rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : t ∈ Set.Ioc p.1 p.2 <;> simp [h]

lemma integral_map (L : E →L[ℝ] E') (B : E' →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕)
    (X : ι → Ω → F) :
    (V.map L ●[B] X) = (V ●[B.comp L] X) := by
  ext t ω
  simp only [integral, map]
  rw [Finsupp.sum_mapRange_index (by simp)]
  rfl

end SimpleProcess

section General

variable {ι Ω E F G' : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G'} {X : ι → Ω → F} {G : Finset ι} {T : ι}

/-- A process `X` is a **good integrator** for the bilinear map `B` if, at every time `t`, the
elementary integrals `(V ●[B] X)_t` of the simple processes `V` bounded by `1` are bounded in
probability. -/
def IsGoodIntegrator (B : E →L[ℝ] F →L[ℝ] G') (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : Prop :=
  ∀ t, ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
    P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ ε

lemma IsGoodIntegrator.exists_nonneg (hX : IsGoodIntegrator B X 𝓕 P) (t : ι) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
      P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ ε := by
  obtain ⟨C, hC⟩ := hX t ε hε
  exact ⟨max C 0, le_max_right _ _, fun V hV ↦ (measure_mono fun ω hω ↦
    (le_max_left C 0).trans hω).trans (hC V hV)⟩

/-- A good integrator for `B` is a good integrator for `B ∘ L`, for `L` of norm at most `1`. -/
lemma IsGoodIntegrator.comp_left {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    (hX : IsGoodIntegrator B X 𝓕 P) (L : E'' →L[ℝ] E) (hL : ‖L‖ ≤ 1) :
    IsGoodIntegrator (B.comp L) X 𝓕 P := fun t ε hε ↦ by
  obtain ⟨C, hC⟩ := hX t ε hε
  refine ⟨C, fun V hV ↦ ?_⟩
  rw [← SimpleProcess.integral_map]
  refine hC (V.map L) fun s ω ↦ ?_
  rw [SimpleProcess.coe_map]
  calc ‖L (V s ω)‖ ≤ ‖L‖ * ‖V s ω‖ := L.le_opNorm _
    _ ≤ 1 * 1 := mul_le_mul hL (hV s ω) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

omit [OrderBot ι] in
/-- The increments of a grid sum stopped at a point `u` of the grid. -/
lemma sum_gridNext_min_eq {M N : Type*} [AddCommGroup M] [AddCommMonoid N] (c : ι → M → N)
    (hc : ∀ s, c s 0 = 0) (f : ι → M) {u : ι} (hu : u ∈ G) :
    ∑ s ∈ G, c s (f (min (gridNext G s) u) - f (min s u))
      = ∑ s ∈ G with s < u, c s (f (gridNext G s) - f s) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with h
  · rw [min_eq_left (gridNext_le hu h), min_eq_left h.le]
  · have h1 : min s u = u := min_eq_right (not_lt.1 h)
    have h2 : min (gridNext G s) u = u := min_eq_right ((not_lt.1 h).trans le_gridNext)
    rw [h1, h2, sub_self, hc]

omit [OrderBot ι] in
/-- If `s*` is the largest point of `G` before the point `u` of `G`, the points of `G` before `u`
are `s*` and the points before `s*`. -/
lemma filter_lt_eq_insert {u s : ι} (hu : u ∈ G) (hs : s ∈ G) (hsu : s < u)
    (h_max : ∀ s' ∈ G, s' < u → s' ≤ s) :
    {s' ∈ G | s' < u} = insert s {s' ∈ G | s' < s} ∧ gridNext G s = u := by
  refine ⟨?_, le_antisymm (gridNext_le hu hsu) ?_⟩
  · ext s'
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hs', hs'u⟩
      rcases (h_max s' hs' hs'u).eq_or_lt with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨hs', h⟩
    · rintro (rfl | ⟨hs', h⟩)
      · exact ⟨hs, hsu⟩
      · exact ⟨hs', h.trans hsu⟩
  · by_contra h
    have h_lt : s < gridNext G s := lt_gridNext hu hsu
    exact absurd (h_max _ (gridNext_mem h_lt) (not_le.1 h)) (not_le.2 h_lt)

/-- **Maximal inequality on a grid**: if the elementary integrals at time `T` of the simple
processes bounded by `1` exceed `C` in norm with probability at most `ε`, then for every such
process `V` and every finite grid `G` containing the endpoints of its intervals, the probability
that `‖(V ●[B] X)_u‖ ≥ C` for some `u ∈ G` with `u ≤ T` is at most `ε`. -/
theorem measure_exists_le_norm_integral_le (hX : StronglyAdapted 𝓕 X) {C : ℝ} {ε : ℝ≥0∞}
    (hX_good : ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
      P {ω | C ≤ ‖(V ●[B] X) T ω‖} ≤ ε)
    (V : SimpleProcess E 𝓕) (hV : ∀ s ω, ‖V s ω‖ ≤ 1)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) :
    P {ω | ∃ u ∈ G, u ≤ T ∧ C ≤ ‖(V ●[B] X) u ω‖} ≤ ε := by
  classical
  set S : ι → Ω → G' := fun u ω ↦ (V ●[B] X) u ω
  have hS_adapted : StronglyAdapted 𝓕 S := SimpleProcess.stronglyAdapted_integral hX V
  -- the first point of the grid before `T` at which `‖S‖` exceeds `C`
  set ρ : Ω → WithTop ι := fun ω ↦
    if h : ({u ∈ G | u ≤ T ∧ C ≤ ‖S u ω‖}).Nonempty
    then (({u ∈ G | u ≤ T ∧ C ≤ ‖S u ω‖}).min' h : WithTop ι) else ⊤
  have hρ_le_iff (ω : Ω) (t : ι) : ρ ω ≤ t ↔ ∃ u ∈ G, u ≤ t ∧ u ≤ T ∧ C ≤ ‖S u ω‖ := by
    simp only [ρ]
    split_ifs with h
    · rw [WithTop.coe_le_coe]
      constructor
      · intro ht
        have hmem := Finset.mem_filter.1 (({u ∈ G | u ≤ T ∧ C ≤ ‖S u ω‖}).min'_mem h)
        exact ⟨_, hmem.1, ht, hmem.2⟩
      · rintro ⟨u, hu, hut, hC⟩
        exact (Finset.min'_le _ u (Finset.mem_filter.2 ⟨hu, hC⟩)).trans hut
    · simp only [top_le_iff, WithTop.coe_ne_top, false_iff, not_exists, not_and]
      exact fun u hu _ huT hCu ↦ h ⟨u, Finset.mem_filter.2 ⟨hu, huT, hCu⟩⟩
  have hρ : IsStoppingTime 𝓕 ρ := by
    intro t
    have h_eq : {ω | ρ ω ≤ t} = ⋃ u ∈ {u ∈ G | u ≤ t}, {ω | u ≤ T ∧ C ≤ ‖S u ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hρ_le_iff, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨u, hu, hut, h⟩
        exact ⟨u, ⟨hu, hut⟩, h⟩
      · rintro ⟨u, ⟨hu, hut⟩, h⟩
        exact ⟨u, hu, hut, h⟩
    rw [h_eq]
    refine Finset.measurableSet_biUnion _ fun u hu ↦ ?_
    by_cases huT : u ≤ T
    · simp only [huT, true_and]
      exact 𝓕.mono (Finset.mem_filter.1 hu).2 _
        (measurableSet_le measurable_const (hS_adapted u).norm.measurable)
    · simp only [huT, false_and, Set.ofPred_false, MeasurableSet.empty]
  have hρ_mem (ω : Ω) (u : ι) (h : ρ ω = u) : u ∈ G ∧ u ≤ T ∧ C ≤ ‖S u ω‖ := by
    simp only [ρ] at h
    split_ifs at h with hne
    · rw [WithTop.coe_inj] at h
      exact h ▸ Finset.mem_filter.1 (({u ∈ G | u ≤ T ∧ C ≤ ‖S u ω‖}).min'_mem hne)
    · exact absurd h WithTop.top_ne_coe
  -- `V` stopped at `ρ`, as a simple process on the grid
  have hW_meas (s : ι) : StronglyMeasurable[𝓕 s]
      (fun ω ↦ {ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω • V (gridNext G s) ω) :=
    stronglyMeasurable_indicator_one_smul (hρ.measurableSet_gt _)
      (V.stronglyMeasurable_apply_gridNext hG)
  have hW_bdd (s : ι) (ω : Ω) :
      ‖{ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω • V (gridNext G s) ω‖ ≤ 1 :=
    norm_indicator_one_smul_le (hV _ ω) ω
  set W := SimpleProcess.ofGrid G
    (fun s ω ↦ {ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω • V (gridNext G s) ω)
    (fun s _ ↦ hW_meas s) ⟨1, fun s _ ω ↦ hW_bdd s ω⟩
  have hW_eq (ω : Ω) (u : ι) (hu : u ∈ G) (huT : u ≤ T) (hρu : ρ ω = u) :
      (W ●[B] X) T ω = S u ω := by
    simp only [W, S, SimpleProcess.integral_ofGrid_apply, V.integral_apply_eq_sum_gridNext hG]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsu : s < u
    · have h1 : gridNext G s ≤ u := gridNext_le hu hsu
      rw [Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ι) < ρ ω} by
        rw [Set.mem_ofPred_eq, hρu]; exact WithTop.coe_lt_coe.2 hsu), Pi.one_apply, one_smul,
        min_eq_left (h1.trans huT), min_eq_left (hsu.le.trans huT), min_eq_left h1,
        min_eq_left hsu.le]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ι) < ρ ω} by
        rw [Set.mem_ofPred_eq, hρu, WithTop.coe_lt_coe]; exact hsu), zero_smul, map_zero,
        zero_apply, min_eq_right (not_lt.1 hsu),
        min_eq_right ((not_lt.1 hsu).trans le_gridNext), sub_self, map_zero]
  refine le_trans (measure_mono ?_) (hX_good W fun t ω ↦ SimpleProcess.norm_ofGrid_apply_le _ _ _
    zero_le_one (fun s _ ω ↦ hW_bdd s ω) t ω)
  rintro ω ⟨u, hu, huT, hCu⟩
  have h_ne : ρ ω ≠ ⊤ := fun h ↦ by
    have := (hρ_le_iff ω u).2 ⟨u, hu, le_rfl, huT, hCu⟩
    rw [h] at this
    exact absurd this (by simp)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 h_ne
  obtain ⟨hvG, hvT, hCv⟩ := hρ_mem ω v hv.symm
  change C ≤ ‖(W ●[B] X) T ω‖
  rw [hW_eq ω v hvG hvT hv.symm]
  exact hCv

end General

section Hilbert

variable {ι Ω H : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Y : ι → Ω → H} {K : ℝ} {G : Finset ι} {T : ι}

/-- **Lemma 4.1 of Beiglböck–Siorpaes**: let `Y` be an adapted process with values in a Hilbert
space, bounded by `K`, whose elementary integrals at time `T` of the simple processes with values
in the unit ball of the dual exceed `C₀` in norm with probability at most `ε`. For every finite grid
`G ⊆ Iic T` containing `T`, there is a stopping time `ρ`, finite with probability at most `ε`,
before which the mean variation of `Y` along `G` is at most `(C₀ + 2K) P(Ω)`. -/
theorem exists_isStoppingTime_stoppedMeanVariation_le (hY : StronglyAdapted 𝓕 Y)
    (hY_bdd : ∀ t ω, ‖Y t ω‖ ≤ K) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {ε : ℝ≥0∞}
    (hY_good : ∀ V : SimpleProcess (H →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
      P {ω | C₀ ≤ ‖(V ●L Y) T ω‖} ≤ ε)
    (hGT : ∀ s ∈ G, s ≤ T) (hTG : T ∈ G) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≠ ⊤} ≤ ε ∧
      stoppedMeanVariation Y 𝓕 P G ρ ≤ (C₀ + 2 * K) * P.real Set.univ := by
  have hY_int (t : ι) : Integrable (Y t) P :=
    Integrable.of_bound ((hY t).mono (𝓕.le t)).aestronglyMeasurable K (ae_of_all _ (hY_bdd t))
  -- the partial sums of the integral of the direction process along the grid
  have hTop : IsStoppingTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ι)) := by simp [IsStoppingTime]
  set D := condIncrDirProcess Y 𝓕 P G hTop
  set S : ι → Ω → ℝ := fun u ω ↦ (D ●L Y) u ω
  have hS_adapted : StronglyAdapted 𝓕 S := SimpleProcess.stronglyAdapted_integral hY D
  have hS_eq (u : ι) (hu : u ∈ G) (ω : Ω) :
      S u ω = ∑ s ∈ G with s < u, condIncrDir Y 𝓕 P G s ω (Y (gridNext G s) ω - Y s ω) := by
    simp only [S, D, condIncrDirProcess, SimpleProcess.integral_ofGrid_apply,
      ContinuousLinearMap.id_apply, WithTop.coe_lt_top, Set.ofPred_true,
      Set.indicator_univ, Pi.one_apply, one_smul]
    exact sum_gridNext_min_eq (fun s x ↦ condIncrDir Y 𝓕 P G s ω x) (fun s ↦ map_zero _)
      (fun t ↦ Y t ω) hu
  -- the first point of the grid at which the partial sum exceeds `C₀`
  classical
  set ρ : Ω → WithTop ι := fun ω ↦
    if h : ({u ∈ G | C₀ ≤ S u ω}).Nonempty then (({u ∈ G | C₀ ≤ S u ω}).min' h : WithTop ι)
    else ⊤
  have hρ_le_iff (ω : Ω) (t : ι) : ρ ω ≤ t ↔ ∃ u ∈ G, u ≤ t ∧ C₀ ≤ S u ω := by
    simp only [ρ]
    split_ifs with h
    · rw [WithTop.coe_le_coe]
      constructor
      · intro ht
        have hmem := Finset.mem_filter.1 (({u ∈ G | C₀ ≤ S u ω}).min'_mem h)
        exact ⟨_, hmem.1, ht, hmem.2⟩
      · rintro ⟨u, hu, hut, hCu⟩
        exact (Finset.min'_le _ u (Finset.mem_filter.2 ⟨hu, hCu⟩)).trans hut
    · simp only [top_le_iff, WithTop.coe_ne_top, false_iff, not_exists, not_and]
      exact fun u hu _ hCu ↦ h ⟨u, Finset.mem_filter.2 ⟨hu, hCu⟩⟩
  have hρ : IsStoppingTime 𝓕 ρ := by
    intro t
    have h_eq : {ω | ρ ω ≤ t} = ⋃ u ∈ {u ∈ G | u ≤ t}, {ω | C₀ ≤ S u ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hρ_le_iff, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨u, hu, hut, hC⟩
        exact ⟨u, ⟨hu, hut⟩, hC⟩
      · rintro ⟨u, ⟨hu, hut⟩, hC⟩
        exact ⟨u, hu, hut, hC⟩
    rw [h_eq]
    refine Finset.measurableSet_biUnion _ fun u hu ↦ ?_
    exact 𝓕.mono (Finset.mem_filter.1 hu).2 _
      (measurableSet_le measurable_const (hS_adapted u).measurable)
  -- the direction process stopped at `ρ`
  set D' := condIncrDirProcess Y 𝓕 P G hρ
  have hD'_eq (ω : Ω) : (D' ●L Y) T ω = ∑ s ∈ G.filter (fun s : ι ↦ (s : WithTop ι) < ρ ω),
      condIncrDir Y 𝓕 P G s ω (Y (gridNext G s) ω - Y s ω) := by
    rw [integral_condIncrDirProcess_apply hρ hGT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (s : WithTop ι) < ρ ω
    · simp [h]
    · simp [h]
  -- before `ρ`, the integral of `D'` is the partial sum at `ρ`
  have hD'_S (ω : Ω) (u : ι) (hu : u ∈ G) (hρu : ρ ω = u) : (D' ●L Y) T ω = S u ω := by
    rw [hD'_eq, hS_eq u hu, hρu]
    simp_rw [WithTop.coe_lt_coe]
  have hD'_top (ω : Ω) (hρω : ρ ω = ⊤) : (D' ●L Y) T ω = S T ω := by
    rw [hD'_eq, hS_eq T hTG, hρω]
    simp only [WithTop.coe_lt_top]
    rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial)]
    refine (Finset.sum_filter_of_ne fun s hs h ↦ ?_).symm
    refine lt_of_le_of_ne (hGT s hs) fun hsT ↦ h ?_
    rw [hsT, gridNext_eq_self hGT, sub_self, map_zero]
  have hρ_mem (ω : Ω) (u : ι) (h : ρ ω = u) : u ∈ G ∧ C₀ ≤ S u ω := by
    simp only [ρ] at h
    split_ifs at h with hne
    · rw [WithTop.coe_inj] at h
      exact h ▸ Finset.mem_filter.1 (({u ∈ G | C₀ ≤ S u ω}).min'_mem hne)
    · exact absurd h WithTop.top_ne_coe
  have hρ_lt (ω : Ω) (s : ι) (hs : s ∈ G) (h : (s : WithTop ι) < ρ ω) : S s ω < C₀ := by
    by_contra h'
    exact absurd ((hρ_le_iff ω s).2 ⟨s, hs, le_rfl, not_lt.1 h'⟩) (not_le.2 h)
  have hD'_int : Integrable ((D' ●L Y) T) P := by
    have : (D' ●L Y) T = fun ω ↦ ∑ s ∈ G, ({ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω
        • condIncrDir Y 𝓕 P G s ω) (Y (gridNext G s) ω - Y s ω) := by
      ext ω
      rw [integral_condIncrDirProcess_apply hρ hGT]
      simp [smul_apply, smul_eq_mul]
    rw [this]
    exact integrable_finsetSum _ fun s _ ↦ integrable_apply_of_norm_le_one
      ((stronglyMeasurable_indicator_one_smul (hρ.measurableSet_gt _)
        stronglyMeasurable_condIncrDir).mono (𝓕.le s))
      (fun ω ↦ norm_indicator_one_smul_le (norm_condIncrDir_le ω) ω) ((hY_int _).sub (hY_int s))
  have h_le (ω : Ω) : (D' ●L Y) T ω ≤ C₀ + 2 * K := by
    have hK : 0 ≤ K := (norm_nonneg _).trans (hY_bdd ⊥ ω)
    by_cases hρω : ρ ω = ⊤
    · rw [hD'_top ω hρω]
      exact (hρ_lt ω T hTG (by rw [hρω]; exact WithTop.coe_lt_top T)).le.trans (by linarith)
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hρω
    rw [hD'_S ω u (hρ_mem ω u hu.symm).1 hu.symm, hS_eq u (hρ_mem ω u hu.symm).1]
    by_cases h_ex : ({s ∈ G | s < u}).Nonempty
    · set s₀ := ({s ∈ G | s < u}).max' h_ex
      have hs₀ := Finset.mem_filter.1 (({s ∈ G | s < u}).max'_mem h_ex)
      obtain ⟨h_filter, h_next⟩ := filter_lt_eq_insert (hρ_mem ω u hu.symm).1 hs₀.1 hs₀.2
        (fun s' hs' hs'u ↦ Finset.le_max' _ s' (Finset.mem_filter.2 ⟨hs', hs'u⟩))
      have hs₀_not : s₀ ∉ {s' ∈ G | s' < s₀} := by simp
      rw [h_filter, Finset.sum_insert hs₀_not, h_next, ← hS_eq s₀ hs₀.1]
      have h1 : S s₀ ω < C₀ := hρ_lt ω s₀ hs₀.1 (by rw [← hu]; exact WithTop.coe_lt_coe.2 hs₀.2)
      have h2 : condIncrDir Y 𝓕 P G s₀ ω (Y u ω - Y s₀ ω) ≤ 2 * K := by
        refine (Real.le_norm_self _).trans (((condIncrDir Y 𝓕 P G s₀ ω).le_opNorm _).trans ?_)
        refine (mul_le_of_le_one_left (norm_nonneg _) (norm_condIncrDir_le ω)).trans ?_
        refine (norm_sub_le _ _).trans ?_
        linarith [hY_bdd u ω, hY_bdd s₀ ω]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 h_ex, Finset.sum_empty]
      linarith
  refine ⟨ρ, hρ, ?_, ?_⟩
  · refine le_trans (measure_mono ?_) (hY_good D' (norm_condIncrDirProcess_apply_le hρ))
    intro ω (hω : ρ ω ≠ ⊤)
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hω
    change C₀ ≤ ‖(D' ●L Y) T ω‖
    rw [hD'_S ω u (hρ_mem ω u hu.symm).1 hu.symm]
    exact (hρ_mem ω u hu.symm).2.trans (Real.le_norm_self _)
  · rw [← integral_integral_condIncrDirProcess hY_int hρ hGT]
    calc P[(D' ●L Y) T] ≤ ∫ _, C₀ + 2 * K ∂P := integral_mono hD'_int (integrable_const _) h_le
      _ = (C₀ + 2 * K) * P.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

end Hilbert

end ProbabilityTheory
