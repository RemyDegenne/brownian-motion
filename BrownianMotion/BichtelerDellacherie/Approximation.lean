/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Grid
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Probability.Notation

/-!
# Approximating simple processes from the right

For a process `Z` with values in a normed space `E` and with bounded right-continuous paths, the
expectation of the elementary integral `(V ●L Z)_T` of a simple process `V` with values in the unit
ball of the dual of `E` is the limit of the expectations of the elementary integrals of such simple
processes whose intervals have their endpoints in finite grids `D n`
(`integral_integral_le_of_forall_grid`). The approximating intervals are obtained by moving the
endpoints of the intervals between consecutive endpoints of `V` to the right, to the least point of
`D n` above them (`gridCeil`). They remain disjoint, so that the approximating simple processes are
still bounded by `1`.

## Main definitions

* `SimpleProcess.ofFamily I a b c`: the simple process `∑_{i ∈ I} c i 1_{(a i, b i]}`.
* `gridCeil D t`: the least element of the finite set `D` above `t`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section OfFamily

variable {ι Ω E F G' κ : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  {B : E →L[ℝ] F →L[ℝ] G'}

namespace SimpleProcess

/-- The simple process `∑_{i ∈ I} c i 1_{(a i, b i]}`, for `𝓕 (a i)`-measurable bounded `c i`. -/
noncomputable def ofFamily (I : Finset κ) (a b : κ → ι) (hab : ∀ i ∈ I, a i ≤ b i)
    (c : κ → Ω → E) (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i))
    (hc_bdd : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C) : SimpleProcess E 𝓕 where
  valueBot := 0
  value := ∑ i ∈ I, Finsupp.single (a i, b i) (c i)
  le_of_mem_support_value p hp := by
    classical
    obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    exact hab i hi
  stronglyMeasurable_valueBot := stronglyMeasurable_const
  stronglyMeasurable_value' p _ := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hc i hi
    · exact stronglyMeasurable_const
  bounded_valueBot := ⟨0, fun _ ↦ by simp⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := hc_bdd
    refine ⟨∑ _i ∈ I, max C 0, fun p _ ω ↦ ?_⟩
    rw [Finsupp.finsetSum_apply, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [Finsupp.single_apply]
    split_ifs
    · exact (hC i hi ω).trans (le_max_left _ _)
    · simp

variable (I : Finset κ) (a b : κ → ι) (hab : ∀ i ∈ I, a i ≤ b i) (c : κ → Ω → E)
  (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i)) (hc_bdd : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C)

lemma integral_ofFamily_apply (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (ofFamily I a b hab c hc hc_bdd ●[B] X) t ω
      = ∑ i ∈ I, B (c i ω) (X (min (b i) t) ω - X (min (a i) t) ω) := by
  rw [integral, ofFamily]
  dsimp only
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]

lemma ofFamily_apply (u : ι) (ω : Ω) :
    ofFamily I a b hab c hc hc_bdd u ω
      = ∑ i ∈ I, (Set.Ioc (a i) (b i)).indicator (fun _ ↦ c i ω) u := by
  rw [apply_eq]
  simp only [ofFamily, Set.indicator, Set.mem_singleton_iff, Pi.zero_apply, ite_self, zero_add]
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ by simp) (fun _ _ _ ↦ ?_)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp)]
  · split_ifs <;> simp

lemma mem_of_mem_support_ofFamily {p : ι × ι}
    (hp : p ∈ (ofFamily I a b hab c hc hc_bdd).value.support) :
    ∃ i ∈ I, p = (a i, b i) := by
  classical
  obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
  exact ⟨i, hi, Finset.mem_singleton.1 (Finsupp.support_single_subset hp)⟩

end SimpleProcess

end OfFamily

section GridCeil

variable {ι : Type*} [LinearOrder ι] {D : Finset ι} {t T : ι}

/-- The least element of the finite set `D` larger than or equal to `t`, or `t` if there is none. -/
noncomputable def gridCeil (D : Finset ι) (t : ι) : ι :=
  if h : {u ∈ D | t ≤ u}.Nonempty then {u ∈ D | t ≤ u}.min' h else t

lemma le_gridCeil : t ≤ gridCeil D t := by
  unfold gridCeil
  split_ifs with h
  · exact (Finset.mem_filter.1 ({u ∈ D | t ≤ u}.min'_mem h)).2
  · exact le_rfl

lemma gridCeil_le {u : ι} (hu : u ∈ D) (htu : t ≤ u) : gridCeil D t ≤ u := by
  have h : {u ∈ D | t ≤ u}.Nonempty := ⟨u, Finset.mem_filter.2 ⟨hu, htu⟩⟩
  rw [gridCeil, dite_eq_left h]
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hu, htu⟩)

lemma gridCeil_mem (hT : T ∈ D) (htT : t ≤ T) : gridCeil D t ∈ D := by
  have h : {u ∈ D | t ≤ u}.Nonempty := ⟨T, Finset.mem_filter.2 ⟨hT, htT⟩⟩
  rw [gridCeil, dite_eq_left h]
  exact (Finset.mem_filter.1 ({u ∈ D | t ≤ u}.min'_mem h)).1

lemma gridCeil_le_of_le (hT : T ∈ D) (htT : t ≤ T) : gridCeil D t ≤ T := gridCeil_le hT htT

lemma monotoneOn_gridCeil (hT : T ∈ D) : MonotoneOn (gridCeil D) (Set.Iic T) := by
  intro s hs t ht hst
  exact gridCeil_le (gridCeil_mem hT ht) (hst.trans le_gridCeil)

end GridCeil

section Approximation

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : ι → Ω → E} {K C : ℝ} {D : ℕ → Finset ι} {T : ι}

/-- **Approximation of simple processes by simple processes on grids**: let `Z` be a process with
measurable values bounded by `K` and right-continuous paths, and let `D n` be finite sets of times
before `T` containing `T`, whose least elements above each `t ≤ T` converge to `t`. If the
expectations of the elementary integrals at time `T` against `Z` of the simple processes with
values in the unit ball of the dual of `E` and with endpoints in some `D n` are at most `C`, so is
the expectation of `(V ●L Z)_T` for every simple process `V` with values in that unit ball. -/
theorem integral_integral_le_of_forall_grid (hZ_meas : ∀ t, StronglyMeasurable (Z t))
    (hZ_bdd : ∀ t ω, ‖Z t ω‖ ≤ K) (hZ_rc : ∀ ω, IsRightContinuous (Z · ω))
    (hTD : ∀ n, T ∈ D n)
    (hD : ∀ t ≤ T, Tendsto (fun n ↦ gridCeil (D n) t) atTop (𝓝 t))
    (h : ∀ n, ∀ V : SimpleProcess (E →L[ℝ] ℝ) 𝓕,
      (∀ p ∈ V.value.support, p.1 ∈ D n ∧ p.2 ∈ D n) → (∀ t ω, ‖V t ω‖ ≤ 1) → P[(V ●L Z) T] ≤ C)
    (V : SimpleProcess (E →L[ℝ] ℝ) 𝓕) (hV : ∀ t ω, ‖V t ω‖ ≤ 1) :
    P[(V ●L Z) T] ≤ C := by
  classical
  -- the grid of the endpoints of the intervals of `V`
  set G : Finset ι := V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd
  have hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G := fun p hp ↦
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  -- the times stopped at `T` and moved to the right into `D n`
  set φ : ℕ → ι → ι := fun n x ↦ gridCeil (D n) (min x T)
  have hφ (n : ℕ) : Monotone (φ n) := fun x y hxy ↦
    monotoneOn_gridCeil (hTD n) (min_le_right _ _) (min_le_right _ _) (min_le_min_right T hxy)
  have hφT (n : ℕ) (x : ι) : φ n x ≤ T := gridCeil_le_of_le (hTD n) (min_le_right _ _)
  set c : ι → Ω → E →L[ℝ] ℝ := fun s ↦ if s ≤ T then V (gridNext G s) else 0
  have hc_meas (s : ι) (n : ℕ) : StronglyMeasurable[𝓕 (φ n s)] (c s) := by
    simp only [c]
    split_ifs with hsT
    · exact (V.stronglyMeasurable_apply_gridNext hG).mono
        (𝓕.mono ((min_eq_left hsT).symm.le.trans le_gridCeil))
    · exact stronglyMeasurable_const
  have hc_bdd (s : ι) (ω : Ω) : ‖c s ω‖ ≤ 1 := by
    simp only [c]
    split_ifs
    · exact hV _ ω
    · simp
  have hab (n : ℕ) (s : ι) (_ : s ∈ G) : φ n s ≤ φ n (gridNext G s) := hφ n le_gridNext
  -- the approximating simple processes
  set W : ℕ → SimpleProcess (E →L[ℝ] ℝ) 𝓕 := fun n ↦ SimpleProcess.ofFamily G (φ n)
    (fun s ↦ φ n (gridNext G s)) (hab n) c (fun s _ ↦ hc_meas s n) ⟨1, fun s _ ω ↦ hc_bdd s ω⟩
  have hW_end (n : ℕ) : ∀ p ∈ (W n).value.support, p.1 ∈ D n ∧ p.2 ∈ D n := by
    intro p hp
    obtain ⟨s, _, rfl⟩ := SimpleProcess.mem_of_mem_support_ofFamily _ _ _ _ _ _ _ hp
    exact ⟨gridCeil_mem (hTD n) (min_le_right _ _), gridCeil_mem (hTD n) (min_le_right _ _)⟩
  have hW_bdd (n : ℕ) (u : ι) (ω : Ω) : ‖W n u ω‖ ≤ 1 := by
    rw [SimpleProcess.ofFamily_apply]
    -- the intervals `(φ n s, φ n s⁺]` for `s ∈ G` are pairwise disjoint
    by_cases hex : ∃ s ∈ G, u ∈ Set.Ioc (φ n s) (φ n (gridNext G s))
    · obtain ⟨s, hs, hus⟩ := hex
      rw [Finset.sum_eq_single s (fun s' hs' hs's ↦ ?_) (fun h ↦ absurd hs h)]
      · rw [Set.indicator_of_mem hus]
        exact hc_bdd s ω
      refine Set.indicator_of_notMem (fun hus' ↦ ?_) _
      rcases lt_or_gt_of_ne hs's with hlt | hlt
      · exact absurd (hus'.2.trans (hφ n (gridNext_le hs hlt))) (not_le.2 hus.1)
      · exact absurd (hus.2.trans (hφ n (gridNext_le hs' hlt))) (not_le.2 hus'.1)
    · push Not at hex
      rw [Finset.sum_eq_zero fun s hs ↦ Set.indicator_of_notMem (hex s hs) _, norm_zero]
      exact zero_le_one
  -- the elementary integrals, as sums over the grid
  have hW_int (n : ℕ) (ω : Ω) : (W n ●L Z) T ω
      = ∑ s ∈ G, c s ω (Z (φ n (gridNext G s)) ω - Z (φ n s) ω) := by
    simp only [W, SimpleProcess.integral_ofFamily_apply, ContinuousLinearMap.id_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [min_eq_left (hφT n _), min_eq_left (hφT n _)]
  have hV_int (ω : Ω) : (V ●L Z) T ω
      = ∑ s ∈ G, c s ω (Z (min (gridNext G s) T) ω - Z (min s T) ω) := by
    simp only [V.integral_apply_eq_sum_gridNext hG, ContinuousLinearMap.id_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [c]
    split_ifs with hsT
    · rfl
    · have h1 : min s T = T := min_eq_right (not_le.1 hsT).le
      have h2 : min (gridNext G s) T = T := min_eq_right ((not_le.1 hsT).le.trans le_gridNext)
      simp [h1, h2]
  -- pointwise convergence, by right-continuity
  have h_tend (e : ι) (ω : Ω) :
      Tendsto (fun n ↦ Z (φ n e) ω) atTop (𝓝 (Z (min e T) ω)) := by
    have h1 : Tendsto (fun n ↦ φ n e) atTop (𝓝[≥] (min e T)) :=
      tendsto_nhdsWithin_iff.2 ⟨hD _ (min_le_right _ _), Eventually.of_forall fun n ↦ le_gridCeil⟩
    exact ((continuousWithinAt_Ioi_iff_Ici.1 (hZ_rc ω _)).tendsto).comp h1
  have h_lim (ω : Ω) : Tendsto (fun n ↦ (W n ●L Z) T ω) atTop (𝓝 ((V ●L Z) T ω)) := by
    simp_rw [hW_int, hV_int]
    exact tendsto_finsetSum _ fun s _ ↦
      ((c s ω).continuous.tendsto _).comp ((h_tend _ ω).sub (h_tend _ ω))
  -- dominated convergence
  have hF_meas (n : ℕ) : AEStronglyMeasurable ((W n ●L Z) T) P := by
    have : (W n ●L Z) T = fun ω ↦ ∑ s ∈ G, c s ω (Z (φ n (gridNext G s)) ω - Z (φ n s) ω) :=
      funext (hW_int n)
    rw [this]
    exact (Finset.stronglyMeasurable_fun_sum _ fun s _ ↦
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (((hc_meas s 0).mono (𝓕.le _)).prodMk ((hZ_meas _).sub (hZ_meas _)))).aestronglyMeasurable
  have h_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖(W n ●L Z) T ω‖ ≤ #G * (2 * K) := ae_of_all _ fun ω ↦ by
    rw [hW_int]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun s _ ↦ ((c s ω).le_opNorm _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc_bdd s ω)).trans ?_
    refine (norm_sub_le _ _).trans ?_
    linarith [hZ_bdd (φ n (gridNext G s)) ω, hZ_bdd (φ n s) ω]
  have h_tend_int : Tendsto (fun n ↦ P[(W n ●L Z) T]) atTop (𝓝 P[(V ●L Z) T]) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (#G : ℝ) * (2 * K)) hF_meas
      (integrable_const _) h_bound (ae_of_all _ h_lim)
  exact le_of_tendsto' h_tend_int fun n ↦ h n (W n) (hW_end n) (hW_bdd n)

end Approximation

end ProbabilityTheory
