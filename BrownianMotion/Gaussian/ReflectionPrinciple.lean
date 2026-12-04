/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The reflection principle for Brownian motion

The reflection principle `P(∃ s ≤ t, a ≤ B_s) = 2 * P(a ≤ B_t)` for a Brownian motion `B`.
The proof does not use the strong Markov property. It reflects the increment after the first
passage of `a` on a finite grid, where the first passage time is a discrete stopping time, and
passes to the limit along the grids `k * (t / m)` by continuity of the paths.

## Main statements

* `ProbabilityTheory.gaussianReal_Iio_neg_eq_Ioi`: symmetry of the centered Gaussian law
* `ProbabilityTheory.IsFilteredPreBrownian.measure_inter_lt_neg_eq`: reflecting an increment
  of a filtered Brownian motion on a set that is measurable at the start of the increment
* `ProbabilityTheory.IsFilteredPreBrownian.measure_exists_le_two_mul`: the reflection
  inequality on a finite grid
* `ProbabilityTheory.IsFilteredPreBrownian.measure_exists_le_eq_two_mul`: the reflection
  principle for continuous filtered Brownian motion
* `ProbabilityTheory.IsBrownianReal.reflection_principle`: the reflection principle
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The centered Gaussian law is symmetric: `N(0, v)(-∞, -c) = N(0, v)(c, ∞)`. -/
lemma gaussianReal_Iio_neg_eq_Ioi (v : ℝ≥0) (c : ℝ) :
    gaussianReal 0 v (Set.Iio (-c)) = gaussianReal 0 v (Set.Ioi c) := by
  simpa [Measure.map_apply measurable_neg measurableSet_Ioi] using
    congr($(gaussianReal_map_neg (μ := 0) (v := v)) (Set.Ioi c))

/-- A filtered Brownian motion is measurable at each time. -/
lemma IsFilteredPreBrownian.measurable_eval (hX : IsFilteredPreBrownian X 𝓕 P) (t : ℝ≥0) :
    Measurable (X t) :=
  ((hX.stronglyAdapted t).mono (𝓕.le t)).measurable

/-- For `F ∈ 𝓕_s`, reflecting the increment `X_t - X_s` leaves the measure `P (F ∩ ·)`
unchanged. -/
lemma IsFilteredPreBrownian.measure_inter_lt_neg_eq (hX : IsFilteredPreBrownian X 𝓕 P) {s t : ℝ≥0}
    (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) (c : ℝ) :
    P (F ∩ {ω | X t ω - X s ω < -c}) = P (F ∩ {ω | c < X t ω - X s ω}) := by
  have key {S : Set ℝ} (hS : MeasurableSet S) : P (F ∩ (X t - X s) ⁻¹' S) =
      gaussianReal 0 (nndist (t : ℝ) s) S * P F := by
    rw [Set.inter_comm, (Indep_iff _ _ _).1 (hX.indep s t hst) _ _ ⟨S, hS, rfl⟩ hF]
    exact congrArg (· * P F) ((hX.hasLaw_sub t s).measure_eq (p := (· ∈ S)) hS)
  exact (key (S := Set.Iio (-c)) measurableSet_Iio).trans <|
    (congrArg (· * P F) (gaussianReal_Iio_neg_eq_Ioi _ c)).trans
      (key (S := Set.Ioi c) measurableSet_Ioi).symm

section Grid

variable {τ : ℕ → ℝ≥0} {a δ : ℝ}

/-- The first-passage event on the grid `τ`: `k` is the first index with `X (τ k) ≥ a`. -/
private def firstHit (X : ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (a : ℝ) (k : ℕ) : Set Ω :=
  (⋂ j < k, X (τ j) ⁻¹' Set.Iio a) ∩ X (τ k) ⁻¹' Set.Ici a

private lemma mem_firstHit {k : ℕ} {ω : Ω} :
    ω ∈ firstHit X τ a k ↔ (∀ j < k, X (τ j) ω < a) ∧ a ≤ X (τ k) ω := by
  simp [firstHit]

private lemma measurableSet_firstHit (hX : StronglyAdapted 𝓕 X) (hτ : Monotone τ)
    (a : ℝ) (k : ℕ) : MeasurableSet[𝓕 (τ k)] (firstHit X τ a k) :=
  (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
    ((hX (τ j)).mono (𝓕.mono (hτ hj.le))).measurable measurableSet_Iio).inter
    ((hX (τ k)).measurable measurableSet_Ici)

private lemma exists_firstHit {n : ℕ} {ω : Ω} (h : ∃ k ≤ n, a ≤ X (τ k) ω) :
    ∃ k ≤ n, ω ∈ firstHit X τ a k := by
  classical
  obtain ⟨k₀, hk₀, h₀⟩ := h
  have hex : ∃ k, a ≤ X (τ k) ω := ⟨k₀, h₀⟩
  exact ⟨Nat.find hex, (Nat.find_min' hex h₀).trans hk₀,
    mem_firstHit.2 ⟨fun j hj ↦ not_le.1 (Nat.find_min hex hj), Nat.find_spec hex⟩⟩

private lemma disjoint_firstHit {k l : ℕ} (hkl : k < l) :
    Disjoint (firstHit X τ a k) (firstHit X τ a l) :=
  Set.disjoint_left.2 fun _ hk hl ↦
    absurd (mem_firstHit.1 hk).2 (not_le.2 ((mem_firstHit.1 hl).1 k hkl))

/-- Reflecting the increments after the first passage times on a grid. If `W k ⊆ firstHit k` is
measurable at time `τ k`, the pieces of `W k` on which `X (τ n) - X (τ k)` is below `-c`, and the
pieces on which it is above `c`, have unions of the same measure. -/
private lemma measure_biUnion_inter_lt_neg_eq (hX : IsFilteredPreBrownian X 𝓕 P)
    (hτ : Monotone τ) {W : ℕ → Set Ω} (hW : ∀ k, MeasurableSet[𝓕 (τ k)] (W k))
    (hWE : ∀ k, W k ⊆ firstHit X τ a k) (n : ℕ) (c : ℝ) :
    P (⋃ k ≤ n, W k ∩ {ω | X (τ n) ω - X (τ k) ω < -c}) =
      P (⋃ k ≤ n, W k ∩ {ω | c < X (τ n) ω - X (τ k) ω}) := by
  have hm (t) := hX.measurable_eval t
  have key {A : ℕ → Set Ω} (hA : ∀ k, A k ⊆ firstHit X τ a k) (hAm : ∀ k, MeasurableSet (A k)) :
      P (⋃ k ≤ n, A k) = ∑ k ∈ Finset.range (n + 1), P (A k) := by
    rw [← measure_biUnion_finset (fun k _ l _ hkl ↦ ((lt_or_gt_of_ne hkl).elim
      disjoint_firstHit fun h ↦ (disjoint_firstHit h).symm).mono (hA k) (hA l)) fun k _ ↦ hAm k]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [key (A := fun k ↦ W k ∩ {ω | X (τ n) ω - X (τ k) ω < -c})
      (fun k ↦ Set.inter_subset_left.trans (hWE k))
      fun k ↦ (𝓕.le _ _ (hW k)).inter (measurableSet_lt ((hm _).sub (hm _)) measurable_const),
    key (A := fun k ↦ W k ∩ {ω | c < X (τ n) ω - X (τ k) ω})
      (fun k ↦ Set.inter_subset_left.trans (hWE k))
      fun k ↦ (𝓕.le _ _ (hW k)).inter (measurableSet_lt measurable_const ((hm _).sub (hm _)))]
  exact Finset.sum_congr rfl fun k hk ↦
    hX.measure_inter_lt_neg_eq (hτ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (hW k) c

/-- The reflection inequality on a grid: `P(max_{k ≤ n} X (τ k) ≥ a) ≤ 2 * P(X (τ n) ≥ a)`. -/
lemma IsFilteredPreBrownian.measure_exists_le_two_mul (hX : IsFilteredPreBrownian X 𝓕 P)
    (hτ : Monotone τ) (a : ℝ) (n : ℕ) :
    P {ω | ∃ k ≤ n, a ≤ X (τ k) ω} ≤ 2 * P {ω | a ≤ X (τ n) ω} := by
  have h := measure_biUnion_inter_lt_neg_eq hX hτ (measurableSet_firstHit hX.stronglyAdapted hτ a)
    (fun k ↦ subset_rfl) n 0
  calc
    P {ω | ∃ k ≤ n, a ≤ X (τ k) ω}
      ≤ P (⋃ k ≤ n, firstHit X τ a k ∩ {ω | a ≤ X (τ n) ω}) +
        P (⋃ k ≤ n, firstHit X τ a k ∩ {ω | X (τ n) ω - X (τ k) ω < -0}) := by
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
        obtain ⟨k, hk, hωk⟩ := exists_firstHit hω
        by_cases hG : a ≤ X (τ n) ω
        · exact .inl (Set.mem_iUnion₂.2 ⟨k, hk, hωk, hG⟩)
        · exact .inr (Set.mem_iUnion₂.2 ⟨k, hk, hωk, show X (τ n) ω - X (τ k) ω < -0 by
            linarith [(mem_firstHit.1 hωk).2, not_le.1 hG]⟩)
    _ ≤ P {ω | a ≤ X (τ n) ω} + P {ω | a ≤ X (τ n) ω} := by
        rw [h]
        refine add_le_add (measure_mono (Set.iUnion₂_subset fun k _ ↦ Set.inter_subset_right))
          (measure_mono (Set.iUnion₂_subset fun k _ ω hω ↦ ?_))
        have h₁ := (mem_firstHit.1 hω.1).2
        have h₂ : 0 < X (τ n) ω - X (τ k) ω := hω.2
        change a ≤ X (τ n) ω
        linarith
    _ = 2 * P {ω | a ≤ X (τ n) ω} := (two_mul _).symm

/-- On a grid, `P(X (τ n) ≥ a) + P(X (τ n) > a + 2δ)` is at most the probability that the maximum
reaches `a`, up to the probability that the path starts above `a` or has an increment above `δ`. -/
lemma IsFilteredPreBrownian.measure_add_le (hX : IsFilteredPreBrownian X 𝓕 P) (hτ : Monotone τ)
    (n : ℕ) (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    P {ω | a ≤ X (τ n) ω} + P {ω | a + 2 * δ < X (τ n) ω} ≤
      P {ω | ∃ k ≤ n, a ≤ X (τ k) ω} + P {ω | a ≤ X (τ 0) ω} +
        P (⋃ j < n, {ω | δ < X (τ (j + 1)) ω - X (τ j) ω}) := by
  let W (k : ℕ) : Set Ω := firstHit X τ a k ∩ X (τ k) ⁻¹' Set.Iic (a + δ)
  have hR := measure_biUnion_inter_lt_neg_eq hX hτ (W := W) (fun k ↦
    (measurableSet_firstHit hX.stronglyAdapted hτ a k).inter
      ((hX.stronglyAdapted (τ k)).measurable measurableSet_Iic))
    (fun k ↦ Set.inter_subset_left) n δ
  have h₁ : P {ω | a ≤ X (τ n) ω} + P (⋃ k ≤ n, W k ∩ {ω | X (τ n) ω - X (τ k) ω < -δ}) ≤
      P {ω | ∃ k ≤ n, a ≤ X (τ k) ω} := by
    rw [add_comm, ← measure_union _ (measurableSet_le measurable_const (hX.measurable_eval _))]
    · refine measure_mono (Set.union_subset (Set.iUnion₂_subset fun k hk ω hω ↦ ?_) fun ω hω ↦
        ⟨n, le_rfl, hω⟩)
      exact ⟨k, hk, (mem_firstHit.1 hω.1.1).2⟩
    · refine Set.disjoint_left.2 fun ω hω hG ↦ ?_
      obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.1 hω
      linarith [(show a ≤ X (τ n) ω from hG), (show X (τ k) ω ≤ a + δ from hk.1.2),
        (show X (τ n) ω - X (τ k) ω < -δ from hk.2)]
  have h₂ : {ω | a + 2 * δ < X (τ n) ω} ⊆ (⋃ k ≤ n, W k ∩ {ω | δ < X (τ n) ω - X (τ k) ω}) ∪
      ({ω | a ≤ X (τ 0) ω} ∪ ⋃ j < n, {ω | δ < X (τ (j + 1)) ω - X (τ j) ω}) := by
    intro ω hG
    by_cases hB₀ : a ≤ X (τ 0) ω
    · exact .inr (.inl hB₀)
    by_cases hB : ∃ j < n, δ < X (τ (j + 1)) ω - X (τ j) ω
    · exact .inr (.inr (by simpa using hB))
    have hB' (j : ℕ) (hj : j < n) : X (τ (j + 1)) ω - X (τ j) ω ≤ δ :=
      not_lt.1 fun h ↦ hB ⟨j, hj, h⟩
    obtain ⟨k, hkn, hk⟩ := exists_firstHit (a := a) (n := n) ⟨n, le_rfl, by
      linarith [(show a + 2 * δ < X (τ n) ω from hG)]⟩
    rcases k with _ | j
    · exact absurd (mem_firstHit.1 hk).2 hB₀
    · have := hB' j (Nat.lt_of_succ_le hkn)
      have hj := (mem_firstHit.1 hk).1 j (Nat.lt_succ_self j)
      refine .inl (Set.mem_iUnion₂.2 ⟨j + 1, hkn, ⟨hk, ?_⟩, ?_⟩)
      · change X (τ (j + 1)) ω ≤ a + δ
        linarith
      · change δ < X (τ n) ω - X (τ (j + 1)) ω
        linarith [(show a + 2 * δ < X (τ n) ω from hG)]
  calc
    P {ω | a ≤ X (τ n) ω} + P {ω | a + 2 * δ < X (τ n) ω}
      ≤ P {ω | a ≤ X (τ n) ω} + (P (⋃ k ≤ n, W k ∩ {ω | X (τ n) ω - X (τ k) ω < -δ}) +
        (P {ω | a ≤ X (τ 0) ω} + P (⋃ j < n, {ω | δ < X (τ (j + 1)) ω - X (τ j) ω}))) := by
        gcongr
        rw [hR]
        exact (measure_mono h₂).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ _ := by rw [← add_assoc, ← add_assoc]; gcongr

end Grid

section Limit

private lemma eventually_div_lt (t : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ((t / m : ℝ≥0) : ℝ) < η := by
  simpa using (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).eventually (gt_mem_nhds hη)

private lemma monotone_grid (h : ℝ≥0) : Monotone fun k : ℕ ↦ (k : ℝ≥0) * h :=
  fun _ _ hij ↦ by dsimp only; gcongr

private lemma grid_last {m : ℕ} (hm : 1 ≤ m) (t : ℝ≥0) : (m : ℝ≥0) * (t / m) = t := by
  have : (m : ℝ≥0) ≠ 0 := by positivity
  field_simp

private lemma eventually_exists_grid_ge {ω : Ω} (hc : Continuous fun u ↦ X u ω) {t s : ℝ≥0}
    (ht : 0 < t) (hst : s ≤ t) {b : ℝ} (hb : b < X s ω) :
    ∀ᶠ m : ℕ in atTop, ∃ k ≤ m, b ≤ X (k * (t / m)) ω := by
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc.continuousAt (X s ω - b) (sub_pos.2 hb)
  filter_upwards [eventually_div_lt t hη, eventually_ge_atTop 1] with m hm hm1
  have hpos : 0 < t / m := by positivity
  have h₁ : ⌊s / (t / m)⌋₊ * (t / m) ≤ s := (le_div_iff₀ hpos).1 (Nat.floor_le zero_le)
  have h₂ : s < (⌊s / (t / m)⌋₊ + 1) * (t / m) := (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one _)
  refine ⟨_, Nat.floor_le_of_le ((div_le_iff₀ hpos).2 (hst.trans_eq (grid_last hm1 t).symm)), ?_⟩
  have hd : dist (⌊s / (t / m)⌋₊ * (t / m)) s < η := by
    rw [NNReal.dist_eq]
    have h₁' := NNReal.coe_le_coe.2 h₁
    have h₂' := NNReal.coe_lt_coe.2 h₂
    push_cast at hm h₁' h₂' ⊢
    rw [abs_lt]
    constructor <;> linarith
  have := h hd
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.1]

private lemma eventually_forall_increment_le {ω : Ω} (hc : Continuous fun u ↦ X u ω) (t : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ j < m,
      X ((j + 1 : ℕ) * (t / m)) ω - X (j * (t / m)) ω ≤ δ := by
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  filter_upwards [eventually_div_lt t hη, eventually_ge_atTop 1] with m hm hm1 j hj
  have hmem (i : ℕ) (hi : i ≤ m) : (i : ℝ≥0) * (t / m) ∈ Set.Icc 0 t :=
    ⟨zero_le, (monotone_grid (t / m) hi).trans_eq (grid_last hm1 t)⟩
  have := h _ (hmem (j + 1) hj) _ (hmem j hj.le) (by
    rw [NNReal.dist_eq]
    push_cast
    rwa [show ((j : ℝ) + 1) * (t / m) - j * (t / m) = t / m by ring, abs_of_nonneg (by positivity)])
  rw [Real.dist_eq] at this
  exact (le_abs_self _).trans this.le

private lemma measure_exists_le_le (hX : IsFilteredPreBrownian X 𝓕 P)
    (hc : ∀ ω, Continuous fun u ↦ X u ω) {t : ℝ≥0} (ht : 0 < t) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ s ≤ t, a ≤ X s ω} ≤ 2 * P {ω | a - ε ≤ X t ω} := by
  let H (m : ℕ) : Set Ω := {ω | ∃ k ≤ m, a - ε ≤ X (k * (t / m)) ω}
  let F (N : ℕ) : Set Ω := ⋂ m ≥ N + 1, H m
  have hH {m : ℕ} (hm : 1 ≤ m) : P (H m) ≤ 2 * P {ω | a - ε ≤ X t ω} := by
    have := hX.measure_exists_le_two_mul (monotone_grid (t / m)) (a - ε) m
    rwa [grid_last hm] at this
  have hmono : Monotone F := fun N N' h ω hω ↦
    Set.mem_iInter₂.2 fun m hm ↦ Set.mem_iInter₂.1 hω m (by omega)
  calc
    P {ω | ∃ s ≤ t, a ≤ X s ω} ≤ P (⋃ N, F N) := by
        refine measure_mono fun ω ⟨s, hst, has⟩ ↦ ?_
        obtain ⟨N, hN⟩ := eventually_atTop.1
          (eventually_exists_grid_ge (hc ω) ht hst (show a - ε < X s ω by linarith))
        exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun m hm ↦ hN m (by omega)⟩
    _ = ⨆ N, P (F N) := hmono.measure_iUnion
    _ ≤ _ := iSup_le fun N ↦
        (measure_mono (Set.iInter₂_subset (N + 1) le_rfl)).trans (hH (by omega))

private lemma measure_add_le_exists (hX : IsFilteredPreBrownian X 𝓕 P)
    (hc : ∀ ω, Continuous fun u ↦ X u ω) {t : ℝ≥0} {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | a ≤ X t ω} + P {ω | a + 2 * δ < X t ω} ≤ P {ω | ∃ s ≤ t, a ≤ X s ω} := by
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hm := hX.measurable_eval
  have h₀ : P {ω | a ≤ X 0 ω} = 0 := by
    refine measure_mono_null (t := {ω | ¬ X 0 ω = 0}) (fun ω (hω : a ≤ X 0 ω) h ↦ ?_)
      (ae_iff.1 hX.eval_zero_ae_eq_zero)
    rw [h] at hω
    linarith
  have hB : Tendsto (fun m : ℕ ↦ P (⋃ j < m,
      {ω | δ < X ((j + 1 : ℕ) * (t / m)) ω - X (j * (t / m)) ω})) atTop (𝓝 0) := by
    rw [← measure_empty (μ := P)]
    exact tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (L := atTop) (A := ∅) P
      (fun m ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_lt measurable_const ((hm _).sub (hm _))) fun ω ↦
      (eventually_forall_increment_le (hc ω) t hδ).mono fun m hm ↦
        ⟨fun h ↦ by
          obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 h
          exact absurd (hm j hj) (not_le.2 h), False.elim⟩
  have hlim := tendsto_const_nhds (x := P {ω | ∃ s ≤ t, a ≤ X s ω}).add hB
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
  have h := hX.measure_add_le (monotone_grid (t / m)) m a hδ.le
  rw [grid_last hm1] at h
  simp only [Nat.cast_zero, zero_mul, h₀, add_zero] at h ⊢
  refine h.trans (add_le_add (measure_mono fun ω ⟨k, hk, h⟩ ↦ ⟨_, ?_, h⟩) le_rfl)
  exact (monotone_grid (t / m) hk).trans_eq (grid_last hm1 t)

/-- If `X` is a filtered pre-Brownian motion with continuous paths, then
`P(∃ s ≤ t, a ≤ X_s) = 2 * P(a ≤ X_t)` for `t > 0` and `a > 0`. -/
lemma IsFilteredPreBrownian.measure_exists_le_eq_two_mul (hX : IsFilteredPreBrownian X 𝓕 P)
    (hc : ∀ ω, Continuous fun u ↦ X u ω) {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ s ≤ t, a ≤ X s ω} = 2 * P {ω | a ≤ X t ω} := by
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hm := hX.measurable_eval
  have hge : P {ω | a ≤ X t ω} ≤ P {ω | a < X t ω} := by
    have := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
    exact (((hX.hasLaw_eval t).measure_eq (p := (a ≤ ·)) measurableSet_Ici).trans
      ((measure_congr Ioi_ae_eq_Ici).symm.trans
        ((hX.hasLaw_eval t).measure_eq (p := (a < ·)) measurableSet_Ioi).symm)).le
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun j : ℕ ↦ P {ω | a - 1 / ((j : ℝ) + 1) ≤ X t ω}) atTop
        (𝓝 (P {ω | a ≤ X t ω})) := by
      refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop P
        (fun j ↦ measurableSet_le measurable_const (hm t)) fun ω ↦ ?_
      by_cases h : a ≤ X t ω
      · refine .of_forall fun j ↦ iff_of_true ?_ h
        have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        change a - 1 / ((j : ℝ) + 1) ≤ X t ω
        linarith
      · refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (sub_pos.2 (not_le.1 h)))).mono fun j hj ↦ iff_of_false ?_ h
        change ¬ a - 1 / ((j : ℝ) + 1) ≤ X t ω
        linarith
    exact ge_of_tendsto' (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofNat_ne_top))
      fun j : ℕ ↦ measure_exists_le_le hX hc ht a (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  · have hlim : Tendsto (fun j : ℕ ↦
        P {ω | a ≤ X t ω} + P {ω | a + 2 * (1 / ((j : ℝ) + 1)) < X t ω}) atTop
        (𝓝 (P {ω | a ≤ X t ω} + P {ω | a < X t ω})) := by
      refine tendsto_const_nhds.add (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop P
        (fun j ↦ measurableSet_lt measurable_const (hm t)) fun ω ↦ ?_)
      by_cases h : a < X t ω
      · exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (half_pos (sub_pos.2 h)))).mono fun j hj ↦
          iff_of_true (show a + 2 * (1 / ((j : ℝ) + 1)) < X t ω by linarith) h
      · refine .of_forall fun j ↦ iff_of_false ?_ h
        have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        change ¬ a + 2 * (1 / ((j : ℝ) + 1)) < X t ω
        linarith [not_lt.1 h]
    calc
      2 * P {ω | a ≤ X t ω} = P {ω | a ≤ X t ω} + P {ω | a ≤ X t ω} := two_mul _
      _ ≤ P {ω | a ≤ X t ω} + P {ω | a < X t ω} := by gcongr
      _ ≤ _ := le_of_tendsto' hlim fun j ↦
          measure_add_le_exists hX hc ha (by positivity)

end Limit

/-- **The reflection principle.** For a Brownian motion `B`, a time `t > 0` and a level `a > 0`,
`P(B_s ≥ a for some s ≤ t) = 2 * P(B_t ≥ a)`. -/
theorem IsBrownianReal.reflection_principle (hX : IsBrownianReal X P) {t : ℝ≥0} (ht : 0 < t)
    {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ s ≤ t, a ≤ X s ω} = 2 * P {ω | a ≤ X t ω} := by
  have hP := hX.toIsPreBrownianReal
  have h := (hP.isBrownianReal_mk.toIsPreBrownianReal.isFilteredPreBrownian
    hP.measurable_mk).measure_exists_le_eq_two_mul hP.continuous_mk ht ha
  have h₁ : {ω | ∃ s ≤ t, a ≤ hP.mk X s ω} =ᵐ[P] {ω | ∃ s ≤ t, a ≤ X s ω} :=
    eventuallyEqSet_iff.2 (hX.mk_ae_forall_eq.mono fun ω hω ↦ by simp [hω])
  have h₂ : {ω | a ≤ hP.mk X t ω} =ᵐ[P] {ω | a ≤ X t ω} :=
    eventuallyEqSet_iff.2 (hX.mk_ae_forall_eq.mono fun ω hω ↦ by simp [hω])
  rwa [measure_congr h₁, measure_congr h₂] at h

end ProbabilityTheory
