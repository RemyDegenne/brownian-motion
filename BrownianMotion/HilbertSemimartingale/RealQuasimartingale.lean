/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.HilbertSemimartingale.Decomposition

/-!
# Real quasimartingales as quasimartingales with values in `ℝ`

A real quasimartingale (`IsRealQuasimartingale`) is defined by upper bounds on the expectations of
the elementary integrals of the indicators of the elementary predictable sets, and a quasimartingale
with values in a normed space (`IsQuasimartingale`) by upper bounds on the expectations of the
elementary integrals of the simple processes with values in the unit ball of the dual. For real
processes, the two definitions agree (`isRealQuasimartingale_iff_isQuasimartingale`).

For a simple process `V` bounded by `1` and a grid `G` containing its endpoints, `⊥` and `t`,
`E[(V ● X)_t] ≤ ∑_{s ∈ G, s < t} E|E[X_{s⁺} - X_s | 𝓕_s]|`, and the right-hand side is
`2 E[(1_S ● X)_t] - E[X_t - X_⊥]` for the elementary predictable set `S` on which the conditional
increments are positive.

As a consequence, the results on quasimartingales with values in a Hilbert space apply to real
quasimartingales: a real càdlàg quasimartingale is a special semimartingale
(`IsRealQuasimartingale.isSpecialSemimartingale`).

## Main statements

* `isRealQuasimartingale_iff_isQuasimartingale`: the two definitions of real quasimartingales
  agree.
* `IsRealQuasimartingale.isSpecialSemimartingale`: a real càdlàg quasimartingale is a special
  semimartingale.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal

namespace ProbabilityTheory

open scoped SimpleProcess

section Bridge

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ}

/-- A quasimartingale with values in `ℝ` is a real quasimartingale. -/
lemma IsQuasimartingale.isRealQuasimartingale (hX : IsQuasimartingale 𝓕 X P) :
    IsRealQuasimartingale 𝓕 X P := by
  refine ⟨fun t ↦ (hX.stronglyAdapted t).measurable, hX.integrable, fun t ↦ ?_⟩
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  refine ⟨C, fun S ↦ ?_⟩
  have h := hC ((S.indicator (1 : ℝ)).map (ContinuousLinearMap.mul ℝ ℝ)) fun s ω ↦ by
    rw [SimpleProcess.coe_map, ContinuousLinearMap.opNorm_mul_apply,
      ElementaryPredictableSet.coe_indicator]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  unfold SimpleProcess.integralEval at h
  rwa [SimpleProcess.integral_map, ContinuousLinearMap.id_comp] at h

variable [IsFiniteMeasure P]

/-- **A real quasimartingale is a quasimartingale with values in `ℝ`**: the elementary integrals of
the simple processes bounded by `1` have bounded expectations at each time. -/
theorem IsRealQuasimartingale.isQuasimartingale (hX : IsRealQuasimartingale 𝓕 X P) :
    IsQuasimartingale 𝓕 X P := by
  classical
  refine ⟨fun t ↦ (hX.adapted t).stronglyMeasurable, hX.integrable, fun t ↦ ?_⟩
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  refine ⟨2 * C - P[X t - X ⊥], fun V hV ↦ ?_⟩
  -- the grid of the endpoints of `V`, with `⊥` and `t`
  set G : Finset ι := insert ⊥ (insert t (V.value.support.image Prod.fst
    ∪ V.value.support.image Prod.snd))
  have hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G := fun p hp ↦
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hp))),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hp)))⟩
  have hbotG : ⊥ ∈ G := Finset.mem_insert_self _ _
  have htG : t ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  set Gt : Finset ι := G.filter (· < t)
  have hGt (s : ι) (hs : s ∈ Gt) : gridNext G s ≤ t :=
    gridNext_le htG (Finset.mem_filter.1 hs).2
  set Δ : ι → Ω → ℝ := fun s ↦ X (gridNext G s) - X s
  set m : ι → Ω → ℝ := fun s ↦ P[Δ s | 𝓕 s]
  set A : ι → Set Ω := fun s ↦ {ω | 0 < m s ω}
  have hA (s : ι) : MeasurableSet[𝓕 s] (A s) :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hΔ_int (s : ι) : Integrable (Δ s) P := (hX.integrable _).sub (hX.integrable s)
  -- the elementary integral of `V` on the grid
  have hV_int (ω : Ω) : (V ●L X) t ω = ∑ s ∈ Gt, V (gridNext G s) ω (Δ s ω) := by
    unfold SimpleProcess.integralEval
    rw [V.integral_apply_eq_sum_gridNext hG, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s < t
    · rw [ite_eq_left hs, min_eq_left (gridNext_le htG hs), min_eq_left hs.le]
      rfl
    · rw [ite_eq_right hs, min_eq_right (not_lt.1 hs),
        min_eq_right ((not_lt.1 hs).trans le_gridNext), sub_self, map_zero]
  have hW_int (s : ι) : Integrable (fun ω ↦ V (gridNext G s) ω (Δ s ω)) P :=
    integrable_apply_of_norm_le_one ((V.stronglyMeasurable_apply_gridNext hG).mono (𝓕.le s))
      (fun ω ↦ hV _ ω) (hΔ_int s)
  -- `E[(V ● X)_t] ≤ ∑_{s < t} E|m_s|`
  have h_le_mv : P[(V ●L X) t] ≤ ∑ s ∈ Gt, ∫ ω, ‖m s ω‖ ∂P := by
    simp_rw [hV_int]
    rw [integral_finsetSum _ fun s _ ↦ hW_int s]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have h := integral_apply_sub_le_integral_indicator_norm_condExp (Y := X) (s := s)
      (u := gridNext G s) hX.integrable (V.stronglyMeasurable_apply_gridNext hG)
      MeasurableSet.univ (fun ω ↦ by simpa using hV _ ω)
    refine h.trans (le_of_eq ?_)
    simp only [Set.indicator_univ]
    rfl
  -- `E|m_s| = 2 E[1_{A_s} Δ_s] - E[Δ_s]`
  have h_abs (s : ι) : ∫ ω, ‖m s ω‖ ∂P
      = 2 * ∫ ω, (A s).indicator (Δ s) ω ∂P - ∫ ω, Δ s ω ∂P := by
    have h1 : ∫ ω, (A s).indicator (Δ s) ω ∂P = ∫ ω, (A s).indicator (m s) ω ∂P := by
      rw [integral_indicator (𝓕.le s _ (hA s)), integral_indicator (𝓕.le s _ (hA s)),
        setIntegral_condExp (𝓕.le s) (hΔ_int s) (hA s)]
    have h2 : ∫ ω, Δ s ω ∂P = ∫ ω, m s ω ∂P := (integral_condExp (𝓕.le s)).symm
    have h_pt (ω : Ω) : ‖m s ω‖ = 2 * (A s).indicator (m s) ω - m s ω := by
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ A s
      · rw [Set.indicator_of_mem hω, abs_of_pos hω]
        ring
      · rw [Set.indicator_of_notMem hω, abs_of_nonpos (not_lt.1 hω)]
        ring
    have hm_int : Integrable (m s) P := integrable_condExp
    rw [h1, h2, integral_congr_ae (ae_of_all _ h_pt), integral_sub
      ((hm_int.indicator (𝓕.le s _ (hA s))).const_mul 2) hm_int, integral_const_mul]
  -- the elementary predictable set on which the conditional increments are positive
  set S : ElementaryPredictableSet 𝓕 :=
    { setBot := ∅
      I := Gt.image fun s ↦ (s, gridNext G s)
      set := fun p ↦ {ω | 0 < P[X p.2 - X p.1 | 𝓕 p.1] ω}
      le_of_mem_I := fun p hp ↦ by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
        exact le_gridNext
      measurableSet_setBot := @MeasurableSet.empty _ (𝓕 ⊥)
      measurableSet_set := fun p _ ↦
        measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
      pairwiseDisjoint := by
        intro p hp q hq hpq
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hq
        have hss' : s ≠ s' := fun h ↦ hpq (by rw [h])
        refine Set.disjoint_prod.2 (Or.inl ?_)
        rcases lt_or_gt_of_ne hss' with hlt | hlt
        · exact Set.Ioc_disjoint_Ioc_of_le (gridNext_le (Finset.mem_filter.1 hs').1 hlt)
        · exact (Set.Ioc_disjoint_Ioc_of_le
            (gridNext_le (Finset.mem_filter.1 hs).1 hlt)).symm }
  have hS_int : P[(S.indicator (1 : ℝ) ● X) t]
      = ∑ s ∈ Gt, ∫ ω, (A s).indicator (Δ s) ω ∂P := by
    have h_eq (ω : Ω) : (S.indicator (1 : ℝ) ● X) t ω
        = ∑ s ∈ Gt, (A s).indicator (Δ s) ω := by
      rw [ElementaryPredictableSet.integral_indicator_apply]
      simp only [S]
      rw [Finset.sum_image fun s _ s' _ h ↦ (Prod.ext_iff.1 h).1]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have h1 : MeasureTheory.stoppedProcess X (fun _ ↦ (t : WithTop ι)) (gridNext G s) ω
          = X (gridNext G s) ω := by
        simp only [MeasureTheory.stoppedProcess, ← WithTop.coe_min, min_eq_left (hGt s hs)]
        rfl
      have h2 : MeasureTheory.stoppedProcess X (fun _ ↦ (t : WithTop ι)) s ω = X s ω := by
        simp only [MeasureTheory.stoppedProcess, ← WithTop.coe_min,
          min_eq_left (Finset.mem_filter.1 hs).2.le]
        rfl
      simp only [Set.indicator, Set.mem_ofPred_eq, A, m, Δ, h1, h2,
        ContinuousLinearMap.mul_apply', one_mul, Pi.sub_apply]
    simp_rw [h_eq]
    exact integral_finsetSum _ fun s _ ↦ (hΔ_int s).indicator (𝓕.le s _ (hA s))
  -- the telescoping sum of the increments
  have h_tele : ∑ s ∈ Gt, ∫ ω, Δ s ω ∂P = P[X t - X ⊥] := by
    rw [← integral_finsetSum _ fun s _ ↦ hΔ_int s]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have h := sum_gridNext_sub (fun s ↦ X s ω) hbotG htG bot_le
    simp only [bot_le, true_and] at h
    simp only [Δ, Pi.sub_apply]
    exact h
  calc P[(V ●L X) t] ≤ ∑ s ∈ Gt, ∫ ω, ‖m s ω‖ ∂P := h_le_mv
    _ = 2 * P[(S.indicator (1 : ℝ) ● X) t] - P[X t - X ⊥] := by
        rw [Finset.sum_congr rfl fun s _ ↦ h_abs s, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hS_int, h_tele]
    _ ≤ 2 * C - P[X t - X ⊥] := by linarith [hC S]

/-- **The two definitions of real quasimartingales agree.** -/
theorem isRealQuasimartingale_iff_isQuasimartingale :
    IsRealQuasimartingale 𝓕 X P ↔ IsQuasimartingale 𝓕 X P :=
  ⟨IsRealQuasimartingale.isQuasimartingale, IsQuasimartingale.isRealQuasimartingale⟩

end Bridge

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] {X : ι → Ω → ℝ}

/-- **Real quasimartingales are special semimartingales**: a real càdlàg quasimartingale is a
special semimartingale. -/
theorem IsRealQuasimartingale.isSpecialSemimartingale (hX : IsRealQuasimartingale 𝓕 X P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isQuasimartingale.isSpecialSemimartingale hX_cadlag

end ProbabilityTheory

section Examples

open ProbabilityTheory MeasureTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsRealQuasimartingale 𝓕 X P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : IsRealQuasimartingale 𝓕 X P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  hX.isSpecialSemimartingale hX_cadlag

end Examples
