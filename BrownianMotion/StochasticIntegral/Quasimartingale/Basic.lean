/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.MeanVariation
public import BrownianMotion.StochasticIntegral.SimpleProcess
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Notation

/-!
# Quasimartingales

A process `X` with values in a normed space `F` is a *quasimartingale* (`IsQuasimartingale`) if it
is adapted and integrable, and if at each time `t` the expectations of the elementary integrals
`(V ●L X)_t` of the simple processes `V` with values in the unit ball of the dual `F*` are bounded
from above.

For a real process, it suffices to bound the expectations of the elementary integrals of the
indicators of the elementary predictable sets (`isQuasimartingale_iff_integral_indicator_le`): for a
simple process `V` bounded by `1` and a grid `G` containing its endpoints, `⊥` and `t`,
`E[(V ● X)_t] ≤ ∑_{s ∈ G, s < t} E|E[X_{s⁺} - X_s | 𝓕_s]|`, and the right-hand side is
`2 E[(1_S ● X)_t] - E[X_t - X_⊥]` for the elementary predictable set `S` on which the conditional
increments are positive. Martingales and submartingales are quasimartingales.

## Main definitions

* `IsQuasimartingale 𝓕 X P`: `X` is a quasimartingale.
* `variationBound X 𝓕 P t`: the supremum of the expectations `E[(1_S ● X)_t]` for a real process
  `X`.

## Main statements

* `IsQuasimartingale.exists_integral_indicator_le`, `IsQuasimartingale.of_integral_indicator_le`,
  `isQuasimartingale_iff_integral_indicator_le`: real quasimartingales through the indicators of the
  elementary predictable sets.
* `Martingale.isQuasimartingale`, `Submartingale.isQuasimartingale`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §9.
* K. M. Rao, *Quasi-martingales*, Math. Scand. 24 (1969).
-/

@[expose] public section

open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

section Definition

variable {ι Ω F : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A process `X` with values in a normed space `F` is a **quasimartingale** if it is adapted and
integrable, and if at each time `t` the expectations of the elementary integrals `(V ● X)_t` of the
simple processes `V` with values in the unit ball of the dual `F*` are bounded from above. -/
structure IsQuasimartingale [OrderBot ι] (𝓕 : Filtration ι mΩ) (X : ι → Ω → F) (P : Measure Ω) :
    Prop where
  stronglyAdapted : StronglyAdapted 𝓕 X
  integrable : ∀ t, Integrable (X t) P
  boundedVariation : ∀ t, ∃ C, ∀ V : SimpleProcess (F →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
    P[(V ●L X) t] ≤ C

end Definition

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Real quasimartingales -/

lemma IsQuasimartingale.adapted (hX : IsQuasimartingale 𝓕 X μ) : Adapted 𝓕 X :=
  fun t ↦ (hX.stronglyAdapted t).measurable

lemma IsQuasimartingale.measurable (hX : IsQuasimartingale 𝓕 X μ) (t : ι) :
    Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl

/-- The expectations of the elementary integrals of the indicators of the elementary predictable
sets against a real quasimartingale are bounded from above at each time. -/
lemma IsQuasimartingale.exists_integral_indicator_le (hX : IsQuasimartingale 𝓕 X μ) (t : ι) :
    ∃ C, ∀ S : ElementaryPredictableSet 𝓕, μ[(S.indicator (1 : ℝ) ● X) t] ≤ C := by
  obtain ⟨C, hC⟩ := hX.boundedVariation t
  refine ⟨C, fun S ↦ ?_⟩
  have h := hC ((S.indicator (1 : ℝ)).map (ContinuousLinearMap.mul ℝ ℝ)) fun s ω ↦ by
    rw [SimpleProcess.coe_map, ContinuousLinearMap.opNorm_mul_apply,
      ElementaryPredictableSet.coe_indicator]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  unfold SimpleProcess.integralEval at h
  rwa [SimpleProcess.integral_map, ContinuousLinearMap.id_comp] at h

/-- The minimal bound on the variation of the process. -/
noncomputable
def variationBound (X : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (μ : Measure Ω) (t : ι) : ℝ :=
  ⨆ S : ElementaryPredictableSet 𝓕, μ[(S.indicator (1 : ℝ) ● X) t]

lemma IsQuasimartingale.integral_indicator_le_variationBound (hX : IsQuasimartingale 𝓕 X μ)
    (t : ι) (S : ElementaryPredictableSet 𝓕) :
    μ[(S.indicator (1 : ℝ) ● X) t] ≤ variationBound X 𝓕 μ t := by
  unfold variationBound
  refine le_ciSup (f := fun S ↦ ∫ x, (S.indicator 1 ● X) t x ∂μ) ?_ S
  obtain ⟨C, hC⟩ := hX.exists_integral_indicator_le t
  exact ⟨C, by simp [mem_upperBounds, hC]⟩

section OfIndicator

variable {P : Measure Ω} [IsFiniteMeasure P]

/-- **Real quasimartingales through indicators**: an adapted integrable real process, the
expectations of whose elementary integrals of the indicators of the elementary predictable sets are
bounded from above at each time, is a quasimartingale. -/
theorem IsQuasimartingale.of_integral_indicator_le (hX_ad : Adapted 𝓕 X)
    (hX_int : ∀ t, Integrable (X t) P)
    (hX_bdd : ∀ t, ∃ C, ∀ S : ElementaryPredictableSet 𝓕, P[(S.indicator (1 : ℝ) ● X) t] ≤ C) :
    IsQuasimartingale 𝓕 X P := by
  classical
  refine ⟨fun t ↦ (hX_ad t).stronglyMeasurable, hX_int, fun t ↦ ?_⟩
  obtain ⟨C, hC⟩ := hX_bdd t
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
  have hΔ_int (s : ι) : Integrable (Δ s) P := (hX_int _).sub (hX_int s)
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
      (u := gridNext G s) hX_int (V.stronglyMeasurable_apply_gridNext hG)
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

/-- **Real quasimartingales through indicators**: a real process is a quasimartingale if and only if
it is adapted and integrable, and the expectations of its elementary integrals of the indicators of
the elementary predictable sets are bounded from above at each time. -/
theorem isQuasimartingale_iff_integral_indicator_le :
    IsQuasimartingale 𝓕 X P ↔ Adapted 𝓕 X ∧ (∀ t, Integrable (X t) P) ∧
      ∀ t, ∃ C, ∀ S : ElementaryPredictableSet 𝓕, P[(S.indicator (1 : ℝ) ● X) t] ≤ C :=
  ⟨fun hX ↦ ⟨hX.adapted, hX.integrable, hX.exists_integral_indicator_le⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ IsQuasimartingale.of_integral_indicator_le h₁ h₂ h₃⟩

end OfIndicator

/-! ### Martingales and submartingales are quasimartingales -/

/-- The elementary stochastic integral of the indicator of an elementary predictable set against a
martingale has zero expectation. -/
lemma _root_.MeasureTheory.Martingale.integral_elementaryPredictableSet_indicator_eq_zero
    [SigmaFiniteFiltration μ 𝓕] (hX : Martingale X 𝓕 μ) (S : ElementaryPredictableSet 𝓕) (t : ι) :
    μ[(S.indicator (1 : ℝ) ● X) t] = 0 := by
  rw [ElementaryPredictableSet.integral_integral_indicator_one hX.integrable]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases le_or_gt p.1 t with hpt | hpt
  · have hA : MeasurableSet[𝓕 (min p.1 t)] (S.set p) := by
      rw [min_eq_left hpt]
      exact S.measurableSet_set p hp
    rw [integral_sub (hX.integrable _).integrableOn (hX.integrable _).integrableOn, sub_eq_zero]
    exact (hX.setIntegral_eq (min_le_min_right t (S.le_of_mem_I p hp)) hA).symm
  · simp [min_eq_right hpt.le, min_eq_right (hpt.le.trans (S.le_of_mem_I p hp))]

lemma _root_.MeasureTheory.Martingale.isQuasimartingale [IsFiniteMeasure μ]
    (hX : Martingale X 𝓕 μ) :
    IsQuasimartingale 𝓕 X μ :=
  .of_integral_indicator_le hX.stronglyAdapted.adapted hX.integrable
    fun t ↦ ⟨0, fun S ↦ (hX.integral_elementaryPredictableSet_indicator_eq_zero S t).le⟩

omit [OrderBot ι] in
/-- For a submartingale `X`, times `s ≤ t` and a set `B ∈ 𝓕 s`, the expectation of the increment
`X t - X s` over `B` is at most the expectation of the increment. -/
lemma _root_.MeasureTheory.Submartingale.setIntegral_sub_setIntegral_le
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) {s t : ι} (hst : s ≤ t) {B : Set Ω}
    (hB : MeasurableSet[𝓕 s] B) :
    ∫ ω in B, X t ω ∂μ - ∫ ω in B, X s ω ∂μ ≤ μ[X t] - μ[X s] := by
  have h1 := integral_add_compl (𝓕.le _ _ hB) (hX.integrable t)
  have h2 := integral_add_compl (𝓕.le _ _ hB) (hX.integrable s)
  have h3 := hX.setIntegral_le hst hB.compl
  linarith

/-- Auxiliary lemma for `Submartingale.integral_elementaryPredictableSet_indicator_le`, stated in
terms of the data of an elementary predictable set to allow for an induction on the set of
intervals. -/
lemma _root_.MeasureTheory.Submartingale.sum_setIntegral_sub_le_aux
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) (A : ι × ι → Set Ω)
    (I : Finset (ι × ι)) :
    ∀ t, (∀ p ∈ I, p.1 ≤ p.2) → (∀ p ∈ I, MeasurableSet[𝓕 p.1] (A p)) →
      Set.PairwiseDisjoint ↑I (fun p : ι × ι ↦ Set.Ioc p.1 p.2 ×ˢ A p) →
      ∑ p ∈ I, (∫ ω in A p, X (min p.2 t) ω ∂μ - ∫ ω in A p, X (min p.1 t) ω ∂μ)
        ≤ μ[X t] - μ[X ⊥] := by
  classical
  induction I using Finset.induction_on_max_value (fun p : ι × ι ↦ p.1) with
  | empty =>
    intro t _ _ _
    have h := hX.setIntegral_le (bot_le : ⊥ ≤ t) MeasurableSet.univ
    simpa using h
  | insert q I hqI hq_max ih =>
    intro t hle hA hdisj
    set s := q.1 with hs
    have hle_s : ∀ p ∈ insert q I, p.1 ≤ s := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact le_rfl
      · exact hq_max p hp
    -- the part of the sum before time `s`
    have h_before : ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 (min s t)) ω ∂μ
        - ∫ ω in A p, X (min p.1 (min s t)) ω ∂μ) ≤ μ[X (min s t)] - μ[X ⊥] := by
      rw [Finset.sum_insert hqI]
      have hq0 : ∫ ω in A q, X (min q.2 (min s t)) ω ∂μ
          - ∫ ω in A q, X (min q.1 (min s t)) ω ∂μ = 0 := by
        have hq2 : min q.2 (min s t) = min q.1 (min s t) := by
          rw [← min_assoc, ← min_assoc, min_eq_right (hle q (Finset.mem_insert_self q I)),
            min_self]
        rw [hq2, sub_self]
      rw [hq0, zero_add]
      exact ih (min s t) (fun p hp ↦ hle p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hA p (Finset.mem_insert_of_mem hp))
        (hdisj.subset (by simp))
    -- the part of the sum after time `s`
    have h_after : ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ
        - ∫ ω in A p, X (min p.2 (min s t)) ω ∂μ) ≤ μ[X t] - μ[X (min s t)] := by
      rcases le_total t s with hts | hst
      · simp [min_eq_right hts]
      rw [min_eq_left hst]
      let J := (insert q I).filter (fun p ↦ s < p.2)
      have hJ_sub : J ⊆ insert q I := Finset.filter_subset _ _
      have hJ_meas : ∀ p ∈ J, MeasurableSet[𝓕 s] (A p) :=
        fun p hp ↦ 𝓕.mono (hle_s p (hJ_sub hp)) _ (hA p (hJ_sub hp))
      have hJ_disj : Set.Pairwise (↑J) (Disjoint on A) := by
        intro p hp p' hp' hpp'
        have hpJ := Finset.mem_filter.1 hp
        have hpJ' := Finset.mem_filter.1 hp'
        have h := hdisj hpJ.1 hpJ'.1 hpp'
        simp only [Function.onFun, Set.disjoint_prod] at h ⊢
        refine h.resolve_left ?_
        rw [Set.not_disjoint_iff]
        refine ⟨min p.2 p'.2, ⟨?_, min_le_left _ _⟩, ⟨?_, min_le_right _ _⟩⟩
        · exact (hle_s p hpJ.1).trans_lt (lt_min hpJ.2 hpJ'.2)
        · exact (hle_s p' hpJ'.1).trans_lt (lt_min hpJ.2 hpJ'.2)
      calc ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ - ∫ ω in A p, X (min p.2 s) ω ∂μ)
      _ ≤ ∑ p ∈ J, (∫ ω in A p, X t ω ∂μ - ∫ ω in A p, X s ω ∂μ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        split_ifs with hsp
        · rw [min_eq_right hsp.le]
          refine sub_le_sub_right (hX.setIntegral_le (min_le_right _ _) ?_) _
          exact 𝓕.mono (le_min (hle p hp) ((hle_s p hp).trans hst)) _ (hA p hp)
        · rw [min_eq_left ((not_lt.1 hsp).trans hst), min_eq_left (not_lt.1 hsp), sub_self]
      _ = ∫ ω in ⋃ p ∈ J, A p, X t ω ∂μ - ∫ ω in ⋃ p ∈ J, A p, X s ω ∂μ := by
        rw [Finset.sum_sub_distrib,
          integral_biUnion_finset J (fun p hp ↦ 𝓕.le _ _ (hJ_meas p hp)) hJ_disj
            (fun _ _ ↦ (hX.integrable t).integrableOn),
          integral_biUnion_finset J (fun p hp ↦ 𝓕.le _ _ (hJ_meas p hp)) hJ_disj
            (fun _ _ ↦ (hX.integrable s).integrableOn)]
      _ ≤ μ[X t] - μ[X s] :=
        hX.setIntegral_sub_setIntegral_le hst (Finset.measurableSet_biUnion _ hJ_meas)
    calc ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ - ∫ ω in A p, X (min p.1 t) ω ∂μ)
    _ = ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 (min s t)) ω ∂μ
          - ∫ ω in A p, X (min p.1 (min s t)) ω ∂μ)
        + ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ
          - ∫ ω in A p, X (min p.2 (min s t)) ω ∂μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← min_assoc p.1, min_eq_left (hle_s p hp)]
      ring
    _ ≤ (μ[X (min s t)] - μ[X ⊥]) + (μ[X t] - μ[X (min s t)]) := add_le_add h_before h_after
    _ = μ[X t] - μ[X ⊥] := by ring

/-- The expectation of the elementary stochastic integral of the indicator of an elementary
predictable set against a submartingale `X` is bounded by `μ[X t] - μ[X ⊥]`. -/
lemma _root_.MeasureTheory.Submartingale.integral_elementaryPredictableSet_indicator_le
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) (S : ElementaryPredictableSet 𝓕)
    (t : ι) :
    μ[(S.indicator (1 : ℝ) ● X) t] ≤ μ[X t] - μ[X ⊥] := by
  rw [ElementaryPredictableSet.integral_integral_indicator_one hX.integrable]
  simp_rw [integral_sub (hX.integrable _).integrableOn (hX.integrable _).integrableOn]
  exact hX.sum_setIntegral_sub_le_aux S.set S.I t S.le_of_mem_I S.measurableSet_set
    S.pairwiseDisjoint

lemma _root_.MeasureTheory.Submartingale.isQuasimartingale [IsFiniteMeasure μ]
    (hX : Submartingale X 𝓕 μ) :
    IsQuasimartingale 𝓕 X μ :=
  .of_integral_indicator_le hX.stronglyAdapted.adapted hX.integrable
    fun t ↦ ⟨μ[X t] - μ[X ⊥], fun S ↦ hX.integral_elementaryPredictableSet_indicator_le S t⟩

end ProbabilityTheory
