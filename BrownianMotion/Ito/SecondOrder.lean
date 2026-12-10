/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.Pathwise
public import BrownianMotion.Ito.QuadVariation

/-!
# Riemann sums of first and second order

For a semimartingale `X` with values in a Hilbert space and an adapted process `Y` with càdlàg
paths, along the partitions `partitionIic n t` of `[⊥, t]`:
* the sums `∑_{d} B (Y_{d⁻}, X_d - X_{d⁻})` converge in probability to the stochastic integral
  `∫_{(⊥, t]} B (Y₋, dX)` (`IsSemimartingale.tendstoInMeasure_sum_partitionIic`);
* for real `Y`, the sums `∑_{d} Y_{d⁻} ‖X_d - X_{d⁻}‖²` converge in probability to the integral
  `∫_{(⊥, t]} Y₋ d[X]` against the quadratic variation
  (`IsSemimartingale.tendstoInMeasure_sum_mul_sq`, Métivier 25.4).

The second statement is proved by writing `‖X_d - X_{d⁻}‖²` as the increment of `[X]` plus twice the
increment of `∫ ⟪X₋, dX⟫` minus twice `⟪X_{d⁻}, X_d - X_{d⁻}⟫`. The sums of the increments of `[X]`
converge pathwise to the Lebesgue–Stieltjes integral (`tendsto_sum_mul_sub_leftStep_partitionIic`),
and the two other sums converge to the same stochastic integral `∫ ⟪Y₋ X₋, dX⟫`, by associativity of
the stochastic integral and by the first statement.

## Main statements

* `sum_mul_sub_leftStep_eq_setIntegral`: a Riemann–Stieltjes sum is the integral of a step
  function.
* `tendsto_sum_mul_sub_leftStep_partitionIic`: convergence of the Riemann–Stieltjes sums.
* `tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral`: convergence of the Riemann–Stieltjes
  sums against a function of locally bounded variation, to `stieltjesIntegral`.
* `IsSemimartingale.tendstoInMeasure_sum_partitionIic`: convergence of the first-order sums.
* `IsSemimartingale.tendstoInMeasure_sum_mul_sub_inner`: the cross terms vanish in the limit.
* `IsSemimartingale.tendstoInMeasure_sum_mul_sq`: convergence of the second-order sums.
* `stieltjesIntegral_apply_eq_sum`, `stieltjesIntegral_mul_eq_setIntegral_stieltjesMeasureOfMono`:
  pathwise identities between Stieltjes integrals, from the uniqueness of the limits of the
  Riemann sums.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 25.4.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology RealInnerProductSpace Function

namespace ProbabilityTheory

section RiemannStieltjes

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {g y : ι → ℝ}

/-- **A Riemann–Stieltjes sum is the integral of a step function**: for an increasing
right-continuous `g` and a finite set `G` containing `⊥` and its largest element `t`,
`∑_{d ∈ G} y_{d⁻} (g_d - g_{d⁻}) = ∫_{(⊥, t]} y_{leftStep G s} dg(s)`. -/
lemma sum_mul_sub_leftStep_eq_setIntegral (hg : Monotone g) (hg_rc : IsRightContinuous g)
    (y : ι → ℝ) {G : Finset ι} {t : ι} (ht : t ∈ G) (hle : ∀ d ∈ G, d ≤ t) :
    ∑ d ∈ G, y (leftStep G d) * (g d - g (leftStep G d))
      = ∫ s in Set.Ioc ⊥ t, y (leftStep G s) ∂(stieltjesMeasureOfMono g) := by
  have h_int (d : ι) (hd : d ∈ G) :
      IntegrableOn (fun s ↦ y (leftStep G s)) (Set.Ioc (leftStep G d) d)
        (stieltjesMeasureOfMono g) := by
    refine (integrableOn_const (C := y (leftStep G d)) ?_).congr_fun
      (fun s hs ↦ by rw [leftStep_eq_of_mem_Ioc hs]) measurableSet_Ioc
    rw [stieltjesMeasureOfMono_Ioc hg hg_rc]
    exact ENNReal.ofReal_ne_top
  rw [← iUnion_Ioc_leftStep ht hle, integral_biUnion_finset G (fun _ _ ↦ measurableSet_Ioc)
    (pairwise_disjoint_Ioc_leftStep G) h_int]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ y (leftStep G d))
    fun s hs ↦ by rw [leftStep_eq_of_mem_Ioc hs], setIntegral_const, smul_eq_mul, mul_comm,
    measureReal_def, stieltjesMeasureOfMono_Ioc hg hg_rc, ENNReal.toReal_ofReal
      (sub_nonneg.2 (hg (leftStep_le_self G d)))]

/-- **Convergence of the Riemann–Stieltjes sums**: for an increasing right-continuous `g` and a
càdlàg `y`, `∑_{d} y_{d⁻} (g_d - g_{d⁻})` along the partitions `partitionIic n t` converges to
`∫_{(⊥, t]} y₋ dg`, where `y₋ = y - Δ y` is the left-limit function of `y`. -/
theorem tendsto_sum_mul_sub_leftStep_partitionIic (hg : Monotone g) (hg_rc : IsRightContinuous g)
    (hy : IsCadlag y) (t : ι) :
    Tendsto (fun n ↦ ∑ d ∈ partitionIic n t, y (leftStep (partitionIic n t) d)
        * (g d - g (leftStep (partitionIic n t) d))) atTop
      (𝓝 (∫ s in Set.Ioc ⊥ t, (y s - Δ y s) ∂(stieltjesMeasureOfMono g))) := by
  simp_rw [sum_mul_sub_leftStep_eq_setIntegral hg hg_rc y (mem_partitionIic_self _ t)
    fun _ hd ↦ le_of_mem_partitionIic hd]
  -- `y` is bounded on `[⊥, t]`
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hy
    (Set.Icc_bot (a := t) ▸ isCompact_Icc)).exists_norm_le
  have h_fin : stieltjesMeasureOfMono g (Set.Ioc ⊥ t) ≠ ∞ := by
    rw [stieltjesMeasureOfMono_Ioc hg hg_rc]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ((stieltjesMeasureOfMono g).restrict (Set.Ioc ⊥ t)) :=
    isFiniteMeasure_restrict.2 h_fin
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ ae_of_all _ fun s ↦ hC _ ⟨_, le_of_mem_partitionIic
      (leftStep_mem (bot_mem_partitionIic n t) s), rfl⟩) ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun s hs ↦ hy.tendsto_leftStep_partitionIic hs.2))
  · have h := (integrableOn_finset_iUnion (s := partitionIic n t)
      (f := fun s ↦ y (leftStep (partitionIic n t) s)) (μ := stieltjesMeasureOfMono g)
      (t := fun d ↦ Set.Ioc (leftStep (partitionIic n t) d) d)).2 fun d _ ↦ by
        refine (integrableOn_const (C := y (leftStep (partitionIic n t) d)) ?_).congr_fun
          (fun s hs ↦ by simp only [leftStep_eq_of_mem_Ioc hs]) measurableSet_Ioc
        rw [stieltjesMeasureOfMono_Ioc hg hg_rc]
        exact ENNReal.ofReal_ne_top
    rw [iUnion_Ioc_leftStep (mem_partitionIic_self n t) fun _ hd ↦ le_of_mem_partitionIic hd] at h
    exact h.aestronglyMeasurable

/-- The left values `y s - Δ y s` of a càdlàg function `y` are integrable on `(⊥, T]` against the
Stieltjes measure of an increasing right-continuous function. -/
lemma integrableOn_sub_jump_stieltjesMeasureOfMono (hg : Monotone g) (hg_rc : IsRightContinuous g)
    (hy : IsCadlag y) (T : ι) :
    IntegrableOn (fun s ↦ y s - Δ y s) (Set.Ioc ⊥ T) (stieltjesMeasureOfMono g) := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hy
    (Set.Icc_bot (a := T) ▸ isCompact_Icc)).exists_norm_le
  have h_fin : stieltjesMeasureOfMono g (Set.Ioc ⊥ T) ≠ ∞ := by
    rw [stieltjesMeasureOfMono_Ioc hg hg_rc]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ((stieltjesMeasureOfMono g).restrict (Set.Ioc ⊥ T)) :=
    isFiniteMeasure_restrict.2 h_fin
  have h_meas (n : ℕ) : AEStronglyMeasurable (fun s ↦ y (leftStep (partitionIic n T) s))
      ((stieltjesMeasureOfMono g).restrict (Set.Ioc ⊥ T)) := by
    have h := (integrableOn_finset_iUnion (s := partitionIic n T)
      (f := fun s ↦ y (leftStep (partitionIic n T) s)) (μ := stieltjesMeasureOfMono g)
      (t := fun d ↦ Set.Ioc (leftStep (partitionIic n T) d) d)).2 fun d _ ↦ by
        refine (integrableOn_const (C := y (leftStep (partitionIic n T) d)) ?_).congr_fun
          (fun s hs ↦ by simp only [leftStep_eq_of_mem_Ioc hs]) measurableSet_Ioc
        rw [stieltjesMeasureOfMono_Ioc hg hg_rc]
        exact ENNReal.ofReal_ne_top
    rw [iUnion_Ioc_leftStep (mem_partitionIic_self n T) fun _ hd ↦ le_of_mem_partitionIic hd] at h
    exact h.aestronglyMeasurable
  have h_lim : ∀ᵐ s ∂(stieltjesMeasureOfMono g).restrict (Set.Ioc ⊥ T),
      Tendsto (fun n ↦ y (leftStep (partitionIic n T) s)) atTop (𝓝 (y s - Δ y s)) :=
    (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun s hs ↦ hy.tendsto_leftStep_partitionIic hs.2)
  refine Integrable.mono' (integrable_const C)
    (aestronglyMeasurable_of_tendsto_ae atTop h_meas h_lim) ?_
  filter_upwards [h_lim] with s hs
  exact le_of_tendsto' hs.norm fun n ↦ hC _ ⟨_, le_of_mem_partitionIic
    (leftStep_mem (bot_mem_partitionIic n T) s), rfl⟩

end RiemannStieltjes

section RiemannStieltjesSigned

variable {ι E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {g : ι → F} {y : ι → E}

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] in
/-- On `[⊥, t]`, the step function `s ↦ y (leftStep G s)` is the sum of the indicators of the cells
`(d⁻, d]` of `G` with values `y d⁻`, plus the indicator of `{⊥}` with value `y ⊥`. -/
lemma indicator_bot_add_sum_indicator_Ioc_leftStep {G : Finset ι} {t s : ι} (ht : t ∈ G)
    (hle : ∀ d ∈ G, d ≤ t) (hs : s ≤ t) :
    ({⊥} : Set ι).indicator (fun _ ↦ y ⊥) s
        + ∑ d ∈ G, (Set.Ioc (leftStep G d) d).indicator (fun _ ↦ y (leftStep G d)) s
      = y (leftStep G s) := by
  rcases eq_or_ne s ⊥ with rfl | hs0
  · rw [Set.indicator_of_mem rfl, leftStep_bot, Finset.sum_eq_zero fun d _ ↦
      Set.indicator_of_notMem (fun (h : ⊥ ∈ Set.Ioc (leftStep G d) d) ↦ not_lt_bot h.1) _,
      add_zero]
  have hmem : s ∈ ⋃ d ∈ G, Set.Ioc (leftStep G d) d := by
    rw [iUnion_Ioc_leftStep ht hle]
    exact ⟨bot_lt_iff_ne_bot.2 hs0, hs⟩
  obtain ⟨d₀, hd₀, hsd₀⟩ := Set.mem_iUnion₂.1 hmem
  rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hs0), zero_add,
    Finset.sum_eq_single_of_mem d₀ hd₀ fun d hd hne ↦ Set.indicator_of_notMem
      (fun h ↦ Set.disjoint_left.1 (pairwise_disjoint_Ioc_leftStep G hd hd₀ hne) h hsd₀) _,
    Set.indicator_of_mem hsd₀, leftStep_eq_of_mem_Ioc hsd₀]

/-- **Convergence of the Riemann–Stieltjes sums against a function of locally bounded variation**:
for a right-continuous `g` of locally bounded variation and a càdlàg `y`, the sums
`∑_{d} B (y_{d⁻}, g_d - g_{d⁻})` along the partitions `partitionIic n t` converge to the
Lebesgue–Stieltjes integral `∫_{(⊥, t]} B (y₋, dg)`, where `y₋ = y - Δ y`. -/
theorem tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral (B : E →L[ℝ] F →L[ℝ] G)
    (hg : LocallyBoundedVariationOn g Set.univ) (hg_rc : IsRightContinuous g) (hy : IsCadlag y)
    (t : ι) :
    Tendsto (fun n ↦ ∑ d ∈ partitionIic n t, B (y (leftStep (partitionIic n t) d))
        (g d - g (leftStep (partitionIic n t) d))) atTop
      (𝓝 (stieltjesIntegral B (fun s ↦ y s - Δ y s) g t)) := by
  classical
  set V : ℕ → ι → E := fun n s ↦ ({⊥} : Set ι).indicator (fun _ ↦ y ⊥) s
    + ∑ d ∈ partitionIic n t, (Set.Ioc (leftStep (partitionIic n t) d) d).indicator
      (fun _ ↦ y (leftStep (partitionIic n t) d)) s
  have hV_int (n : ℕ) : stieltjesIntegral B (V n) g t = ∑ d ∈ partitionIic n t,
      B (y (leftStep (partitionIic n t) d)) (g d - g (leftStep (partitionIic n t) d)) := by
    rw [stieltjesIntegral_indicator_bot_add_sum_indicator_Ioc hg hg_rc _
      (fun d _ ↦ leftStep_le_self _ d)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdt := le_of_mem_partitionIic hd
    rw [min_eq_left hdt, min_eq_left ((leftStep_le_self _ d).trans hdt)]
  simp_rw [← hV_int]
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hy
    (Set.Icc_bot (a := t) ▸ isCompact_Icc)).exists_norm_le
  have hV_eq (n : ℕ) (s : ι) (hs : s ≤ t) : V n s = y (leftStep (partitionIic n t) s) :=
    indicator_bot_add_sum_indicator_Ioc_leftStep (mem_partitionIic_self n t)
      (fun _ hd ↦ le_of_mem_partitionIic hd) hs
  have h_supp : ∀ᵐ s ∂(stieltjesMeasureIic g t).variation, s ∈ Set.Ioc ⊥ t := by
    rw [ae_iff]
    exact variation_stieltjesMeasureIic_compl_Ioc_bot hg hg_rc
  refine tendsto_stieltjesIntegral_of_dominated_convergence hg hg_rc (fun _ ↦ C) (fun n ↦ ?_)
    (integrable_const C) (fun n ↦ ?_) ?_
  · exact ((stronglyMeasurable_const.indicator (measurableSet_singleton _)).add
      (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
        stronglyMeasurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable
  · filter_upwards [h_supp] with s hs
    rw [hV_eq n s hs.2]
    exact hC _ ⟨_, le_of_mem_partitionIic (leftStep_mem (bot_mem_partitionIic n t) s), rfl⟩
  · filter_upwards [h_supp] with s hs
    simp_rw [hV_eq _ s hs.2]
    exact hy.tendsto_leftStep_partitionIic hs.2

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The left values `y s - Δ y s` of a càdlàg function `y` are integrable against the Stieltjes
measure on `[⊥, t]` of a right-continuous function of locally bounded variation. -/
lemma integrable_sub_jump_stieltjesMeasureIic (hg : LocallyBoundedVariationOn g Set.univ)
    (hg_rc : IsRightContinuous g) (hy : IsCadlag y) (t : ι) :
    (stieltjesMeasureIic g t).Integrable (fun s ↦ y s - Δ y s) := by
  classical
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hy
    (Set.Icc_bot (a := t) ▸ isCompact_Icc)).exists_norm_le
  set V : ℕ → ι → E := fun n s ↦ ({⊥} : Set ι).indicator (fun _ ↦ y ⊥) s
    + ∑ d ∈ partitionIic n t, (Set.Ioc (leftStep (partitionIic n t) d) d).indicator
      (fun _ ↦ y (leftStep (partitionIic n t) d)) s
  have hV_eq (n : ℕ) (s : ι) (hs : s ≤ t) : V n s = y (leftStep (partitionIic n t) s) :=
    indicator_bot_add_sum_indicator_Ioc_leftStep (mem_partitionIic_self n t)
      (fun _ hd ↦ le_of_mem_partitionIic hd) hs
  have h_supp : ∀ᵐ s ∂(stieltjesMeasureIic g t).variation, s ∈ Set.Ioc ⊥ t := by
    rw [ae_iff]
    exact variation_stieltjesMeasureIic_compl_Ioc_bot hg hg_rc
  have hV_meas (n : ℕ) : AEStronglyMeasurable (V n) (stieltjesMeasureIic g t).variation :=
    ((stronglyMeasurable_const.indicator (measurableSet_singleton _)).add
      (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
        stronglyMeasurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable
  have h_lim : ∀ᵐ s ∂(stieltjesMeasureIic g t).variation,
      Tendsto (fun n ↦ V n s) atTop (𝓝 (y s - Δ y s)) := by
    filter_upwards [h_supp] with s hs
    simp_rw [hV_eq _ s hs.2]
    exact hy.tendsto_leftStep_partitionIic hs.2
  refine Integrable.mono' (integrable_const C)
    (aestronglyMeasurable_of_tendsto_ae atTop hV_meas h_lim) ?_
  filter_upwards [h_lim, h_supp] with s hs hs'
  refine le_of_tendsto' hs.norm fun n ↦ ?_
  rw [hV_eq n s hs'.2]
  exact hC _ ⟨_, le_of_mem_partitionIic (leftStep_mem (bot_mem_partitionIic n t) s), rfl⟩

omit [MeasurableSpace ι] [BorelSpace ι] [NormedSpace ℝ E] in
/-- The left values of a càdlàg function on `[⊥, t]` obey the bounds of the function on
`[⊥, t]`. -/
lemma _root_.IsCadlag.norm_sub_jump_le (hy : IsCadlag y) {t : ι} {C : ℝ}
    (hC : ∀ s ≤ t, ‖y s‖ ≤ C) {s : ι} (hst : s ≤ t) :
    ‖y s - Δ y s‖ ≤ C :=
  le_of_tendsto (hy.tendsto_leftStep_partitionIic hst).norm (Eventually.of_forall fun n ↦
    hC _ (le_of_mem_partitionIic (leftStep_mem (bot_mem_partitionIic n t) s)))

omit [CompleteSpace G] in
/-- **Stieltjes integrals against integrators converging in variation**: if `f N` and `g` are
right-continuous with locally bounded variation and the variation of `g - f N` on `Iic t` tends to
`0`, then `∫_{(⊥, t]} B (y₋, d f_N) → ∫_{(⊥, t]} B (y₋, dg)` for every càdlàg `y`. -/
lemma tendsto_stieltjesIntegral_of_tendsto_eVariationOn (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℕ → ι → F} (hf : ∀ N, LocallyBoundedVariationOn (f N) Set.univ)
    (hf_rc : ∀ N, IsRightContinuous (f N)) (hg : LocallyBoundedVariationOn g Set.univ)
    (hg_rc : IsRightContinuous g) (hy : IsCadlag y) {t : ι}
    (hvar : Tendsto (fun N ↦ eVariationOn (fun u ↦ g u - f N u) (Set.Iic t)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ stieltjesIntegral B (fun s ↦ y s - Δ y s) (f N) t) atTop
      (𝓝 (stieltjesIntegral B (fun s ↦ y s - Δ y s) g t)) := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hy
    (Set.Icc_bot (a := t) ▸ isCompact_Icc)).exists_norm_le
  have hC' : ∀ s ≤ t, ‖y s‖ ≤ C := fun s hs ↦ hC _ ⟨s, hs, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' ⊥ bot_le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_le (N : ℕ) : ‖stieltjesIntegral B (fun s ↦ y s - Δ y s) (f N) t
      - stieltjesIntegral B (fun s ↦ y s - Δ y s) g t‖
      ≤ C * ‖B‖ * (eVariationOn (fun u ↦ g u - f N u) (Set.Iic t)).toReal := by
    have hgf : LocallyBoundedVariationOn (fun u ↦ g u - f N u) Set.univ :=
      LocallyBoundedVariationOn.sub hg (hf N)
    have hgf_rc : IsRightContinuous (fun u ↦ g u - f N u) := fun u ↦ (hg_rc u).sub (hf_rc N u)
    have h_eq : stieltjesIntegral B (fun s ↦ y s - Δ y s) g t
        = stieltjesIntegral B (fun s ↦ y s - Δ y s) (f N) t
          + stieltjesIntegral B (fun s ↦ y s - Δ y s) (fun u ↦ g u - f N u) t := by
      rw [← stieltjesIntegral_add_right (hf N) (hf_rc N) hgf hgf_rc
        (integrable_sub_jump_stieltjesMeasureIic (hf N) (hf_rc N) hy t)
        (integrable_sub_jump_stieltjesMeasureIic hgf hgf_rc hy t)]
      congr 1
      ext u
      simp
    rw [h_eq, sub_add_cancel_left, norm_neg, stieltjesIntegral]
    refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const fun s (hs : s ∈ Set.Ioc ⊥ t) ↦
      hy.norm_sub_jump_le hC' hs.2).trans ?_
    gcongr
    rw [← variation_stieltjesMeasureIic_univ hgf hgf_rc]
    exact measureReal_mono (Set.subset_univ _)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h_le ?_
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvar).const_mul (C * ‖B‖)
  simpa using this

omit [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] in
/-- **Stieltjes integrals against finite combinations of linear forms**: for an integrator
`a = ∑ k, c k • ε k` with values in `E →L[ℝ] ℝ`, a combination of fixed linear forms `ε k` with real
coefficients of locally bounded variation, and a càdlàg integrand `y`,
`∫_{(⊥, t]} y₋ da = ∑ k ∫_{(⊥, t]} (ε k ∘ y)₋ dc k`. -/
lemma stieltjesIntegral_apply_eq_sum {κ : Type*} [Fintype κ] {a : ι → E →L[ℝ] ℝ}
    (ha_bv : LocallyBoundedVariationOn a Set.univ) (ha_rc : IsRightContinuous a)
    {c : κ → ι → ℝ} (hc_bv : ∀ k, LocallyBoundedVariationOn (c k) Set.univ)
    (hc_rc : ∀ k, IsRightContinuous (c k)) {ε : κ → E →L[ℝ] ℝ}
    (ha : ∀ s, a s = ∑ k, c k s • ε k) (hy : IsCadlag y) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ y s - Δ y s) a t
      = ∑ k, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ ε k (y s) - Δ (fun s ↦ ε k (y s)) s) (c k) t := by
  have h_lhs := tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral
    (ContinuousLinearMap.apply ℝ ℝ) ha_bv ha_rc hy t
  have h_rhs := tendsto_finsetSum Finset.univ fun k _ ↦
    tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
      (hc_bv k) (hc_rc k) (hy.continuous_comp (ε k).continuous) t
  refine tendsto_nhds_unique h_lhs (h_rhs.congr fun n ↦ ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [ha, ContinuousLinearMap.apply_apply, ← Finset.sum_sub_distrib, _root_.sum_apply,
    _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.mul_apply', Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] in
/-- For an increasing right-continuous real function `g` and a càdlàg integrand `y`, the Stieltjes
integral `∫_{(⊥, t]} y₋ dg` is the integral of `y₋` with respect to the Stieltjes measure of `g`. -/
lemma stieltjesIntegral_mul_eq_setIntegral_stieltjesMeasureOfMono {g y : ι → ℝ} (hg : Monotone g)
    (hg_rc : IsRightContinuous g) (hy : IsCadlag y) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ y s - Δ y s) g t
      = ∫ s in Set.Ioc ⊥ t, (y s - Δ y s) ∂(stieltjesMeasureOfMono g) := by
  refine tendsto_nhds_unique (tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral
    (ContinuousLinearMap.mul ℝ ℝ) ((hg.monotoneOn _).locallyBoundedVariationOn) hg_rc hy t) ?_
  simpa only [ContinuousLinearMap.mul_apply'] using
    tendsto_sum_mul_sub_leftStep_partitionIic hg hg_rc hy t

end RiemannStieltjesSigned

section InMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Convergence in measure of real random variables is stable under continuous functions of two
variables. -/
lemma _root_.MeasureTheory.TendstoInMeasure.comp₂ {E₁ E₂ E₃ : Type*} [PseudoMetricSpace E₁]
    [PseudoMetricSpace E₂] [PseudoMetricSpace E₃] [IsFiniteMeasure P] {f₁ : ℕ → Ω → E₁}
    {f₂ : ℕ → Ω → E₂} {g₁ : Ω → E₁} {g₂ : Ω → E₂}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂)
    (hf₁ : ∀ n, AEStronglyMeasurable (f₁ n) P) (hf₂ : ∀ n, AEStronglyMeasurable (f₂ n) P)
    {h : E₁ → E₂ → E₃} (hh : Continuous fun p : E₁ × E₂ ↦ h p.1 p.2) :
    TendstoInMeasure P (fun n ω ↦ h (f₁ n ω) (f₂ n ω)) atTop (fun ω ↦ h (g₁ ω) (g₂ ω)) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n ↦
    hh.comp_aestronglyMeasurable ((hf₁ n).prodMk (hf₂ n))]
  intro ns hns
  obtain ⟨ns₁, hns₁, h1⟩ := (exists_seq_tendstoInMeasure_atTop_iff hf₁).1 h₁ ns hns
  obtain ⟨ns₂, hns₂, h2⟩ := (exists_seq_tendstoInMeasure_atTop_iff hf₂).1 h₂ (ns ∘ ns₁)
    (hns.comp hns₁)
  refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
  filter_upwards [h1, h2] with ω hω1 hω2
  exact (hh.tendsto _).comp ((hω1.comp hns₂.tendsto_atTop).prodMk_nhds hω2)

/-- Convergence in measure is stable under sums. -/
lemma _root_.MeasureTheory.TendstoInMeasure.add' {E : Type*} [SeminormedAddCommGroup E]
    [IsFiniteMeasure P] {f₁ f₂ : ℕ → Ω → E} {g₁ g₂ : Ω → E}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂)
    (hf₁ : ∀ n, AEStronglyMeasurable (f₁ n) P) (hf₂ : ∀ n, AEStronglyMeasurable (f₂ n) P) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun ω ↦ g₁ ω + g₂ ω) :=
  h₁.comp₂ h₂ hf₁ hf₂ (h := fun a b ↦ a + b) (by fun_prop)

/-- Convergence in measure is stable under differences. -/
lemma _root_.MeasureTheory.TendstoInMeasure.sub' {E : Type*} [SeminormedAddCommGroup E]
    [IsFiniteMeasure P] {f₁ f₂ : ℕ → Ω → E} {g₁ g₂ : Ω → E}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂)
    (hf₁ : ∀ n, AEStronglyMeasurable (f₁ n) P) (hf₂ : ∀ n, AEStronglyMeasurable (f₂ n) P) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω - f₂ n ω) atTop (fun ω ↦ g₁ ω - g₂ ω) :=
  h₁.comp₂ h₂ hf₁ hf₂ (h := fun a b ↦ a - b) (by fun_prop)

/-- **Passing to the limit in an inequality between sequences converging in measure.** -/
lemma _root_.MeasureTheory.TendstoInMeasure.ae_le_of_eventually_le [IsFiniteMeasure P]
    {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂)
    (hf₁ : ∀ n, AEStronglyMeasurable (f₁ n) P) (hf₂ : ∀ n, AEStronglyMeasurable (f₂ n) P)
    (hle : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, f₁ n ω ≤ f₂ n ω) :
    ∀ᵐ ω ∂P, g₁ ω ≤ g₂ ω := by
  obtain ⟨ns, hns, h⟩ := (exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ (hf₁ n).prodMk (hf₂ n))).1 (h₁.comp₂ h₂ hf₁ hf₂ (h := fun a b ↦ (a, b))
      (by fun_prop)) id strictMono_id
  obtain ⟨N, hN⟩ := eventually_atTop.1 hle
  have h_all : ∀ᵐ ω ∂P, ∀ n, N ≤ ns n → f₁ (ns n) ω ≤ f₂ (ns n) ω :=
    ae_all_iff.2 fun n ↦ by
      by_cases hn : N ≤ ns n
      · filter_upwards [hN (ns n) hn] with ω hω _ using hω
      · exact ae_of_all _ fun ω h ↦ absurd h hn
  filter_upwards [h, h_all] with ω hω hω_le
  refine le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hω)
    ((continuous_snd.tendsto _).comp hω) ?_
  filter_upwards [(hns.tendsto_atTop.eventually_ge_atTop N)] with n hn
  exact hω_le n hn

/-- Convergence in measure is stable under finite sums. -/
lemma _root_.MeasureTheory.tendstoInMeasure_finsetSum {E : Type*} [SeminormedAddCommGroup E]
    [IsFiniteMeasure P] {κ : Type*} (s : Finset κ) {f : κ → ℕ → Ω → E} {g : κ → Ω → E}
    (h : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (g i))
    (hf : ∀ i ∈ s, ∀ n, AEStronglyMeasurable (f i n) P) :
    TendstoInMeasure P (fun n ω ↦ ∑ i ∈ s, f i n ω) atTop (fun ω ↦ ∑ i ∈ s, g i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add'
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (hf a (Finset.mem_insert_self a s)) fun n ↦ Finset.aestronglyMeasurable_fun_sum s
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) n

/-- Convergence uniformly on compacts in probability implies convergence in measure at each
time. -/
lemma TendstoUcp.tendstoInMeasure {ι G : Type*} [Preorder ι] [NormedAddCommGroup G]
    {Y : ℕ → ι → Ω → G} {Y' : ι → Ω → G} (h : TendstoUcp P Y Y') (t : ι) :
    TendstoInMeasure P (fun n ↦ Y n t) atTop (Y' t) := by
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h t ε hε)
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω (hω : ε ≤ ‖Y n t ω - Y' t ω‖ₑ) ↦ ?_
  exact hω.trans (le_iSup₂ (f := fun (s : ι) (_ : s ≤ t) ↦ ‖Y n s ω - Y' s ω‖ₑ) t le_rfl)

/-- **Approximation lemma for convergence in measure**: if `f' N n → g' N` for each `N`,
`g' N → g`, and `‖f n - f' N n‖ ≤ e N n` where `e N n → e' N` and `e' N → 0`, all in measure,
then `f n → g` in measure. -/
lemma _root_.MeasureTheory.tendstoInMeasure_of_approx {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → Ω → E} {g : Ω → E}
    {f' : ℕ → ℕ → Ω → E} {g' : ℕ → Ω → E} {e : ℕ → ℕ → Ω → ℝ} {e' : ℕ → Ω → ℝ}
    (hf' : ∀ N, TendstoInMeasure P (f' N) atTop (g' N)) (hg' : TendstoInMeasure P g' atTop g)
    (hle : ∀ N n, ∀ᵐ ω ∂P, ‖f n ω - f' N n ω‖ ≤ e N n ω)
    (he : ∀ N, TendstoInMeasure P (e N) atTop (e' N)) (he' : TendstoInMeasure P e' atTop 0) :
    TendstoInMeasure P f atTop g := by
  simp only [tendstoInMeasure_iff_dist] at hf' hg' he he' ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  set η := δ / 2 / 2
  have hη : 0 < η := ENNReal.half_pos (ENNReal.half_pos hδ.ne').ne'
  have hηδ : η + η + (η + η) = δ := by simp only [η, ENNReal.add_halves]
  have hε3 : 0 < ε / 3 := by positivity
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨N, hN1, hN2⟩ := ((ENNReal.tendsto_nhds_zero.1 (hg' _ hε3) η hη).and
    (ENNReal.tendsto_nhds_zero.1 (he' _ hε6) η hη)).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hf' N _ hε3) η hη,
    ENNReal.tendsto_nhds_zero.1 (he N _ hε6) η hη] with n hn1 hn2
  have hZ : P {ω | ¬ ‖f n ω - f' N n ω‖ ≤ e N n ω} = 0 := ae_iff.1 (hle N n)
  calc P {ω | ε ≤ dist (f n ω) (g ω)}
      ≤ P (({ω | ε / 6 ≤ dist (e N n ω) (e' N ω)}
          ∪ {ω | ε / 6 ≤ dist (e' N ω) ((0 : Ω → ℝ) ω)})
        ∪ ({ω | ε / 3 ≤ dist (f' N n ω) (g' N ω)} ∪ {ω | ε / 3 ≤ dist (g' N ω) (g ω)})
        ∪ {ω | ¬ ‖f n ω - f' N n ω‖ ≤ e N n ω}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra h_not
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at h_not hω
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h_not
        rw [Real.dist_eq] at h1
        rw [Pi.zero_apply, Real.dist_eq, sub_zero] at h2
        obtain ⟨-, h1'⟩ := abs_lt.1 h1
        obtain ⟨-, h2'⟩ := abs_lt.1 h2
        have h_tri := dist_triangle4 (f n ω) (f' N n ω) (g' N ω) (g ω)
        rw [dist_eq_norm (f n ω) (f' N n ω)] at h_tri
        linarith
    _ ≤ P {ω | ε / 6 ≤ dist (e N n ω) (e' N ω)}
          + P {ω | ε / 6 ≤ dist (e' N ω) ((0 : Ω → ℝ) ω)}
        + (P {ω | ε / 3 ≤ dist (f' N n ω) (g' N ω)} + P {ω | ε / 3 ≤ dist (g' N ω) (g ω)})
        + P {ω | ¬ ‖f n ω - f' N n ω‖ ≤ e N n ω} :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) (measure_union_le _ _))) le_rfl)
    _ ≤ η + η + (η + η) + 0 :=
        add_le_add (add_le_add (add_le_add hn2 hN2) (add_le_add hn1 hN1)) hZ.le
    _ = δ := by rw [add_zero, hηδ]

end InMeasure

section Helpers

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

omit [OrderTopology ι] in
/-- A process with almost surely càdlàg paths and strongly measurable values is indistinguishable
from a process with càdlàg paths and strongly measurable values. -/
lemma exists_isCadlag_ae_eq [TopologicalSpace F] [Zero F] {I : ι → Ω → F}
    (hI : ∀ t, StronglyMeasurable (I t)) (hI_cadlag : ∀ᵐ ω ∂P, IsCadlag (I · ω)) :
    ∃ I' : ι → Ω → F, (∀ t, StronglyMeasurable (I' t)) ∧ (∀ ω, IsCadlag (I' · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, I' t ω = I t ω := by
  classical
  obtain ⟨N, hN_sub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hI_cadlag)
  refine ⟨fun t ω ↦ if ω ∈ Nᶜ then I t ω else 0, fun t ↦ (hI t).ite hN.compl
    stronglyMeasurable_const, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ Nᶜ
    · simp only [hω, ite_true]
      exact not_not.1 fun h ↦ hω (hN_sub h)
    · simp only [hω, ite_false]
      exact IsCadlag.const
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp [hω]

/-- The left-limit process of a product is the product of the left-limit processes. -/
lemma leftLimProcess_smul_apply [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : ι → Ω → ℝ}
    {X : ι → Ω → F} {t : ι} {ω : Ω} (hY : ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l))
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (fun s ω ↦ Y s ω • X s ω) t ω = leftLimProcess Y t ω • leftLimProcess X t ω := by
  set f : ι → ℝ × F := fun s ↦ (Y s ω, X s ω)
  have hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
    obtain ⟨a, ha⟩ := hY
    obtain ⟨b, hb⟩ := hX
    exact ⟨(a, b), ha.prodMk_nhds hb⟩
  have h1 : (Δ f t).1 = Δ (Y · ω) t := ((ContinuousLinearMap.fst ℝ ℝ F).jump_comp hf).symm
  have h2 : (Δ f t).2 = Δ (X · ω) t := ((ContinuousLinearMap.snd ℝ ℝ F).jump_comp hf).symm
  have h3 : Δ (fun s ↦ Y s ω • X s ω) t
      = Y t ω • X t ω - (f t - Δ f t).1 • (f t - Δ f t).2 :=
    jump_comp_of_continuous (g := fun p : ℝ × F ↦ p.1 • p.2) (by fun_prop) hf
  rw [leftLimProcess_apply, leftLimProcess_apply, leftLimProcess_apply, h3, Prod.fst_sub,
    Prod.snd_sub, h1, h2, sub_sub_cancel]

/-- The left-limit process of the composition of a process with left limits with a continuous
function is the composition of its left-limit process with that function. -/
lemma leftLimProcess_comp_apply {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {g : E → G} (hg : Continuous g) {Y : ι → Ω → E} {s : ι} {ω : Ω}
    (hY : ∃ l, Tendsto (Y · ω) (𝓝[<] s) (𝓝 l)) :
    leftLimProcess (fun s ω ↦ g (Y s ω)) s ω = g (leftLimProcess Y s ω) := by
  rw [leftLimProcess_apply, leftLimProcess_apply, jump_comp_of_continuous hg hY, sub_sub_cancel]

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- A process dominated by a process with paths bounded on the intervals `Iic t` also has paths
bounded on these intervals. -/
lemma bddAbove_image_norm_of_le {M : Type*} [Norm M] {V : ι → Ω → M} {Φ : ι → Ω → ℝ}
    (hΦ_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖Φ s ω‖) '' Set.Iic t))
    (hle : ∀ s ω, ‖V s ω‖ ≤ Φ s ω) (ω : Ω) (u : ι) :
    BddAbove ((fun s ↦ ‖V s ω‖) '' Set.Iic u) := by
  obtain ⟨C, hC⟩ := hΦ_bdd ω u
  exact ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact (hle s ω).trans ((Real.le_norm_self _).trans
    (hC ⟨s, hs, rfl⟩))⟩

/-- The left-limit process of a continuous function of two processes with left limits is that
function of their left-limit processes. -/
lemma leftLimProcess_comp₂_apply {E₁ E₂ M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup M] {φ : E₁ → E₂ → M}
    (hφ : Continuous fun p : E₁ × E₂ ↦ φ p.1 p.2) {Y₁ : ι → Ω → E₁} {Y₂ : ι → Ω → E₂} {t : ι}
    {ω : Ω} (h₁ : ∃ l, Tendsto (Y₁ · ω) (𝓝[<] t) (𝓝 l))
    (h₂ : ∃ l, Tendsto (Y₂ · ω) (𝓝[<] t) (𝓝 l)) :
    leftLimProcess (fun s ω ↦ φ (Y₁ s ω) (Y₂ s ω)) t ω
      = φ (leftLimProcess Y₁ t ω) (leftLimProcess Y₂ t ω) := by
  set f : ι → E₁ × E₂ := fun s ↦ (Y₁ s ω, Y₂ s ω)
  have hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨(a, b), ha.prodMk_nhds hb⟩
  have e1 : (Δ f t).1 = Δ (Y₁ · ω) t := ((ContinuousLinearMap.fst ℝ E₁ E₂).jump_comp hf).symm
  have e2 : (Δ f t).2 = Δ (Y₂ · ω) t := ((ContinuousLinearMap.snd ℝ E₁ E₂).jump_comp hf).symm
  have e3 : Δ (fun s ↦ φ (Y₁ s ω) (Y₂ s ω)) t
      = φ (Y₁ t ω) (Y₂ t ω) - φ (f t - Δ f t).1 (f t - Δ f t).2 :=
    jump_comp_of_continuous (g := fun p : E₁ × E₂ ↦ φ p.1 p.2) hφ hf
  rw [leftLimProcess_apply, leftLimProcess_apply, leftLimProcess_apply, e3, Prod.fst_sub,
    Prod.snd_sub, e1, e2, sub_sub_cancel]

/-- **A measurable bound for a càdlàg process on `[⊥, t]`**. -/
lemma exists_measurable_bound_of_isCadlag [SecondCountableTopology ι] {E : Type*}
    [NormedAddCommGroup E] {Y : ι → Ω → E} (hY : ∀ s, StronglyMeasurable (Y s))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (t : ι) :
    ∃ C : Ω → ℝ, Measurable C ∧ ∀ ω, ∀ s ≤ t, ‖Y s ω‖ ≤ C ω := by
  set D : Set ι := insert t {d ∈ denseSet ι | d ≤ t}
  have hD : D.Countable := ((denseSet_countable ι).mono (Set.sep_subset _ _)).insert t
  have : Countable D := hD.to_subtype
  have hDt (d : D) : (d : ι) ≤ t :=
    (Set.mem_insert_iff.1 d.property).elim (fun h ↦ le_of_eq h)
      (fun h ↦ (Set.mem_sep_iff.1 h).2)
  refine ⟨fun ω ↦ ⨆ d : D, ‖Y d ω‖, Measurable.iSup fun d ↦ (hY d).norm.measurable,
    fun ω s hst ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun d : D ↦ ‖Y d ω‖) := by
    obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact (hY_cadlag ω)
      (Set.Icc_bot (a := t) ▸ isCompact_Icc)).exists_norm_le
    refine ⟨C, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact hC _ ⟨d, hDt d, rfl⟩
  have h_le (d : ι) (hd : d ∈ D) : ‖Y d ω‖ ≤ ⨆ d : D, ‖Y d ω‖ :=
    le_ciSup (f := fun d : D ↦ ‖Y d ω‖) hbdd ⟨d, hd⟩
  rcases hst.eq_or_lt with rfl | hlt
  · exact h_le s (Set.mem_insert s _)
  · have := le_zero_of_forall_mem_denseSet (f := fun u ↦ ‖Y u ω‖ - ⨆ d : D, ‖Y d ω‖)
      (((hY_cadlag ω).isRightContinuous s).norm.sub continuousWithinAt_const) (S := Set.Iic t)
      hlt.le (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)) fun d hd hdt ↦ by
        have := h_le d (Set.mem_insert_of_mem _ ⟨hd, hdt⟩)
        linarith
    linarith

end Helpers

section FirstOrder

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

/-- **Riemann sums converge in probability to the stochastic integral**: for a semimartingale `X`
and an adapted process `Y` with càdlàg paths, the sums `∑_{d} B (Y_{d⁻}, X_d - X_{d⁻})` along the
partitions `partitionIic n t` converge in probability to `∫_{(⊥, t]} B (Y₋, dX)`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_partitionIic (hX : IsSemimartingale X 𝓕 P)
    {Y : ι → Ω → E} (hY : StronglyAdapted 𝓕 Y) (hY_cadlag : ∀ ω, IsCadlag (Y · ω))
    (B : E →L[ℝ] F →L[ℝ] G) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        B (Y (leftStep (partitionIic n t) d) ω) (X d ω - X (leftStep (partitionIic n t) d) ω))
      atTop (stochIntegral B (leftLimProcess Y) X 𝓕 P t) := by
  classical
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  refine ((tendstoUcp_stochIntegral_comp_leftStep hX.isRightContinuous hX.stronglyMeasurable hA hY
    hY_cadlag).tendstoInMeasure t).congr_left fun n ↦ ?_
  filter_upwards [ae_stochIntegral_comp_leftStep hX.isCadlag hX.stronglyMeasurable hA hY
    (denseFinset ι n) t] with ω hω
  rw [hω, insert_insert_filter_lt_denseFinset, sum_gridNext_eq_sum_leftStep
    (bot_mem_partitionIic n t) (fun a b ↦ B (Y a ω) (X b ω - X a ω)) fun _ ↦ by simp]

end FirstOrder

section SecondOrder

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X Y : ι → Ω → F}

/-- **Riemann sums of the cross term, bilinear version** (Métivier, 25.4): let `X` be a
semimartingale with values in a Hilbert space, `U` an adapted process with càdlàg paths,
`B : E →L F →L G` with `G` a Hilbert space, `I = ∫ B (U₋, dX)`, and `W` an adapted process with
càdlàg paths, paired with `G` through `C`. Along the partitions `partitionIic n t`, the sums
`∑_{d} C (W_{d⁻}) (I_d - I_{d⁻} - B (U_{d⁻}) (X_d - X_{d⁻}))` converge to `0` in probability: both
`∑_{d} C (W_{d⁻}) (I_d - I_{d⁻})` and `∑_{d} C (W_{d⁻}) (B (U_{d⁻}) (X_d - X_{d⁻}))` converge to
`∫ C (W₋) (B (U₋) dX)`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_sub_stochIntegral {E K G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (hX : IsSemimartingale X 𝓕 P) {U : ι → Ω → E} (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (B : E →L[ℝ] F →L[ℝ] G) {W : ι → Ω → K}
    (hW : StronglyAdapted 𝓕 W) (hW_cadlag : ∀ ω, IsCadlag (W · ω)) (C : K →L[ℝ] G →L[ℝ] ℝ)
    (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t, C (W (leftStep (partitionIic n t) d) ω)
        (stochIntegral B (leftLimProcess U) X 𝓕 P d ω
          - stochIntegral B (leftLimProcess U) X 𝓕 P (leftStep (partitionIic n t) d) ω
          - B (U (leftStep (partitionIic n t) d) ω)
            (X d ω - X (leftStep (partitionIic n t) d) ω)))
      atTop 0 := by
  classical
  -- instance search does not find the norm of `K →L E →L (F →L ℝ)` unaided
  let _ : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  -- the bilinear maps of the associativity
  obtain ⟨B₄, hB₄⟩ : ∃ B₄ : (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ, ∀ y x, B₄ y x = y x :=
    ⟨(ContinuousLinearMap.apply ℝ ℝ).flip, fun _ _ ↦ rfl⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B₃ : K →L[ℝ] E →L[ℝ] (F →L[ℝ] ℝ), ∀ w u x, B₃ w u x = C w (B u x) :=
    ⟨(ContinuousLinearMap.compL ℝ F G ℝ).bilinearComp C B, fun _ _ _ ↦ rfl⟩
  have hB : ∀ (w : K) (u : E) (x : F), C w (B u x) = B₄ (B₃ w u) x := fun w u x ↦ by
    rw [hB₄, hB₃]
  -- a common control process of `X` for `B` and `B₄`
  obtain ⟨A₁, hA₁⟩ := hX.exists_isControlProcess B
  obtain ⟨A₄, hA₄⟩ := hX.exists_isControlProcess B₄
  have hA : IsControlProcess B X (A₁ + A₄) 𝓕 P :=
    hA₁.add_right hA₄.adapted hA₄.nonneg hA₄.monotone hA₄.isRightContinuous
  have hA' : IsControlProcess B₄ X (A₁ + A₄) 𝓕 P := by
    rw [add_comm]
    exact hA₄.add_right hA₁.adapted hA₁.nonneg hA₁.monotone hA₁.isRightContinuous
  set I := stochIntegral B (leftLimProcess U) X 𝓕 P
  have hUl_pred := hU.isStronglyPredictable_leftLimProcess_of_isCadlag hU_cadlag
  obtain ⟨ΦU, hΦU, hΦU_bdd, -, hΦU_lim⟩ :=
    exists_isStronglyPredictable_norm_comp_leftStep_le hU hU_cadlag
  obtain ⟨ΦW, hΦW, hΦW_bdd, hΦW_step, hΦW_lim⟩ :=
    exists_isStronglyPredictable_norm_comp_leftStep_le hW hW_cadlag
  have hUl_bdd := bddAbove_image_norm_of_le hΦU_bdd hΦU_lim
  have hV : IsControlIntegrable 𝓕 (A₁ + A₄) (leftLimProcess U) :=
    IsControlIntegrable.of_bddAbove hUl_pred hUl_bdd
  -- a càdlàg modification of `I`, and its control process for `C`
  obtain ⟨I', hI'_meas, hI'_cadlag, hI'_eq⟩ := exists_isCadlag_ae_eq
    (stronglyMeasurable_stochIntegral hX.stronglyMeasurable)
    (hX.ae_isCadlag_stochIntegral ⟨_, hA, hV⟩)
  have hAI := isControlProcess_stochIntegral hX.isRightContinuous hX.stronglyMeasurable hA hA' hB
    hV (S := I') hI'_eq
  -- the processes of the decomposition
  have hB₃_cont : Continuous fun p : K × E ↦ B₃ p.1 p.2 := B₃.continuous₂
  let Wn : ℕ → ι → Ω → K := fun n s ω ↦ W (leftStep (denseFinset ι n) s) ω
  let Z : ι → Ω → F →L[ℝ] ℝ := fun s ω ↦ B₃ (W s ω) (U s ω)
  have hZ : StronglyAdapted 𝓕 Z := by
    intro s
    have h1 : StronglyMeasurable[𝓕 s] (fun ω ↦ (W s ω, U s ω)) := (hW s).prodMk (hU s)
    exact hB₃_cont.comp_stronglyMeasurable h1
  have hZ_cadlag (ω : Ω) : IsCadlag (Z · ω) :=
    (hW_cadlag ω).continuous_comp₂ (hU_cadlag ω) (φ := fun w u ↦ B₃ w u) hB₃_cont
  let An : ℕ → Ω → ℝ := fun n ω ↦ stochIntegral B₄
    (fun s ω ↦ B₃ (Wn n s ω) (leftLimProcess U s ω)) X 𝓕 P t ω
  let Bn : ℕ → Ω → ℝ := fun n ω ↦ stochIntegral B₄
    (fun s ω ↦ Z (leftStep (denseFinset ι n) s) ω) X 𝓕 P t ω
  let L : Ω → ℝ := fun ω ↦ stochIntegral B₄
    (fun s ω ↦ B₃ (leftLimProcess W s ω) (leftLimProcess U s ω)) X 𝓕 P t ω
  -- the Riemann sums are `An - Bn`
  have h_id (n : ℕ) : ∀ᵐ ω ∂P, An n ω - Bn n ω
      = ∑ d ∈ partitionIic n t, C (W (leftStep (partitionIic n t) d) ω)
        (I d ω - I (leftStep (partitionIic n t) d) ω
          - B (U (leftStep (partitionIic n t) d) ω)
            (X d ω - X (leftStep (partitionIic n t) d) ω)) := by
    have hW_pred : IsStronglyPredictable 𝓕 (Wn n) :=
      hW.isStronglyPredictable_comp_leftStep (denseFinset ι n)
    have hW_bdd := bddAbove_image_norm_of_le hΦW_bdd (hΦW_step n)
    filter_upwards [ae_stochIntegral_comp_leftStep hX.isCadlag hX.stronglyMeasurable hA' hZ
        (denseFinset ι n) t,
      ae_stochIntegral_comp_leftStep (B := C) hI'_cadlag hI'_meas hAI hW (denseFinset ι n) t,
      hX.ae_stochIntegral_stochIntegral hB hUl_pred hUl_bdd
        (fun ω ↦ (hI'_cadlag ω).isRightContinuous) hI'_meas hI'_eq hW_pred hW_bdd,
      hI'_eq] with ω hBω hIω hAω hI'ω
    have hA_eq : An n ω = ∑ d ∈ partitionIic n t, C (W (leftStep (partitionIic n t) d) ω)
        (I d ω - I (leftStep (partitionIic n t) d) ω) := by
      simp only [An]
      rw [← hAω t, hIω, insert_insert_filter_lt_denseFinset,
        sum_gridNext_eq_sum_leftStep (bot_mem_partitionIic n t)
          (fun a b ↦ C (W a ω) (I' b ω - I' a ω)) fun _ ↦ by simp]
      simp only [hI'ω]
      rfl
    have hB_eq : Bn n ω = ∑ d ∈ partitionIic n t, C (W (leftStep (partitionIic n t) d) ω)
        (B (U (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)) := by
      simp only [Bn]
      rw [hBω, insert_insert_filter_lt_denseFinset,
        sum_gridNext_eq_sum_leftStep (bot_mem_partitionIic n t)
          (fun a b ↦ B₄ (Z a ω) (X b ω - X a ω)) fun _ ↦ by simp]
      simp only [Z, hB₄, hB₃]
    rw [hA_eq, hB_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [map_sub]
  -- the convergence of `An`
  have hW_lim (s : ι) (ω : Ω) : Tendsto (fun n ↦ Wn n s ω) atTop (𝓝 (leftLimProcess W s ω)) :=
    tendsto_comp_leftStep_denseFinset (fun ω t ↦ (hW_cadlag ω).tendsto_nhdsLT t) s ω
  have hpred {V : ι → Ω → K} (hV : IsStronglyPredictable 𝓕 V) :
      IsStronglyPredictable 𝓕 (fun s ω ↦ B₃ (V s ω) (leftLimProcess U s ω)) := by
    unfold IsStronglyPredictable at hV hUl_pred ⊢
    exact hB₃_cont.comp_stronglyMeasurable (hV.prodMk hUl_pred)
  have hΦ_bdd : ∀ ω u, BddAbove ((fun s ↦ ‖(‖B₃‖ • (ΦW * ΦU)) s ω‖) '' Set.Iic u) := by
    intro ω u
    obtain ⟨CW, hCW⟩ := hΦW_bdd ω u
    obtain ⟨CU, hCU⟩ := hΦU_bdd ω u
    refine ⟨‖B₃‖ * (CW * CU), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, norm_mul, norm_norm]
    gcongr
    · exact (norm_nonneg _).trans (hCW ⟨s, hs, rfl⟩)
    · exact hCW ⟨s, hs, rfl⟩
    · exact hCU ⟨s, hs, rfl⟩
  have hA_lim : TendstoInMeasure P An atTop L := by
    refine (hX.tendstoUcp_stochIntegral (B := B₄) (Φ := ‖B₃‖ • (ΦW * ΦU))
      (fun n ↦ hpred (hW.isStronglyPredictable_comp_leftStep (denseFinset ι n)))
      ((hΦW.mul hΦU).const_smul _) hΦ_bdd (fun n s ω ↦ ?_) fun s ω ↦ ?_).tendstoInMeasure t
    · simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      refine (B₃.le_opNorm₂ _ _).trans ?_
      rw [mul_assoc]
      gcongr
      · exact (norm_nonneg _).trans (hΦW_step n s ω)
      · exact hΦW_step n s ω
      · exact hΦU_lim s ω
    · exact ((B₃.flip (leftLimProcess U s ω)).continuous.tendsto _).comp (hW_lim s ω)
  -- the convergence of `Bn`
  have hB_lim : TendstoInMeasure P Bn atTop L := by
    have h := (tendstoUcp_stochIntegral_comp_leftStep hX.isRightContinuous hX.stronglyMeasurable
      hA' hZ hZ_cadlag).tendstoInMeasure t
    have hZl : leftLimProcess Z = fun s ω ↦ B₃ (leftLimProcess W s ω) (leftLimProcess U s ω) := by
      funext s ω
      exact leftLimProcess_comp₂_apply (φ := fun w u ↦ B₃ w u) (by exact hB₃_cont)
        ((hW_cadlag ω).tendsto_nhdsLT s) ((hU_cadlag ω).tendsto_nhdsLT s)
    rw [hZl] at h
    exact h
  -- conclusion
  have hAn_meas (n : ℕ) : AEStronglyMeasurable (An n) P :=
    (stronglyMeasurable_stochIntegral hX.stronglyMeasurable t).aestronglyMeasurable
  have hBn_meas (n : ℕ) : AEStronglyMeasurable (Bn n) P :=
    (stronglyMeasurable_stochIntegral hX.stronglyMeasurable t).aestronglyMeasurable
  refine ((hA_lim.sub' hB_lim hAn_meas hBn_meas).congr_left h_id).congr_right
    (ae_of_all _ fun ω ↦ ?_)
  simp

/-- **Riemann sums of the cross term** (Métivier, 25.4): for semimartingales `X` and `Y` with values
in a Hilbert space and an adapted real process `W` with càdlàg paths, along the partitions
`partitionIic n t`, the sums `∑_{d} W_{d⁻} (I_d - I_{d⁻} - ⟪X_{d⁻}, Y_d - Y_{d⁻}⟫)`, where
`I = ∫ ⟪X₋, dY⟫`, converge to `0` in probability: both `∑_{d} W_{d⁻} (I_d - I_{d⁻})` and
`∑_{d} W_{d⁻} ⟪X_{d⁻}, Y_d - Y_{d⁻}⟫` converge to `∫ ⟪W₋ X₋, dY⟫`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_mul_sub_inner (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) {W : ι → Ω → ℝ} (hW : StronglyAdapted 𝓕 W)
    (hW_cadlag : ∀ ω, IsCadlag (W · ω)) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t, W (leftStep (partitionIic n t) d) ω
        * (stochIntegral (innerSL ℝ) (leftLimProcess X) Y 𝓕 P d ω
          - stochIntegral (innerSL ℝ) (leftLimProcess X) Y 𝓕 P (leftStep (partitionIic n t) d) ω
          - ⟪X (leftStep (partitionIic n t) d) ω, Y d ω - Y (leftStep (partitionIic n t) d) ω⟫))
      atTop 0 := by
  exact hY.tendstoInMeasure_sum_sub_stochIntegral hX.stronglyAdapted hX.isCadlag (innerSL ℝ) hW
      hW_cadlag (ContinuousLinearMap.mul ℝ ℝ) t

/-- **Riemann sums against the quadratic variation** (Métivier, 25.4): for a semimartingale `X` with
values in a Hilbert space and an adapted real process `Y` with càdlàg paths, the sums
`∑_{d} Y_{d⁻} ‖X_d - X_{d⁻}‖²` along the partitions `partitionIic n t` converge in probability to
`∫_{(⊥, t]} Y₋ d[X]`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_mul_sq (hX : IsSemimartingale X 𝓕 P)
    {Y : ι → Ω → ℝ} (hY : StronglyAdapted 𝓕 Y) (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t, Y (leftStep (partitionIic n t) d) ω
        * ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2) atTop
      (fun ω ↦ ∫ s in Set.Ioc ⊥ t, (Y s ω - Δ (Y · ω) s)
        ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) := by
  classical
  set I := stochIntegral (innerSL ℝ) (leftLimProcess X) X 𝓕 P
  set Cn : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t, Y (leftStep (partitionIic n t) d) ω
    * (semimartQuadVariation X 𝓕 P d ω
      - semimartQuadVariation X 𝓕 P (leftStep (partitionIic n t) d) ω)
  set Dn : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t, Y (leftStep (partitionIic n t) d) ω
    * (I d ω - I (leftStep (partitionIic n t) d) ω
      - ⟪X (leftStep (partitionIic n t) d) ω, X d ω - X (leftStep (partitionIic n t) d) ω⟫)
  -- the decomposition of the Riemann sums
  have h_id (n : ℕ) (ω : Ω) : Cn n ω + 2 * Dn n ω
      = ∑ d ∈ partitionIic n t, Y (leftStep (partitionIic n t) d) ω
        * ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2 := by
    simp only [Cn, Dn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [semimartQuadVariation, I]
    set a := X (leftStep (partitionIic n t) d) ω
    set b := X d ω
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    linear_combination (2 * Y (leftStep (partitionIic n t) d) ω) * real_inner_comm a b
  -- measurability
  have hY_sm (s : ι) : StronglyMeasurable (Y s) := (hY s).mono (𝓕.le s)
  have hX_sm (s : ι) : StronglyMeasurable (X s) := hX.stronglyMeasurable s
  have hI_sm (s : ι) : StronglyMeasurable (I s) := stronglyMeasurable_stochIntegral hX_sm s
  have hQ_sm (s : ι) : StronglyMeasurable (semimartQuadVariation X 𝓕 P s) :=
    (hX.stronglyAdapted_semimartQuadVariation s).mono (𝓕.le s)
  have hCn_meas (n : ℕ) : AEStronglyMeasurable (Cn n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hY_sm _).mul
      ((hQ_sm _).sub (hQ_sm _))).aestronglyMeasurable
  have hDn_meas (n : ℕ) : AEStronglyMeasurable (Dn n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hY_sm _).mul
      (((hI_sm _).sub (hI_sm _)).sub ((hX_sm _).inner ((hX_sm _).sub (hX_sm _)))))
      |>.aestronglyMeasurable
  -- the convergences
  have hC_lim : TendstoInMeasure P Cn atTop (fun ω ↦ ∫ s in Set.Ioc ⊥ t, (Y s ω - Δ (Y · ω) s)
      ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) := by
    refine tendstoInMeasure_of_tendsto_ae hCn_meas ?_
    filter_upwards [hX.ae_monotone_semimartQuadVariation,
      hX.ae_isCadlag_semimartQuadVariation] with ω hmono hcad
    exact tendsto_sum_mul_sub_leftStep_partitionIic hmono hcad.isRightContinuous (hY_cadlag ω) t
  have hD_lim : TendstoInMeasure P Dn atTop 0 :=
    hX.tendstoInMeasure_sum_mul_sub_inner hX hY hY_cadlag t
  have h2D := hD_lim.comp₂ hD_lim hDn_meas hDn_meas (h := fun a _ ↦ 2 * a) (by fun_prop)
  refine ((hC_lim.add' h2D hCn_meas fun n ↦ (hDn_meas n).const_mul 2).congr_left
    fun n ↦ ae_of_all _ fun ω ↦ h_id n ω).congr_right (ae_of_all _ fun ω ↦ ?_)
  simp

end SecondOrder

end ProbabilityTheory
