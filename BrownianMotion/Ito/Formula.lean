/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.SecondOrder
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Itô's formula

For a real semimartingale `X` and a function `f : ℝ → ℝ` of class `C²`, almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - f' (X_{s-}) ΔX_s - ½ f'' (X_{s-}) ΔX_s²)`,
where `[X]` is the quadratic variation of `X` (`semimartQuadVariation`).

The proof writes `f (X_t) - f (X_⊥)` as a telescoping sum along the partitions `partitionIic n t`
and expands each increment with Taylor's formula at order two. The first-order sums converge to the
stochastic integral (`IsSemimartingale.tendstoInMeasure_sum_partitionIic`), the second-order sums
converge to the integral against the quadratic variation
(`IsSemimartingale.tendstoInMeasure_sum_mul_sq`), and the sums of the remainders converge to the sum
of the remainders over the jumps, pathwise along a subsequence
(`IsCadlag.tendsto_sum_partitionIic_of_isLittleO`).

## Main statements

* `ContDiff.exists_abs_taylor_remainder_le`: the second-order Taylor remainder of a `C²` function
  is `o((b - a)²)`, uniformly on compact sets.
* `IsSemimartingale.ae_itoFormula`: Itô's formula for real semimartingales, at a fixed time.
* `IsSemimartingale.ae_itoFormula_forall`: Itô's formula, almost surely for all times at once. It
  follows from the fixed-time version on the countable dense set `denseSet ι`, since both sides are
  right-continuous in time.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 27.1.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology

section Taylor

variable {f : ℝ → ℝ}

/-- **Second-order Taylor estimate, uniformly on compact sets**: for a function `f` of class `C²`
and a compact set `K`, the remainder `f b - f a - f' a (b - a) - f'' a (b - a)² / 2` is at most
`ε (b - a)²` for `a ∈ K` and `b` close enough to `a`, uniformly in `a`. -/
lemma ContDiff.exists_abs_taylor_remainder_le (hf : ContDiff ℝ 2 f) {K : Set ℝ}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b, |b - a| ≤ δ →
      |f b - f a - deriv f a * (b - a) - deriv (deriv f) a / 2 * (b - a) ^ 2|
        ≤ ε * (b - a) ^ 2 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have hf1' : Differentiable ℝ (deriv f) := hf'.differentiable (by norm_num)
  have hf2 : Continuous (deriv (deriv f)) := hf'.continuous_deriv le_rfl
  -- uniform continuity of `f''` around `K`
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt (deriv (deriv f)) (fun a _ ↦ hf2.continuousAt)
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ / 2, half_pos hδ, fun a ha b hab ↦ ?_⟩
  have h2 (c : ℝ) (hc : c ∈ Set.uIcc a b) : ‖deriv (deriv f) c - deriv (deriv f) a‖ ≤ ε := by
    have hac : Dist.dist a c < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact (Set.abs_sub_left_of_mem_uIcc hc).trans_lt (hab.trans_lt (half_lt_self hδ))
    rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    exact (hδU hac ha).le
  -- the first derivative of the remainder
  set g₁ : ℝ → ℝ := fun y ↦ deriv f y - deriv f a - deriv (deriv f) a * (y - a)
  have hg₁ (y : ℝ) : HasDerivAt g₁ (deriv (deriv f) y - deriv (deriv f) a) y := by
    have := ((hf1' y).hasDerivAt.sub_const (deriv f a)).sub
      (((hasDerivAt_id' y).sub_const a).const_mul (deriv (deriv f) a))
    convert this using 1
    ring
  have hg₁_le (y : ℝ) (hy : y ∈ Set.uIcc a b) : ‖g₁ y‖ ≤ ε * |b - a| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg₁ x).hasDerivWithinAt) (fun x hx ↦ h2 x hx) (convex_uIcc a b)
      Set.left_mem_uIcc hy
    have hg₁a : g₁ a = 0 := by simp [g₁]
    rw [hg₁a, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hy) hε.le)
  -- the remainder
  set g : ℝ → ℝ := fun y ↦ f y - f a - deriv f a * (y - a) - deriv (deriv f) a / 2 * (y - a) ^ 2
  have hg (y : ℝ) : HasDerivAt g (g₁ y) y := by
    have := (((hf1 y).hasDerivAt.sub_const (f a)).sub
      (((hasDerivAt_id' y).sub_const a).const_mul (deriv f a))).sub
      ((((hasDerivAt_id' y).sub_const a).pow 2).const_mul (deriv (deriv f) a / 2))
    convert this using 1
    simp only [g₁]
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hg x).hasDerivWithinAt) hg₁_le (convex_uIcc a b) Set.left_mem_uIcc
    Set.right_mem_uIcc
  have hga : g a = 0 := by simp [g]
  rw [hga, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h
  exact h

/-- The second-order Taylor remainder of a function of class `C²` is continuous. -/
lemma ContDiff.continuous_taylorRemainder (hf : ContDiff ℝ 2 f) :
    Continuous fun p : ℝ × ℝ ↦
      f p.2 - f p.1 - deriv f p.1 * (p.2 - p.1) - deriv (deriv f) p.1 / 2 * (p.2 - p.1) ^ 2 := by
  have hf0 : Continuous f := hf.continuous
  have hf1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf2 : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2.continuous_deriv le_rfl
  fun_prop

/-- The second-order Taylor remainder `r a b` of a function of class `C²` is `o(‖b - a‖²)`,
uniformly on compact sets. -/
lemma ContDiff.norm_taylorRemainder_le (hf : ContDiff ℝ 2 f) (K : Set ℝ) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ δ →
      ‖f b - f a - deriv f a * (b - a) - deriv (deriv f) a / 2 * (b - a) ^ 2‖
        ≤ ε * ‖b - a‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := hf.exists_abs_taylor_remainder_le hK hε
  refine ⟨δ, hδ, fun a ha b _ hab ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs] at hab ⊢
  exact h a ha b hab

end Taylor

section TaylorNormed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}

/-- **Second-order Taylor estimate in a normed space, uniformly on compact sets**: for a function
`f` of class `C²` and a compact set `K`, the remainder
`f b - f a - Df(a) (b - a) - D²f(a) (b - a) (b - a) / 2` is at most `ε ‖b - a‖²` for `a ∈ K` and `b`
close enough to `a`, uniformly in `a`. -/
lemma ContDiff.exists_norm_taylor_remainder_le (hf : ContDiff ℝ 2 f) {K : Set F}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b, ‖b - a‖ ≤ δ →
      ‖f b - f a - fderiv ℝ f a (b - a) - fderiv ℝ (fderiv ℝ f) a (b - a) (b - a) / 2‖
        ≤ ε * ‖b - a‖ ^ 2 := by
  have hf0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD1 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  have hsymm (x : F) : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  -- uniform continuity of `D²f` around `K`
  let _ : UniformSpace (F →L[ℝ] F →L[ℝ] ℝ) := PseudoMetricSpace.toUniformSpace
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt (fderiv ℝ (fderiv ℝ f))
      (fun a _ ↦ hD2.continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨δ / 2, half_pos hδ, fun a ha b hab ↦ ?_⟩
  set B₀ := fderiv ℝ (fderiv ℝ f) a
  have h2 (c : F) (hc : c ∈ segment ℝ a b) : ‖fderiv ℝ (fderiv ℝ f) c - B₀‖ ≤ ε := by
    have hac : Dist.dist a c < δ := by
      rw [dist_comm, dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hc).trans_lt (hab.trans_lt (half_lt_self hδ))
    have h : Dist.dist (fderiv ℝ (fderiv ℝ f) a) (fderiv ℝ (fderiv ℝ f) c) < ε := hδU hac ha
    calc ‖fderiv ℝ (fderiv ℝ f) c - B₀‖ = ‖B₀ - fderiv ℝ (fderiv ℝ f) c‖ :=
          norm_sub_rev (fderiv ℝ (fderiv ℝ f) c) B₀
      _ = Dist.dist B₀ (fderiv ℝ (fderiv ℝ f) c) := (dist_eq_norm B₀ (fderiv ℝ (fderiv ℝ f) c)).symm
      _ ≤ ε := h.le
  -- the first derivative of the remainder
  set u : F → (F →L[ℝ] ℝ) := fun z ↦ fderiv ℝ f z - B₀ (z - a)
  have hu (z : F) : HasFDerivAt u (fderiv ℝ (fderiv ℝ f) z - B₀) z := by
    refine ((hD1 z).hasFDerivAt.sub (B₀.hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const a))).congr_fderiv ?_
    ext v w
    simp
  have hu_le (y : F) (hy : y ∈ segment ℝ a b) : ‖u y - u a‖ ≤ ε * ‖b - a‖ :=
    ((convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hu z).hasFDerivWithinAt) h2 (left_mem_segment ℝ a b) hy).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) hε.le)
  -- the remainder
  set g : F → ℝ := fun y ↦ f y - f a - fderiv ℝ f a (y - a) - B₀ (y - a) (y - a) / 2
  have hg (y : F) : HasFDerivAt g (u y - u a) y := by
    have hq := B₀.hasFDerivAt_of_bilinear ((hasFDerivAt_id y).sub_const a)
      ((hasFDerivAt_id y).sub_const a)
    have := (((hf0 y).hasFDerivAt.sub_const (f a)).sub
      ((fderiv ℝ f a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a))).sub
      (hq.const_smul (1 / 2 : ℝ))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp [g]
      ring
    ext v
    have hs1 : B₀ v y = B₀ y v := hsymm a v y
    have hs2 : B₀ v a = B₀ a v := hsymm a v a
    simp only [ContinuousLinearMap.comp_id, one_div, id_eq, ContinuousLinearMap.precompR_apply,
      map_sub, _root_.sub_apply, ContinuousLinearMap.compL_apply, smul_add, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.id_apply, sub_self, sub_zero, u]
    rw [hs1, hs2]
    ring
  have h := (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (hg y).hasFDerivWithinAt) hu_le (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have hga : g a = 0 := by simp [g]
  rw [hga, sub_zero, mul_assoc, ← sq] at h
  exact h

/-- The second-order Taylor remainder of a function of class `C²` on a normed space is
continuous. -/
lemma ContDiff.continuous_taylorRemainder_fderiv (hf : ContDiff ℝ 2 f) :
    Continuous fun p : F × F ↦ f p.2 - f p.1 - fderiv ℝ f p.1 (p.2 - p.1)
      - fderiv ℝ (fderiv ℝ f) p.1 (p.2 - p.1) (p.2 - p.1) / 2 := by
  have hf0 : Continuous f := hf.continuous
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  fun_prop

/-- The second-order Taylor remainder `r a b` of a function of class `C²` on a normed space is
`o(‖b - a‖²)`, uniformly on compact sets. -/
lemma ContDiff.norm_taylorRemainder_fderiv_le (hf : ContDiff ℝ 2 f) (K : Set F)
    (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ δ →
      ‖f b - f a - fderiv ℝ f a (b - a) - fderiv ℝ (fderiv ℝ f) a (b - a) (b - a) / 2‖
        ≤ ε * ‖b - a‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := hf.exists_norm_taylor_remainder_le hK hε
  exact ⟨δ, hδ, fun a ha b _ hab ↦ h a ha b hab⟩

end TaylorNormed

namespace ProbabilityTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] {X : ι → Ω → ℝ}

/-- **Itô's formula** (Métivier, 27.1): for a real semimartingale `X`, a function `f` of class `C²`
and a time `t`, almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - f' (X_{s-}) ΔX_s - ½ f'' (X_{s-}) ΔX_s²)`. -/
theorem IsSemimartingale.ae_itoFormula (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ω ↦ deriv f (leftLimProcess X s ω)) X
          𝓕 P t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) := by
  classical
  -- the derivatives of `f` and the Taylor remainder
  have hf0 : Continuous f := hf.continuous
  have hf1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have hf2 : Continuous (deriv (deriv f)) := hf'.continuous_deriv le_rfl
  have hg2 : Continuous fun x ↦ deriv (deriv f) x / 2 := hf2.div_const 2
  set r : ℝ → ℝ → ℝ := fun a b ↦
    f b - f a - deriv f a * (b - a) - deriv (deriv f) a / 2 * (b - a) ^ 2
  have hr_cont : Continuous (uncurry r) := hf.continuous_taylorRemainder
  have hr : ∀ K : Set ℝ, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ δ →
      ‖r a b‖ ≤ ε * ‖b - a‖ ^ 2 := hf.norm_taylorRemainder_le
  -- the processes `f' (X)` and `f'' (X) / 2`
  have hXm (s : ι) : StronglyMeasurable (X s) := hX.stronglyMeasurable s
  set Y₁ : ι → Ω → ℝ := fun s ω ↦ deriv f (X s ω)
  set Y₂ : ι → Ω → ℝ := fun s ω ↦ deriv (deriv f) (X s ω) / 2
  have hY₁ : StronglyAdapted 𝓕 Y₁ := fun s ↦ hf1.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY₂ : StronglyAdapted 𝓕 Y₂ := fun s ↦ hg2.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY₁_cadlag (ω : Ω) : IsCadlag (Y₁ · ω) := (hX.isCadlag ω).continuous_comp hf1
  have hY₂_cadlag (ω : Ω) : IsCadlag (Y₂ · ω) := (hX.isCadlag ω).continuous_comp hg2
  -- the three sums
  set T₁ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    Y₁ (leftStep (partitionIic n t) d) ω * (X d ω - X (leftStep (partitionIic n t) d) ω)
  set T₂ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    Y₂ (leftStep (partitionIic n t) d) ω * ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2
  set T₃ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    r (X (leftStep (partitionIic n t) d) ω) (X d ω)
  have h_id (n : ℕ) (ω : Ω) : T₁ n ω + T₂ n ω + T₃ n ω = f (X t ω) - f (X ⊥ ω) := by
    rw [← sum_sub_leftStep (fun s ↦ f (X s ω)) (bot_mem_partitionIic n t)
      (mem_partitionIic_self n t) fun _ hd ↦ le_of_mem_partitionIic hd]
    simp only [T₁, T₂, T₃, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [r, Y₁, Y₂, Real.norm_eq_abs, sq_abs]
    ring
  -- measurability
  have hT₁m (n : ℕ) : AEStronglyMeasurable (T₁ n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hf1.comp_stronglyMeasurable (hXm _)).mul
      ((hXm _).sub (hXm _))).aestronglyMeasurable
  have hT₂m (n : ℕ) : AEStronglyMeasurable (T₂ n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hg2.comp_stronglyMeasurable (hXm _)).mul
      (((hXm _).sub (hXm _)).norm.pow 2)).aestronglyMeasurable
  have hT₃m (n : ℕ) : AEStronglyMeasurable (T₃ n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
      hr_cont.comp_stronglyMeasurable ((hXm _).prodMk (hXm _))).aestronglyMeasurable
  -- the limits of the first two sums
  have hT₁ : TendstoInMeasure P T₁ atTop
      (stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (leftLimProcess Y₁) X 𝓕 P t) := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      hX.tendstoInMeasure_sum_partitionIic hY₁ hY₁_cadlag (ContinuousLinearMap.mul ℝ ℝ) t
  have hT₂ : TendstoInMeasure P T₂ atTop (fun ω ↦ ∫ s in Set.Ioc ⊥ t, (Y₂ s ω - Δ (Y₂ · ω) s)
      ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) :=
    hX.tendstoInMeasure_sum_mul_sq hY₂ hY₂_cadlag t
  -- the limit of the sums of the remainders, along a subsequence
  obtain ⟨φ, hφ, hφ_lim⟩ := hX.exists_subseq_tendsto_sumSqIncrement
  have hT₃ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ T₃ (φ n) ω) atTop
      (𝓝 (∑' s : Set.Iic t, r (X s ω - Δ (X · ω) s) (X s ω))) := by
    filter_upwards [hφ_lim t] with ω hω
    have hB : ∀ᶠ n in map φ atTop, ∑ d ∈ partitionIic n t,
        ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2
          ≤ semimartQuadVariation X 𝓕 P t ω + 1 := by
      rw [eventually_map]
      filter_upwards [hω.eventually (gt_mem_nhds (lt_add_one _))] with n hn
      rw [toReal_sumSqIncrement] at hn
      exact hn.le
    have h := (hX.isCadlag ω).tendsto_sum_partitionIic_of_isLittleO t hr_cont hr
      hφ.tendsto_atTop hB
    exact tendsto_map'_iff.1 h
  -- uniqueness of the limit in probability
  have h_lim := ((hT₁.comp hφ.tendsto_atTop).add' (hT₂.comp hφ.tendsto_atTop)
    (fun n ↦ hT₁m _) fun n ↦ hT₂m _).add'
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ hT₃m _) hT₃)
    (fun n ↦ (hT₁m _).add (hT₂m _)) fun n ↦ hT₃m _
  replace h_lim := h_lim.congr_left fun n ↦ ae_of_all _ fun ω ↦ h_id (φ n) ω
  have h_const : TendstoInMeasure P (fun (_ : ℕ) ω ↦ f (X t ω) - f (X ⊥ ω)) atTop
      (fun ω ↦ f (X t ω) - f (X ⊥ ω)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ ((hf0.comp_stronglyMeasurable (hXm t)).sub
      (hf0.comp_stronglyMeasurable (hXm ⊥))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ tendsto_const_nhds)
  filter_upwards [tendstoInMeasure_ae_unique h_const h_lim] with ω hω
  -- identification of the limits
  have hY₁_eq : leftLimProcess Y₁ = fun s ω ↦ deriv f (leftLimProcess X s ω) := by
    ext s ω
    exact leftLimProcess_comp_apply hf1 ((hX.isCadlag ω).tendsto_nhdsLT s)
  have hY₂_eq (s : ι) : Y₂ s ω - Δ (Y₂ · ω) s = deriv (deriv f) (leftLimProcess X s ω) / 2 :=
    leftLimProcess_comp_apply hg2 ((hX.isCadlag ω).tendsto_nhdsLT s)
  simp only [hY₁_eq, hY₂_eq, integral_div] at hω
  have hJ : ∑' s : Set.Iic t, r (X s ω - Δ (X · ω) s) (X s ω)
      = ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) := by
    refine tsum_congr fun s ↦ ?_
    simp only [r, leftLimProcess_apply, sub_sub_cancel]
  rw [hJ] at hω
  linarith

/-- **Itô's formula, for all times at once** (Métivier, 27.1): for a real semimartingale `X` and a
function `f` of class `C²`, almost surely, for all `t`,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - f' (X_{s-}) ΔX_s - ½ f'' (X_{s-}) ΔX_s²)`. -/
theorem IsSemimartingale.ae_itoFormula_forall (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ω ↦ deriv f (leftLimProcess X s ω)) X
          𝓕 P t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) := by
  classical
  have hf0 : Continuous f := hf.continuous
  have hf1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf2 : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hf).2.2.continuous_deriv le_rfl
  set r : ℝ → ℝ → ℝ := fun a b ↦
    f b - f a - deriv f a * (b - a) - deriv (deriv f) a / 2 * (b - a) ^ 2
  have hr : ∀ K : Set ℝ, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ δ →
      ‖r a b‖ ≤ ε * ‖b - a‖ ^ 2 := hf.norm_taylorRemainder_le
  -- the formula holds almost surely at all the times of the countable dense set
  have h_dense := (ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦ hX.ae_itoFormula hf d
  -- the stochastic integral has càdlàg paths
  set Y₁ : ι → Ω → ℝ := fun s ω ↦ deriv f (X s ω)
  have hY₁ : StronglyAdapted 𝓕 Y₁ := fun s ↦ hf1.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY₁_cadlag (ω : Ω) : IsCadlag (Y₁ · ω) := (hX.isCadlag ω).continuous_comp hf1
  have hY₁_eq : leftLimProcess Y₁ = fun s ω ↦ deriv f (leftLimProcess X s ω) := by
    ext s ω
    exact leftLimProcess_comp_apply hf1 ((hX.isCadlag ω).tendsto_nhdsLT s)
  have h_int : IsStochIntegrable (ContinuousLinearMap.mul ℝ ℝ)
      (fun s ω ↦ deriv f (leftLimProcess X s ω)) X 𝓕 P := by
    rw [← hY₁_eq]
    exact hX.isStochIntegrable_leftLimProcess hY₁ hY₁_cadlag _
  filter_upwards [h_dense, hX.ae_isCadlag_stochIntegral h_int,
    hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation,
    hX.ae_jumpSqSum_lt_top] with ω hd hI hmono hcad hjump
  -- the jump terms
  set g : ι → ℝ := fun s ↦ f (X s ω) - f (leftLimProcess X s ω)
    - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
    - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2
  have hg_eq (s : ι) : g s = r (X s ω - Δ (X · ω) s) (X s ω) := by
    simp only [g, r, leftLimProcess_apply, sub_sub_cancel]
  have hg_sum (T : ι) : Summable fun s : Set.Iic T ↦ ‖g s‖ :=
    ((hX.isCadlag ω).summable_norm_of_isLittleO T hr
      (summable_norm_jump_sq (hjump T).ne)).congr fun s ↦ by rw [hg_eq]
  -- the integrand against the quadratic variation
  have h_int2 (T : ι) : IntegrableOn (fun s ↦ deriv (deriv f) (leftLimProcess X s ω))
      (Set.Ioc ⊥ T) (stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)) :=
    (integrableOn_sub_jump_stieltjesMeasureOfMono hmono hcad.isRightContinuous
      ((hX.isCadlag ω).continuous_comp hf2) T).congr_fun
      (fun s _ ↦ leftLimProcess_comp_apply hf2 ((hX.isCadlag ω).tendsto_nhdsLT s))
      measurableSet_Ioc
  -- the right-hand side as a function of time
  set R : ι → ℝ := fun t ↦ f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ω ↦ deriv f (leftLimProcess X s ω)) X
          𝓕 P t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, g s
  have hR (t : ι) : ContinuousWithinAt R (Set.Ioi t) t := by
    rcases (𝓝[>] t).eq_or_neBot with h_bot | h_ne
    · rw [ContinuousWithinAt, h_bot]
      exact tendsto_bot
    obtain ⟨T, htT⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)
    exact ((tendsto_const_nhds.add (hI.isRightContinuous t).tendsto).add
      ((tendsto_setIntegral_Ioc_nhdsGT htT (h_int2 T)).div_const 2)).add
      (tendsto_tsum_Iic_nhdsGT htT (hg_sum T))
  intro t
  exact eq_of_forall_mem_denseSet (g := R)
    (fun t ↦ ((hX.isCadlag ω).continuous_comp hf0).isRightContinuous t) hR hd t

end ProbabilityTheory
