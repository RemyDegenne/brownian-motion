/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Stieltjes vector measures without density of the order

Let `α` be a linear order with compact segments (e.g. `ℝ`, `ℝ≥0` or `ℕ`), and `f : α → E` a
bounded variation function with values in a complete normed additive group. Mathlib associates to
`f` a vector measure `BoundedVariationOn.vectorMeasure`, but its API assumes that `α` is densely
ordered. We construct here the same measure, `BoundedVariationOn.stieltjesMeasure`, with an API that
does not assume density: it gives mass `f.rightLim b - f.rightLim a` to `Ioc a b`, and the mass of a
singleton `{b}` is `f.rightLim b - f.rightLim a` if `a ⋖ b` (for instance on `ℕ`),
`f.rightLim b - f.leftLim b` if `b` is a limit of smaller points, and `f.rightLim b - f b` if `b` is
the bottom element.

We also prove that the "distribution function" `x ↦ ν (Iic x)` of a vector measure with finite
variation is right-continuous, has left limits `ν (Iio x)` and has bounded variation.

## Main definitions

* `BoundedVariationOn.stieltjesMeasure`: the vector measure associated to a bounded variation
  function, without density assumption on the order.

## Main statements

* `BoundedVariationOn.stieltjesMeasure_Ioc`: the measure of `Ioc a b` is
  `f.rightLim b - f.rightLim a`.
* `BoundedVariationOn.stieltjesMeasure_singleton_of_covBy`,
  `BoundedVariationOn.stieltjesMeasure_singleton_of_forall_not_covBy` and
  `BoundedVariationOn.stieltjesMeasure_singleton_of_isBot`: the mass of singletons.
* `BoundedVariationOn.variation_stieltjesMeasure_Ioc`: the variation of the measure on `Ioc a b` is
  the variation of `f.rightLim` on `Icc a b`.
* `BoundedVariationOn.variation_stieltjesMeasure_restrict_compl_botSet`: away from the bottom
  element, the variation of the measure is the Stieltjes measure of the variation of `f.rightLim`.
* `BoundedVariationOn.stieltjesMeasure_eq_vectorMeasure`: in a densely ordered space, the measure
  coincides with Mathlib's `BoundedVariationOn.vectorMeasure`.
* `MeasureTheory.VectorMeasure.ext_of_Ioc`: two vector measures that agree on all intervals
  `Ioc a b` and on the bottom element are equal.
* `MeasureTheory.VectorMeasure.variation_withDensity_le_smul`: the variation of the measure with
  density `v` is at most `‖B‖` times the measure with density `‖v‖` with respect to the variation.
* `MeasureTheory.VectorMeasure.integral_withDensity_eq_integral`: associativity of the integral
  against a vector measure with density, `∫ B₁ (w, d(v · μ)) = ∫ B₄ (B₃ (w, v), dμ)` when
  `B₁ x (B₂ y z) = B₄ (B₃ x y) z`.
* `MeasureTheory.VectorMeasure.continuousWithinAt_Ioi_apply_Iic`,
  `MeasureTheory.VectorMeasure.tendsto_apply_Iic_nhdsLT` and
  `MeasureTheory.VectorMeasure.eVariationOn_apply_Iic_Icc_le`: the distribution function
  `x ↦ ν (Iic x)` of a vector measure with finite variation is right-continuous with left limits
  and has bounded variation.

## Implementation notes

The construction is the one of `BoundedVariationOn.vectorMeasure` in Mathlib (due to Sébastien
Gouëzel): an additive content on the semiring of intervals `Ioc a b`, dominated by the Stieltjes
measure of the variation of `f.rightLim`, extended to a vector measure, plus a Dirac mass at the
bottom element if any. That construction does not use the density of the order, but it is private
in Mathlib and the definition is not exposed, so we repeat it here. Once upstreamed, the results of
this file should replace the `DenselyOrdered` assumptions of the Mathlib API.
-/

@[expose] public section

open Filter Set MeasureTheory MeasurableSpace
open scoped Topology NNReal ENNReal

section Prerequisites

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {a : α}

/-- If `a` is not a bottom element and does not cover any element, then `{a}` is the intersection
of the intervals `Ioc (u n) a` for a strictly increasing sequence `u n < a` tending to `a`. -/
lemma exists_seq_strictMono_singleton_eq_iInter_Ioc [FirstCountableTopology α]
    (ha : ¬ IsBot a) (ha' : ∀ b, ¬ b ⋖ a) :
    ∃ u : ℕ → α, StrictMono u ∧ (∀ n, u n < a) ∧ Tendsto u atTop (𝓝 a) ∧
      {a} = ⋂ n, Ioc (u n) a := by
  obtain ⟨b, hb⟩ : ∃ b, b < a := by simpa [IsBot] using ha
  have hlub : IsLUB (Iio a) a := by
    refine ⟨fun x hx ↦ le_of_lt hx, fun c hc ↦ ?_⟩
    by_contra! hca
    exact ha' c ⟨hca, fun d hcd hda ↦ (hc hda).not_gt hcd⟩
  obtain ⟨u, hu_mono, hu_lt, hu_lim, -⟩ :=
    hlub.exists_seq_strictMono_tendsto_of_notMem (lt_irrefl a) ⟨b, hb⟩
  refine ⟨u, hu_mono, hu_lt, hu_lim, Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · rw [mem_singleton_iff.1 hx]
    simp [hu_lt]
  · simp only [mem_iInter, mem_Ioc] at hx
    exact le_antisymm (hx 0).2 (le_of_tendsto' hu_lim fun n ↦ (hx n).1.le)

end Prerequisites

namespace MeasureTheory.VectorMeasure

/-- The norm of the mass of a set is bounded by its variation. -/
lemma norm_apply_le_toReal_variation {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E]
    (ν : VectorMeasure X E) [IsFiniteMeasure ν.variation] (s : Set X) :
    ‖ν s‖ ≤ (ν.variation s).toReal := by
  have h := eNorm_measure_le_variation ν s
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

/-- A vector measure whose variation vanishes on the complement of a measurable set `s` is equal
to its restriction to `s`. -/
lemma restrict_eq_self_of_variation_compl {X E : Type*} {mX : MeasurableSpace X}
    [NormedAddCommGroup E] {μ : VectorMeasure X E} {s : Set X} (hs : MeasurableSet s)
    (h : μ.variation sᶜ = 0) : μ.restrict s = μ := by
  ext A hA
  rw [restrict_apply _ hs hA]
  have h0 : μ (A \ s) = 0 := by
    have h1 := eNorm_measure_le_variation μ (A \ s)
    rw [measure_mono_null (sdiff_subset_compl A s) h] at h1
    exact eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h1)
  conv_rhs => rw [← inter_union_sdiff A s]
  rw [of_union (disjoint_sdiff_inter.symm.mono_left le_rfl) (hA.inter hs) (hA.diff hs), h0,
    add_zero]

section WithDensity

variable {X E F G : Type*} {mX : MeasurableSpace X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The variation of the vector measure with density `v` with respect to `μ` and the pairing `B` is
bounded by `‖B‖` times the measure with density `‖v‖` with respect to the variation of `μ`. -/
lemma variation_withDensity_le_smul (μ : VectorMeasure X F) (v : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) :
    (μ.withDensity v B).variation ≤ ‖B‖₊ • μ.variation.withDensity (fun x ↦ ‖v x‖ₑ) := by
  by_cases hv : μ.Integrable v
  · refine variation_le_of_forall_eNorm_le fun S hS ↦ ?_
    rw [withDensity_apply hv, smul_apply, MeasureTheory.withDensity_apply _ hS,
      ENNReal.smul_def, smul_eq_mul, ← variation_restrict hS]
    exact eNorm_integral_le_lintegral_eNorm.trans_eq (by rw [eNorm_eq_nnNorm])
  · simp only [withDensity, hv, ↓reduceDIte, variation_zero]
    exact Measure.zero_le _

/-- The vector measure with density an integrable function has finite variation. -/
lemma isFiniteMeasure_variation_withDensity {μ : VectorMeasure X F} {v : X → E}
    (B : E →L[ℝ] F →L[ℝ] G) (hv : μ.Integrable v) :
    IsFiniteMeasure (μ.withDensity v B).variation := by
  have : IsFiniteMeasure (μ.variation.withDensity fun x ↦ ‖v x‖ₑ) :=
    isFiniteMeasure_withDensity hv.2.ne
  exact isFiniteMeasure_of_le _ (variation_withDensity_le_smul μ v B)

/-- The variation of the vector measure with density `v` is absolutely continuous with respect to
the variation of the original measure. -/
lemma variation_withDensity_absolutelyContinuous (μ : VectorMeasure X F) (v : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) : (μ.withDensity v B).variation ≪ μ.variation := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ nonpos_iff_eq_zero.1 ?_
  refine (variation_withDensity_le_smul μ v B s).trans ?_
  rw [smul_apply, MeasureTheory.withDensity_apply _ hs, Measure.restrict_eq_zero.2 hμs,
    lintegral_zero_measure, smul_zero]

/-- A function `g` such that `‖g‖ ‖v‖` is integrable against the variation of `μ` is integrable
against the vector measure with density `v`. -/
lemma integrable_withDensity_of_integrable_norm_mul {H : Type*} [NormedAddCommGroup H]
    {μ : VectorMeasure X F} {v : X → E} (B : E →L[ℝ] F →L[ℝ] G) (hv : μ.Integrable v)
    {g : X → H} (hg : AEStronglyMeasurable g μ.variation)
    (hgv : Integrable (fun x ↦ ‖g x‖ * ‖v x‖) μ.variation) :
    (μ.withDensity v B).Integrable g := by
  refine ⟨hg.mono_ac (variation_withDensity_absolutelyContinuous μ v B), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ x, ‖g x‖ₑ ∂(μ.withDensity v B).variation
  _ ≤ ∫⁻ x, ‖g x‖ₑ ∂(‖B‖₊ • μ.variation.withDensity (fun x ↦ ‖v x‖ₑ)) :=
    lintegral_mono' (variation_withDensity_le_smul μ v B) le_rfl
  _ = ‖B‖₊ * ∫⁻ x, ‖v x‖ₑ * ‖g x‖ₑ ∂μ.variation := by
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hv.1.eNorm hg.eNorm]
    rfl
  _ < ∞ := by
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have h := hgv.2
    rw [hasFiniteIntegral_iff_eNorm] at h
    convert h using 3 with x
    rw [mul_comm]
    simp

/-- **Associativity of the integral against a vector measure with density**: if
`B₁ x (B₂ y z) = B₄ (B₃ x y) z`, then integrating `w` through `B₁` against the measure with density
`v` (through `B₂`) with respect to `μ` is the same as integrating `B₃ w v` through `B₄` against
`μ`. -/
theorem integral_withDensity_eq_integral {H I J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
    {B₄ : J →L[ℝ] G →L[ℝ] I} (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    {μ : VectorMeasure X G} {v : X → F} {w : X → E} (hv : μ.Integrable v)
    (hw : AEStronglyMeasurable w μ.variation)
    (hwv : Integrable (fun x ↦ ‖w x‖ * ‖v x‖) μ.variation) :
    ∫ᵛ x, w x ∂[B₁; μ.withDensity v B₂] = ∫ᵛ x, B₃ (w x) (v x) ∂[B₄; μ] := by
  classical
  set ν := μ.withDensity v B₂ with hν_def
  have := isFiniteMeasure_variation_withDensity B₂ hv
  have hac := variation_withDensity_absolutelyContinuous μ v B₂
  -- reduce to a strongly measurable `w`
  obtain ⟨w', hw', hww'⟩ := hw
  have hw'v : Integrable (fun x ↦ ‖w' x‖ * ‖v x‖) μ.variation :=
    hwv.congr (hww'.mono fun x hx ↦ by simp [hx])
  rw [integral_congr_ae (hac.ae_le hww'),
    integral_congr_ae (g := fun x ↦ B₃ (w' x) (v x)) (hww'.mono fun x hx ↦ by simp only [hx])]
  -- the result for indicator functions
  have h_ind (y : E) {S : Set X} (hS : MeasurableSet S) :
      ∫ᵛ x, S.indicator (fun _ ↦ y) x ∂[B₁; ν] =
        ∫ᵛ x, B₃ (S.indicator (fun _ ↦ y) x) (v x) ∂[B₄; μ] := by
    have h_pair : (ContinuousLinearMap.compL ℝ G H I (B₁ y)) ∘L B₂ = B₄ ∘L (B₃ y) := by
      ext a b
      simp [hB]
    have h_eq : (fun x ↦ B₃ (S.indicator (fun _ ↦ y) x) (v x)) =
        S.indicator (fun x ↦ B₃ y (v x)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [integral_indicator_const y hS, hν_def, withDensity_apply hv,
      continuousLinearMap_apply_integral (hv.restrict (s := S)), h_eq, integral_indicator hS,
      integral_continuousLinearMap_comp (hv.restrict (s := S)), h_pair]
  -- the result for simple functions
  have h_simple (s : SimpleFunc X E) :
      ∫ᵛ x, s x ∂[B₁; ν] = ∫ᵛ x, B₃ (s x) (v x) ∂[B₄; μ] := by
    have h_eq : (⇑s) = fun x ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun _ ↦ y) x := by
      ext x
      rw [Finset.sum_eq_single (s x)]
      · simp
      · intro y _ hy
        simp [Set.indicator, Ne.symm hy]
      · intro h
        exact absurd (s.mem_range_self x) h
    have h_int (y : E) : μ.Integrable fun x ↦ B₃ ((s ⁻¹' {y}).indicator (fun _ ↦ y) x) (v x) := by
      refine (hv.norm.const_mul (‖B₃‖ * ‖y‖)).mono'
        (B₃.aestronglyMeasurable_comp₂ (((stronglyMeasurable_const (b := y)).indicator
          (s.measurableSet_fiber y)).aestronglyMeasurable) hv.1) (Eventually.of_forall fun x ↦ ?_)
      refine (B₃.le_opNorm₂ _ _).trans ?_
      gcongr
      exact norm_indicator_le_norm_self (fun _ ↦ y) x
    conv_lhs => rw [h_eq]
    conv_rhs => rw [h_eq]
    simp_rw [map_sum, sum_apply]
    rw [integral_finsetSum _ fun y _ ↦ (integrable_const y).indicator (s.measurableSet_fiber y),
      integral_finsetSum _ fun y _ ↦ h_int y]
    exact Finset.sum_congr rfl fun y _ ↦ h_ind y (s.measurableSet_fiber y)
  -- approximation by simple functions and dominated convergence
  borelize E
  have : TopologicalSpace.SeparableSpace (range w' ∪ {0} : Set E) :=
    hw'.separableSpace_range_union_singleton
  let s : ℕ → SimpleFunc X E := SimpleFunc.approxOn _ hw'.measurable (range w' ∪ {0}) 0 (by simp)
  have hs_le (n : ℕ) (x : X) : ‖s n x‖ ≤ ‖w' x‖ + ‖w' x‖ :=
    SimpleFunc.norm_approxOn_zero_le hw'.measurable (by simp) x n
  have hs_lim (x : X) : Tendsto (fun n ↦ s n x) atTop (𝓝 (w' x)) :=
    SimpleFunc.tendsto_approxOn hw'.measurable (by simp) (subset_closure (by simp))
  have h1 : Tendsto (fun n ↦ ∫ᵛ x, s n x ∂[B₁; ν]) atTop (𝓝 (∫ᵛ x, w' x ∂[B₁; ν])) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖w' x‖ + ‖w' x‖)
      (fun n ↦ (s n).aestronglyMeasurable) ?_ (fun n ↦ Eventually.of_forall (hs_le n))
      (Eventually.of_forall hs_lim)
    refine integrable_withDensity_of_integrable_norm_mul B₂ hv
      (hw'.aestronglyMeasurable.norm.add hw'.aestronglyMeasurable.norm) ?_
    refine (hw'v.add hw'v).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), add_mul]
  have h2 : Tendsto (fun n ↦ ∫ᵛ x, B₃ (s n x) (v x) ∂[B₄; μ]) atTop
      (𝓝 (∫ᵛ x, B₃ (w' x) (v x) ∂[B₄; μ])) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖B₃‖ * ((‖w' x‖ + ‖w' x‖) * ‖v x‖))
      (fun n ↦ B₃.aestronglyMeasurable_comp₂ (s n).aestronglyMeasurable hv.1)
      ((hw'v.add hw'v).const_mul ‖B₃‖ |>.congr (Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply]; ring))
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · refine (B₃.le_opNorm₂ _ _).trans ?_
      rw [mul_assoc]
      gcongr
      exact hs_le n x
    · exact ((B₃.flip (v x)).continuous.tendsto _).comp (hs_lim x)
  exact tendsto_nhds_unique (h1.congr fun n ↦ h_simple (s n)) h2

end WithDensity

section DistributionFunction

variable {α E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [MeasurableSpace α] [OpensMeasurableSpace α] [NormedAddCommGroup E]
  {ν : VectorMeasure α E} {a b : α}

lemma apply_Iic_sub_apply_Iic (hab : a ≤ b) : ν (Iic b) - ν (Iic a) = ν (Ioc a b) := by
  have hd : Disjoint (Iic a) (Ioc a b) := disjoint_left.2 fun x hx hx' ↦ not_le.2 hx'.1 hx
  rw [← Iic_union_Ioc_eq_Iic hab, of_union hd measurableSet_Iic measurableSet_Ioc]
  abel

lemma apply_Iio_sub_apply_Iic (hab : a < b) : ν (Iio b) - ν (Iic a) = ν (Ioo a b) := by
  have : Iio b = Iic a ∪ Ioo a b := by
    ext x
    simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
    constructor
    · intro hx
      rcases le_or_gt x a with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    · rintro (h | h)
      · exact h.trans_lt hab
      · exact h.2
  have hd : Disjoint (Iic a) (Ioo a b) := disjoint_left.2 fun x hx hx' ↦ not_le.2 hx'.1 hx
  rw [this, of_union hd measurableSet_Iic measurableSet_Ioo]
  abel

/-- The variation of the distribution function `x ↦ ν (Iic x)` on `Icc a b` is bounded by the
variation of `ν` on `Ioc a b`. -/
lemma eVariationOn_apply_Iic_Icc_le (ν : VectorMeasure α E) (a b : α) :
    eVariationOn (fun x ↦ ν (Iic x)) (Icc a b) ≤ ν.variation (Ioc a b) := by
  simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall, mem_Icc, and_imp,
    eDist_eq_eNorm_sub]
  intro n u u_mono u_mem
  calc ∑ i ∈ Finset.range n, ‖ν (Iic (u (i + 1))) - ν (Iic (u i))‖ₑ
  _ ≤ ∑ i ∈ Finset.range n, ν.variation (Ioc (u i) (u (i + 1))) := by
    gcongr with i
    rw [apply_Iic_sub_apply_Iic (u_mono (Nat.le_succ i))]
    exact eNorm_measure_le_variation _ _
  _ = ν.variation (⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1))) := by
    rw [measure_biUnion_finset ?_ (fun i hi ↦ measurableSet_Ioc)]
    rintro i - j - hij
    simp only [Function.onFun]
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt_irrefl _ (hx3.trans_le (hx2.trans (u_mono (Nat.succ_le_of_lt h))))
    · exact lt_irrefl _ (hx1.trans_le (hx4.trans (u_mono (Nat.succ_le_of_lt h))))
  _ ≤ ν.variation (Ioc a b) := by
    refine measure_mono (iUnion₂_subset fun i _ x hx ↦ ⟨?_, ?_⟩)
    · exact (u_mem i).1.trans_lt hx.1
    · exact hx.2.trans (u_mem (i + 1)).2

/-- The variation of the distribution function `x ↦ ν (Iic x)` is bounded by the total variation
of `ν`. -/
lemma eVariationOn_apply_Iic_le (ν : VectorMeasure α E) (s : Set α) :
    eVariationOn (fun x ↦ ν (Iic x)) s ≤ ν.variation univ := by
  simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall]
  intro n u ⟨u_mono, _⟩
  calc ∑ i ∈ Finset.range n, edist (ν (Iic (u (i + 1)))) (ν (Iic (u i)))
  _ ≤ eVariationOn (fun x ↦ ν (Iic x)) (Icc (u 0) (u n)) :=
    eVariationOn.sum_le_of_monotoneOn_Iic (f := fun x ↦ ν (Iic x)) (s := Icc (u 0) (u n))
      (u_mono.monotoneOn _) (fun i hi ↦ ⟨u_mono (Nat.zero_le i), u_mono hi⟩)
  _ ≤ ν.variation univ :=
    (eVariationOn_apply_Iic_Icc_le ν _ _).trans (measure_mono (subset_univ _))

variable [IsFiniteMeasure ν.variation]

/-- The distribution function `x ↦ ν (Iic x)` of a vector measure with finite variation is
right-continuous. -/
lemma continuousWithinAt_Ioi_apply_Iic [FirstCountableTopology α] (a : α) :
    ContinuousWithinAt (fun x ↦ ν (Iic x)) (Ioi a) a := by
  rcases eq_or_neBot (𝓝[>] a) with h | h
  · rw [ContinuousWithinAt, h]
    exact tendsto_bot
  have hne : ¬ (IsTop a ∨ ∃ b, a ⋖ b) := by rw [← nhdsGT_eq_bot_iff]; exact h.ne
  push Not at hne
  obtain ⟨htop, hcov⟩ := hne
  obtain ⟨r, hr⟩ : ∃ r, a < r := by simpa [IsTop] using htop
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hvar : Tendsto (fun x ↦ (ν.variation (Ioc a x)).toReal) (𝓝[>] a) (𝓝 0) := by
    have := tendsto_measure_biInter_gt (μ := ν.variation) (s := fun x ↦ Ioc a x) (a := a)
      (fun r _ ↦ measurableSet_Ioc.nullMeasurableSet)
      (fun i j _ hij ↦ Ioc_subset_Ioc_right hij) ⟨r, hr, measure_ne_top _ _⟩
    have h_inter : ⋂ r, ⋂ (_ : r > a), Ioc a r = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hx
      have hax : a < x := (hx r hr).1
      obtain ⟨c, hac, hcx⟩ : ∃ c, a < c ∧ c < x := by
        by_contra! H
        exact hcov x ⟨hax, fun c hac hcx ↦ (H c hac).not_gt hcx⟩
      exact (hx c hac).2.not_gt hcx
    rw [h_inter, measure_empty] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hvar
  filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
  rw [apply_Iic_sub_apply_Iic hx.le]
  exact norm_apply_le_toReal_variation ν _

/-- The distribution function `x ↦ ν (Iic x)` of a vector measure with finite variation tends to
`ν (Iio a)` on the left of `a`. -/
lemma tendsto_apply_Iic_nhdsLT [FirstCountableTopology α] (a : α) :
    Tendsto (fun x ↦ ν (Iic x)) (𝓝[<] a) (𝓝 (ν (Iio a))) := by
  rcases eq_or_neBot (𝓝[<] a) with h | h
  · rw [h]
    exact tendsto_bot
  have hne : ¬ (IsBot a ∨ ∃ b, b ⋖ a) := by rw [← nhdsLT_eq_bot_iff]; exact h.ne
  push Not at hne
  obtain ⟨hbot, hcov⟩ := hne
  obtain ⟨r, hr⟩ : ∃ r, r < a := by simpa [IsBot] using hbot
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hvar : Tendsto (fun x ↦ (ν.variation (Ioo x a)).toReal) (𝓝[<] a) (𝓝 0) := by
    have := tendsto_measure_biInter_gt (ι := αᵒᵈ) (μ := ν.variation)
      (s := fun x ↦ Ioo (OrderDual.ofDual x) a) (a := OrderDual.toDual a)
      (fun r _ ↦ measurableSet_Ioo.nullMeasurableSet)
      (fun i j _ hij ↦ Ioo_subset_Ioo_left hij) ⟨OrderDual.toDual r, hr, measure_ne_top _ _⟩
    have h_inter : ⋂ r, ⋂ (_ : r > OrderDual.toDual a), Ioo (OrderDual.ofDual r) a = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false]
      intro hx
      have hxa : x < a := (hx (OrderDual.toDual r) hr).2
      obtain ⟨c, hxc, hca⟩ : ∃ c, x < c ∧ c < a := by
        by_contra! H
        exact hcov x ⟨hxa, fun c hxc hca ↦ (H c hxc).not_gt hca⟩
      exact (hx (OrderDual.toDual c) hca).1.not_gt hxc
    rw [h_inter, measure_empty] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hvar
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
  rw [norm_sub_rev, apply_Iio_sub_apply_Iic hx]
  exact norm_apply_le_toReal_variation ν _

end DistributionFunction

section Ext

variable {α E : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [NormedAddCommGroup E]

/-- Two vector measures on a second countable linear order that agree on all intervals `Ioc a b`
and on the bottom element (if any) are equal. -/
theorem ext_of_Ioc {μ ν : VectorMeasure α E} (h : ∀ a b, a ≤ b → μ (Ioc a b) = ν (Ioc a b))
    (hbot : μ botSet = ν botSet) : μ = ν := by
  have hsingle (a : α) : μ {a} = ν {a} := by
    by_cases ha : IsBot a
    · rw [← botSet_eq_singleton_of_isBot ha, hbot]
    by_cases ha' : ∃ b, b ⋖ a
    · obtain ⟨b, hb⟩ := ha'
      have : Ioc b a = {a} := by rw [← Ioi_inter_Iic, hb.Ioi_eq, Ici_inter_Iic, Icc_self]
      rw [← this, h b a hb.le]
    push Not at ha'
    obtain ⟨u, u_mono, u_lt, -, hu⟩ := exists_seq_strictMono_singleton_eq_iInter_Ioc ha ha'
    have hanti : Antitone fun n ↦ Ioc (u n) a :=
      fun m n hmn ↦ Ioc_subset_Ioc_left (u_mono.monotone hmn)
    rw [hu]
    refine tendsto_nhds_unique
      (tendsto_vectorMeasure_iInter_atTop_nat hanti fun n ↦ measurableSet_Ioc) ?_
    simp_rw [h _ _ (u_lt _).le]
    exact tendsto_vectorMeasure_iInter_atTop_nat hanti fun n ↦ measurableSet_Ioc
  have hIcc (a b : α) : μ (Icc a b) = ν (Icc a b) := by
    rcases lt_or_ge b a with hab | hab
    · simp [hab]
    have hd : Disjoint (Icc a a) (Ioc a b) := by
      rw [Icc_self]
      exact disjoint_singleton_left.2 fun h ↦ lt_irrefl a h.1
    rw [← Icc_union_Ioc_eq_Icc le_rfl hab, of_union hd measurableSet_Icc measurableSet_Ioc,
      of_union hd measurableSet_Icc measurableSet_Ioc, Icc_self, hsingle, h a b hab]
  rcases isEmpty_or_nonempty α with hα | hα
  · ext s hs
    have : s = ∅ := Subsingleton.elim _ _
    simp [this]
  apply VectorMeasure.ext_of_generateFrom _ _
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Icc α)) (isPiSystem_Icc id id); swap
  · rintro s ⟨l, u, -, rfl⟩
    exact hIcc l u
  obtain ⟨u, u_mono, hu⟩ : ∃ u : ℕ → α, Monotone u ∧ Tendsto u atTop atTop :=
    Filter.exists_seq_monotone_tendsto_atTop_atTop _
  obtain ⟨v, v_mono, hv⟩ : ∃ v : ℕ → α, Antitone v ∧ Tendsto v atTop atBot :=
    Filter.exists_seq_antitone_tendsto_atTop_atBot _
  have : ⋃ n, Icc (v n) (u n) = univ := by
    apply eq_univ_iff_forall.2 (fun x ↦ ?_)
    simp only [mem_iUnion, mem_Icc]
    exact ((tendsto_atBot.1 hv x).and (tendsto_atTop.1 hu x)).exists
  rw [← this]
  have M : Monotone (fun n ↦ Icc (v n) (u n)) := fun m n hmn ↦ Icc_subset_Icc (v_mono hmn)
    (u_mono hmn)
  apply tendsto_nhds_unique (VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat M (v := μ)
    (fun n ↦ measurableSet_Icc))
  simp only [hIcc]
  exact VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat M (fun n ↦ measurableSet_Icc)

end Ext

end MeasureTheory.VectorMeasure

namespace BoundedVariationOn

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [SecondCountableTopology α] [CompactIccSpace α] [hα : MeasurableSpace α] [BorelSpace α]
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : α → E} {a b : α}

open scoped Classical in
/-- Auxiliary measure used to construct the vector measure associated to a bounded variation
function: the Stieltjes measure of the variation of `f.rightLim`. -/
private noncomputable def measureAux (hf : BoundedVariationOn f univ) : Measure α :=
  if h : Nonempty α then (hf.stieltjesFunctionRightLim h.some).measure else 0

private instance (hf : BoundedVariationOn f univ) : IsFiniteMeasure hf.measureAux := by
  by_cases h : Nonempty α; swap
  · simp only [BoundedVariationOn.measureAux, h, ↓reduceDIte]
    infer_instance
  simp only [BoundedVariationOn.measureAux, h, ↓reduceDIte]
  apply StieltjesFunction.isFiniteMeasure_of_forall_abs_le
    (C := (eVariationOn f.rightLim univ).toReal) _ (fun x ↦ ?_)
  exact variationOnFromTo.abs_le_eVariationOn hf.rightLim

private lemma measureAux_Ioc (hf : BoundedVariationOn f univ) (h : a ≤ b) :
    hf.measureAux (Ioc a b) = eVariationOn f.rightLim (Icc a b) := by
  have hα : Nonempty α := ⟨a⟩
  simp only [measureAux, hα, ↓reduceDIte, StieltjesFunction.measure_Ioc,
    stieltjesFunctionRightLim_apply]
  rw [← variationOnFromTo.add hf.rightLim.locallyBoundedVariationOn (mem_univ hα.some) (mem_univ a)
    (mem_univ b), add_sub_cancel_left, variationOnFromTo.eq_of_le _ _ h, univ_inter,
    ENNReal.ofReal_toReal (hf.rightLim.mono (subset_univ _))]

/-- Given a bounded variation function `f`, there is a vector measure giving mass
`f.rightLim b - f.rightLim a` to each interval `Ioc a b`, no mass to `botSet`, and dominated by
`measureAux`. This does not use the density of the order. -/
private lemma exists_vectorMeasure_le_measureAux (hf : BoundedVariationOn f univ) :
    ∃ m : VectorMeasure α E, (∀ u v, u ≤ v → m (Set.Ioc u v) = f.rightLim v - f.rightLim u) ∧
      m botSet = 0 ∧ ∀ s, ‖m s‖ₑ ≤ hf.measureAux s := by
  rcases isEmpty_or_nonempty α with h'α | h'α
  · exact ⟨0, by simp⟩
  let m := AddContent.onIoc f.rightLim
  have A : ∀ s ∈ {s | ∃ u v, u ≤ v ∧ s = Ioc u v}, ‖m s‖ₑ ≤ hf.measureAux s := by
    rintro s ⟨u, v, huv, rfl⟩
    rw [AddContent.onIoc_apply huv, measureAux_Ioc hf huv, ← eDist_eq_eNorm_sub]
    exact eVariationOn.edist_le _ ⟨huv, le_rfl⟩ ⟨le_rfl, huv⟩
  have B : hα = generateFrom {s | ∃ u v, u ≤ v ∧ s = Ioc u v} := by
    borelize α
    convert borel_eq_generateFrom_Ioc_le α using 2
    grind only
  rcases VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure_of_generateFrom
    IsSetSemiring.Ioc A B with ⟨m', hm', h'm'⟩
  refine ⟨m', fun u v huv ↦ ?_, ?_, h'm'⟩
  · rw [hm']
    · exact AddContent.onIoc_apply huv
    · exact ⟨u, v, huv, rfl⟩
  · apply eNorm_eq_zero.1
    apply le_bot_iff.1
    exact (h'm' _).trans (by simp [measureAux, h'α])

open scoped Classical in
/-- The vector measure associated to a bounded variation function `f`. It gives mass
`f.rightLim b - f.rightLim a` to the interval `Ioc a b` and mass `f.rightLim a - f a` to the bottom
element `a`, if any. It coincides with `BoundedVariationOn.vectorMeasure` in densely ordered
spaces, see `BoundedVariationOn.stieltjesMeasure_eq_vectorMeasure`, but its API does not assume
density. -/
@[no_expose] noncomputable def stieltjesMeasure (hf : BoundedVariationOn f univ) :
    VectorMeasure α E :=
  hf.exists_vectorMeasure_le_measureAux.choose +
  (if h : ∃ x, IsBot x then VectorMeasure.dirac h.choose (f.rightLim h.choose - f h.choose) else 0)

@[simp] lemma stieltjesMeasure_Ioc (hf : BoundedVariationOn f univ) (h : a ≤ b) :
    hf.stieltjesMeasure (Ioc a b) = f.rightLim b - f.rightLim a := by
  classical
  have A : hf.exists_vectorMeasure_le_measureAux.choose (Ioc a b) =
      f.rightLim b - f.rightLim a :=
    hf.exists_vectorMeasure_le_measureAux.choose_spec.1 a b h
  have B : (if hx : ∃ (x : α), IsBot x then VectorMeasure.dirac hx.choose
      (f.rightLim hx.choose - f hx.choose) else 0) (Ioc a b) = 0 := by
    by_cases hx : ∃ (x : α), IsBot x
    · simp only [hx, ↓reduceDIte]
      rw [VectorMeasure.dirac_apply_of_notMem]
      simp only [mem_Ioc, not_and_or, not_lt, not_le]
      exact Or.inl (hx.choose_spec _)
    · simp [hx]
  simp [stieltjesMeasure, A, B]

lemma stieltjesMeasure_singleton_of_isBot (hf : BoundedVariationOn f univ) (ha : IsBot a) :
    hf.stieltjesMeasure {a} = f.rightLim a - f a := by
  have h : ∃ x, IsBot x := ⟨a, ha⟩
  have heqa : h.choose = a := subsingleton_isBot _ h.choose_spec ha
  have A : hf.exists_vectorMeasure_le_measureAux.choose {a} = 0 := by
    rw [← botSet_eq_singleton_of_isBot ha]
    exact hf.exists_vectorMeasure_le_measureAux.choose_spec.2.1
  simp only [stieltjesMeasure, h, ↓reduceDIte, add_apply, A, zero_add]
  rw [VectorMeasure.dirac_apply_of_mem (MeasurableSet.singleton a)]
  · rw [heqa]
  · simp [heqa]

lemma stieltjesMeasure_singleton_of_covBy (hf : BoundedVariationOn f univ) (hab : a ⋖ b) :
    hf.stieltjesMeasure {b} = f.rightLim b - f.rightLim a := by
  have : Ioc a b = {b} := by rw [← Ioi_inter_Iic, hab.Ioi_eq, Ici_inter_Iic, Icc_self]
  rw [← this, stieltjesMeasure_Ioc hf hab.le]

lemma stieltjesMeasure_singleton_of_forall_not_covBy (hf : BoundedVariationOn f univ)
    (ha : ¬ IsBot a) (ha' : ∀ b, ¬ b ⋖ a) :
    hf.stieltjesMeasure {a} = f.rightLim a - f.leftLim a := by
  obtain ⟨u, u_mono, u_lt_a, u_lim, A⟩ := exists_seq_strictMono_singleton_eq_iInter_Ioc ha ha'
  have L1 : Tendsto (fun n ↦ hf.stieltjesMeasure (Ioc (u n) a)) atTop
      (𝓝 (hf.stieltjesMeasure {a})) := by
    rw [A]
    apply VectorMeasure.tendsto_vectorMeasure_iInter_atTop_nat ?_ (fun n ↦ measurableSet_Ioc)
    exact fun m n hmn ↦ Ioc_subset_Ioc_left (u_mono.monotone hmn)
  have L2 : Tendsto (fun n ↦ hf.stieltjesMeasure (Ioc (u n) a)) atTop
      (𝓝 (f.rightLim a - f.leftLim a)) := by
    simp_rw [hf.stieltjesMeasure_Ioc (u_lt_a _).le]
    apply tendsto_const_nhds.sub
    have : Tendsto u atTop (𝓝[<] a) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      u_lim (Eventually.of_forall u_lt_a)
    convert! (hf.rightLim.tendsto_leftLim a).comp this using 2
    have : (𝓝[<] a).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact mem_closure_of_tendsto u_lim (Eventually.of_forall u_lt_a)
    exact (leftLim_rightLim (hf.tendsto_leftLim _)).symm
  exact tendsto_nhds_unique L1 L2

open scoped Classical in
/-- Auxiliary measure, which is proved to coincide with the variation of `hf.stieltjesMeasure`. -/
private noncomputable def variationAux (hf : BoundedVariationOn f univ) : Measure α :=
  hf.measureAux +
  (if h : ∃ x, IsBot x then ‖f.rightLim h.choose - f h.choose‖₊ • Measure.dirac h.choose else 0)

private instance (hf : BoundedVariationOn f univ) : IsFiniteMeasure hf.variationAux := by
  classical
  have : IsFiniteMeasure (if h : ∃ x, IsBot x then ‖Function.rightLim f h.choose - f h.choose‖₊ •
      Measure.dirac h.choose else 0) := by split_ifs <;> infer_instance
  exact isFiniteMeasureAdd

open VectorMeasure

private lemma variation_stieltjesMeasure_le_variationAux (hf : BoundedVariationOn f univ) :
    hf.stieltjesMeasure.variation ≤ hf.variationAux := by
  apply variation_le_of_forall_eNorm_le (fun s hs ↦ ?_)
  simp only [stieltjesMeasure, add_apply, variationAux]
  grw [eNorm_add_le]
  gcongr
  · apply hf.exists_vectorMeasure_le_measureAux.choose_spec.2.2
  · split_ifs with h
    · by_cases hx : h.choose ∈ s <;> simp [hx, hs]
    · simp

instance (hf : BoundedVariationOn f univ) : IsFiniteMeasure hf.stieltjesMeasure.variation :=
  isFiniteMeasure_of_le _ (variation_stieltjesMeasure_le_variationAux hf)

private lemma variationAux_Ioc (hf : BoundedVariationOn f univ) (h : a ≤ b) :
    hf.variationAux (Ioc a b) = eVariationOn f.rightLim (Icc a b) := by
  classical
  have : (if h : ∃ x, IsBot x then ‖Function.rightLim f h.choose - f h.choose‖₊ •
      Measure.dirac h.choose else 0) (Ioc a b) = 0 := by
    split_ifs with h
    · simp [not_lt.mpr (h.choose_spec a)]
    · simp
  simp only [variationAux, add_apply, this, add_zero, measureAux_Ioc hf h]

private lemma eVariationOn_Icc_le_variation (hf : BoundedVariationOn f univ) {a b : α} :
    eVariationOn f.rightLim (Icc a b) ≤ hf.stieltjesMeasure.variation (Ioc a b) := by
  simp only [eVariationOn, iSup_le_iff, Prod.forall, Subtype.forall, mem_Icc, and_imp,
    eDist_eq_eNorm_sub]
  intro n u u_mono u_mem
  calc ∑ i ∈ Finset.range n, ‖Function.rightLim f (u (i + 1)) - Function.rightLim f (u i)‖ₑ
  _ ≤ ∑ i ∈ Finset.range n, hf.stieltjesMeasure.variation (Ioc (u i) (u (i + 1))) := by
    gcongr with i
    grw [← eNorm_measure_le_variation, stieltjesMeasure_Ioc _ (u_mono (Nat.le_succ i))]
  _ = hf.stieltjesMeasure.variation (⋃ i ∈ Finset.range n, Ioc (u i) (u (i + 1))) := by
    rw [measure_biUnion_finset ?_ (fun i hi ↦ measurableSet_Ioc)]
    rintro i - j - hij
    simp only [Function.onFun]
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt_irrefl _ (hx3.trans_le (hx2.trans (u_mono (Nat.succ_le_of_lt h))))
    · exact lt_irrefl _ (hx1.trans_le (hx4.trans (u_mono (Nat.succ_le_of_lt h))))
  _ ≤ hf.stieltjesMeasure.variation (Ioc a b) := by
    refine measure_mono (iUnion₂_subset fun i _ x hx ↦ ⟨?_, ?_⟩)
    · exact (u_mem i).1.trans_lt hx.1
    · exact hx.2.trans (u_mem (i + 1)).2

/-- The variation of the Stieltjes measure of `f` on `Ioc a b` is the variation of `f.rightLim`
on `Icc a b`. When the order is dense, this is also the variation on `Ioc a b`, but not in general
(think of `ℕ`, where `Ioc n (n + 1) = {n + 1}`). -/
lemma variation_stieltjesMeasure_Ioc (hf : BoundedVariationOn f univ) (h : a ≤ b) :
    hf.stieltjesMeasure.variation (Ioc a b) = eVariationOn f.rightLim (Icc a b) :=
  le_antisymm ((variation_stieltjesMeasure_le_variationAux hf _).trans (variationAux_Ioc hf h).le)
    (eVariationOn_Icc_le_variation hf)

/-- Away from the bottom element, the variation of the Stieltjes measure of `f` is the Stieltjes
measure of the variation of `f.rightLim`. -/
lemma variation_stieltjesMeasure_restrict_compl_botSet (hf : BoundedVariationOn f univ) (x₀ : α) :
    hf.stieltjesMeasure.variation.restrict botSetᶜ = (hf.stieltjesFunctionRightLim x₀).measure := by
  refine (hf.stieltjesFunctionRightLim x₀).eq_measure_of_measure_Ioc (fun a b hab ↦ ?_) ?_
  · rw [Measure.restrict_apply measurableSet_Ioc, ← sdiff_eq, Ioc_sdiff_botSet,
      variation_stieltjesMeasure_Ioc hf hab.le, stieltjesFunctionRightLim_apply,
      ← variationOnFromTo.add hf.rightLim.locallyBoundedVariationOn
      (mem_univ x₀) (mem_univ a) (mem_univ b), add_sub_cancel_left,
      variationOnFromTo.eq_of_le _ _ hab.le, univ_inter,
      ENNReal.ofReal_toReal (hf.rightLim.mono (subset_univ _))]
  · rw [Measure.restrict_apply measurableSet_botSet, inter_compl_self, measure_empty]

/-- In a densely ordered space, `BoundedVariationOn.stieltjesMeasure` coincides with Mathlib's
`BoundedVariationOn.vectorMeasure`. -/
lemma stieltjesMeasure_eq_vectorMeasure [DenselyOrdered α] (hf : BoundedVariationOn f univ) :
    hf.stieltjesMeasure = hf.vectorMeasure := by
  refine ext_of_Ioc (fun (a b : α) (hab : a ≤ b) ↦ by simp [hab]) ?_
  by_cases h : ∃ x : α, IsBot x
  · obtain ⟨x, hx⟩ := h
    rw [botSet_eq_singleton_of_isBot hx, stieltjesMeasure_singleton_of_isBot hf hx,
      vectorMeasure_singleton, leftLim_eq_of_isBot hx]
  · have : (botSet : Set α) = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ h ⟨x, hx⟩
    simp [this]

end BoundedVariationOn

section Examples

open NNReal

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

example {f : ℕ → E} (hf : BoundedVariationOn f univ) (n : ℕ) :
    hf.stieltjesMeasure {n + 1} = f (n + 1) - f n := by
  rw [hf.stieltjesMeasure_singleton_of_covBy (Order.covBy_add_one n),
    continuous_of_discreteTopology.continuousWithinAt.rightLim_eq,
    continuous_of_discreteTopology.continuousWithinAt.rightLim_eq]

example {f : ℕ → E} (hf : BoundedVariationOn f univ) (a b : ℕ) :
    hf.stieltjesMeasure.variation (Ioc a b) = eVariationOn f.rightLim (Icc a b) := by
  rcases le_total a b with hab | hab
  · exact hf.variation_stieltjesMeasure_Ioc hab
  · rcases hab.eq_or_lt with rfl | hab
    · simp
    · rw [Ioc_eq_empty_of_le hab.le, Icc_eq_empty_of_lt hab, measure_empty,
        eVariationOn.subsingleton _ subsingleton_empty]

example {f : ℝ≥0 → E} (hf : BoundedVariationOn f univ) {a b : ℝ≥0} (hab : a ≤ b) :
    hf.stieltjesMeasure (Ioc a b) = f.rightLim b - f.rightLim a :=
  hf.stieltjesMeasure_Ioc hab

example {f : ℝ≥0 → E} (hf : BoundedVariationOn f univ) {a : ℝ≥0} (ha : a ≠ 0) :
    hf.stieltjesMeasure {a} = f.rightLim a - f.leftLim a :=
  hf.stieltjesMeasure_singleton_of_forall_not_covBy (fun h ↦ ha h.eq_bot) fun _ h ↦
    let ⟨_, hbc, hca⟩ := exists_between h.1; h.2 hbc hca

example {ν : VectorMeasure ℝ≥0 E} [IsFiniteMeasure ν.variation] (a : ℝ≥0) :
    ContinuousWithinAt (fun x ↦ ν (Iic x)) (Ioi a) a :=
  VectorMeasure.continuousWithinAt_Ioi_apply_Iic a

example {ν : VectorMeasure ℕ E} [IsFiniteMeasure ν.variation] (a : ℕ) :
    Filter.Tendsto (fun x ↦ ν (Iic x)) (nhdsWithin a (Iio a)) (nhds (ν (Iio a))) :=
  VectorMeasure.tendsto_apply_Iic_nhdsLT a

end Examples
