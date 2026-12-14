/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.LinearAlgebra
public import BrownianMotion.Ito.SecondOrder
public import BrownianMotion.SemimartingaleIntegral.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Preliminaries for Itô's formula

The second-order Taylor remainder `f b - f a - Df a (b - a) - D²f a (b - a, b - a) / 2` of a
function of class `C²` on a normed space is `o(‖b - a‖²)`, uniformly on compact sets
(`ContDiff.exists_norm_taylor_remainder_le`), and is a continuous function of `(a, b)`. For a
semimartingale `Y` and a continuous function `g`, the process `g (Y₋)` belongs to `L(Y)`, and its
integral is the integral with respect to control processes
(`IsSemimartingale.semimartIntegral_comp_leftLimProcess`).

These are the common ingredients of the proofs of Itô's formula
(`IsSemimartingale.ae_itoFormula_hilbert`, in `BrownianMotion.Ito.FormulaTrace`, and its special
cases).

## Main statements

* `ContDiff.exists_norm_taylor_remainder_le`: the Taylor remainder is `o(‖b - a‖²)`, uniformly on
  compact sets.
* `IsSemimartingale.semimartIntegral_comp_leftLimProcess`: `g (Y₋) ∈ L(Y)` for continuous `g`.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology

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

/-- For a continuous function `g`, the process `g (Y₋)` is integrable with respect to the
semimartingale `Y`, and its integral is the integral with respect to control processes, up to
indistinguishability. -/
theorem IsSemimartingale.semimartIntegral_comp_leftLimProcess {F E G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    {g : F → E} (hg : Continuous g) :
    IsSemimartIntegrable B (fun s ω ↦ g (leftLimProcess Y s ω)) Y 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((fun s ω ↦ g (leftLimProcess Y s ω)) ●[B; 𝓕, P] Y) t ω
        = stochIntegral B (fun s ω ↦ g (leftLimProcess Y s ω)) Y 𝓕 P t ω := by
  set Z : ι → Ω → E := fun s ω ↦ g (Y s ω)
  have hZ : StronglyAdapted 𝓕 Z := fun s ↦ hg.comp_stronglyMeasurable (hY.stronglyAdapted s)
  have hZ_cadlag (ω : Ω) : IsCadlag (Z · ω) := (hY.isCadlag ω).continuous_comp hg
  have hZ_eq : leftLimProcess Z = fun s ω ↦ g (leftLimProcess Y s ω) := by
    ext s ω
    exact leftLimProcess_comp_apply hg ((hY.isCadlag ω).tendsto_nhdsLT s)
  obtain ⟨Φ, -, hΦ_bdd, -, hΦ_le⟩ := exists_isStronglyPredictable_norm_comp_leftStep_le hZ hZ_cadlag
  have h_pred := hZ.isStronglyPredictable_leftLimProcess_of_isCadlag hZ_cadlag
  have h_bdd := bddAbove_image_norm_of_le hΦ_bdd hΦ_le
  rw [← hZ_eq]
  exact ⟨hY.isSemimartIntegrable_of_bddAbove h_pred h_bdd,
    hY.semimartIntegral_eq_stochIntegral_of_bddAbove h_pred h_bdd⟩

end ProbabilityTheory
