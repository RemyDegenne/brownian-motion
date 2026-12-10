/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.FormulaTrace

/-!
# Itô's formula in finite dimension

Let `X` be a semimartingale with values in a finite-dimensional real inner product space `F`, with
an orthonormal basis `(b i)`, and let `f : F → ℝ` be a function of class `C²`. Write
`X^i = ⟪b i, X⟫` for the coordinates of `X`. Then almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∑_{i,j} ∫_{(⊥, t]} D²f (X₋) (b i, b j) d[X^i, X^j]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`.

This is Itô's formula in a Hilbert space (`IsSemimartingale.ae_itoFormula_hilbert`), with the
trace-class tensor quadratic variation written in coordinates: almost surely, for all `t` and all
bilinear forms `B`, `[[X]]_t (B) = ∑_{i,j} B (b i, b j) [X^i, X^j]_t`
(`IsSemimartingale.ae_semimartTraceQuadVariation_apply_eq_sum`). Both sides are limits of the sums
`∑_d B (ΔX_d, ΔX_d)` along the partitions `partitionIic n t`.

## Main statements

* `IsSemimartingale.ae_semimartTraceQuadVariation_apply_eq_sum`: the trace-class tensor quadratic
  variation in coordinates.
* `IsSemimartingale.ae_itoFormula_of_orthonormalBasis`: Itô's formula in finite dimension, at a
  fixed time.
* `IsSemimartingale.ae_itoFormula_of_orthonormalBasis_forall`: the same, almost surely for all
  times at once.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 27.1.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω F κ : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype κ]
  {X : ι → Ω → F}

omit [CompleteSpace F] in
/-- Expansion of a bilinear form in an orthonormal basis. -/
lemma _root_.OrthonormalBasis.apply_apply_eq_sum (b : OrthonormalBasis κ ℝ F)
    (B₂ : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    B₂ v w = ∑ i, ∑ j, ⟪b i, v⟫ * ⟪b j, w⟫ * B₂ (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr' v, ← b.sum_repr' w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### The trace-class tensor quadratic variation in coordinates -/

/-- **The trace-class tensor quadratic variation in coordinates**: for an orthonormal basis `b` of a
finite-dimensional space, almost surely, for all `t` and all bilinear forms `B`,
`[[X]]_t (B) = ∑_{i,j} B (b i, b j) [X^i, X^j]_t`, where `X^i = ⟪b i, X⟫`. -/
theorem IsSemimartingale.ae_semimartTraceQuadVariation_apply_eq_sum (hX : IsSemimartingale X 𝓕 P)
    (b : OrthonormalBasis κ ℝ F) :
    ∀ᵐ ω ∂P, ∀ t (B : F →L[ℝ] F →L[ℝ] ℝ),
      semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F B)
        = ∑ i, ∑ j, B (b i) (b j)
          * semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P t ω := by
  classical
  set c : κ → κ → ι → Ω → ℝ := fun i j ↦
    semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P
  have hXc (i : κ) : IsSemimartingale (fun s ω ↦ ⟪b i, X s ω⟫) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (b i))
  -- the bilinear forms `(u, v) ↦ ⟪b k, u⟫ ⟪b l, v⟫`
  set E : κ → κ → F →L[ℝ] F →L[ℝ] ℝ := fun k l ↦
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (innerSL ℝ (b k)) (innerSL ℝ (b l))
  have hE (k l : κ) (u v : F) : E k l u v = ⟪b k, u⟫ * ⟪b l, v⟫ := by simp [E]
  -- at a fixed time, `[[X]]_t (E k l) = [X^k, X^l]_t`, as limits of the same sums
  have h_fixed (k l : κ) (t : ι) : ∀ᵐ ω ∂P,
      semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F (E k l)) = c k l t ω := by
    have h₁ := hX.tendstoInMeasure_sum_apply_semimartTraceQuadVariation
      (Y := fun _ _ ↦ BilinFormSpace.of F (E k l)) (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ IsCadlag.const) t
    have h₁' : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        ⟪⟪b k, X d ω⟫ - ⟪b k, X (leftStep (partitionIic n t) d) ω⟫,
          ⟪b l, X d ω⟫ - ⟪b l, X (leftStep (partitionIic n t) d) ω⟫⟫) atTop
        (fun ω ↦ semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F (E k l))) := by
      refine (h₁.congr_left fun n ↦ ae_of_all _ fun ω ↦ ?_).congr_right ?_
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [LinearIsometryEquiv.symm_apply_apply, hE, inner_sub_right]
        simp [mul_comm]
        ring
      · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
          with ω ⟨hrc, hbv⟩
        simp only [jump_const, sub_zero]
        rw [stieltjesIntegral_const hbv hrc, semimartTraceQuadVariation_bot, Pi.zero_apply,
          sub_zero, ContinuousLinearMap.apply_apply]
    exact tendstoInMeasure_ae_unique h₁' ((hXc k).tendstoInMeasure_sum_inner (hXc l) t)
  -- for all times, by right-continuity
  have h_dense : ∀ᵐ ω ∂P, ∀ k l, ∀ d ∈ denseSet ι,
      semimartTraceQuadVariation X 𝓕 P d ω (BilinFormSpace.of F (E k l)) = c k l d ω :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦
      (ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦ h_fixed k l d
  have h_cov : ∀ᵐ ω ∂P, ∀ k l, IsRightContinuous (c k l · ω) :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ by
      filter_upwards [(hXc k).ae_locallyBoundedVariationOn_semimartCovariation (hXc l)]
        with ω h using h.1
  filter_upwards [h_dense, h_cov, hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
    with ω hd hc ⟨hrc, _⟩ t B
  have h_all (k l : κ) : semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F (E k l))
      = c k l t ω :=
    eq_of_forall_mem_denseSet
      (f := fun t ↦ semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F (E k l)))
      (fun t ↦ ((ContinuousLinearMap.apply ℝ ℝ (BilinFormSpace.of F (E k l))).continuous.tendsto
        _).comp (hrc t)) (fun t ↦ hc k l t) (hd k l) t
  -- expansion of `B` in the forms `E k l`
  have hB : B = ∑ k, ∑ l, B (b k) (b l) • E k l := by
    ext u v
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, hE]
    rw [b.apply_apply_eq_sum B u v]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hB' : BilinFormSpace.of F B = ∑ k, ∑ l, B (b k) (b l) • BilinFormSpace.of F (E k l) := hB
  rw [hB', map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, h_all, smul_eq_mul]

/-- **Stieltjes integrals against the trace-class tensor quadratic variation in coordinates**: for
an orthonormal basis `b` of a finite-dimensional space and a continuous
`Φ : F → F →L[ℝ] F →L[ℝ] ℝ`,
almost surely, for all `t`,
`∫_{(⊥, t]} Φ (X₋) d[[X]] = ∑_{i,j} ∫_{(⊥, t]} Φ (X₋) (b i, b j) d[X^i, X^j]`. -/
theorem IsSemimartingale.ae_stieltjesIntegral_semimartTraceQuadVariation_eq_sum
    (hX : IsSemimartingale X 𝓕 P) (b : OrthonormalBasis κ ℝ F) {Φ : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hΦ : Continuous Φ) :
    ∀ᵐ ω ∂P, ∀ t, stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
        (fun s ↦ BilinFormSpace.of F (Φ (leftLimProcess X s ω)))
        (semimartTraceQuadVariation X 𝓕 P · ω) t
      = ∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ Φ (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t := by
  classical
  set c : κ → κ → ι → Ω → ℝ := fun i j ↦
    semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P
  have hXc (i : κ) : IsSemimartingale (fun s ω ↦ ⟪b i, X s ω⟫) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (b i))
  have h_cov : ∀ᵐ ω ∂P, ∀ i j, IsRightContinuous (c i j · ω) ∧
      LocallyBoundedVariationOn (c i j · ω) Set.univ :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (hXc i).ae_locallyBoundedVariationOn_semimartCovariation (hXc j)
  filter_upwards [hX.ae_semimartTraceQuadVariation_apply_eq_sum b, h_cov,
    hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation] with ω h_eq h_cov ⟨hrc, hbv⟩ t
  have hΦ' : Continuous fun x ↦ BilinFormSpace.of F (Φ x) :=
    (BilinFormSpace.of F).continuous.comp hΦ
  have hg (i j : κ) : Continuous fun x ↦ Φ x (b i) (b j) :=
    (ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) (b i)).continuous.comp hΦ)
  -- the integrands as left limits of càdlàg paths
  have h_left : (fun s ↦ BilinFormSpace.of F (Φ (leftLimProcess X s ω)))
      = fun s ↦ BilinFormSpace.of F (Φ (X s ω))
        - Δ (fun s ↦ BilinFormSpace.of F (Φ (X s ω))) s := by
    funext s
    exact (leftLimProcess_comp_apply hΦ' ((hX.isCadlag ω).tendsto_nhdsLT s)).symm
  have h_left' (i j : κ) : (fun s ↦ Φ (leftLimProcess X s ω) (b i) (b j))
      = fun s ↦ Φ (X s ω) (b i) (b j) - Δ (fun s ↦ Φ (X s ω) (b i) (b j)) s := by
    funext s
    exact (leftLimProcess_comp_apply (hg i j) ((hX.isCadlag ω).tendsto_nhdsLT s)).symm
  simp_rw [h_left, h_left']
  -- both sides are limits of the same Riemann sums
  have h_lhs := tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral
    (ContinuousLinearMap.apply ℝ ℝ) hbv hrc ((hX.isCadlag ω).continuous_comp hΦ') t
  have h_rhs := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
      (h_cov i j).2 (h_cov i j).1 ((hX.isCadlag ω).continuous_comp (hg i j)) t
  refine tendsto_nhds_unique h_lhs (h_rhs.congr fun n ↦ ?_)
  have h_term (a d : ι) : (ContinuousLinearMap.apply ℝ ℝ) (BilinFormSpace.of F (Φ (X a ω)))
      (semimartTraceQuadVariation X 𝓕 P d ω - semimartTraceQuadVariation X 𝓕 P a ω)
      = ∑ i, ∑ j, (ContinuousLinearMap.mul ℝ ℝ) (Φ (X a ω) (b i) (b j))
        (c i j d ω - c i j a ω) := by
    rw [ContinuousLinearMap.apply_apply, _root_.sub_apply, h_eq d, h_eq a,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.mul_apply']
    ring
  simp_rw [Function.comp_apply, h_term]
  conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]

/-! ### Itô's formula in finite dimension -/

/-- Version of `IsSemimartingale.ae_itoFormula_of_orthonormalBasis` for the integral with respect to
control processes, `stochIntegral`. -/
theorem IsSemimartingale.ae_itoFormula_of_orthonormalBasis_stochIntegral
    (hX : IsSemimartingale X 𝓕 P) (b : OrthonormalBasis κ ℝ F) {f : F → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  filter_upwards [hX.ae_itoFormula_hilbert_stochIntegral hf t,
    hX.ae_stieltjesIntegral_semimartTraceQuadVariation_eq_sum b hD2] with ω h₁ h₂
  rw [h₁, h₂ t]

/-- **Itô's formula in finite dimension** (Métivier, 27.1): for a semimartingale `X` with values in
a finite-dimensional inner product space with an orthonormal basis `b`, a function `f` of class
`C²` and a time `t`, almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∑_{i,j} ∫_{(⊥, t]} D²f (X₋) (b i, b j) d[X^i, X^j]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`,
where `X^i = ⟪b i, X⟫`. -/
theorem IsSemimartingale.ae_itoFormula_of_orthonormalBasis (hX : IsSemimartingale X 𝓕 P)
    (b : OrthonormalBasis κ ℝ F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω))
          ●[(ContinuousLinearMap.apply ℝ ℝ).flip; 𝓕, P] X) t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  filter_upwards [hX.ae_itoFormula_of_orthonormalBasis_stochIntegral b hf t,
    (hX.semimartIntegral_comp_leftLimProcess (ContinuousLinearMap.apply ℝ ℝ).flip
      (hf.continuous_fderiv (by norm_num))).2] with ω h₁ h₂
  rw [h₁, h₂ t]

/-- Version of `IsSemimartingale.ae_itoFormula_of_orthonormalBasis_forall` for the integral with
respect to control processes, `stochIntegral`. -/
theorem IsSemimartingale.ae_itoFormula_of_orthonormalBasis_forall_stochIntegral
    (hX : IsSemimartingale X 𝓕 P) (b : OrthonormalBasis κ ℝ F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  filter_upwards [hX.ae_itoFormula_hilbert_forall_stochIntegral hf,
    hX.ae_stieltjesIntegral_semimartTraceQuadVariation_eq_sum b hD2] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- **Itô's formula in finite dimension, for all times at once** (Métivier, 27.1): for a
semimartingale `X` with values in a finite-dimensional inner product space with an orthonormal basis
`b` and a function `f` of class `C²`, almost surely, for all `t`,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∑_{i,j} ∫_{(⊥, t]} D²f (X₋) (b i, b j) d[X^i, X^j]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`,
where `X^i = ⟪b i, X⟫`. -/
theorem IsSemimartingale.ae_itoFormula_of_orthonormalBasis_forall (hX : IsSemimartingale X 𝓕 P)
    (b : OrthonormalBasis κ ℝ F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω))
          ●[(ContinuousLinearMap.apply ℝ ℝ).flip; 𝓕, P] X) t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  filter_upwards [hX.ae_itoFormula_of_orthonormalBasis_forall_stochIntegral b hf,
    (hX.semimartIntegral_comp_leftLimProcess (ContinuousLinearMap.apply ℝ ℝ).flip
      (hf.continuous_fderiv (by norm_num))).2] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) (b : OrthonormalBasis κ ℝ F) {f : F → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω))
          ●[(ContinuousLinearMap.apply ℝ ℝ).flip; 𝓕, P] X) t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) :=
  hX.ae_itoFormula_of_orthonormalBasis_forall b hf

end Examples
