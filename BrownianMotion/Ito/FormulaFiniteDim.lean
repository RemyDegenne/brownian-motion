/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.Covariation
public import BrownianMotion.Ito.Formula

/-!
# Itô's formula in finite dimension

Let `X` be a semimartingale with values in a finite-dimensional real inner product space `F`, with
an orthonormal basis `(b i)`, and let `f : F → ℝ` be a function of class `C²`. Write
`X^i = ⟪b i, X⟫` for the coordinates of `X`. Then almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∑_{i,j} ∫_{(⊥, t]} D²f (X₋) (b i, b j) d[X^i, X^j]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`.

The proof is the same as in dimension one (`IsSemimartingale.ae_itoFormula`): the second-order
sums are expanded in the basis and converge to integrals against the covariations
(`IsSemimartingale.tendstoInMeasure_sum_mul_inner`).

## Main statements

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

/-- **Itô's formula in finite dimension** (Métivier, 27.1): for a semimartingale `X` with values in
a finite-dimensional inner product space with an orthonormal basis `b`, a function `f` of class
`C²` and a time `t`, almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∑_{i,j} ∫_{(⊥, t]} D²f (X₋) (b i, b j) d[X^i, X^j]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`,
where `X^i = ⟪b i, X⟫`. -/
theorem IsSemimartingale.ae_itoFormula_of_orthonormalBasis (hX : IsSemimartingale X 𝓕 P)
    (b : OrthonormalBasis κ ℝ F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  classical
  -- the derivatives of `f` and the Taylor remainder
  have hf0 : Continuous f := hf.continuous
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  set r : F → F → ℝ := fun a c ↦ f c - f a - fderiv ℝ f a (c - a)
    - fderiv ℝ (fderiv ℝ f) a (c - a) (c - a) / 2
  have hr_cont : Continuous (uncurry r) := hf.continuous_taylorRemainder_fderiv
  have hr : ∀ K : Set F, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ c ∈ K, ‖c - a‖ ≤ δ →
      ‖r a c‖ ≤ ε * ‖c - a‖ ^ 2 := hf.norm_taylorRemainder_fderiv_le
  -- the processes
  have hXm (s : ι) : StronglyMeasurable (X s) := hX.stronglyMeasurable s
  set Y₁ : ι → Ω → F →L[ℝ] ℝ := fun s ω ↦ fderiv ℝ f (X s ω)
  have hY₁ : StronglyAdapted 𝓕 Y₁ := fun s ↦ hD1.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY₁_cadlag (ω : Ω) : IsCadlag (Y₁ · ω) := (hX.isCadlag ω).continuous_comp hD1
  set Xc : κ → ι → Ω → ℝ := fun i s ω ↦ ⟪b i, X s ω⟫
  have hXc (i : κ) : IsSemimartingale (Xc i) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (b i))
  have hg (i j : κ) : Continuous fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b j) := by fun_prop
  set W : κ → κ → ι → Ω → ℝ := fun i j s ω ↦ fderiv ℝ (fderiv ℝ f) (X s ω) (b i) (b j)
  have hW (i j : κ) : StronglyAdapted 𝓕 (W i j) :=
    fun s ↦ (hg i j).comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hW_cadlag (i j : κ) (ω : Ω) : IsCadlag (W i j · ω) :=
    (hX.isCadlag ω).continuous_comp (hg i j)
  -- the three sums
  set T₁ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    fderiv ℝ f (X (leftStep (partitionIic n t) d) ω) (X d ω - X (leftStep (partitionIic n t) d) ω)
  set S : κ → κ → ℕ → Ω → ℝ := fun i j n ω ↦ ∑ d ∈ partitionIic n t,
    W i j (leftStep (partitionIic n t) d) ω
      * ⟪Xc i d ω - Xc i (leftStep (partitionIic n t) d) ω,
        Xc j d ω - Xc j (leftStep (partitionIic n t) d) ω⟫
  set T₂ : ℕ → Ω → ℝ := fun n ω ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, S i j n ω
  set T₃ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    r (X (leftStep (partitionIic n t) d) ω) (X d ω)
  have h_id (n : ℕ) (ω : Ω) : T₁ n ω + T₂ n ω + T₃ n ω = f (X t ω) - f (X ⊥ ω) := by
    rw [← sum_sub_leftStep (fun s ↦ f (X s ω)) (bot_mem_partitionIic n t)
      (mem_partitionIic_self n t) fun _ hd ↦ le_of_mem_partitionIic hd]
    have hS : ∑ i : κ, ∑ j : κ, S i j n ω = ∑ d ∈ partitionIic n t, ∑ i : κ, ∑ j : κ,
        W i j (leftStep (partitionIic n t) d) ω
          * ⟪Xc i d ω - Xc i (leftStep (partitionIic n t) d) ω,
            Xc j d ω - Xc j (leftStep (partitionIic n t) d) ω⟫ := by
      simp only [S]
      symm
      rw [Finset.sum_comm (s := partitionIic n t) (t := (Finset.univ : Finset κ))]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    simp only [T₁, T₂, T₃]
    rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    set a := X (leftStep (partitionIic n t) d) ω
    set c := X d ω
    have hexp := b.apply_apply_eq_sum (fderiv ℝ (fderiv ℝ f) a) (c - a) (c - a)
    have hsum : ∑ i, ∑ j, W i j (leftStep (partitionIic n t) d) ω
        * ⟪Xc i d ω - Xc i (leftStep (partitionIic n t) d) ω,
          Xc j d ω - Xc j (leftStep (partitionIic n t) d) ω⟫
        = ∑ i, ∑ j, ⟪b i, c - a⟫ * ⟪b j, c - a⟫ * fderiv ℝ (fderiv ℝ f) a (b i) (b j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [W, Xc, inner_sub_right, RCLike.inner_apply, conj_trivial]
      ring
    rw [hsum, ← hexp]
    simp only [r]
    ring
  -- measurability
  have hsum_meas (φ : F × F → ℝ) (hφ : Continuous φ) (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ ∑ d ∈ partitionIic n t,
        φ (X (leftStep (partitionIic n t) d) ω, X d ω)) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
      hφ.comp_stronglyMeasurable ((hXm _).prodMk (hXm _))).aestronglyMeasurable
  have hT₁m (n : ℕ) : AEStronglyMeasurable (T₁ n) P :=
    hsum_meas (fun p ↦ fderiv ℝ f p.1 (p.2 - p.1)) (by fun_prop) n
  have hSm (i j : κ) (n : ℕ) : AEStronglyMeasurable (S i j n) P :=
    hsum_meas (fun p ↦ fderiv ℝ (fderiv ℝ f) p.1 (b i) (b j)
      * ⟪⟪b i, p.2⟫ - ⟪b i, p.1⟫, ⟪b j, p.2⟫ - ⟪b j, p.1⟫⟫) (by fun_prop) n
  have hSsum (n : ℕ) : AEStronglyMeasurable (fun ω ↦ ∑ i, ∑ j, S i j n ω) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hSm i j n
  have hT₂m (n : ℕ) : AEStronglyMeasurable (T₂ n) P := (hSsum n).const_mul _
  have hT₃m (n : ℕ) : AEStronglyMeasurable (T₃ n) P := hsum_meas (uncurry r) hr_cont n
  -- the limits of the first two sums
  have hT₁ : TendstoInMeasure P T₁ atTop
      (stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip (leftLimProcess Y₁) X 𝓕 P t) := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply] using
      hX.tendstoInMeasure_sum_partitionIic hY₁ hY₁_cadlag (ContinuousLinearMap.apply ℝ ℝ).flip t
  set L : κ → κ → Ω → ℝ := fun i j ω ↦ stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
    (fun s ↦ W i j s ω - Δ (W i j · ω) s) (semimartCovariation (Xc i) (Xc j) 𝓕 P · ω) t
  have hS_lim (i j : κ) : TendstoInMeasure P (S i j) atTop (L i j) :=
    (hXc i).tendstoInMeasure_sum_mul_inner (hXc j) (hW i j) (hW_cadlag i j) t
  have hT₂' := tendstoInMeasure_finsetSum Finset.univ (f := fun i n ω ↦ ∑ j, S i j n ω)
    (g := fun i ω ↦ ∑ j, L i j ω)
    (fun i _ ↦ tendstoInMeasure_finsetSum Finset.univ (fun j _ ↦ hS_lim i j)
      fun j _ n ↦ hSm i j n)
    fun i _ n ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hSm i j n
  have hT₂ : TendstoInMeasure P T₂ atTop (fun ω ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, L i j ω) :=
    hT₂'.comp₂ hT₂' hSsum hSsum (h := fun a _ ↦ (1 / 2 : ℝ) * a) (by fun_prop)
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
  have hY₁_eq : leftLimProcess Y₁ = fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω) := by
    funext s ω
    exact leftLimProcess_comp_apply hD1 ((hX.isCadlag ω).tendsto_nhdsLT s)
  have hW_eq (i j : κ) : (fun s ↦ W i j s ω - Δ (W i j · ω) s)
      = fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j) := by
    funext s
    exact leftLimProcess_comp_apply (hg i j) ((hX.isCadlag ω).tendsto_nhdsLT s)
  have hJ : ∑' s : Set.Iic t, r (X s ω - Δ (X · ω) s) (X s ω)
      = ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
    refine tsum_congr fun s ↦ ?_
    simp only [r, leftLimProcess_apply, sub_sub_cancel]
  simp only [L, hW_eq, hY₁_eq] at hω
  rw [hJ] at hω
  linarith

/-- **Itô's formula in finite dimension, for all times at once** (Métivier, 27.1): for a
semimartingale `X` with values in a finite-dimensional inner product space with an orthonormal basis
`b` and a function `f` of class `C²`, almost surely, for all `t`,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∑_{i,j} ∫_{(⊥, t]} D²f (X₋) (b i, b j) d[X^i, X^j]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`,
where `X^i = ⟪b i, X⟫`. -/
theorem IsSemimartingale.ae_itoFormula_of_orthonormalBasis_forall (hX : IsSemimartingale X 𝓕 P)
    (b : OrthonormalBasis κ ℝ F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  classical
  have hf0 : Continuous f := hf.continuous
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  set r : F → F → ℝ := fun a c ↦ f c - f a - fderiv ℝ f a (c - a)
    - fderiv ℝ (fderiv ℝ f) a (c - a) (c - a) / 2
  have hr : ∀ K : Set F, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ c ∈ K, ‖c - a‖ ≤ δ →
      ‖r a c‖ ≤ ε * ‖c - a‖ ^ 2 := hf.norm_taylorRemainder_fderiv_le
  -- the formula holds almost surely at all the times of the countable dense set
  have h_dense := (ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦
    hX.ae_itoFormula_of_orthonormalBasis b hf d
  -- the stochastic integral has càdlàg paths
  set Y₁ : ι → Ω → F →L[ℝ] ℝ := fun s ω ↦ fderiv ℝ f (X s ω)
  have hY₁ : StronglyAdapted 𝓕 Y₁ := fun s ↦ hD1.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY₁_cadlag (ω : Ω) : IsCadlag (Y₁ · ω) := (hX.isCadlag ω).continuous_comp hD1
  have hY₁_eq : leftLimProcess Y₁ = fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω) := by
    funext s ω
    exact leftLimProcess_comp_apply hD1 ((hX.isCadlag ω).tendsto_nhdsLT s)
  have h_int : IsStochIntegrable (ContinuousLinearMap.apply ℝ ℝ).flip
      (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P := by
    rw [← hY₁_eq]
    exact hX.isStochIntegrable_leftLimProcess hY₁ hY₁_cadlag _
  -- the coordinates and their covariations
  set Xc : κ → ι → Ω → ℝ := fun i s ω ↦ ⟪b i, X s ω⟫
  have hXc (i : κ) : IsSemimartingale (Xc i) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (b i))
  have hg (i j : κ) : Continuous fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b j) := by fun_prop
  filter_upwards [h_dense, hX.ae_isCadlag_stochIntegral h_int, hX.ae_jumpSqSum_lt_top,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (hXc i).ae_locallyBoundedVariationOn_semimartCovariation (hXc j)]
    with ω hd hI hjump hcov
  -- the jump terms
  set g : ι → ℝ := fun s ↦ f (X s ω) - f (leftLimProcess X s ω)
    - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
    - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2
  have hg_eq (s : ι) : g s = r (X s ω - Δ (X · ω) s) (X s ω) := by
    simp only [g, r, leftLimProcess_apply, sub_sub_cancel]
  have hg_sum (T : ι) : Summable fun s : Set.Iic T ↦ ‖g s‖ :=
    ((hX.isCadlag ω).summable_norm_of_isLittleO T hr
      (summable_norm_jump_sq (hjump T).ne)).congr fun s ↦ by rw [hg_eq]
  -- the integrals against the covariations are right-continuous
  have hcov_rc (i j : κ) : IsRightContinuous fun t ↦ stieltjesIntegral
      (ContinuousLinearMap.mul ℝ ℝ)
      (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
      (semimartCovariation (Xc i) (Xc j) 𝓕 P · ω) t := by
    obtain ⟨hrc, hbv⟩ := hcov i j
    refine isRightContinuous_stieltjesIntegral hbv hrc fun T ↦ ?_
    exact (integrable_sub_jump_stieltjesMeasureIic hbv hrc
      ((hX.isCadlag ω).continuous_comp (hg i j)) T).congr (ae_of_all _ fun s ↦
        leftLimProcess_comp_apply (hg i j) ((hX.isCadlag ω).tendsto_nhdsLT s))
  -- the right-hand side as a function of time
  set R : ι → ℝ := fun t ↦ f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (Xc i) (Xc j) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, g s
  have hR (t : ι) : ContinuousWithinAt R (Set.Ioi t) t := by
    rcases (𝓝[>] t).eq_or_neBot with h_bot | h_ne
    · rw [ContinuousWithinAt, h_bot]
      exact tendsto_bot
    obtain ⟨T, htT⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)
    have h2 := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ (hcov_rc i j t).tendsto
    exact ((tendsto_const_nhds.add (hI.isRightContinuous t).tendsto).add (h2.div_const 2)).add
      (tendsto_tsum_Iic_nhdsGT htT (hg_sum T))
  intro t
  exact eq_of_forall_mem_denseSet (g := R)
    (fun t ↦ ((hX.isCadlag ω).continuous_comp hf0).isRightContinuous t) hR hd t

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ω ↦ deriv f (leftLimProcess X s ω)) X
          𝓕 P t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) :=
  hX.ae_itoFormula_forall hf

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) (b : OrthonormalBasis κ ℝ F) {f : F → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + (∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (b i) (b j))
          (semimartCovariation (fun s ω ↦ ⟪b i, X s ω⟫) (fun s ω ↦ ⟪b j, X s ω⟫) 𝓕 P · ω) t) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) :=
  hX.ae_itoFormula_of_orthonormalBasis_forall b hf

end Examples
