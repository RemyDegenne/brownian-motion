/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.FormulaPreliminaries
public import BrownianMotion.Ito.TraceQuadVariation

/-!
# Itô's formula in a Hilbert space

Let `X` be a semimartingale with values in a Hilbert space `F` and `f : F → ℝ` a function of class
`C²`. Then almost surely, for all `t`,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∫_{(⊥, t]} D²f (X₋) d[[X]]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`,
where `[[X]]` is the trace-class tensor quadratic variation (`semimartTraceQuadVariation`), which
pairs with every continuous bilinear form. No assumption is made on the second derivative of `f`
beyond its continuity: this applies for instance to `f = ‖·‖²`.

## Main statements

* `IsSemimartingale.ae_itoFormula_hilbert`: Itô's formula at a fixed time.
* `IsSemimartingale.ae_itoFormula_hilbert_forall`: the same, almost surely for all times at once.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 27.2.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : ι → Ω → F}

/-- Version of `IsSemimartingale.ae_itoFormula_hilbert` for the integral with respect to control
processes, `stochIntegral`. -/
theorem IsSemimartingale.ae_itoFormula_hilbert_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
          (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
          (semimartTraceQuadVariation X 𝓕 P · ω) t / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  classical
  -- the derivatives of `f` and the Taylor remainder
  have hf0 : Continuous f := hf.continuous
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  set Φ : F → BilinFormSpace F := fun x ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) x)
  have hΦ : Continuous Φ := (BilinFormSpace.of F).continuous.comp hD2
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
  set Y₂ : ι → Ω → BilinFormSpace F := fun s ω ↦ Φ (X s ω)
  have hY₂ : StronglyAdapted 𝓕 Y₂ := fun s ↦ hΦ.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY₂_cadlag (ω : Ω) : IsCadlag (Y₂ · ω) := (hX.isCadlag ω).continuous_comp hΦ
  -- the three sums
  set T₁ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    fderiv ℝ f (X (leftStep (partitionIic n t) d) ω) (X d ω - X (leftStep (partitionIic n t) d) ω)
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    fderiv ℝ (fderiv ℝ f) (X (leftStep (partitionIic n t) d) ω)
      (X d ω - X (leftStep (partitionIic n t) d) ω) (X d ω - X (leftStep (partitionIic n t) d) ω)
  set T₂ : ℕ → Ω → ℝ := fun n ω ↦ (1 / 2 : ℝ) * S n ω
  set T₃ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    r (X (leftStep (partitionIic n t) d) ω) (X d ω)
  have h_id (n : ℕ) (ω : Ω) : T₁ n ω + T₂ n ω + T₃ n ω = f (X t ω) - f (X ⊥ ω) := by
    rw [← sum_sub_leftStep (fun s ↦ f (X s ω)) (bot_mem_partitionIic n t)
      (mem_partitionIic_self n t) fun _ hd ↦ le_of_mem_partitionIic hd]
    simp only [T₁, T₂, T₃, S]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [r]
    ring
  -- measurability
  have hT₁m (n : ℕ) : AEStronglyMeasurable (T₁ n) P :=
    hX.aestronglyMeasurable_sum_partitionIic (fun p ↦ fderiv ℝ f p.1 (p.2 - p.1))
      (by fun_prop) n t
  have hSm (n : ℕ) : AEStronglyMeasurable (S n) P :=
    hX.aestronglyMeasurable_sum_partitionIic
      (fun p ↦ fderiv ℝ (fderiv ℝ f) p.1 (p.2 - p.1) (p.2 - p.1)) (by fun_prop) n t
  have hT₂m (n : ℕ) : AEStronglyMeasurable (T₂ n) P := (hSm n).const_mul _
  have hT₃m (n : ℕ) : AEStronglyMeasurable (T₃ n) P :=
    hX.aestronglyMeasurable_sum_partitionIic (uncurry r) hr_cont n t
  -- the limits of the first two sums
  have hT₁ : TendstoInMeasure P T₁ atTop
      (stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip (leftLimProcess Y₁) X 𝓕 P t) := by
    simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply] using
      hX.tendstoInMeasure_sum_partitionIic hY₁ hY₁_cadlag (ContinuousLinearMap.apply ℝ ℝ).flip t
  have hS : TendstoInMeasure P S atTop (fun ω ↦ stieltjesIntegral
      (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Y₂ s ω - Δ (Y₂ · ω) s)
      (semimartTraceQuadVariation X 𝓕 P · ω) t) := by
    refine (hX.tendstoInMeasure_sum_apply_semimartTraceQuadVariation hY₂ hY₂_cadlag t).congr_left
      fun n ↦ ae_of_all _ fun ω ↦ ?_
    simp [Y₂, Φ, S]
  have hT₂ := hS.comp₂ hS hSm hSm (h := fun a _ ↦ (1 / 2 : ℝ) * a) (by fun_prop)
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
  have hY₂_eq : (fun s ↦ Y₂ s ω - Δ (Y₂ · ω) s) = fun s ↦ Φ (leftLimProcess X s ω) := by
    funext s
    exact leftLimProcess_comp_apply hΦ ((hX.isCadlag ω).tendsto_nhdsLT s)
  have hJ : ∑' s : Set.Iic t, r (X s ω - Δ (X · ω) s) (X s ω)
      = ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
    refine tsum_congr fun s ↦ ?_
    simp only [r, leftLimProcess_apply, sub_sub_cancel]
  simp only [hY₂_eq, hY₁_eq] at hω
  rw [hJ] at hω
  linarith

/-- **Itô's formula in a Hilbert space** (Métivier, 27.2): let `X` be a semimartingale with values
in a Hilbert space `F` and `f : F → ℝ` a function of class `C²`. Then for every `t`, almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∫_{(⊥, t]} D²f (X₋) d[[X]]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`, where
`[[X]]` is the trace-class tensor quadratic variation. -/
theorem IsSemimartingale.ae_itoFormula_hilbert (hX : IsSemimartingale X 𝓕 P)
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω))
          ●[(ContinuousLinearMap.apply ℝ ℝ).flip; 𝓕, P] X) t ω
      + stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
          (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
          (semimartTraceQuadVariation X 𝓕 P · ω) t / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  filter_upwards [hX.ae_itoFormula_hilbert_stochIntegral hf t,
    (hX.semimartIntegral_comp_leftLimProcess (ContinuousLinearMap.apply ℝ ℝ).flip
      (hf.continuous_fderiv (by norm_num))).2] with ω h₁ h₂
  rw [h₁, h₂ t]

/-- Version of `IsSemimartingale.ae_itoFormula_hilbert_forall` for the integral with respect to
control processes, `stochIntegral`. -/
theorem IsSemimartingale.ae_itoFormula_hilbert_forall_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
          (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
          (semimartTraceQuadVariation X 𝓕 P · ω) t / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  classical
  have hf0 : Continuous f := hf.continuous
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  set Φ : F → BilinFormSpace F := fun x ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) x)
  have hΦ : Continuous Φ := (BilinFormSpace.of F).continuous.comp hD2
  set r : F → F → ℝ := fun a c ↦ f c - f a - fderiv ℝ f a (c - a)
    - fderiv ℝ (fderiv ℝ f) a (c - a) (c - a) / 2
  have hr : ∀ K : Set F, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ c ∈ K, ‖c - a‖ ≤ δ →
      ‖r a c‖ ≤ ε * ‖c - a‖ ^ 2 := hf.norm_taylorRemainder_fderiv_le
  -- the formula holds almost surely at all the times of the countable dense set
  have h_dense := (ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦
    hX.ae_itoFormula_hilbert_stochIntegral hf d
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
  filter_upwards [h_dense, hX.ae_isCadlag_stochIntegral h_int, hX.ae_jumpSqSum_lt_top,
    hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation] with ω hd hI hjump ⟨hrc, hbv⟩
  -- the jump terms
  set g : ι → ℝ := fun s ↦ f (X s ω) - f (leftLimProcess X s ω)
    - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
    - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2
  have hg_eq (s : ι) : g s = r (X s ω - Δ (X · ω) s) (X s ω) := by
    simp only [g, r, leftLimProcess_apply, sub_sub_cancel]
  have hg_sum (T : ι) : Summable fun s : Set.Iic T ↦ ‖g s‖ :=
    ((hX.isCadlag ω).summable_norm_of_isLittleO T hr
      (summable_norm_jump_sq (hjump T).ne)).congr fun s ↦ by rw [hg_eq]
  -- the integral against the tensor quadratic variation is right-continuous
  have hQ_rc : IsRightContinuous fun t ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
      (fun s ↦ Φ (leftLimProcess X s ω)) (semimartTraceQuadVariation X 𝓕 P · ω) t :=
    isRightContinuous_stieltjesIntegral hbv hrc fun T ↦
      (integrable_sub_jump_stieltjesMeasureIic hbv hrc ((hX.isCadlag ω).continuous_comp hΦ)
        T).congr (ae_of_all _ fun s ↦
          leftLimProcess_comp_apply hΦ ((hX.isCadlag ω).tendsto_nhdsLT s))
  -- the right-hand side as a function of time
  set R : ι → ℝ := fun t ↦ f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
          (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) X 𝓕 P t ω
      + stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
          (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
          (semimartTraceQuadVariation X 𝓕 P · ω) t / 2
      + ∑' s : Set.Iic t, g s
  have hR (t : ι) : ContinuousWithinAt R (Set.Ioi t) t := by
    rcases (𝓝[>] t).eq_or_neBot with h_bot | h_ne
    · rw [ContinuousWithinAt, h_bot]
      exact tendsto_bot
    obtain ⟨T, htT⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : Set.Ioi t ∈ 𝓝[>] t)
    exact ((tendsto_const_nhds.add (hI.isRightContinuous t).tendsto).add
      ((hQ_rc t).tendsto.div_const 2)).add (tendsto_tsum_Iic_nhdsGT htT (hg_sum T))
  intro t
  exact eq_of_forall_mem_denseSet (g := R)
    (fun t ↦ ((hX.isCadlag ω).continuous_comp hf0).isRightContinuous t) hR hd t

/-- **Itô's formula in a Hilbert space, for all times at once** (Métivier, 27.2): for a
semimartingale `X` with values in a Hilbert space `F` and a function `f : F → ℝ` of class `C²`,
almost surely, for all `t`,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∫_{(⊥, t]} D²f (X₋) d[[X]]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - Df (X_{s-}) ΔX_s - ½ D²f (X_{s-}) (ΔX_s, ΔX_s))`. -/
theorem IsSemimartingale.ae_itoFormula_hilbert_forall (hX : IsSemimartingale X 𝓕 P)
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω))
          ●[(ContinuousLinearMap.apply ℝ ℝ).flip; 𝓕, P] X) t ω
      + stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
          (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
          (semimartTraceQuadVariation X 𝓕 P · ω) t / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) := by
  filter_upwards [hX.ae_itoFormula_hilbert_forall_stochIntegral hf,
    (hX.semimartIntegral_comp_leftLimProcess (ContinuousLinearMap.apply ℝ ℝ).flip
      (hf.continuous_fderiv (by norm_num))).2] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {f : F → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω))
          ●[(ContinuousLinearMap.apply ℝ ℝ).flip; 𝓕, P] X) t ω
      + stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
          (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
          (semimartTraceQuadVariation X 𝓕 P · ω) t / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) :=
  hX.ae_itoFormula_hilbert_forall hf

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω))
          ●[(ContinuousLinearMap.apply ℝ ℝ).flip; 𝓕, P] X) t ω
      + stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
          (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
          (semimartTraceQuadVariation X 𝓕 P · ω) t / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
          - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2) :=
  hX.ae_itoFormula_hilbert hf t

end Examples
