/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.Covariation
public import BrownianMotion.Ito.FormulaPreliminaries
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The tensor quadratic variation and Itô's formula in infinite dimension

Let `F` be a Hilbert space and `F ⊗₂ F` the Hilbert–Schmidt tensor product of `F` with itself, the
completion of the algebraic tensor product `F ⊗ F` for the inner product
`⟪x ⊗ y, x' ⊗ y'⟫ = ⟪x, x'⟫ ⟪y, y'⟫`. For a semimartingale `X` with values in `F`, the tensor
quadratic variation `[[X]]` is the `F ⊗₂ F`-valued process
`[[X]]_t = X_t ⊗ X_t - X_⊥ ⊗ X_⊥ - ∫_{(⊥, t]} X₋ ⊗ dX - ∫_{(⊥, t]} dX ⊗ X₋`.

The sums `∑_{d} (X_d - X_{d⁻}) ⊗ (X_d - X_{d⁻})` along the partitions `partitionIic n t` converge
in probability to `[[X]]_t`. Since `‖x ⊗ x‖ = ‖x‖²`, this gives
`‖[[X]]_t - [[X]]_s‖ ≤ [X]_t - [X]_s`, hence the paths of `[[X]]` have locally bounded variation
and the Lebesgue–Stieltjes integrals against them are defined. Itô's formula follows as in finite
dimension, for functions whose second derivative extends continuously to `F ⊗₂ F`, as in
Métivier, 27.2 (see `BrownianMotion/Ito/FormulaHilbert.lean`).

## Main definitions

* `HSTensor F`: the Hilbert–Schmidt tensor square `F ⊗₂ F`, a type synonym for the completion of
  `F ⊗ F`.
* `tmulCompletionL F`, `tmulSwapCompletionL F`: the bilinear maps `(x, y) ↦ x ⊗ y` and
  `(x, y) ↦ y ⊗ x` from `F × F` to `F ⊗₂ F`.
* `semimartTensorQuadVariation X 𝓕 P`: the tensor quadratic variation `[[X]]`.

## Main statements

* `IsSemimartingale.tendstoInMeasure_sum_tmul`: `∑_{d} ΔX_d ⊗ ΔX_d → [[X]]_t` in probability.
* `IsSemimartingale.ae_locallyBoundedVariationOn_semimartTensorQuadVariation`: the paths of `[[X]]`
  are right-continuous with locally bounded variation, almost surely.
* `IsSemimartingale.tendstoInMeasure_sum_apply_tmul`: `∑_{d} Y_{d⁻} (ΔX_d ⊗ ΔX_d) → ∫ Y₋ d[[X]]`.
* `IsSemimartingale.ae_itoFormula_of_hilbertSchmidt`: Itô's formula in infinite dimension.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 26.11, 26.12 and 27.2.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace TensorProduct

namespace ProbabilityTheory

section TensorMap

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Hilbert–Schmidt tensor square `F ⊗₂ F` of a real inner product space `F`: the completion of
the algebraic tensor product `F ⊗ F` for the inner product `⟪x ⊗ y, x' ⊗ y'⟫ = ⟪x, x'⟫ ⟪y, y'⟫`.
It is a type synonym, whose topology is the one of its norm. -/
def HSTensor : Type _ := UniformSpace.Completion (F ⊗[ℝ] F)

noncomputable instance : NormedAddCommGroup (HSTensor F) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (F ⊗[ℝ] F)))

noncomputable instance : InnerProductSpace ℝ (HSTensor F) :=
  inferInstanceAs (InnerProductSpace ℝ (UniformSpace.Completion (F ⊗[ℝ] F)))

instance : CompleteSpace (HSTensor F) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (F ⊗[ℝ] F)))

/-- The embedding of the algebraic tensor product `F ⊗ F` into the Hilbert–Schmidt tensor
square. -/
noncomputable def toHSTensorL : F ⊗[ℝ] F →L[ℝ] HSTensor F :=
  UniformSpace.Completion.toComplL

/-- The continuous bilinear map `(x, y) ↦ x ⊗ y` from `F × F` to the Hilbert–Schmidt tensor
square `F ⊗₂ F`. -/
noncomputable def tmulCompletionL : F →L[ℝ] F →L[ℝ] HSTensor F :=
  (ContinuousLinearMap.compL ℝ F (F ⊗[ℝ] F) (HSTensor F) (toHSTensorL F)).comp
    (TensorProduct.mkL ℝ F F)

/-- The continuous bilinear map `(x, y) ↦ y ⊗ x` from `F × F` to the Hilbert–Schmidt tensor
square `F ⊗₂ F`. -/
noncomputable def tmulSwapCompletionL : F →L[ℝ] F →L[ℝ] HSTensor F :=
  (ContinuousLinearMap.compL ℝ F (F ⊗[ℝ] F) (HSTensor F) (toHSTensorL F)).comp
    (TensorProduct.mkL ℝ F F).flip

variable {F}

lemma tmulSwapCompletionL_apply (x y : F) : tmulSwapCompletionL F x y = tmulCompletionL F y x :=
  rfl

@[simp]
lemma norm_tmulCompletionL (x y : F) : ‖tmulCompletionL F x y‖ = ‖x‖ * ‖y‖ :=
  (UniformSpace.Completion.norm_coe (x ⊗ₜ[ℝ] y)).trans (TensorProduct.norm_tmul x y)

end TensorMap

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : ι → Ω → F}

/-- The tensor quadratic variation `[[X]]` of a process with values in a Hilbert space `F`, with
values in the Hilbert–Schmidt tensor product of `F` with itself (Métivier, 26.11):
`[[X]]_t = X_t ⊗ X_t - X_⊥ ⊗ X_⊥ - ∫_{(⊥, t]} X₋ ⊗ dX - ∫_{(⊥, t]} dX ⊗ X₋`.
It is meaningful for semimartingales `X`. -/
noncomputable def semimartTensorQuadVariation (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : ι → Ω → HSTensor F :=
  fun t ω ↦ tmulCompletionL F (X t ω) (X t ω) - tmulCompletionL F (X ⊥ ω) (X ⊥ ω)
    - stochIntegral (tmulCompletionL F) (leftLimProcess X) X 𝓕 P t ω
    - stochIntegral (tmulSwapCompletionL F) (leftLimProcess X) X 𝓕 P t ω

@[simp]
lemma semimartTensorQuadVariation_bot : semimartTensorQuadVariation X 𝓕 P ⊥ = 0 := by
  ext ω
  simp [semimartTensorQuadVariation, stochIntegral_bot]

lemma IsSemimartingale.stronglyAdapted_semimartTensorQuadVariation
    (hX : IsSemimartingale X 𝓕 P) :
    StronglyAdapted 𝓕 (semimartTensorQuadVariation X 𝓕 P) := fun t ↦
  ((((tmulCompletionL F).continuous₂.comp_stronglyMeasurable
      ((hX.stronglyAdapted t).prodMk (hX.stronglyAdapted t))).sub
    ((tmulCompletionL F).continuous₂.comp_stronglyMeasurable
      (((hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le)).prodMk
        ((hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le))))).sub
    (stronglyAdapted_stochIntegral hX.stronglyAdapted t)).sub
    (stronglyAdapted_stochIntegral hX.stronglyAdapted t)

variable [CompleteSpace F] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- The tensor quadratic variation of a semimartingale has almost surely càdlàg paths. -/
theorem IsSemimartingale.ae_isCadlag_semimartTensorQuadVariation (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (semimartTensorQuadVariation X 𝓕 P · ω) := by
  filter_upwards [hX.ae_isCadlag_stochIntegral (hX.isStochIntegrable_leftLimProcess
      hX.stronglyAdapted hX.isCadlag (tmulCompletionL F)),
    hX.ae_isCadlag_stochIntegral (hX.isStochIntegrable_leftLimProcess
      hX.stronglyAdapted hX.isCadlag (tmulSwapCompletionL F))] with ω h1 h2
  exact ((((hX.isCadlag ω).continuous_comp₂ (hX.isCadlag ω)
    (φ := fun x y ↦ tmulCompletionL F x y) (tmulCompletionL F).continuous₂).sub
    IsCadlag.const).sub h1).sub h2

omit [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace F] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Sums of a continuous function of the values of `X` at consecutive points of the partitions are
strongly measurable. -/
lemma IsSemimartingale.aestronglyMeasurable_sum_partitionIic {M : Type*} [NormedAddCommGroup M]
    (hX : IsSemimartingale X 𝓕 P) (φ : F × F → M) (hφ : Continuous φ) (n : ℕ) (t : ι) :
    AEStronglyMeasurable (fun ω ↦ ∑ d ∈ partitionIic n t,
      φ (X (leftStep (partitionIic n t) d) ω, X d ω)) P :=
  (Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
    hφ.comp_stronglyMeasurable ((hX.stronglyMeasurable _).prodMk
      (hX.stronglyMeasurable _))).aestronglyMeasurable

/-- **The tensor quadratic variation is the limit of the sums of the tensor squares of the
increments** (Métivier, 26.11): the sums `∑_{d} ΔX_d ⊗ ΔX_d` along the partitions `partitionIic n t`
converge in probability to `[[X]]_t`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_tmul (hX : IsSemimartingale X 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        tmulCompletionL F (X d ω - X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)) atTop
      (semimartTensorQuadVariation X 𝓕 P t) := by
  classical
  -- the sums of the tensor squares, in terms of first-order sums
  have h_id (n : ℕ) (ω : Ω) : (tmulCompletionL F (X t ω) (X t ω) - tmulCompletionL F (X ⊥ ω) (X ⊥ ω)
        - ∑ d ∈ partitionIic n t, tmulCompletionL F (X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω))
        - ∑ d ∈ partitionIic n t, tmulSwapCompletionL F (X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)
      = ∑ d ∈ partitionIic n t, tmulCompletionL F (X d ω - X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω) := by
    rw [← sum_sub_leftStep (fun s ↦ tmulCompletionL F (X s ω) (X s ω)) (bot_mem_partitionIic n t)
      (mem_partitionIic_self n t) fun _ hd ↦ le_of_mem_partitionIic hd,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [tmulSwapCompletionL_apply, map_sub, _root_.sub_apply]
    abel
  have h1 := hX.tendstoInMeasure_sum_partitionIic hX.stronglyAdapted hX.isCadlag
    (tmulCompletionL F) t
  have h2 := hX.tendstoInMeasure_sum_partitionIic hX.stronglyAdapted hX.isCadlag
    (tmulSwapCompletionL F) t
  have hc : AEStronglyMeasurable
      (fun ω ↦ tmulCompletionL F (X t ω) (X t ω) - tmulCompletionL F (X ⊥ ω) (X ⊥ ω)) P :=
    (((tmulCompletionL F).continuous₂.comp_stronglyMeasurable
      ((hX.stronglyMeasurable t).prodMk (hX.stronglyMeasurable t))).sub
      ((tmulCompletionL F).continuous₂.comp_stronglyMeasurable ((hX.stronglyMeasurable ⊥).prodMk
        (hX.stronglyMeasurable ⊥)))).aestronglyMeasurable
  have h0 : TendstoInMeasure P
      (fun (_ : ℕ) ω ↦ tmulCompletionL F (X t ω) (X t ω) - tmulCompletionL F (X ⊥ ω) (X ⊥ ω))
      atTop (fun ω ↦ tmulCompletionL F (X t ω) (X t ω) - tmulCompletionL F (X ⊥ ω) (X ⊥ ω)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ hc) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  have hm1 (n : ℕ) := hX.aestronglyMeasurable_sum_partitionIic
    (fun p ↦ tmulCompletionL F p.1 (p.2 - p.1))
    ((tmulCompletionL F).continuous₂.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))) n t
  have hm2 (n : ℕ) := hX.aestronglyMeasurable_sum_partitionIic
    (fun p ↦ tmulSwapCompletionL F p.1 (p.2 - p.1))
    ((tmulSwapCompletionL F).continuous₂.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))) n t
  have h := (h0.sub' h1 (fun _ ↦ hc) hm1).sub' h2 (fun n ↦ hc.sub (hm1 n)) hm2
  refine (h.congr_left fun n ↦ ae_of_all _ fun ω ↦ h_id n ω).congr_right
    (ae_of_all _ fun ω ↦ ?_)
  simp only [semimartTensorQuadVariation]

omit [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace F] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- For `s` in the `n`-th finite set `denseFinset ι n` and `s ≤ t`, a sum along the partition
`partitionIic n t` minus the sum along `partitionIic n s` is the sum over the cells above `s`. -/
lemma sum_partitionIic_sub_sum_partitionIic {M : Type*} [AddCommGroup M] (g : ι → ι → M)
    {n : ℕ} {s t : ι} (hs : s ∈ denseFinset ι n)
    (hst : s ≤ t) :
    ∑ d ∈ partitionIic n t, g (leftStep (partitionIic n t) d) d
        - ∑ d ∈ partitionIic n s, g (leftStep (partitionIic n s) d) d
      = ∑ d ∈ (partitionIic n t).filter (fun d ↦ ¬ d ≤ s),
          g (leftStep (partitionIic n t) d) d := by
  classical
  have h : ∑ d ∈ (partitionIic n t).filter (· ≤ s),
        g (leftStep ((partitionIic n t).filter (· ≤ s)) d) d
      = ∑ d ∈ (partitionIic n t).filter (· ≤ s), g (leftStep (partitionIic n t) d) d :=
    Finset.sum_congr rfl fun d hd ↦ by rw [leftStep_filter_le (Finset.mem_filter.1 hd).2]
  rw [partitionIic_eq_filter hs hst, h,
    ← Finset.sum_filter_add_sum_filter_not (partitionIic n t) (· ≤ s), add_sub_cancel_left]

/-- **Increments of the tensor quadratic variation** (Métivier, 26.11): for `s` in the countable
dense set and `s ≤ t`, almost surely `‖[[X]]_t - [[X]]_s‖ ≤ [X]_t - [X]_s`. -/
lemma IsSemimartingale.ae_norm_sub_le_of_mem_denseSet (hX : IsSemimartingale X 𝓕 P) {s t : ι}
    (hs : s ∈ denseSet ι) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ‖semimartTensorQuadVariation X 𝓕 P t ω - semimartTensorQuadVariation X 𝓕 P s ω‖
      ≤ semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω := by
  classical
  -- the sums along the partitions
  have hA (u : ι) := hX.tendstoInMeasure_sum_tmul u
  have hS (u : ι) : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n u,
      ⟪X d ω - X (leftStep (partitionIic n u) d) ω, X d ω - X (leftStep (partitionIic n u) d) ω⟫)
      atTop (semimartQuadVariation X 𝓕 P u) := by
    rw [← semimartCovariation_self]
    exact hX.tendstoInMeasure_sum_inner hX u
  have hτ : Continuous fun p : F × F ↦ tmulCompletionL F (p.2 - p.1) (p.2 - p.1) := by fun_prop
  have hAm (n : ℕ) (u : ι) := hX.aestronglyMeasurable_sum_partitionIic _ hτ n u
  have hSm (n : ℕ) (u : ι) := hX.aestronglyMeasurable_sum_partitionIic
    (fun p ↦ ⟪p.2 - p.1, p.2 - p.1⟫) (by fun_prop) n u
  have hdiff := (hA t).sub' (hA s) (hAm · t) (hAm · s)
  have hnorm := hdiff.comp₂ hdiff (fun n ↦ (hAm n t).sub (hAm n s))
    (fun n ↦ (hAm n t).sub (hAm n s)) (h := fun a _ ↦ ‖a‖) (by fun_prop)
  have hSd := (hS t).sub' (hS s) (hSm · t) (hSm · s)
  refine hnorm.ae_le_of_eventually_le hSd (fun n ↦ ((hAm n t).sub (hAm n s)).norm)
    (fun n ↦ (hSm n t).sub (hSm n s)) ?_
  filter_upwards [eventually_mem_denseFinset hs] with n hn
  refine ae_of_all _ fun ω ↦ ?_
  have h1 := sum_partitionIic_sub_sum_partitionIic
    (fun a d ↦ tmulCompletionL F (X d ω - X a ω) (X d ω - X a ω)) hn hst
  have h2 := sum_partitionIic_sub_sum_partitionIic
    (fun a d ↦ ⟪X d ω - X a ω, X d ω - X a ω⟫) hn hst
  rw [h1, h2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_tmulCompletionL, real_inner_self_eq_norm_sq, sq]

/-- **Increments of the tensor quadratic variation** (Métivier, 26.11): almost surely, for all
`s ≤ t`, `‖[[X]]_t - [[X]]_s‖ ≤ [X]_t - [X]_s`. -/
theorem IsSemimartingale.ae_norm_sub_semimartTensorQuadVariation_le
    (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t →
      ‖semimartTensorQuadVariation X 𝓕 P t ω - semimartTensorQuadVariation X 𝓕 P s ω‖
        ≤ semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω := by
  have h_dense : ∀ᵐ ω ∂P, ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t →
      ‖semimartTensorQuadVariation X 𝓕 P t ω - semimartTensorQuadVariation X 𝓕 P s ω‖
        ≤ semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω := by
    refine (ae_ball_iff (denseSet_countable ι)).2 fun s hs ↦
      (ae_ball_iff (denseSet_countable ι)).2 fun t _ ↦ ?_
    by_cases hst : s ≤ t
    · filter_upwards [hX.ae_norm_sub_le_of_mem_denseSet hs hst] with ω h _ using h
    · exact ae_of_all _ fun ω h ↦ absurd h hst
  filter_upwards [h_dense, hX.ae_isCadlag_semimartTensorQuadVariation,
    hX.ae_isCadlag_semimartQuadVariation] with ω hd hc hc' s t hst
  exact norm_sub_le_of_forall_mem_denseSet hc.isRightContinuous hc'.isRightContinuous hd hst

/-- **The tensor quadratic variation has paths of locally bounded variation** (Métivier, 26.11):
almost surely, the path of `[[X]]` is right-continuous and has locally bounded variation. -/
theorem IsSemimartingale.ae_locallyBoundedVariationOn_semimartTensorQuadVariation
    (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsRightContinuous (semimartTensorQuadVariation X 𝓕 P · ω) ∧
      LocallyBoundedVariationOn (semimartTensorQuadVariation X 𝓕 P · ω) Set.univ := by
  filter_upwards [hX.ae_norm_sub_semimartTensorQuadVariation_le,
    hX.ae_isCadlag_semimartTensorQuadVariation, hX.ae_monotone_semimartQuadVariation]
    with ω h hc hm
  exact ⟨hc.isRightContinuous, locallyBoundedVariationOn_of_norm_sub_le hm h⟩

/-- **Riemann sums against the tensor quadratic variation** (Métivier, 26.12): for a semimartingale
`X` with values in a Hilbert space `F` and an adapted process `Y` with càdlàg paths and values in
the continuous linear forms on `F ⊗₂ F`, the sums `∑_{d} Y_{d⁻} (ΔX_d ⊗ ΔX_d)` along the partitions
`partitionIic n t` converge in probability to the Lebesgue–Stieltjes integral
`∫_{(⊥, t]} Y₋ d[[X]]`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_apply_tmul (hX : IsSemimartingale X 𝓕 P)
    {Y : ι → Ω → HSTensor F →L[ℝ] ℝ} (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t, Y (leftStep (partitionIic n t) d) ω
        (tmulCompletionL F (X d ω - X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω))) atTop
      (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
        (fun s ↦ Y s ω - Δ (Y · ω) s) (semimartTensorQuadVariation X 𝓕 P · ω) t) := by
  classical
  set C : (HSTensor F →L[ℝ] ℝ) →L[ℝ] HSTensor F →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  set I₁ := stochIntegral (tmulCompletionL F) (leftLimProcess X) X 𝓕 P
  set I₂ := stochIntegral (tmulSwapCompletionL F) (leftLimProcess X) X 𝓕 P
  set Q := semimartTensorQuadVariation X 𝓕 P
  set Cn : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    C (Y (leftStep (partitionIic n t) d) ω) (Q d ω - Q (leftStep (partitionIic n t) d) ω)
  set D₁ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t, C (Y (leftStep (partitionIic n t) d) ω)
    (I₁ d ω - I₁ (leftStep (partitionIic n t) d) ω
      - tmulCompletionL F (X (leftStep (partitionIic n t) d) ω)
        (X d ω - X (leftStep (partitionIic n t) d) ω))
  set D₂ : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t, C (Y (leftStep (partitionIic n t) d) ω)
    (I₂ d ω - I₂ (leftStep (partitionIic n t) d) ω
      - tmulSwapCompletionL F (X (leftStep (partitionIic n t) d) ω)
        (X d ω - X (leftStep (partitionIic n t) d) ω))
  -- the decomposition of the Riemann sums
  have h_id (n : ℕ) (ω : Ω) : Cn n ω + D₁ n ω + D₂ n ω
      = ∑ d ∈ partitionIic n t, Y (leftStep (partitionIic n t) d) ω
        (tmulCompletionL F (X d ω - X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)) := by
    simp only [Cn, D₁, D₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← map_add, ← map_add]
    simp only [C, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply]
    congr 1
    simp only [Q, I₁, I₂, semimartTensorQuadVariation, tmulSwapCompletionL_apply, map_sub,
      _root_.sub_apply]
    abel
  -- measurability
  have hY_sm (s : ι) : StronglyMeasurable (Y s) := (hY s).mono (𝓕.le s)
  have hX_sm (s : ι) : StronglyMeasurable (X s) := hX.stronglyMeasurable s
  have hQ_sm (s : ι) : StronglyMeasurable (Q s) :=
    (hX.stronglyAdapted_semimartTensorQuadVariation s).mono (𝓕.le s)
  have hI₁_sm (s : ι) : StronglyMeasurable (I₁ s) := stronglyMeasurable_stochIntegral hX_sm s
  have hI₂_sm (s : ι) : StronglyMeasurable (I₂ s) := stronglyMeasurable_stochIntegral hX_sm s
  have hC := C.continuous₂
  have hτ₁ := (tmulCompletionL F).continuous₂
  have hτ₂ := (tmulSwapCompletionL F).continuous₂
  have hCn_meas (n : ℕ) : AEStronglyMeasurable (Cn n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ hC.comp_stronglyMeasurable
      ((hY_sm _).prodMk ((hQ_sm _).sub (hQ_sm _)))).aestronglyMeasurable
  have hD₁_meas (n : ℕ) : AEStronglyMeasurable (D₁ n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ hC.comp_stronglyMeasurable
      ((hY_sm _).prodMk (((hI₁_sm _).sub (hI₁_sm _)).sub (hτ₁.comp_stronglyMeasurable
        ((hX_sm _).prodMk ((hX_sm _).sub (hX_sm _))))))).aestronglyMeasurable
  have hD₂_meas (n : ℕ) : AEStronglyMeasurable (D₂ n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ hC.comp_stronglyMeasurable
      ((hY_sm _).prodMk (((hI₂_sm _).sub (hI₂_sm _)).sub (hτ₂.comp_stronglyMeasurable
        ((hX_sm _).prodMk ((hX_sm _).sub (hX_sm _))))))).aestronglyMeasurable
  -- the convergences
  have hC_lim : TendstoInMeasure P Cn atTop (fun ω ↦ stieltjesIntegral C
      (fun s ↦ Y s ω - Δ (Y · ω) s) (Q · ω) t) := by
    refine tendstoInMeasure_of_tendsto_ae hCn_meas ?_
    filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTensorQuadVariation] with ω ⟨hrc, hbv⟩
    exact tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral C hbv hrc (hY_cadlag ω) t
  have hD₁_lim : TendstoInMeasure P D₁ atTop 0 :=
    hX.tendstoInMeasure_sum_sub_stochIntegral hX.stronglyAdapted hX.isCadlag
      (tmulCompletionL F) hY hY_cadlag C t
  have hD₂_lim : TendstoInMeasure P D₂ atTop 0 :=
    hX.tendstoInMeasure_sum_sub_stochIntegral hX.stronglyAdapted hX.isCadlag
      (tmulSwapCompletionL F) hY hY_cadlag C t
  refine (((hC_lim.add' hD₁_lim hCn_meas hD₁_meas).add' hD₂_lim
    (fun n ↦ (hCn_meas n).add (hD₁_meas n)) hD₂_meas).congr_left
    fun n ↦ ae_of_all _ fun ω ↦ h_id n ω).congr_right (ae_of_all _ fun ω ↦ ?_)
  simp

end ProbabilityTheory
