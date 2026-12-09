/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.SecondOrder
public import Mathlib.Analysis.BoundedVariation

/-!
# The covariation of two semimartingales

For semimartingales `X` and `Y` with values in a Hilbert space, the covariation `[X, Y]` is defined
by the integration by parts formula
`[X, Y]_t = ⟪X_t, Y_t⟫ - ⟪X_⊥, Y_⊥⟫ - ∫_{(⊥, t]} ⟪X₋, dY⟫ - ∫_{(⊥, t]} ⟪Y₋, dX⟫`.
In particular `[X, X] = [X]` (`semimartCovariation_self`) and the integration by parts formula holds
by definition (`inner_eq_add_semimartCovariation`).

## Main definitions

* `semimartCovariation X Y 𝓕 P`: the covariation `[X, Y]`.

## Main statements

* `IsSemimartingale.ae_semimartQuadVariation_add`: `[X + Y] = [X] + 2 [X, Y] + [Y]`, almost surely.
* `IsSemimartingale.ae_locallyBoundedVariationOn_semimartCovariation`: the paths of `[X, Y]` are
  almost surely right-continuous with locally bounded variation.
* `IsSemimartingale.tendstoInMeasure_sum_inner`: the sums `∑_{d} ⟪X_d - X_{d⁻}, Y_d - Y_{d⁻}⟫`
  converge in probability to `[X, Y]_t` (Métivier, 25.1).
* `mul_eq_add_semimartCovariation`: integration by parts for real processes.
* `IsSemimartingale.tendstoInMeasure_sum_mul_inner`: the sums
  `∑_{d} W_{d⁻} ⟪X_d - X_{d⁻}, Y_d - Y_{d⁻}⟫` along the partitions `partitionIic n t` converge in
  probability to `∫_{(⊥, t]} W₋ d[X, Y]` (Métivier, 25.4).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 25.3 and 25.4.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology RealInnerProductSpace Function

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X Y : ι → Ω → F}

/-- The covariation `[X, Y]` of two processes with values in a Hilbert space, defined by the
integration by parts formula
`[X, Y]_t = ⟪X_t, Y_t⟫ - ⟪X_⊥, Y_⊥⟫ - ∫_{(⊥, t]} ⟪X₋, dY⟫ - ∫_{(⊥, t]} ⟪Y₋, dX⟫`.
It is meaningful for semimartingales `X` and `Y`. -/
noncomputable def semimartCovariation (X Y : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    ι → Ω → ℝ :=
  fun t ω ↦ ⟪X t ω, Y t ω⟫ - ⟪X ⊥ ω, Y ⊥ ω⟫
    - stochIntegral (innerSL ℝ) (leftLimProcess X) Y 𝓕 P t ω
    - stochIntegral (innerSL ℝ) (leftLimProcess Y) X 𝓕 P t ω

lemma semimartCovariation_comm : semimartCovariation X Y 𝓕 P = semimartCovariation Y X 𝓕 P := by
  ext t ω
  simp only [semimartCovariation, real_inner_comm (X t ω), real_inner_comm (X ⊥ ω)]
  ring

/-- The covariation of a process with itself is its quadratic variation. -/
lemma semimartCovariation_self : semimartCovariation X X 𝓕 P = semimartQuadVariation X 𝓕 P := by
  ext t ω
  simp only [semimartCovariation, semimartQuadVariation, real_inner_self_eq_norm_sq]
  ring

/-- **Integration by parts**: `⟪X_t, Y_t⟫ = ⟪X_⊥, Y_⊥⟫ + ∫_{(⊥, t]} ⟪X₋, dY⟫ + ∫_{(⊥, t]} ⟪Y₋, dX⟫
+ [X, Y]_t`. -/
lemma inner_eq_add_semimartCovariation (t : ι) (ω : Ω) :
    ⟪X t ω, Y t ω⟫ = ⟪X ⊥ ω, Y ⊥ ω⟫ + stochIntegral (innerSL ℝ) (leftLimProcess X) Y 𝓕 P t ω
      + stochIntegral (innerSL ℝ) (leftLimProcess Y) X 𝓕 P t ω
      + semimartCovariation X Y 𝓕 P t ω := by
  simp only [semimartCovariation]
  ring

/-- The covariation at `⊥` vanishes. -/
@[simp]
lemma semimartCovariation_bot : semimartCovariation X Y 𝓕 P ⊥ = 0 := by
  ext ω
  simp [semimartCovariation, stochIntegral_bot]

lemma IsSemimartingale.stronglyAdapted_semimartCovariation (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) :
    StronglyAdapted 𝓕 (semimartCovariation X Y 𝓕 P) := fun t ↦
  ((((hX.stronglyAdapted t).inner (hY.stronglyAdapted t)).sub
    (((hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le)).inner
      ((hY.stronglyAdapted ⊥).mono (𝓕.mono bot_le)))).sub
    (stronglyAdapted_stochIntegral hY.stronglyAdapted t)).sub
    (stronglyAdapted_stochIntegral hX.stronglyAdapted t)

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The left-limit process of a semimartingale is locally bounded. -/
lemma IsSemimartingale.bddAbove_norm_leftLimProcess (hX : IsSemimartingale X 𝓕 P) (ω : Ω)
    (t : ι) :
    BddAbove ((fun s ↦ ‖leftLimProcess X s ω‖) '' Set.Iic t) := by
  obtain ⟨Φ, -, hΦ_bdd, -, hΦ_le⟩ :=
    exists_isStronglyPredictable_norm_comp_leftStep_le hX.stronglyAdapted hX.isCadlag
  obtain ⟨C, hC⟩ := hΦ_bdd ω t
  exact ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact (hΦ_le s ω).trans ((Real.le_norm_self _).trans
    (hC ⟨s, hs, rfl⟩))⟩

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- The left-limit process of a sum of semimartingales is the sum of their left-limit processes. -/
lemma IsSemimartingale.leftLimProcess_add (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) :
    leftLimProcess (X + Y) = leftLimProcess X + leftLimProcess Y := by
  ext s ω
  have h := jump_add ((hX.isCadlag ω).tendsto_nhdsLT s) ((hY.isCadlag ω).tendsto_nhdsLT s)
  simp only [leftLimProcess_apply, Pi.add_apply]
  rw [show (fun x ↦ X x ω + Y x ω) = (X · ω) + (Y · ω) from rfl, h]
  abel

variable [CompleteSpace F] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Polarization of the quadratic variation**: almost surely, for all `t`,
`[X + Y]_t = [X]_t + 2 [X, Y]_t + [Y]_t`. -/
theorem IsSemimartingale.ae_semimartQuadVariation_add (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, semimartQuadVariation (X + Y) 𝓕 P t ω = semimartQuadVariation X 𝓕 P t ω
      + 2 * semimartCovariation X Y 𝓕 P t ω + semimartQuadVariation Y 𝓕 P t ω := by
  have hXl_pred := hX.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hX.isCadlag
  have hYl_pred := hY.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hY.isCadlag
  have hsum_bdd (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖(leftLimProcess X + leftLimProcess Y) s ω‖) '' Set.Iic t) := by
    obtain ⟨CX, hCX⟩ := hX.bddAbove_norm_leftLimProcess ω t
    obtain ⟨CY, hCY⟩ := hY.bddAbove_norm_leftLimProcess ω t
    refine ⟨CX + CY, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hCX ⟨s, hs, rfl⟩) (hCY ⟨s, hs, rfl⟩))
  filter_upwards [hX.stochIntegral_add_right hY (B := innerSL ℝ) (hXl_pred.add hYl_pred) hsum_bdd,
    hX.stochIntegral_add (B := innerSL ℝ) hXl_pred hX.bddAbove_norm_leftLimProcess hYl_pred
      hY.bddAbove_norm_leftLimProcess,
    hY.stochIntegral_add (B := innerSL ℝ) hXl_pred hX.bddAbove_norm_leftLimProcess hYl_pred
      hY.bddAbove_norm_leftLimProcess] with ω h1 h2 h3 t
  simp only [semimartQuadVariation, semimartCovariation, hX.leftLimProcess_add hY, h1 t, h2 t,
    h3 t, Pi.add_apply, norm_add_sq_real]
  ring

/-- Almost surely, `[X, Y] = ([X + Y] - [X] - [Y]) / 2`. -/
theorem IsSemimartingale.ae_semimartCovariation_eq (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, semimartCovariation X Y 𝓕 P t ω = (semimartQuadVariation (X + Y) 𝓕 P t ω
      - semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation Y 𝓕 P t ω) / 2 := by
  filter_upwards [hX.ae_semimartQuadVariation_add hY] with ω h t
  rw [h t]
  ring

/-- **The covariation has paths of locally bounded variation**: almost surely, the path of
`[X, Y]` is right-continuous and has locally bounded variation. -/
theorem IsSemimartingale.ae_locallyBoundedVariationOn_semimartCovariation
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) :
    ∀ᵐ ω ∂P, IsRightContinuous (semimartCovariation X Y 𝓕 P · ω) ∧
      LocallyBoundedVariationOn (semimartCovariation X Y 𝓕 P · ω) Set.univ := by
  have hXY := hX.add hY
  filter_upwards [hX.ae_semimartCovariation_eq hY, hXY.ae_monotone_semimartQuadVariation,
    hX.ae_monotone_semimartQuadVariation, hY.ae_monotone_semimartQuadVariation,
    hXY.ae_isCadlag_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation,
    hY.ae_isCadlag_semimartQuadVariation] with ω h_eq hm hmX hmY hc hcX hcY
  have h_fun : (semimartCovariation X Y 𝓕 P · ω) = fun t ↦ (1 / 2 : ℝ)
      * (semimartQuadVariation (X + Y) 𝓕 P t ω - semimartQuadVariation X 𝓕 P t ω
        - semimartQuadVariation Y 𝓕 P t ω) := by
    ext t
    rw [h_eq t]
    ring
  rw [h_fun]
  refine ⟨((hc.sub hcX).sub hcY).continuous_comp (continuous_const.mul continuous_id)
    |>.isRightContinuous, ?_⟩
  exact LocallyBoundedVariationOn.fun_mul
    (monotoneOn_const : MonotoneOn (fun _ : ι ↦ (1 / 2 : ℝ)) Set.univ).locallyBoundedVariationOn
    (LocallyBoundedVariationOn.sub (LocallyBoundedVariationOn.sub
      (hm.monotoneOn _).locallyBoundedVariationOn (hmX.monotoneOn _).locallyBoundedVariationOn)
      (hmY.monotoneOn _).locallyBoundedVariationOn)

/-- **Riemann sums against the covariation** (Métivier, 25.4): for semimartingales `X` and `Y`
with values in a Hilbert space and an adapted real process `W` with càdlàg paths, the sums
`∑_{d} W_{d⁻} ⟪X_d - X_{d⁻}, Y_d - Y_{d⁻}⟫` along the partitions `partitionIic n t` converge in
probability to the Lebesgue–Stieltjes integral `∫_{(⊥, t]} W₋ d[X, Y]`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_mul_inner (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) {W : ι → Ω → ℝ} (hW : StronglyAdapted 𝓕 W)
    (hW_cadlag : ∀ ω, IsCadlag (W · ω)) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t, W (leftStep (partitionIic n t) d) ω
        * ⟪X d ω - X (leftStep (partitionIic n t) d) ω,
          Y d ω - Y (leftStep (partitionIic n t) d) ω⟫) atTop
      (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ W s ω - Δ (W · ω) s)
        (semimartCovariation X Y 𝓕 P · ω) t) := by
  classical
  set Ixy := stochIntegral (innerSL ℝ) (leftLimProcess X) Y 𝓕 P
  set Iyx := stochIntegral (innerSL ℝ) (leftLimProcess Y) X 𝓕 P
  set Cn : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t, W (leftStep (partitionIic n t) d) ω
    * (semimartCovariation X Y 𝓕 P d ω
      - semimartCovariation X Y 𝓕 P (leftStep (partitionIic n t) d) ω)
  set Dxy : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t, W (leftStep (partitionIic n t) d) ω
    * (Ixy d ω - Ixy (leftStep (partitionIic n t) d) ω
      - ⟪X (leftStep (partitionIic n t) d) ω, Y d ω - Y (leftStep (partitionIic n t) d) ω⟫)
  set Dyx : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t, W (leftStep (partitionIic n t) d) ω
    * (Iyx d ω - Iyx (leftStep (partitionIic n t) d) ω
      - ⟪Y (leftStep (partitionIic n t) d) ω, X d ω - X (leftStep (partitionIic n t) d) ω⟫)
  -- the decomposition of the Riemann sums
  have h_id (n : ℕ) (ω : Ω) : Cn n ω + Dxy n ω + Dyx n ω
      = ∑ d ∈ partitionIic n t, W (leftStep (partitionIic n t) d) ω
        * ⟪X d ω - X (leftStep (partitionIic n t) d) ω,
          Y d ω - Y (leftStep (partitionIic n t) d) ω⟫ := by
    simp only [Cn, Dxy, Dyx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [semimartCovariation, Ixy, Iyx, inner_sub_left, inner_sub_right]
    rw [real_inner_comm (Y (leftStep (partitionIic n t) d) ω) (X d ω),
      real_inner_comm (Y (leftStep (partitionIic n t) d) ω)
        (X (leftStep (partitionIic n t) d) ω)]
    ring
  -- measurability
  have hW_sm (s : ι) : StronglyMeasurable (W s) := (hW s).mono (𝓕.le s)
  have hX_sm (s : ι) : StronglyMeasurable (X s) := hX.stronglyMeasurable s
  have hY_sm (s : ι) : StronglyMeasurable (Y s) := hY.stronglyMeasurable s
  have hIxy_sm (s : ι) : StronglyMeasurable (Ixy s) := stronglyMeasurable_stochIntegral hY_sm s
  have hIyx_sm (s : ι) : StronglyMeasurable (Iyx s) := stronglyMeasurable_stochIntegral hX_sm s
  have hQ_sm (s : ι) : StronglyMeasurable (semimartCovariation X Y 𝓕 P s) :=
    (hX.stronglyAdapted_semimartCovariation hY s).mono (𝓕.le s)
  have hCn_meas (n : ℕ) : AEStronglyMeasurable (Cn n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hW_sm _).mul
      ((hQ_sm _).sub (hQ_sm _))).aestronglyMeasurable
  have hDxy_meas (n : ℕ) : AEStronglyMeasurable (Dxy n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hW_sm _).mul
      (((hIxy_sm _).sub (hIxy_sm _)).sub ((hX_sm _).inner ((hY_sm _).sub (hY_sm _)))))
      |>.aestronglyMeasurable
  have hDyx_meas (n : ℕ) : AEStronglyMeasurable (Dyx n) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hW_sm _).mul
      (((hIyx_sm _).sub (hIyx_sm _)).sub ((hY_sm _).inner ((hX_sm _).sub (hX_sm _)))))
      |>.aestronglyMeasurable
  -- the convergences
  have hC_lim : TendstoInMeasure P Cn atTop (fun ω ↦ stieltjesIntegral
      (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ W s ω - Δ (W · ω) s)
      (semimartCovariation X Y 𝓕 P · ω) t) := by
    refine tendstoInMeasure_of_tendsto_ae hCn_meas ?_
    filter_upwards [hX.ae_locallyBoundedVariationOn_semimartCovariation hY] with ω ⟨hrc, hbv⟩
    simpa only [ContinuousLinearMap.mul_apply'] using
      tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) hbv
        hrc (hW_cadlag ω) t
  have hDxy_lim : TendstoInMeasure P Dxy atTop 0 :=
    hX.tendstoInMeasure_sum_mul_sub_inner hY hW hW_cadlag t
  have hDyx_lim : TendstoInMeasure P Dyx atTop 0 :=
    hY.tendstoInMeasure_sum_mul_sub_inner hX hW hW_cadlag t
  refine (((hC_lim.add' hDxy_lim hCn_meas hDxy_meas).add' hDyx_lim
    (fun n ↦ (hCn_meas n).add (hDxy_meas n)) hDyx_meas).congr_left
    fun n ↦ ae_of_all _ fun ω ↦ h_id n ω).congr_right (ae_of_all _ fun ω ↦ ?_)
  simp

/-- **The covariation is the limit of the sums of the products of the increments** (Métivier,
25.1): for semimartingales `X` and `Y` with values in a Hilbert space, the sums
`∑_{d} ⟪X_d - X_{d⁻}, Y_d - Y_{d⁻}⟫` along the partitions `partitionIic n t` converge in probability
to `[X, Y]_t`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_inner (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        ⟪X d ω - X (leftStep (partitionIic n t) d) ω,
          Y d ω - Y (leftStep (partitionIic n t) d) ω⟫) atTop
      (semimartCovariation X Y 𝓕 P t) := by
  have h := hX.tendstoInMeasure_sum_mul_inner hY (W := fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ IsCadlag.const) t
  simp only [one_mul] at h
  refine h.congr_right ?_
  filter_upwards [hX.ae_locallyBoundedVariationOn_semimartCovariation hY] with ω ⟨hrc, hbv⟩
  simp only [jump_const, sub_zero]
  rw [stieltjesIntegral_const hbv hrc, ContinuousLinearMap.mul_apply', one_mul,
    semimartCovariation_bot, Pi.zero_apply, sub_zero]

omit [CompleteSpace F] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **Integration by parts for real processes**:
`X_t Y_t = X_⊥ Y_⊥ + ∫_{(⊥, t]} X₋ dY + ∫_{(⊥, t]} Y₋ dX + [X, Y]_t`. -/
lemma mul_eq_add_semimartCovariation {X Y : ι → Ω → ℝ} (t : ι) (ω : Ω) :
    X t ω * Y t ω = X ⊥ ω * Y ⊥ ω
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (leftLimProcess X) Y 𝓕 P t ω
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (leftLimProcess Y) X 𝓕 P t ω
      + semimartCovariation X Y 𝓕 P t ω := by
  have h : innerSL ℝ = ContinuousLinearMap.mul ℝ ℝ :=
    ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ by
      rw [ContinuousLinearMap.mul_apply']
      simp [mul_comm]
  have h_inner (a b : ℝ) : ⟪a, b⟫ = a * b := by simp [mul_comm]
  have := inner_eq_add_semimartCovariation (X := X) (Y := Y) (𝓕 := 𝓕) (P := P) t ω
  rwa [h, h_inner, h_inner] at this

end ProbabilityTheory
