/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.FiniteVariationIntegral
public import BrownianMotion.SemimartingaleIntegral.SemimartingaleControl

/-! # The stochastic integral against square-integrable martingales

Let `M` be a square-integrable martingale with values in a Hilbert space and `V` a bounded
predictable process. The stochastic integral `stochIntegral B V M 𝓕 P`, built from the control
process of `M`, agrees with the isometric stochastic integral `stochasticIntegralL2 B hM` of
`BrownianMotion.SquareIntegrable.IsometricIntegral` (Métivier, 24.4 (5°)). As a consequence, the
stochastic integral of a locally bounded predictable process against a locally square-integrable
martingale is a locally square-integrable martingale, up to indistinguishability (Métivier,
24.4 (4°)).

The proof of the agreement approximates `V` by simple processes `Wₙ` in `L²(ν)`, where `ν` is the
Doléans measure of `⟨M⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²`: the elementary integrals then converge both in the
space of square-integrable martingales and for the control seminorms of the control process of
`M`.

## Main statements

* `ProbabilityTheory.ae_tendsto_of_tsum_lintegral_iSup_sq_ne_top`: a Borel-Cantelli argument for
  the almost sure uniform convergence of processes.
* `ProbabilityTheory.IsSquareIntegrable.ae_stochIntegral_eq_stochasticIntegralL2`: the stochastic
  integral of a bounded predictable process against a square-integrable martingale is the
  isometric stochastic integral.
* `ProbabilityTheory.IsControlProcess.stopIndicator`,
  `ProbabilityTheory.stochIntegral_stopIndicator`: stopping the integrator.
* `ProbabilityTheory.exists_isLocallySquareIntegrable_of_ae_stopIndicator_eq`: a process which,
  stopped along a localizing sequence, is indistinguishable from square-integrable martingales, has
  a modification which is a locally square-integrable martingale with càdlàg paths.
* `ProbabilityTheory.IsLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral`: the
  stochastic integral of a bounded predictable process against a locally square-integrable
  martingale is indistinguishable from a locally square-integrable martingale with càdlàg paths.

## Implementation notes

The integrands are bounded. The extension to locally bounded predictable integrands, by
localization with the stopping of the integrand
(`ProbabilityTheory.ae_stoppedProcess_stochIntegral`), needs stopping times `τₙ` increasing to `⊤`
such that the processes `1_{[[⊥, τₙ]]} V` are bounded, which is not done here. Unbounded
integrands are treated in `BrownianMotion.SemimartingaleIntegral.MaximalClass`
(`IsLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_of_ae`), by
localizing the predictable process `∫ ‖V‖² d⟨M⟩` instead of `V`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 24.4.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

/-! ### Almost sure convergence from convergence of the suprema in `L²` -/

section AeTendsto

variable {ι Ω G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup G]

/-- If `Σₙ E (sup_t ‖Zₙ t - Y t‖)² < ∞`, then almost surely `Zₙ t → Y t` for all `t`. -/
lemma ae_tendsto_of_tsum_lintegral_iSup_sq_ne_top {Z : ℕ → ι → Ω → G} {Y : ι → Ω → G}
    (h_meas : ∀ n, AEMeasurable (fun ω ↦ ⨆ t, ‖Z n t ω - Y t ω‖ₑ) P)
    (h : ∑' n, ∫⁻ ω, (⨆ t, ‖Z n t ω - Y t ω‖ₑ) ^ 2 ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ Z n t ω) atTop (𝓝 (Y t ω)) := by
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (⨆ t, ‖Z n t ω - Y t ω‖ₑ) ^ 2
  have hf_meas (n : ℕ) : AEMeasurable (f n) P := (h_meas n).pow_const 2
  have h_sum : ∫⁻ ω, ∑' n, f n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum hf_meas]
    exact h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf_meas) h_sum] with ω hω t
  have h_lim : Tendsto (fun n ↦ f n ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  rw [tendsto_iff_edist_tendsto_0]
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨0, fun n _ ↦ le_top⟩
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 h_lim (ε ^ 2)
    (ENNReal.pow_pos hε 2)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [eDist_eq_eNorm_sub, ← ENNReal.pow_le_pow_left_iff two_ne_zero]
  exact (pow_le_pow_left' (le_iSup (fun t ↦ ‖Z n t ω - Y t ω‖ₑ) t) 2).trans (hN n hn)

end AeTendsto

section SquareIntegrable

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F} {V : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- **Doob's inequality** in terms of the norm of the space of square-integrable martingales:
`E (sup_t ‖Y_t‖)² ≤ 4 ‖Y‖²`. -/
lemma IsSquareIntegrable.lintegral_iSup_sq_le_enorm_mk {Y : ι → Ω → G}
    (hY : IsSquareIntegrable Y 𝓕 P) :
    ∫⁻ ω, (⨆ t, ‖Y t ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ‖SquareIntegrable.mk Y hY.isAESquareIntegrable‖ₑ ^ 2 := by
  have : Nonempty ι := ⟨⊥⟩
  rw [SquareIntegrable.enorm_mk hY, hY.iSup_eLpNorm_eq_eLpNorm_limitProcess,
    eLpNorm_two_sq Filtration.stronglyMeasurable_limit_process'.aestronglyMeasurable]
  exact hY.lintegral_iSup_sq_le

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- **Doob's inequality** for an element of the space of square-integrable martingales:
`E (sup_t ‖X_t‖)² ≤ 4 ‖X‖²`. -/
lemma SquareIntegrable.lintegral_iSup_sq_le (X : SquareIntegrable G P 𝓕) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂P ≤ 4 * ‖X‖ₑ ^ 2 := by
  have h := X.isSquareIntegrable_coe.lintegral_iSup_sq_le_enorm_mk
  rwa [show SquareIntegrable.mk ⇑X X.isSquareIntegrable_coe.isAESquareIntegrable = X from
    SquareIntegrable.ext (SquareIntegrable.mk_indist _)] at h

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- Doob's inequality for the difference of two elements of the space of square-integrable
martingales: `E (sup_t ‖X_t - Y_t‖)² ≤ 4 ‖X - Y‖²`. -/
lemma SquareIntegrable.lintegral_iSup_sq_sub_le (X Y : SquareIntegrable G P 𝓕) :
    ∫⁻ ω, (⨆ t, ‖X t ω - Y t ω‖ₑ) ^ 2 ∂P ≤ 4 * ‖X - Y‖ₑ ^ 2 := by
  have h := (X - Y).isSquareIntegrable_coe.lintegral_iSup_sq_le_enorm_mk
  have h_mk : SquareIntegrable.mk ⇑(X - Y) (X - Y).isSquareIntegrable_coe.isAESquareIntegrable
      = X - Y := SquareIntegrable.ext (SquareIntegrable.mk_indist _)
  rw [h_mk] at h
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [SquareIntegrable.coe_sub X Y] with ω hω
  congr 1
  exact iSup_congr fun t ↦ by rw [hω t]; rfl

omit [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] [TopologicalSpace ι] in
/-- The sum of the squared jumps up to `t` is bounded by the real sum. -/
lemma jumpSqSumReal_le_toReal (t : ι) (ω : Ω) :
    jumpSqSumReal M t ω ≤ (jumpSqSum M t ω).toReal := by
  by_cases h : ∀ s, jumpSqSum M s ω ≠ ∞
  · rw [jumpSqSumReal_of_ne_top h]
  · rw [jumpSqSumReal_of_not h]
    exact ENNReal.toReal_nonneg

omit [InnerProductSpace ℝ G] [CompleteSpace G] [Approximable 𝓕 P] in
omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- For a square-integrable martingale, `E Σ_{s ≤ t} ‖ΔM_s‖²` is bounded uniformly in `t`. -/
lemma IsSquareIntegrable.lintegral_ofReal_jumpSqSumReal_le (hM : IsSquareIntegrable M 𝓕 P)
    (t : ι) :
    ∫⁻ ω, ENNReal.ofReal (jumpSqSumReal M t ω) ∂P ≤ 4 * ⨆ s, ∫⁻ ω, ‖M s ω‖ₑ ^ 2 ∂P := by
  set S := ⨆ s, ∫⁻ ω, ‖M s ω‖ₑ ^ 2 ∂P
  have h_sq (s : ι) : ∫⁻ ω, ‖M s ω‖ₑ ^ 2 ∂P ≤ S :=
    le_iSup (fun s ↦ ∫⁻ ω, ‖M s ω‖ₑ ^ 2 ∂P) s
  calc ∫⁻ ω, ENNReal.ofReal (jumpSqSumReal M t ω) ∂P
      ≤ ∫⁻ ω, jumpSqSum M t ω ∂P := lintegral_mono fun ω ↦
        (ENNReal.ofReal_le_ofReal (jumpSqSumReal_le_toReal t ω)).trans ENNReal.ofReal_toReal_le
    _ ≤ ∫⁻ ω, ‖M t ω - M ⊥ ω‖ₑ ^ 2 ∂P := hM.lintegral_jumpSqSum_le t
    _ ≤ ∫⁻ ω, (2 * ‖M t ω‖ₑ ^ 2 + 2 * ‖M ⊥ ω‖ₑ ^ 2) ∂P := lintegral_mono fun ω ↦ by
        rw [sub_eq_add_neg, ← eNorm_neg (M ⊥ ω)]
        exact eNorm_add_sq_le _ _
    _ = 2 * ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖M ⊥ ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left'
          ((((hM.memLp_two t).aestronglyMeasurable.eNorm).pow_const 2).const_mul 2),
          lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ ≤ 2 * S + 2 * S := add_le_add (mul_le_mul_right (h_sq t) 2) (mul_le_mul_right (h_sq ⊥) 2)
    _ = 4 * S := by ring

omit [NormedSpace ℝ E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] [PolishSpace ι] in
/-- The squared distance in `L2Predictable E 𝓕 ν` between the classes of two predictable processes
is the integral of the squared norm of their difference. -/
lemma enorm_toL2Predictable_sub_sq {ν : Measure (ι × Ω)} {V W : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mem : MemLp (uncurry W) 2 ν) :
    ‖hW.toL2Predictable hW_mem - hV.toL2Predictable hV_mem‖ₑ ^ 2
      = ∫⁻ p, ‖W p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂ν := by
  have h_meas : StronglyMeasurable[𝓕.predictable] (fun p : ι × Ω ↦ W p.1 p.2 - V p.1 p.2) :=
    hW.sub hV
  have h_ae : ⇑(hW.toL2Predictable hW_mem - hV.toL2Predictable hV_mem)
      =ᵐ[ν.trim 𝓕.predictable_le_prod] fun p : ι × Ω ↦ W p.1 p.2 - V p.1 p.2 := by
    filter_upwards [Lp.coeFn_sub (hW.toL2Predictable hW_mem) (hV.toL2Predictable hV_mem),
      hV.coeFn_toL2Predictable hV_mem, hW.coeFn_toL2Predictable hW_mem] with p h h1 h2
    rw [h, Pi.sub_apply, h1, h2]
    rfl
  rw [Lp.eNorm_def, eLpNorm_congr_ae h_ae, eLpNorm_trim 𝓕.predictable_le_prod h_meas,
    eLpNorm_two_sq (h_meas.mono 𝓕.predictable_le_prod).aestronglyMeasurable]

/-- **Agreement of the stochastic integrals** (Métivier, 24.4 (5°)): for a square-integrable
martingale `M` and a bounded predictable process `V`, the stochastic integral
`stochIntegral B V M 𝓕 P` is indistinguishable from the isometric stochastic integral
`stochasticIntegralL2 B hM V`. -/
theorem IsSquareIntegrable.ae_stochIntegral_eq_stochasticIntegralL2
    (hM : IsSquareIntegrable M 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (h_le : ∀ t ω, ‖V t ω‖ ≤ C) (hV_mem : MemLp (uncurry V) 2 (predQuadVariationMeasure M P 𝓕)) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V M 𝓕 P t ω
      = stochasticIntegralL2 B hM (hV.toL2Predictable hV_mem) t ω := by
  have hQ_fin := hM.isFiniteMeasure_predQuadVariationMeasure
  have hM_adapted : StronglyAdapted 𝓕 M := hM.martingale.stronglyAdapted
  have hM_loc := hM.isLocallySquareIntegrable
  -- the control process `A` of `M`
  set A := martingaleControl B M P 𝓕 with hA_def
  have hA : IsControlProcess B M A 𝓕 P :=
    hM_loc.isControlProcess_martingaleControl hM_adapted hM.cadlag
  have hV_int : IsControlIntegrable 𝓕 A V := .of_bound hV h_le
  -- the process `R = ⟨M⟩ + J` and its Doléans measure `ν`
  have h_fin := hM_loc.ae_jumpSqSum_ne_top
  set R : ι → Ω → ℝ := fun t ω ↦ ⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω with hR_def
  have hR_adapted : Adapted 𝓕 R := fun t ↦ (adapted_predQuadVariation M P 𝓕 t).add
    (hM_adapted.jumpSqSumReal hM.cadlag h_fin t).measurable
  have hQ_rc (ω : Ω) : IsRightContinuous (⟨M; P, 𝓕⟩ₘ · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have hR_rc (ω : Ω) : IsRightContinuous (R · ω) :=
    (hQ_rc ω).add (isRightContinuous_jumpSqSumReal ω)
  have hR_mono (ω : Ω) : Monotone (R · ω) :=
    (monotone_predQuadVariation ω).add (monotone_jumpSqSumReal ω)
  set ν := doleansMeasureOfMono P R hR_adapted hR_rc hR_mono with hν_def
  set S := ⨆ s, ∫⁻ ω, ‖M s ω‖ₑ ^ 2 ∂P
  have hS : S ≠ ∞ := by
    have h := hM.iSup_lintegral_sq_lt_top
    simp_rw [ENNReal.rpow_two] at h
    exact h.ne
  have hJ_int (t : ι) : Integrable (jumpSqSumReal M t) P := by
    refine ⟨((hM_adapted.jumpSqSumReal hM.cadlag h_fin t).mono (𝓕.le t)).aestronglyMeasurable,
      ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_of_nonneg (jumpSqSumReal_nonneg t _)]
    exact (hM.lintegral_ofReal_jumpSqSumReal_le t).trans_lt
      (ENNReal.mul_lt_top (by simp) hS.lt_top)
  have hR_int (t : ι) : Integrable (R t) P := (hM.integrable_predQuadVariation t).add (hJ_int t)
  have hν_fin : IsFiniteMeasure ν := by
    refine isFiniteMeasure_doleansMeasureOfMono_of_integral_le hR_adapted hR_rc hR_mono hR_int
      (C := (⨆ s, ∫⁻ ω, ‖M s ω‖ₑ ^ (2 : ℝ) ∂P).toReal + (4 * S).toReal) fun t ↦ ?_
    have h_bot (ω : Ω) : 0 ≤ R ⊥ ω :=
      add_nonneg (predQuadVariation_nonneg ⊥ ω) (jumpSqSumReal_nonneg ⊥ ω)
    calc ∫ ω, (R t ω - R ⊥ ω) ∂P
        ≤ ∫ ω, R t ω ∂P := integral_mono ((hR_int t).sub (hR_int ⊥)) (hR_int t)
          fun ω ↦ sub_le_self _ (h_bot ω)
      _ = ∫ ω, ⟨M; P, 𝓕⟩ₘ t ω ∂P + ∫ ω, jumpSqSumReal M t ω ∂P :=
          integral_add (hM.integrable_predQuadVariation t) (hJ_int t)
      _ ≤ _ := by
          refine add_le_add ((hM.integral_predQuadVariation_le t).trans
            (hM.integral_sq_norm_le t)) ?_
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (jumpSqSumReal_nonneg t))
            (hJ_int t).aestronglyMeasurable]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hS)
            (hM.lintegral_ofReal_jumpSqSumReal_le t)
  -- integrals against `d⟨M⟩` are bounded by integrals against `dR`
  have h_kernel (ω : Ω) : StieltjesFunction.kernelOfRightContAdaptedMono hR_adapted hR_rc hR_mono ω
      = stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω) + stieltjesMeasureOfMono (jumpSqSumReal M · ω) := by
    rw [StieltjesFunction.kernelOfRightContAdaptedMono_apply,
      StieltjesFunction.measure_rightContMono, stieltjesMeasureOfMono_add
        (monotone_predQuadVariation ω) (hQ_rc ω) (monotone_jumpSqSumReal ω)
        (isRightContinuous_jumpSqSumReal ω)]
  have h_le_ν {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ p, f p ∂(predQuadVariationMeasure M P 𝓕) ≤ ∫⁻ p, f p ∂ν := by
    rw [lintegral_predQuadVariationMeasure hf, hν_def, lintegral_doleansMeasureOfMono _ _ _ hf]
    refine lintegral_mono fun ω ↦ ?_
    rw [h_kernel, predQuadVariationKernel, StieltjesFunction.kernelOfRightContAdaptedMono_apply,
      StieltjesFunction.measure_rightContMono]
    exact lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
  -- the approximating simple processes
  have hV_memν : MemLp (uncurry V) 2 ν :=
    MemLp.of_bound (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ h_le p.1 p.2)
  have h_approx (n : ℕ) : ∃ W : SimpleProcess E 𝓕,
      ∫⁻ p, ‖W p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂ν < 4⁻¹ ^ n :=
    SimpleProcess.exists_lintegral_sub_lt hV hV_memν
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n)
  choose W hW using h_approx
  have hWV_meas (n : ℕ) : Measurable fun p : ι × Ω ↦ ‖W n p.1 p.2 - V p.1 p.2‖ₑ ^ 2 :=
    (((W n).isStronglyPredictable.sub hV).mono 𝓕.predictable_le_prod).eNorm.pow_const 2
  -- the limit of the elementary integrals in the space of square-integrable martingales
  set L := stochasticIntegralL2 B hM (hV.toL2Predictable hV_mem)
  have hL : IsSquareIntegrable (⇑L) 𝓕 P := L.isSquareIntegrable_coe
  have hD (n : ℕ) : IsSquareIntegrable (fun t ω ↦ (W n ●[B] M) t ω - L t ω) 𝓕 P :=
    ((W n).isSquareIntegrable_integral hM).sub hL
  have hD_mk (n : ℕ) : SquareIntegrable.mk _ (hD n).isAESquareIntegrable
      = stochasticIntegralL2 B hM
        (SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕) (W n)
          - hV.toL2Predictable hV_mem) := by
    rw [map_sub, stochasticIntegralL2_toL2Predictable, SimpleProcess.integralL2ₗ_apply]
    refine SquareIntegrable.ext ?_
    filter_upwards [SquareIntegrable.mk_indist (hD n).isAESquareIntegrable,
      SquareIntegrable.coe_sub (SquareIntegrable.mk _
        ((W n).isSquareIntegrable_integral (B := B) hM).isAESquareIntegrable) L,
      SquareIntegrable.mk_indist
        ((W n).isSquareIntegrable_integral (B := B) hM).isAESquareIntegrable]
      with ω h1 h2 h3 t
    rw [h1 t, h2 t]
    simp only [Pi.sub_apply]
    rw [h3 t]
  have hD_le (n : ℕ) : ∫⁻ ω, (⨆ t, ‖(W n ●[B] M) t ω - L t ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ‖B‖ₑ ^ 2 * 4⁻¹ ^ n := by
    have h_toL2 : SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕) (W n)
        = (W n).isStronglyPredictable.toL2Predictable ((W n).memLp_two _) := rfl
    have h_SL : ‖stochasticIntegralL2 B hM‖ₑ ≤ ‖B‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_stochasticIntegralL2_le hM)
    calc ∫⁻ ω, (⨆ t, ‖(W n ●[B] M) t ω - L t ω‖ₑ) ^ 2 ∂P
        ≤ 4 * ‖SquareIntegrable.mk _ (hD n).isAESquareIntegrable‖ₑ ^ 2 :=
          (hD n).lintegral_iSup_sq_le_enorm_mk
      _ ≤ 4 * (‖B‖ₑ * ‖SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕) (W n)
          - hV.toL2Predictable hV_mem‖ₑ) ^ 2 := by
          rw [hD_mk]
          gcongr
          exact ((stochasticIntegralL2 B hM).le_opENorm _).trans (mul_le_mul_left h_SL _)
      _ = 4 * ‖B‖ₑ ^ 2 * ∫⁻ p, ‖W n p.1 p.2 - V p.1 p.2‖ₑ ^ 2
          ∂(predQuadVariationMeasure M P 𝓕) := by
          rw [mul_pow, h_toL2, enorm_toL2Predictable_sub_sq, mul_assoc]
      _ ≤ 4 * ‖B‖ₑ ^ 2 * 4⁻¹ ^ n := by
          gcongr
          exact (h_le_ν (hWV_meas n)).trans (hW n).le
  -- the elementary integrals converge almost surely to the isometric integral
  have hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] M) t ω) atTop (𝓝 (L t ω)) := by
    refine ae_tendsto_of_tsum_lintegral_iSup_sq_ne_top (fun n ↦ (measurable_iSup_enorm P
      (hD n).martingale.stronglyAdapted (hD n).isRightContinuous).aemeasurable) ?_
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hD_le)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt (ENNReal.inv_lt_one.2 (by norm_num))).ne'
  -- the elementary integrals converge to `V` for the control seminorms
  have h_meas_A (ω : Ω) : stieltjesMeasureOfMono (A · ω)
      = ENNReal.ofReal (4 * ‖B‖ ^ 2) • stieltjesMeasureOfMono (R · ω) := by
    have h_eq : (A · ω) = fun t ↦ 1 + 4 * ‖B‖ ^ 2 * R t ω := rfl
    rw [h_eq, stieltjesMeasureOfMono_add monotone_const IsRightContinuous.const
      ((hR_mono ω).const_mul (by positivity))
      (fun x ↦ (continuous_const_mul _).continuousAt.comp_continuousWithinAt (hR_rc ω x)),
      stieltjesMeasureOfMono_const, zero_add,
      stieltjesMeasureOfMono_const_mul_of_nonneg (hR_mono ω) (hR_rc ω) (by positivity)]
  have h_ctrl (k n : ℕ) : controlNormSq P A (controlTime A V k) (fun t ω ↦ W n t ω - V t ω)
      ≤ k * ENNReal.ofReal (4 * ‖B‖ ^ 2) * 4⁻¹ ^ n := by
    calc controlNormSq P A (controlTime A V k) (fun t ω ↦ W n t ω - V t ω)
        ≤ ∫⁻ ω, k * ∫⁻ s, ‖W n s ω - V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ∂P :=
          lintegral_mono fun ω ↦ mul_le_mul' (leftValue_controlTime_le ω)
            (setLIntegral_le_lintegral _ _)
      _ = k * ENNReal.ofReal (4 * ‖B‖ ^ 2) * ∫⁻ p, ‖W n p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂ν := by
          rw [hν_def, lintegral_doleansMeasureOfMono _ _ _ (hWV_meas n), mul_assoc,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ (by simp)]
          congr with ω
          rw [h_meas_A, lintegral_smul_measure, smul_eq_mul,
            StieltjesFunction.kernelOfRightContAdaptedMono_apply,
            StieltjesFunction.measure_rightContMono]
      _ ≤ k * ENNReal.ofReal (4 * ‖B‖ ^ 2) * 4⁻¹ ^ n := by
          gcongr
          exact (hW n).le
  have h_tendsto (k : ℕ) : Tendsto (fun n ↦ controlNormSq P A (controlTime A V k)
      (fun t ω ↦ W n t ω - V t ω)) atTop (𝓝 0) := by
    have h_lim : Tendsto (fun n : ℕ ↦ (k : ℝ≥0∞) * ENNReal.ofReal (4 * ‖B‖ ^ 2) * 4⁻¹ ^ n)
        atTop (𝓝 0) := by
      rw [← mul_zero ((k : ℝ≥0∞) * ENNReal.ofReal (4 * ‖B‖ ^ 2))]
      exact ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
        (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
      (fun n ↦ zero_le) (h_ctrl k)
  filter_upwards [ae_eq_stochIntegral_of_tendsto (fun ω ↦ (hM.cadlag ω).isRightContinuous)
    (fun t ↦ (hM_adapted t).mono (𝓕.le t)) hA hV_int hY
    (hV_int.isStoppingTime_controlTime hA)
    (exists_lt_controlTime hA.monotone hA.isRightContinuous hV_int.lintegral_ne_top)
    h_tendsto] with ω hω t
  exact (hω t).symm

end SquareIntegrable

/-! ### Stopping the integrator -/

section Stopping

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- A control process of `X` is a control process of `1_{σ > ⊥} X^σ`, for every random time `σ`. -/
lemma IsControlProcess.stopIndicator (hA : IsControlProcess B X A 𝓕 P) (σ : Ω → WithTop ι) :
    IsControlProcess B (stopIndicator σ X) A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le W τ hτ := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) (hA.lintegral_iSup_le W hτ)
    rw [SimpleProcess.integral_stopIndicator]
    refine iSup₂_le fun t ht ↦ ?_
    rw [stopIndicator_apply]
    split_ifs
    · refine le_iSup₂_of_le (f := fun (s : ι) (_ : (s : WithTop ι) < τ ω) ↦
        ‖(W ●[B] X) s ω‖ₑ ^ 2) _ ?_ le_rfl
      exact (WithTop.coe_le_coe.2 (WithTop.untopA_le (min_le_left _ _))).trans_lt ht
    · simp

variable [CompleteSpace G]

/-- **Stopping the integrator**: the stochastic integral against `1_{σ > ⊥} X^σ` is
`1_{σ > ⊥} (∫ B (V, dX))^σ`, up to indistinguishability. -/
theorem stochIntegral_stopIndicator [IsFiniteMeasure P] (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : StronglyAdapted 𝓕 X) (hV : IsStochIntegrable B V X 𝓕 P) {σ : Ω → WithTop ι}
    (hσ : IsStoppingTime 𝓕 σ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (stopIndicator σ X) 𝓕 P t ω
      = stopIndicator σ (stochIntegral B V X 𝓕 P) t ω := by
  obtain ⟨A, W, hW⟩ := hV.exists_isApproxSeq
  have hW' : IsApproxSeq B (stopIndicator σ X) A V W P :=
    { hW.toIsControlIntegrable with
      isControlProcess := hW.isControlProcess.stopIndicator σ
      exists_controlNormSq_le := hW.exists_controlNormSq_le }
  have hXσ_rc : ∀ ω, IsRightContinuous (stopIndicator σ X · ω) :=
    isStable_rightContinuous X hX_rc σ hσ
  have hXσ : ∀ t, StronglyMeasurable (stopIndicator σ X t) :=
    fun t ↦ ((stronglyAdapted_stopIndicator hX hX_rc hσ) t).mono (𝓕.le t)
  filter_upwards [hW.ae_tendsto_stochIntegral hX_rc (fun t ↦ (hX t).mono (𝓕.le t)),
    hW'.ae_tendsto_stochIntegral hXσ_rc hXσ] with ω h1 h2 t
  refine tendsto_nhds_unique (h2 t) ?_
  simp_rw [SimpleProcess.integral_stopIndicator, stopIndicator_apply]
  split_ifs
  · exact h1 _
  · exact tendsto_const_nhds

end Stopping

/-! ### The integral against a locally square-integrable martingale -/

section Local

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F} {V : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [Approximable 𝓕 P] in
/-- A process which coincides, up to indistinguishability, with a square-integrable martingale
when stopped along a localizing sequence, is indistinguishable from an adapted locally
square-integrable martingale with càdlàg paths. -/
lemma exists_isLocallySquareIntegrable_of_ae_stopIndicator_eq {S : ι → Ω → G}
    (hS_adapted : StronglyAdapted 𝓕 S) (hS_bot : S ⊥ = 0) {σ : ℕ → Ω → WithTop ι}
    (hσ : IsLocalizingSequence 𝓕 σ P) {Z : ℕ → ι → Ω → G}
    (hZ : ∀ n, IsSquareIntegrable (Z n) 𝓕 P)
    (h_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, stopIndicator (σ n) S t ω = Z n t ω) :
    ∃ Y : ι → Ω → G, IsLocallySquareIntegrable Y 𝓕 P ∧ StronglyAdapted 𝓕 Y ∧
      (∀ ω, IsCadlag (Y · ω)) ∧ Y ⊥ = 0 ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = S t ω := by
  -- the process has almost surely càdlàg paths
  have hS_cadlag : ∀ᵐ ω ∂P, IsCadlag (S · ω) := by
    refine Locally.isCadlag (locally_isCadlag_iff_locally_ae.2 ⟨σ, hσ, fun n ↦ ?_⟩)
    filter_upwards [h_eq n] with ω hω
    have h_path : (stopIndicator (σ n) S · ω) = (Z n · ω) := funext fun t ↦ hω t
    change IsCadlag (stopIndicator (σ n) S · ω)
    rw [h_path]
    exact (hZ n).cadlag ω
  -- the modification `Y` with càdlàg paths
  set G' := {ω | IsCadlag (S · ω)}
  have hG' : MeasurableSet[𝓕 ⊥] G' := Filtration.IsComplete.measurableSet_of_ae hS_cadlag ⊥
  set Y : ι → Ω → G := fun t ↦ G'.indicator (S t)
  have hY_adapted : StronglyAdapted 𝓕 Y := hS_adapted.indicator_of_bot hG'
  have hY_cadlag (ω : Ω) : IsCadlag (Y · ω) := by
    by_cases hω : ω ∈ G'
    · have h : IsCadlag (S · ω) := hω
      simpa [Y, indicator_of_mem hω] using h
    · simp only [Y, indicator_of_notMem hω]
      exact IsCadlag.const
  have hYS : ∀ᵐ ω ∂P, ∀ t, Y t ω = S t ω := by
    filter_upwards [hS_cadlag] with ω hω t
    simp [Y, indicator_of_mem (show ω ∈ G' from hω)]
  refine ⟨Y, ⟨σ, hσ, fun n ↦ ?_⟩, hY_adapted, hY_cadlag, ?_, hYS⟩
  · -- the stopped modification is a square-integrable martingale
    have h_eqY : ∀ᵐ ω ∂P, ∀ t, stopIndicator (σ n) Y t ω = Z n t ω := by
      filter_upwards [h_eq n, hS_cadlag] with ω hω hω' t
      rw [← hω t]
      refine stopIndicator_apply_congr rfl fun s _ ↦ ?_
      simp [Y, indicator_of_mem (show ω ∈ G' from hω')]
    change IsSquareIntegrable (stopIndicator (σ n) Y) 𝓕 P
    refine ⟨(hZ n).martingale.congr_ae (stronglyAdapted_stopIndicator hY_adapted
      (fun ω ↦ (hY_cadlag ω).isRightContinuous) (hσ.isStoppingTime n))
      fun t ↦ ?_, isCadlag_stopIndicator hY_cadlag (hσ.isStoppingTime n), ?_⟩
    · filter_upwards [h_eqY] with ω hω using (hω t).symm
    · refine lt_of_le_of_lt (le_of_eq (iSup_congr fun t ↦ eLpNorm_congr_ae ?_)) (hZ n).bounded
      filter_upwards [h_eqY] with ω hω using hω t
  · ext ω
    by_cases hω : ω ∈ G' <;> simp [Y, hω, hS_bot]

/-- **The stochastic integral against a locally square-integrable martingale** (Métivier,
24.4 (4°)): for an adapted locally square-integrable martingale `M` with càdlàg paths and a bounded
predictable process `V`, the stochastic integral `∫ B (V, dM)` is indistinguishable from an
adapted locally square-integrable martingale with càdlàg paths, vanishing at `⊥`. -/
theorem IsLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∃ Y : ι → Ω → G, IsLocallySquareIntegrable Y 𝓕 P ∧ StronglyAdapted 𝓕 Y ∧
      (∀ ω, IsCadlag (Y · ω)) ∧ Y ⊥ = 0 ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V M 𝓕 P t ω := by
  set S := stochIntegral B V M 𝓕 P with hS_def
  have hA := hM.isControlProcess_martingaleControl (B := B) hM_adapted hM_cadlag
  have hV_int : IsStochIntegrable B V M 𝓕 P := ⟨_, hA, .of_bound hV h_le⟩
  have hS_adapted : StronglyAdapted 𝓕 S := stronglyAdapted_stochIntegral hM_adapted
  set σ := hM.localSeq
  have hσ : IsLocalizingSequence 𝓕 σ P := hM.isLocalizingSequence_localSeq
  have hMn (n : ℕ) : IsSquareIntegrable (stopIndicator (σ n) M) 𝓕 P :=
    hM.stoppedProcess_localSeq n
  -- the stopped integrals are the isometric integrals against the stopped martingales
  have hV_mem (n : ℕ) :
      MemLp (uncurry V) 2 (predQuadVariationMeasure (stopIndicator (σ n) M) P 𝓕) :=
    have := (hMn n).isFiniteMeasure_predQuadVariationMeasure
    MemLp.of_bound (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ h_le p.1 p.2)
  set L : ℕ → SquareIntegrable G P 𝓕 :=
    fun n ↦ stochasticIntegralL2 B (hMn n) (hV.toL2Predictable (hV_mem n))
  set Z : ℕ → ι → Ω → G := fun n ↦ ⇑(L n)
  have hZ (n : ℕ) : IsSquareIntegrable (Z n) 𝓕 P := (L n).isSquareIntegrable_coe
  have h_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stopIndicator (σ n) S t ω = Z n t ω := by
    filter_upwards [stochIntegral_stopIndicator (fun ω ↦ (hM_cadlag ω).isRightContinuous)
      hM_adapted hV_int (hσ.isStoppingTime n),
      (hMn n).ae_stochIntegral_eq_stochasticIntegralL2 (B := B) hV h_le (hV_mem n)] with ω h1 h2 t
    rw [← h1 t, h2 t]
  exact exists_isLocallySquareIntegrable_of_ae_stopIndicator_eq hS_adapted
    (by ext ω; simp [hS_def]) hσ hZ h_eq

end Local

end ProbabilityTheory

section Examples

/-! The stochastic integral against a locally square-integrable martingale, in discrete and
continuous time. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    {V : ℕ → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∃ Y : ℕ → Ω → G, IsLocallySquareIntegrable Y 𝓕 P ∧ StronglyAdapted 𝓕 Y ∧
      (∀ ω, IsCadlag (Y · ω)) ∧ Y 0 = 0 ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V M 𝓕 P t ω :=
  hM.exists_isLocallySquareIntegrable_stochIntegral hM_adapted
    (fun _ ↦ continuous_of_discreteTopology.isCadlag) hV h_le

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {V : ℝ≥0 → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (h_le : ∀ t ω, ‖V t ω‖ ≤ C)
    (hV_mem : MemLp (Function.uncurry V) 2 (predQuadVariationMeasure M P 𝓕)) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V M 𝓕 P t ω
      = stochasticIntegralL2 B hM (hV.toL2Predictable hV_mem) t ω :=
  hM.ae_stochIntegral_eq_stochasticIntegralL2 hV h_le hV_mem

end Examples
