/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.ControlFiniteVariation
public import BrownianMotion.Integral.Properties

/-! # The stochastic integral against a process with finite variation

For an adapted process `X` with finite variation and variation process `|X|`, and a predictable
process `V` with `∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t` and `ω`, the stochastic integral of `V`
against `X` is the pathwise Stieltjes integral `stieltjesIntegralProcess B V X`, up to
indistinguishability (Métivier, 24.4 (3°)).

## Main statements

* `ProbabilityTheory.measurable_lintegral_setOf_bot_lt_coe_lt`: `ω ↦ ∫_{(⊥, τ ω)} f(s, ω) dA_s(ω)`
  is measurable.
* `ProbabilityTheory.HasFiniteVariation.stochIntegral_ae_eq_stieltjesIntegralProcess`: the
  stochastic integral against a process with finite variation is the pathwise Stieltjes integral.

## Implementation notes

We use the control process `‖B‖ (1 + |X|)` of `X`, whose left value at a stopping time `τ > ⊥` is
at least `‖B‖`. Along an approximating sequence `W`, the squared control seminorms decrease
geometrically, hence almost surely `∫_{(⊥, t]} ‖Wₙ - V‖² d|X| → 0` for every `t`. By the
Cauchy-Schwarz inequality, the Stieltjes integrals of the `Wₙ`, which are their elementary
integrals, converge to the Stieltjes integral of `V`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §24.4.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section Measurability

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {A : ι → Ω → ℝ} {τ : Ω → WithTop ι}

/-- For a stopping time `τ` and a measurable function `f` on `ι × Ω`, the integral
`∫_{(⊥, τ ω)} f(s, ω) dA_s(ω)` depends measurably on `ω`. -/
lemma measurable_lintegral_setOf_bot_lt_coe_lt (hA : Adapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hτ : IsStoppingTime 𝓕 τ) {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω ↦ ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
      ∂(stieltjesMeasureOfMono (A · ω)) := by
  have hJ := hτ.measurableSet_setOf_bot_lt_coe_lt
  have h_eq (ω : Ω) : ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
      ∂(stieltjesMeasureOfMono (A · ω)) =
      ∫⁻ s, {p : ι × Ω | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2}.indicator f (s, ω)
        ∂(StieltjesFunction.kernelOfRightContAdaptedMono hA hA_rc hA_mono ω) := by
    have hJω : MeasurableSet {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} :=
      measurable_prodMk_right hJ
    rw [StieltjesFunction.kernelOfRightContAdaptedMono_apply,
      StieltjesFunction.measure_rightContMono, ← lintegral_indicator hJω]
    rfl
  simp_rw [h_eq]
  exact Measurable.lintegral_kernel_prod_right'
    (f := fun p : Ω × ι ↦ {p : ι × Ω | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2}.indicator f
      (p.2, p.1)) ((hf.indicator hJ).comp measurable_swap)

/-- For a measurable function `f` on `ι × Ω`, the integral `∫_{(⊥, T]} f(s, ω) dA_s(ω)` depends
measurably on `ω`. -/
lemma measurable_setLIntegral_Ioc_bot (hA : Adapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) (T : ι) :
    Measurable fun ω ↦ ∫⁻ s in Ioc ⊥ T, f (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) := by
  have hJ : MeasurableSet (Ioc ⊥ T ×ˢ (univ : Set Ω)) := measurableSet_Ioc.prod MeasurableSet.univ
  have h_eq (ω : Ω) : ∫⁻ s in Ioc ⊥ T, f (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) =
      ∫⁻ s, (Ioc ⊥ T ×ˢ (univ : Set Ω)).indicator f (s, ω)
        ∂(StieltjesFunction.kernelOfRightContAdaptedMono hA hA_rc hA_mono ω) := by
    rw [StieltjesFunction.kernelOfRightContAdaptedMono_apply,
      StieltjesFunction.measure_rightContMono, ← lintegral_indicator measurableSet_Ioc]
    congr 1
    ext s
    by_cases hs : s ∈ Ioc ⊥ T <;> simp [hs, indicator]
  simp_rw [h_eq]
  exact Measurable.lintegral_kernel_prod_right'
    (f := fun p : Ω × ι ↦ (Ioc ⊥ T ×ˢ (univ : Set Ω)).indicator f (p.2, p.1))
    ((hf.indicator hJ).comp measurable_swap)

end Measurability

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

omit [NormedSpace ℝ E]
  [NormedSpace ℝ F] [CompleteSpace G] in
/-- A path which is square integrable against `d|X|` on `(⊥, t]` is integrable against the
Stieltjes measure of the path of `X` on `Iic t`. -/
lemma HasFiniteVariation.integrable_stieltjesMeasureIic (hX : HasFiniteVariation X) (ω : Ω)
    (t : ι) {v : ι → E} (hv : StronglyMeasurable v)
    (hv2 : ∫⁻ s in Ioc ⊥ t, ‖v s‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) ≠ ∞) :
    (stieltjesMeasureIic (X · ω) t).Integrable v := by
  set μ := stieltjesMeasureOfMono (variationProcess X ⊥ · ω)
  change Integrable v (stieltjesMeasureIic (X · ω) t).variation
  rw [hX.variation_stieltjesMeasureIic_eq ω t]
  have : IsFiniteMeasure (μ.restrict (Iic t)) :=
    isFiniteMeasure_restrict.2 (Icc_bot (a := t) ▸ measure_Icc_lt_top).ne
  refine MemLp.integrable one_le_two ?_
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hv.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← Icc_bot, ← insert_left_Ioc bot_le, insert_eq]
  refine (lintegral_union_le _ _ _).trans_lt ?_
  rw [setLIntegral_measure_zero _ _ stieltjesMeasureOfMono_singleton_bot, zero_add]
  exact hv2.lt_top

/-- **The stochastic integral against a process with finite variation is the pathwise Stieltjes
integral** (Métivier, 24.4 (3°)): for an adapted process `X` with finite variation and variation
process `|X|`, and a predictable process `V` with `∫_{(⊥, t]} ‖V‖² d|X| < ∞` for all `t` and `ω`,
the stochastic integral of `V` against `X` is `stieltjesIntegralProcess B V X`, up to
indistinguishability. -/
theorem HasFiniteVariation.stochIntegral_ae_eq_stieltjesIntegralProcess [IsFiniteMeasure P]
    (hX_adapt : StronglyAdapted 𝓕 X) (hX : HasFiniteVariation X) (hV : IsStronglyPredictable 𝓕 V)
    (hV_int : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓕 P t ω = stieltjesIntegralProcess B V X t ω := by
  have hX_meas (t : ι) : StronglyMeasurable (X t) := (hX_adapt t).mono (𝓕.le t)
  set A : ι → Ω → ℝ := fun t ω ↦ ‖B‖ * (1 + variationProcess X ⊥ t ω)
  have hA : IsControlProcess B X A 𝓕 P := hX.isControlProcess_one_add hX_adapt B P
  have hV_mono := hX.monotone_variationProcess
  have hV_rc := hX.hasFiniteVariation_variationProcess.isRightContinuous
  have h_meas (ω : Ω) : stieltjesMeasureOfMono (A · ω) =
      ‖B‖₊ • stieltjesMeasureOfMono (variationProcess X ⊥ · ω) := by
    have h1 : stieltjesMeasureOfMono (fun t ↦ 1 + variationProcess X ⊥ t ω) =
        stieltjesMeasureOfMono (variationProcess X ⊥ · ω) := by
      rw [stieltjesMeasureOfMono_add (f := fun _ ↦ (1 : ℝ)) monotone_const
        IsRightContinuous.const (hV_mono ω) (hV_rc ω), stieltjesMeasureOfMono_const, zero_add]
    rw [← h1]
    exact stieltjesMeasureOfMono_const_mul ‖B‖₊ (monotone_const.add (hV_mono ω))
      (IsRightContinuous.const.add (hV_rc ω))
  have hV_A : IsControlIntegrable 𝓕 A V := by
    refine ⟨hV, fun ω t ↦ ?_⟩
    rw [h_meas, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hV_int ω t)
  obtain ⟨W, hW⟩ := exists_isApproxSeq hA hV_A
  suffices h_tendsto : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop
      (𝓝 (stieltjesIntegralProcess B V X t ω)) by
    filter_upwards [hW.ae_tendsto_stochIntegral hX.isRightContinuous hX_meas, h_tendsto]
      with ω h1 h2 t
    exact tendsto_nhds_unique (h1 t) (h2 t)
  -- if `B = 0`, both integrals vanish
  rcases eq_or_ne B 0 with rfl | hB
  · refine ae_of_all _ fun ω t ↦ ?_
    have h0 : stieltjesIntegralProcess (0 : E →L[ℝ] F →L[ℝ] G) V X t ω = 0 :=
      norm_le_zero_iff.1 (norm_stieltjesIntegral_le.trans
        (by rw [ContinuousLinearMap.opNorm_zero, zero_mul]))
    have hW0 (n : ℕ) : (W n ●[(0 : E →L[ℝ] F →L[ℝ] G)] X) t ω = 0 := by
      simp [SimpleProcess.integral_apply_eq_sum]
    simp_rw [hW0, h0]
    exact tendsto_const_nhds
  -- almost surely, the integrals of `‖Wₙ - V‖²` before `τ_k` tend to `0`
  have h_ae (k : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ leftValue A (controlTime A V k) ω *
      ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < controlTime A V k ω}, ‖W n s ω - V s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (A · ω))) atTop (𝓝 0) := by
    have hτ := hV_A.isStoppingTime_controlTime hA k
    have hg_meas (n : ℕ) : Measurable fun ω ↦ leftValue A (controlTime A V k) ω *
        ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < controlTime A V k ω}, ‖W n s ω - V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) :=
      (measurable_leftValue (fun _ ↦ hA.adapted.measurable) hA.isRightContinuous hτ).mul
        (measurable_lintegral_setOf_bot_lt_coe_lt hA.adapted hA.isRightContinuous hA.monotone hτ
          (f := fun p ↦ ‖W n p.1 p.2 - V p.1 p.2‖ₑ ^ 2)
          (((((W n).isStronglyPredictable.mono 𝓕.predictable_le_prod).sub
            (hV.mono 𝓕.predictable_le_prod)).eNorm).pow_const 2))
    obtain ⟨C, hC, hWC⟩ := hW.exists_controlNormSq_le k
    have h_sum : ∫⁻ ω, ∑' n, leftValue A (controlTime A V k) ω *
        ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < controlTime A V k ω}, ‖W n s ω - V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) ∂P ≠ ∞ := by
      rw [lintegral_tsum fun n ↦ (hg_meas n).aemeasurable]
      refine ne_top_of_le_ne_top (b := ∑' n, C * (4 : ℝ≥0∞)⁻¹ ^ n) ?_
        (tsum_le_tsum fun n ↦ hWC n)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by norm_num)).ne')
    filter_upwards [ae_lt_top' (Measurable.tsum hg_meas).aemeasurable h_sum] with ω hω
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  filter_upwards [ae_all_iff.2 h_ae] with ω hω t
  obtain ⟨k, hk⟩ :=
    exists_lt_controlTime hA.monotone hA.isRightContinuous hV_A.lintegral_ne_top ω t
  set μ := stieltjesMeasureOfMono (variationProcess X ⊥ · ω)
  set L := leftValue A (controlTime A V k) ω
  set J := {s : ι | ⊥ < s ∧ (s : WithTop ι) < controlTime A V k ω}
  have hB_ne : ‖B‖ₑ ≠ 0 := by
    rw [← ofReal_norm, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact (norm_nonneg B).lt_of_ne' fun h ↦ hB ((ContinuousLinearMap.opNorm_zero_iff B).1 h)
  have h_left : ‖B‖ₑ ≤ L := by
    refine le_trans ?_ (le_leftValue hk)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (variationProcess_nonneg X bot_le ω)))
  -- the integrals of `‖Wₙ - V‖²` against `d|X|` on `(⊥, t]` tend to `0`
  have h_int : Tendsto (fun n ↦ ∫⁻ s in Ioc ⊥ t, ‖W n s ω - V s ω‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h_bound (n : ℕ) : ∫⁻ s in Ioc ⊥ t, ‖W n s ω - V s ω‖ₑ ^ 2 ∂μ ≤
        (‖B‖ₑ * ‖B‖ₑ)⁻¹ * (L * ∫⁻ s in J, ‖W n s ω - V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω))) := by
      rw [h_meas ω, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        ← eNorm_eq_nnNorm]
      have hBB : ‖B‖ₑ * ‖B‖ₑ ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
      calc ∫⁻ s in Ioc ⊥ t, ‖W n s ω - V s ω‖ₑ ^ 2 ∂μ
          ≤ ∫⁻ s in J, ‖W n s ω - V s ω‖ₑ ^ 2 ∂μ :=
            lintegral_mono_set fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt hk⟩
        _ = (‖B‖ₑ * ‖B‖ₑ)⁻¹ * (‖B‖ₑ * (‖B‖ₑ * ∫⁻ s in J, ‖W n s ω - V s ω‖ₑ ^ 2 ∂μ)) := by
            rw [← mul_assoc ‖B‖ₑ, ← mul_assoc, ENNReal.inv_mul_cancel (mul_ne_zero hB_ne hB_ne)
              hBB, one_mul]
        _ ≤ (‖B‖ₑ * ‖B‖ₑ)⁻¹ * (L * (‖B‖ₑ * ∫⁻ s in J, ‖W n s ω - V s ω‖ₑ ^ 2 ∂μ)) := by
            gcongr
    have h_lim := ENNReal.Tendsto.const_mul (hω k)
      (Or.inr (ENNReal.inv_ne_top.2 (mul_ne_zero hB_ne hB_ne)))
    rw [mul_zero] at h_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
      h_bound
  -- conclusion by the Cauchy-Schwarz inequality
  have h_sq : Tendsto (fun n ↦ ‖(W n ●[B] X) t ω - stieltjesIntegralProcess B V X t ω‖ₑ ^ 2)
      atTop (𝓝 0) := by
    have h_lim := ENNReal.Tendsto.const_mul h_int (Or.inr (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top eNorm_ne_top) ENNReal.ofReal_ne_top) :
        (0 : ℝ≥0∞) ≠ 0 ∨ ‖B‖ₑ ^ 2 * ENNReal.ofReal (variationProcess X ⊥ t ω) ≠ ∞)
    rw [mul_zero] at h_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
      fun n ↦ ?_
    have hW_path : StronglyMeasurable fun s ↦ W n s ω :=
      ((W n).isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable
        measurable_prodMk_right
    have hV_path : StronglyMeasurable fun s ↦ V s ω :=
      (hV.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
    rw [← stieltjesIntegralProcess_simpleProcess hX (W n), stieltjesIntegralProcess_apply,
      stieltjesIntegralProcess_apply, ← stieltjesIntegral_sub
        (hX.integrable_stieltjesMeasureIic ω t hW_path
          (((W n).isControlIntegrable (A := variationProcess X ⊥)).lintegral_ne_top ω t))
        (hX.integrable_stieltjesMeasureIic ω t hV_path (hV_int ω t))]
    exact hX.eNorm_stieltjesIntegral_sq_le B (hW_path.sub hV_path) ω t
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub]
  have h_rpow := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h_sq
  simp only [Function.comp_def, ENNReal.pow_rpow_inv_natCast two_ne_zero] at h_rpow
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h_rpow

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {V : ℕ → Ω → E}
    (hX_adapt : StronglyAdapted 𝓕 X) (hX : HasFiniteVariation X)
    (hV : IsStronglyPredictable 𝓕 V)
    (hV_int : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓕 P t ω = stieltjesIntegralProcess B V X t ω :=
  hX.stochIntegral_ae_eq_stieltjesIntegralProcess hX_adapt hV hV_int

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {V : ℝ≥0 → Ω → E}
    (hX_adapt : StronglyAdapted 𝓕 X) (hX : HasFiniteVariation X)
    (hV : IsStronglyPredictable 𝓕 V)
    (hV_int : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓕 P t ω = stieltjesIntegralProcess B V X t ω :=
  hX.stochIntegral_ae_eq_stieltjesIntegralProcess hX_adapt hV hV_int

end Examples
