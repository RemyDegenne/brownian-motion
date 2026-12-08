/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.FiniteVariation.SimpleProcess
public import BrownianMotion.Integral.ControlProcess

/-! # Control processes of processes with finite variation

Let `X` be an adapted process with finite variation and `|X|` its variation process. By the
Cauchy-Schwarz inequality, for every simple process `V` and every `t`,
`‖∫_{(⊥, t]} B (V, dX)‖² ≤ ‖B‖² |X|_t ∫_{(⊥, t]} ‖V‖² d|X|`. Taking the supremum over `t < τ`
shows that `‖B‖ |X|` is a control process for `X` (Métivier, proof of 23.9).

## Main statements

* `ProbabilityTheory.HasFiniteVariation.variation_stieltjesMeasureIic_eq`: the variation of the
  Stieltjes measure of a path of `X` on `Iic t` is the Stieltjes measure of the path of `|X|`,
  restricted to `Iic t`.
* `ProbabilityTheory.HasFiniteVariation.eNorm_stieltjesIntegral_sq_le`: the Cauchy-Schwarz
  inequality for the Stieltjes integral against a process with finite variation.
* `ProbabilityTheory.HasFiniteVariation.isControlProcess`: `‖B‖ |X|` is a control process for an
  adapted process `X` with finite variation.
* `ProbabilityTheory.HasFiniteVariation.isControlProcess_one_add`: so is `‖B‖ (1 + |X|)`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §23.9.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

-- TODO: move to `Mathlib/MeasureTheory/Integral/MeanInequalities.lean`
/-- The **Cauchy-Schwarz inequality** for the Lebesgue integral of a function with values in
`ℝ≥0∞`: `(∫⁻ f)² ≤ μ univ * ∫⁻ f²`. -/
lemma ENNReal.lintegral_sq_le_measure_univ_mul {α : Type*} {_ : MeasurableSpace α}
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ a, f a ∂μ) ^ 2 ≤ μ univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ a, f a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * μ univ ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = μ univ * ∫⁻ a, f a ^ 2 ∂μ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (μ univ ^ _),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
      rw [mul_comm]

namespace ProbabilityTheory

open scoped SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : ι → Ω → F}

omit [NormedSpace ℝ F] in
/-- The variation of the Stieltjes measure of a path of a process `X` with finite variation on
`Iic t` is the Stieltjes measure of the path of the variation process `|X|`, restricted to
`Iic t`. -/
lemma HasFiniteVariation.variation_stieltjesMeasureIic_eq (hX : HasFiniteVariation X) (ω : Ω)
    (t : ι) :
    (stieltjesMeasureIic (X · ω) t).variation =
      (stieltjesMeasureOfMono (variationProcess X ⊥ · ω)).restrict (Iic t) := by
  have hf := hX.locallyBoundedVariationOn ω
  have hf_rc := hX.isRightContinuous ω
  have hV_mono := hX.monotone_variationProcess ω
  have hV_rc := hX.hasFiniteVariation_variationProcess.isRightContinuous ω
  refine Measure.ext_of_Ioc_finite _ _ ?_ fun a b hab ↦ ?_
  · rw [hX.variation_stieltjesMeasureIic_univ ω t, Measure.restrict_apply_univ, ← Icc_bot,
      ← insert_left_Ioc bot_le, insert_eq]
    have h_Ioc : stieltjesMeasureOfMono (variationProcess X ⊥ · ω) (Ioc ⊥ t) =
        ENNReal.ofReal (variationProcess X ⊥ t ω) := by
      rw [stieltjesMeasureOfMono_Ioc hV_mono hV_rc, variationProcess_self, sub_zero]
    refine le_antisymm (h_Ioc.symm.trans_le (measure_mono subset_union_right)) ?_
    refine (measure_union_le _ _).trans ?_
    rw [stieltjesMeasureOfMono_singleton_bot, zero_add, h_Ioc]
  · rw [variation_stieltjesMeasureIic_Ioc hf hf_rc hab.le,
      eVariationOn_Icc_eq_ofReal_variationProcess_sub hf ⊥ (min_le_min_right t hab.le),
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic,
      stieltjesMeasureOfMono_Ioc hV_mono hV_rc]
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat]
    · rw [min_eq_right hta, min_eq_right (hta.trans hab.le), sub_self, ENNReal.ofReal_zero,
        eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos]
      exact hV_mono hta

/-- The **Cauchy-Schwarz inequality** for the Stieltjes integral against a path of a process `X`
with finite variation: `‖∫_{(⊥, t]} B (v, dX)‖² ≤ ‖B‖² |X|_t ∫_{(⊥, t]} ‖v‖² d|X|`, where `|X|` is
the variation process of `X`. -/
lemma HasFiniteVariation.eNorm_stieltjesIntegral_sq_le (hX : HasFiniteVariation X)
    (B : E →L[ℝ] F →L[ℝ] G) {v : ι → E} (hv : StronglyMeasurable v) (ω : Ω) (t : ι) :
    ‖stieltjesIntegral B v (X · ω) t‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * ENNReal.ofReal (variationProcess X ⊥ t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖v s‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) := by
  set μ := stieltjesMeasureOfMono (variationProcess X ⊥ · ω)
  have h_var : (stieltjesMeasureIic (X · ω) t).variation.restrict (Ioc ⊥ t) =
      μ.restrict (Ioc ⊥ t) := by
    rw [hX.variation_stieltjesMeasureIic_eq ω t, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Iic, min_self]
  have h_Ioc : μ (Ioc ⊥ t) = ENNReal.ofReal (variationProcess X ⊥ t ω) := by
    rw [stieltjesMeasureOfMono_Ioc (hX.monotone_variationProcess ω)
      (hX.hasFiniteVariation_variationProcess.isRightContinuous ω), variationProcess_self, sub_zero]
  calc ‖stieltjesIntegral B v (X · ω) t‖ₑ ^ 2
      ≤ (‖B‖ₑ * ∫⁻ s in Ioc ⊥ t, ‖v s‖ₑ ∂(stieltjesMeasureIic (X · ω) t).variation) ^ 2 :=
        pow_le_pow_left₀ zero_le eNorm_stieltjesIntegral_le 2
    _ = ‖B‖ₑ ^ 2 * (∫⁻ s in Ioc ⊥ t, ‖v s‖ₑ ∂μ) ^ 2 := by rw [h_var, mul_pow]
    _ ≤ ‖B‖ₑ ^ 2 * ((μ.restrict (Ioc ⊥ t)) univ * ∫⁻ s in Ioc ⊥ t, ‖v s‖ₑ ^ 2 ∂μ) := by
        gcongr
        exact ENNReal.lintegral_sq_le_measure_univ_mul _ hv.eNorm.aemeasurable
    _ = _ := by rw [Measure.restrict_apply_univ, h_Ioc, mul_assoc]

variable [CompleteSpace G]

/-- For a simple process `V` and an adapted process `X` with finite variation and variation
process `|X|`, `‖(V ●[B] X)_t‖² ≤ ‖B‖² |X|_t ∫_{(⊥, t]} ‖V‖² d|X|`. -/
lemma HasFiniteVariation.eNorm_integral_sq_le (hX : HasFiniteVariation X)
    (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (ω : Ω) (t : ι) :
    ‖(V ●[B] X) t ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * ENNReal.ofReal (variationProcess X ⊥ t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) := by
  rw [← stieltjesIntegralProcess_simpleProcess hX V, stieltjesIntegralProcess_apply]
  exact hX.eNorm_stieltjesIntegral_sq_le B
    ((V.isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right)
    ω t

/-- **Control process of a process with finite variation** (Métivier, proof of 23.9): for an
adapted process `X` with finite variation, `‖B‖ |X|` is a control process for `X`, where `|X|` is
the variation process of `X`. -/
theorem HasFiniteVariation.isControlProcess (hX_adapt : StronglyAdapted 𝓕 X)
    (hX : HasFiniteVariation X) (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    IsControlProcess B X (fun t ω ↦ ‖B‖ * variationProcess X ⊥ t ω) 𝓕 P := by
  have hV_rc := hX.hasFiniteVariation_variationProcess.isRightContinuous
  have h_meas (ω : Ω) : stieltjesMeasureOfMono (fun t ↦ ‖B‖ * variationProcess X ⊥ t ω) =
      ‖B‖₊ • stieltjesMeasureOfMono (variationProcess X ⊥ · ω) :=
    stieltjesMeasureOfMono_const_mul ‖B‖₊ (hX.monotone_variationProcess ω) (hV_rc ω)
  refine
    { adapted t := ((hX.stronglyAdapted_variationProcess hX_adapt t).measurable).const_mul _
      nonneg t ω := mul_nonneg (norm_nonneg B) (variationProcess_nonneg X bot_le ω)
      monotone ω := (hX.monotone_variationProcess ω).const_mul (norm_nonneg B)
      isRightContinuous ω x := (continuous_const_mul ‖B‖).continuousAt.comp_continuousWithinAt
        (hV_rc ω x)
      lintegral_iSup_le V τ _ := lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_ }
  have h_sub : Ioc ⊥ t ⊆ {s | ⊥ < s ∧ (s : WithTop ι) < τ ω} :=
    fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩
  have h_B : ‖B‖ₑ ^ 2 = ENNReal.ofReal ‖B‖ * (‖B‖₊ : ℝ≥0∞) := by
    rw [sq, ← ofReal_norm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg B)]
    rfl
  refine (hX.eNorm_integral_sq_le B V ω t).trans ?_
  calc ‖B‖ₑ ^ 2 * ENNReal.ofReal (variationProcess X ⊥ t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω))
      ≤ ‖B‖ₑ ^ 2 * leftValue (variationProcess X ⊥) τ ω *
        ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (variationProcess X ⊥ · ω)) := by
        gcongr ‖B‖ₑ ^ 2 * ?_ * ?_
        · exact le_leftValue ht
        · exact lintegral_mono_set h_sub
    _ = leftValue (fun t ω ↦ ‖B‖ * variationProcess X ⊥ t ω) τ ω *
        ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (fun t ↦ ‖B‖ * variationProcess X ⊥ t ω)) := by
        rw [leftValue_const_mul (norm_nonneg B), h_meas ω, Measure.restrict_smul,
          lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, h_B]
        ring

/-- For an adapted process `X` with finite variation, `‖B‖ (1 + |X|)` is a control process for
`X`, where `|X|` is the variation process of `X`. Its left value at a stopping time `τ > ⊥` is at
least `‖B‖`. -/
theorem HasFiniteVariation.isControlProcess_one_add (hX_adapt : StronglyAdapted 𝓕 X)
    (hX : HasFiniteVariation X) (B : E →L[ℝ] F →L[ℝ] G) (P : Measure Ω) :
    IsControlProcess B X (fun t ω ↦ ‖B‖ * (1 + variationProcess X ⊥ t ω)) 𝓕 P := by
  have h := (hX.isControlProcess hX_adapt B P).add_const (norm_nonneg B)
  convert h using 3 with t ω
  ring

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} (hX_adapt : StronglyAdapted 𝓕 X)
    (hX : HasFiniteVariation X) :
    IsControlProcess B X (fun t ω ↦ ‖B‖ * (1 + variationProcess X ⊥ t ω)) 𝓕 P :=
  hX.isControlProcess_one_add hX_adapt B P

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} (hX_adapt : StronglyAdapted 𝓕 X)
    (hX : HasFiniteVariation X) :
    IsControlProcess B X (fun t ω ↦ ‖B‖ * (1 + variationProcess X ⊥ t ω)) 𝓕 P :=
  hX.isControlProcess_one_add hX_adapt B P

end Examples
