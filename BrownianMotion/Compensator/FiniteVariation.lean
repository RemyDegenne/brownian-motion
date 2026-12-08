/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Doleans
public import BrownianMotion.FiniteVariation.Integral

/-! # Characterization of the compensator of a process with integrable variation

For an adapted real process `A` with finite variation and integrable variation, and a bounded
predictable process `H`, `E[∫_{(⊥, t]} H dA] = E[∫_{(⊥, t]} H dAᵖ]`, where the integrals are the
pathwise Stieltjes integrals `stieltjesIntegral`. We first prove it for increasing `A`, from the
equality of the Doléans measures of `A` and `Aᵖ` on the predictable σ-algebra, then for general `A`
through the decomposition `A - A ⊥ = A⁺ - A⁻` into positive and negative variation processes.

## Main statements

* `ProbabilityTheory.stieltjesMeasureIic_eq_toSignedMeasure`,
  `ProbabilityTheory.stieltjesIntegral_eq_setIntegral_of_monotone`: for a monotone right-continuous
  path, the Stieltjes vector measure and the Stieltjes integral are given by the (positive)
  Stieltjes measure of the path.
* `ProbabilityTheory.integral_doleansMeasureOfMono_of_integrable`: Fubini's theorem for the Doléans
  measure.
* `ProbabilityTheory.HasIntegrableVariation.integral_stieltjesIntegral_compensator_of_monotone`,
  `ProbabilityTheory.HasIntegrableVariation.integral_stieltjesIntegral_compensator`:
  `E[∫_{(⊥, t]} H dA] = E[∫_{(⊥, t]} H dAᵖ]` for every bounded predictable `H`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 15.5.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, 5.21 and 5.22.
-/

@[expose] public section

open MeasureTheory Filter Set Function StieltjesFunction
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

section Pathwise

variable [SecondCountableTopology ι]

/-- For a process `A` with monotone right-continuous paths, the Stieltjes measure of the path of
`A` on `Iic t` is the restriction to `Iic t` of the (positive) Stieltjes measure of the path. -/
lemma stieltjesMeasureIic_eq_toSignedMeasure
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω)) (ω : Ω) (t : ι) :
    stieltjesMeasureIic (A · ω) t
      = ((rightContMono hA_rc hA_mono ω).measure.restrict (Iic t)).toSignedMeasure := by
  set μ := (rightContMono hA_rc hA_mono ω).measure
  have hf := hA_mono ω
  have hf_bv : LocallyBoundedVariationOn (A · ω) univ :=
    (hf.monotoneOn univ).locallyBoundedVariationOn
  refine VectorMeasure.ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [stieltjesMeasureIic_Ioc hf_bv (hA_rc ω) hab,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic, measure_Ioc]
    simp only [rightContMono_apply]
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat, ENNReal.toReal_ofReal (sub_nonneg.2 (hf (le_min hab hat)))]
    · rw [min_eq_right hta, min_eq_right (hta.trans hab), sub_self,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (hf hta)), ENNReal.toReal_zero]
  · rw [stieltjesMeasureIic_botSet hf_bv (hA_rc ω),
      Measure.toSignedMeasure_apply_measurable measurableSet_botSet, measureReal_def,
      Measure.restrict_apply measurableSet_botSet,
      measure_mono_null inter_subset_left (measure_botSet _), ENNReal.toReal_zero]

/-- For a process `A` with monotone right-continuous paths, the Stieltjes integral of a
Banach-valued function against a path of `A` is the integral against the (positive) Stieltjes
measure of the path. -/
lemma stieltjesIntegral_eq_setIntegral_of_monotone {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (v : ι → F) (ω : Ω) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip v (A · ω) t
      = ∫ s in Ioc ⊥ t, v s ∂(rightContMono hA_rc hA_mono ω).measure := by
  rw [stieltjesIntegral, stieltjesMeasureIic_eq_toSignedMeasure hA_rc hA_mono,
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Iic, min_self]

/-- If `f - g = h - h ⊥` for right-continuous functions of locally bounded variation, the
Stieltjes measure of `h` is the difference of the Stieltjes measures of `f` and `g`. -/
lemma stieltjesMeasureIic_eq_sub_of_sub_eq {f g h : ι → ℝ}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hg : LocallyBoundedVariationOn g univ) (hg_rc : IsRightContinuous g)
    (hh : LocallyBoundedVariationOn h univ) (hh_rc : IsRightContinuous h)
    (h_eq : ∀ s, f s - g s = h s - h ⊥) (t : ι) :
    stieltjesMeasureIic h t = stieltjesMeasureIic f t - stieltjesMeasureIic g t := by
  refine VectorMeasure.ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [sub_apply, stieltjesMeasureIic_Ioc hh hh_rc hab,
      stieltjesMeasureIic_Ioc hf hf_rc hab, stieltjesMeasureIic_Ioc hg hg_rc hab]
    have h1 := h_eq (min b t)
    have h2 := h_eq (min a t)
    linarith
  · rw [sub_apply, stieltjesMeasureIic_botSet hh hh_rc,
      stieltjesMeasureIic_botSet hf hf_rc, stieltjesMeasureIic_botSet hg hg_rc, sub_zero]

/-- If `f - g = h - h ⊥` for right-continuous functions of locally bounded variation, the
Stieltjes integral against `h` of a bounded measurable function is the difference of the
Stieltjes integrals against `f` and `g`. -/
lemma stieltjesIntegral_eq_sub_of_sub_eq {f g h : ι → ℝ}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hg : LocallyBoundedVariationOn g univ) (hg_rc : IsRightContinuous g)
    (hh : LocallyBoundedVariationOn h univ) (hh_rc : IsRightContinuous h)
    (h_eq : ∀ s, f s - g s = h s - h ⊥) {v : ι → ℝ} (hv : StronglyMeasurable v) {C : ℝ}
    (hvC : ∀ s, |v s| ≤ C) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip v h t
      = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip v f t
        - stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip v g t := by
  have h_int (k : ι → ℝ) : (stieltjesMeasureIic k t).Integrable v :=
    Integrable.of_bound hv.aestronglyMeasurable C (ae_of_all _ fun s ↦ hvC s)
  rw [stieltjesIntegral, stieltjesMeasureIic_eq_sub_of_sub_eq hf hf_rc hg hg_rc hh hh_rc h_eq,
    VectorMeasure.restrict_sub, VectorMeasure.integral_sub_vectorMeasure (h_int f).restrict
      (h_int g).restrict]
  rfl

end Pathwise

section Doleans

variable [PolishSpace ι] (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hA_mono : ∀ ω, Monotone (A · ω))

/-- The integral of a Banach-valued function with respect to the Doléans measure is the iterated
integral `E[∫ f(s, ω) dA_s(ω)]`. -/
lemma integral_doleansMeasureOfMono_of_integrable [SFinite P] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ι × Ω → F}
    (hf : Integrable f (doleansMeasureOfMono P A hA hA_rc hA_mono)) :
    ∫ p, f p ∂(doleansMeasureOfMono P A hA hA_rc hA_mono)
      = ∫ ω, ∫ s, f (s, ω) ∂(kernelOfRightContAdaptedMono hA hA_rc hA_mono ω) ∂P := by
  have hf_meas := hf.aestronglyMeasurable
  rw [doleansMeasureOfMono,
    integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable] at hf
  rw [doleansMeasureOfMono, integral_map measurable_swap.aemeasurable hf_meas]
  exact Measure.integral_compProd hf

/-- The inner integral `ω ↦ ∫ f(s, ω) dA_s(ω)` of a function which is integrable with respect to
the Doléans measure is integrable. -/
lemma integrable_integral_kernelOfRightContAdaptedMono [SFinite P]
    {f : ι × Ω → ℝ} (hf_meas : StronglyMeasurable f)
    (hf : Integrable f (doleansMeasureOfMono P A hA hA_rc hA_mono)) :
    Integrable (fun ω ↦ ∫ s, f (s, ω) ∂(kernelOfRightContAdaptedMono hA hA_rc hA_mono ω)) P := by
  rw [doleansMeasureOfMono,
    integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable] at hf
  have h := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).1 hf).2
  refine h.mono' ?_ (ae_of_all _ fun ω ↦ norm_integral_le_integral_norm _)
  exact (StronglyMeasurable.integral_kernel_prod_right' (f := fun p : Ω × ι ↦ f (p.2, p.1))
    (hf_meas.comp_measurable measurable_swap)).aestronglyMeasurable

variable [IsFiniteMeasure P] {H : ι → Ω → ℝ} {C : ℝ}

include hA hA_rc hA_mono in
/-- Auxiliary lemma: for a bounded predictable `H`, the expectation of `∫_{(⊥, t]} H dA` is the
integral of `1_{(⊥, t]} H` against the Doléans measure of `A`, if that measure is finite on
`Iic t × Ω`. -/
private lemma integral_stieltjesIntegral_eq_integral_doleansMeasureOfMono
    (hH : StronglyMeasurable (uncurry H)) (hHC : ∀ t ω, |H t ω| ≤ C)
    (t : ι) (hfin : doleansMeasureOfMono P A hA hA_rc hA_mono (Iic t ×ˢ univ) ≠ ∞) :
    Integrable (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t)
      P ∧
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t ∂P
      = ∫ p, (Ioc ⊥ t ×ˢ univ).indicator (uncurry H) p
        ∂(doleansMeasureOfMono P A hA hA_rc hA_mono) := by
  set G : ι × Ω → ℝ := (Ioc ⊥ t ×ˢ univ).indicator (uncurry H) with hG_def
  have hS : MeasurableSet (Ioc ⊥ t ×ˢ (univ : Set Ω)) := measurableSet_Ioc.prod .univ
  have hG_meas : StronglyMeasurable G := hH.indicator hS
  have hG_int : Integrable G (doleansMeasureOfMono P A hA hA_rc hA_mono) := by
    refine IntegrableOn.integrable_indicator ?_ hS
    refine Measure.integrableOn_of_bounded (M := C) ?_ hH.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hHC p.1 p.2)
    exact ne_top_of_le_ne_top hfin
      (measure_mono (prod_mono Ioc_subset_Iic_self subset_rfl))
  have h_eq (ω : Ω) : stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t
      = ∫ s, G (s, ω) ∂(kernelOfRightContAdaptedMono hA hA_rc hA_mono ω) := by
    rw [stieltjesIntegral_eq_setIntegral_of_monotone hA_rc hA_mono,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    ext s
    by_cases hs : s ∈ Ioc ⊥ t <;> simp [hG_def, hs, indicator]
  simp_rw [h_eq]
  exact ⟨integrable_integral_kernelOfRightContAdaptedMono hA hA_rc hA_mono hG_meas hG_int,
    (integral_doleansMeasureOfMono_of_integrable hA hA_rc hA_mono hG_int).symm⟩

end Doleans

section Compensator

variable [PolishSpace ι] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P]
  {H : ι → Ω → ℝ} {C : ℝ}

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- The Doléans measure of a process with integrable variation is finite on `Iic t × Ω`. -/
lemma HasIntegrableVariation.doleansMeasureOfMono_Iic_prod_lt_top
    (hA_iv : HasIntegrableVariation A P)
    (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (t : ι) :
    doleansMeasureOfMono P A hA hA_rc hA_mono (Iic t ×ˢ univ) < ∞ := by
  rw [doleansMeasureOfMono_prod hA hA_rc hA_mono measurableSet_Iic .univ, Measure.restrict_univ]
  simp_rw [kernelOfRightContAdaptedMono_Iic]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hA_iv.2
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [show |A t ω - A ⊥ ω| = dist (A t ω) (A ⊥ ω) from (Real.dist_eq _ _).symm, ← edist_dist]
  exact eVariationOn.edist_le (A · ω) (mem_univ t) (mem_univ ⊥)

omit [𝓕.IsComplete P] in
/-- For a compensator `B` with increasing paths of an increasing process `A` with integrable
variation, `E[∫_{(⊥, t]} H dA] = E[∫_{(⊥, t]} H dB]` for every bounded predictable `H`, and both
integrals are integrable. -/
private lemma integral_stieltjesIntegral_of_isCompensator_of_monotone
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hB : IsCompensator A B 𝓕 P) (hB_mono : ∀ ω, Monotone (B · ω))
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ t ω, |H t ω| ≤ C) (t : ι) :
    Integrable (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω)
        (A · ω) t) P ∧
      Integrable (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω)
        (B · ω) t) P ∧
      ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t ∂P
        = ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (B · ω) t ∂P := by
  have hA_int : HasLocallyIntegrableVariation A 𝓕 P := hA_iv.hasLocallyIntegrableVariation
  have hH' : StronglyMeasurable (uncurry H) := hH.mono 𝓕.predictable_le_prod
  have hG : StronglyMeasurable[𝓕.predictable] ((Ioc ⊥ t ×ˢ univ).indicator (uncurry H)) :=
    hH.indicator (measurableSet_predictable_Ioc_prod ⊥ t MeasurableSet.univ)
  have hfinA := hA_iv.doleansMeasureOfMono_Iic_prod_lt_top hA.adapted hA_rc hA_mono t
  have hfinB : doleansMeasureOfMono P B hB.isStronglyPredictable.stronglyAdapted.adapted
      hB.hasFiniteVariation.isRightContinuous hB_mono (Iic t ×ˢ univ) < ∞ := by
    rwa [← hA_int.doleansMeasureOfMono_compensator hA hA_rc hA_mono hB hB_mono
      (measurableSet_predictable_Iic_prod MeasurableSet.univ)]
  have kA := integral_stieltjesIntegral_eq_integral_doleansMeasureOfMono _ _ _ hH' hHC t hfinA.ne
  have kB := integral_stieltjesIntegral_eq_integral_doleansMeasureOfMono _ _ _ hH' hHC t hfinB.ne
  refine ⟨kA.1, kB.1, ?_⟩
  rw [kA.2, kB.2, integral_trim 𝓕.predictable_le_prod hG, integral_trim 𝓕.predictable_le_prod hG,
    hA_int.trim_doleansMeasureOfMono_compensator hA hA_rc hA_mono hB hB_mono]

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- The pathwise Stieltjes integrals against indistinguishable processes are almost surely
equal. -/
private lemma ae_stieltjesIntegral_congr {B₁ B₂ : ι → Ω → ℝ}
    (h : ∀ᵐ ω ∂P, ∀ t, B₁ t ω = B₂ t ω) (t : ι) :
    (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (B₁ · ω) t)
      =ᵐ[P] fun ω ↦ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (B₂ · ω) t := by
  filter_upwards [h] with ω hω
  rw [show (B₁ · ω) = (B₂ · ω) from funext hω]

/-- **Characterization of the compensator of an increasing process with integrable variation**:
for every bounded predictable `H`, `E[∫_{(⊥, t]} H dA] = E[∫_{(⊥, t]} H dAᵖ]`. -/
theorem HasIntegrableVariation.integral_stieltjesIntegral_compensator_of_monotone
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ t ω, |H t ω| ≤ C) (t : ι) :
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t ∂P
      = ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω)
          (compensator A 𝓕 P · ω) t ∂P := by
  have hA_int : HasLocallyIntegrableVariation A 𝓕 P := hA_iv.hasLocallyIntegrableVariation
  have hA_sub := hA_int.isLocalSubmartingale hA hA_rc hA_mono
  have hA_cadlag (ω : Ω) : IsCadlag (A · ω) :=
    (hasFiniteVariation_of_monotone hA_rc hA_mono).isCadlag ω
  rw [integral_congr_ae
    (ae_stieltjesIntegral_congr (compensator_eq_predictablePart hA_sub hA_cadlag) t)]
  exact (integral_stieltjesIntegral_of_isCompensator_of_monotone hA_iv hA hA_rc hA_mono
    (hA_sub.isCompensator_predictablePart hA_cadlag) (hA_sub.monotone_predictablePart hA_cadlag) hH
    hHC t).2.2

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- A process with monotone right-continuous paths, vanishing at `⊥` and bounded by the variation
process of a process with integrable variation, has integrable variation. -/
lemma HasIntegrableVariation.hasIntegrableVariation_of_le_variationProcess
    (hA : HasIntegrableVariation A P) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_bot : B ⊥ = 0)
    (hBA : ∀ t ω, B t ω ≤ variationProcess A ⊥ t ω) :
    HasIntegrableVariation B P := by
  refine ⟨hasFiniteVariation_of_monotone hB_rc hB_mono, (lintegral_mono fun ω ↦ ?_).trans_lt hA.2⟩
  refine (eVariationOn_univ_le_iSup_enorm_of_monotone (hB_mono ω) (congr_fun hB_bot ω)).trans
    (iSup_le fun t ↦ ?_)
  have h_nonneg : 0 ≤ B t ω := by simpa [congr_fun hB_bot ω] using hB_mono ω (bot_le (a := t))
  rw [Real.eNorm_of_nonneg h_nonneg]
  refine (ENNReal.ofReal_le_ofReal (hBA t ω)).trans ?_
  rw [variationProcess_eq_toReal_eVariationOn_Icc _ bot_le]
  exact ENNReal.ofReal_toReal_le.trans (eVariationOn.mono _ (subset_univ _))

/-- **Characterization of the compensator of a process with integrable variation** (Métivier
15.5, He-Wang-Yan 5.21): for every bounded predictable `H`,
`E[∫_{(⊥, t]} H dA] = E[∫_{(⊥, t]} H dAᵖ]`. -/
theorem HasIntegrableVariation.integral_stieltjesIntegral_compensator
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ t ω, |H t ω| ≤ C) (t : ι) :
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t ∂P
      = ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω)
          (compensator A 𝓕 P · ω) t ∂P := by
  have hA_fv := hA_iv.hasFiniteVariation
  have hA_int : HasLocallyIntegrableVariation A 𝓕 P := hA_iv.hasLocallyIntegrableVariation
  have hH' : StronglyMeasurable (uncurry H) := hH.mono 𝓕.predictable_le_prod
  have hHω (ω : Ω) : StronglyMeasurable (H · ω) := hH'.comp_measurable measurable_prodMk_right
  -- the positive and negative variation processes
  set A₁ := posVariationProcess A with hA₁_def
  set A₂ := negVariationProcess A with hA₂_def
  have hA₁ := hA_fv.stronglyAdapted_posVariationProcess hA
  have hA₂ := hA_fv.stronglyAdapted_negVariationProcess hA
  have hA₁_rc := hA_fv.isRightContinuous_posVariationProcess
  have hA₂_rc := hA_fv.isRightContinuous_negVariationProcess
  have hA₁_mono (ω : Ω) := monotone_posVariationProcess (hA_fv.locallyBoundedVariationOn ω)
  have hA₂_mono (ω : Ω) := monotone_negVariationProcess (hA_fv.locallyBoundedVariationOn ω)
  have hA₁_iv : HasIntegrableVariation A₁ P :=
    hA_iv.hasIntegrableVariation_of_le_variationProcess hA₁_rc hA₁_mono posVariationProcess_bot
      fun t ω ↦ posVariationProcess_le_variationProcess (hA_fv.locallyBoundedVariationOn ω) t
  have hA₂_iv : HasIntegrableVariation A₂ P :=
    hA_iv.hasIntegrableVariation_of_le_variationProcess hA₂_rc hA₂_mono negVariationProcess_bot
      fun t ω ↦ negVariationProcess_le_variationProcess (hA_fv.locallyBoundedVariationOn ω) t
  have hA₁_int : HasLocallyIntegrableVariation A₁ 𝓕 P := hA₁_iv.hasLocallyIntegrableVariation
  have hA₂_int : HasLocallyIntegrableVariation A₂ 𝓕 P := hA₂_iv.hasLocallyIntegrableVariation
  have h_sub (ω : Ω) (s : ι) : A₁ s ω - A₂ s ω = A s ω - A ⊥ ω :=
    congr_fun (congr_fun (posVariationProcess_sub_negVariationProcess A) s) ω
  -- monotone compensators `C₁` and `C₂` of `A₁` and `A₂`, and the compensator `C₁ - C₂` of `A`
  have hA₁_sub := hA₁_int.isLocalSubmartingale hA₁ hA₁_rc hA₁_mono
  have hA₂_sub := hA₂_int.isLocalSubmartingale hA₂ hA₂_rc hA₂_mono
  have hA₁_cadlag (ω : Ω) : IsCadlag (A₁ · ω) :=
    (hasFiniteVariation_of_monotone hA₁_rc hA₁_mono).isCadlag ω
  have hA₂_cadlag (ω : Ω) : IsCadlag (A₂ · ω) :=
    (hasFiniteVariation_of_monotone hA₂_rc hA₂_mono).isCadlag ω
  obtain ⟨C₁, hC₁, hC₁_mono⟩ : ∃ C₁, IsCompensator A₁ C₁ 𝓕 P ∧ ∀ ω, Monotone (C₁ · ω) :=
    ⟨_, hA₁_sub.isCompensator_predictablePart hA₁_cadlag,
      hA₁_sub.monotone_predictablePart hA₁_cadlag⟩
  obtain ⟨C₂, hC₂, hC₂_mono⟩ : ∃ C₂, IsCompensator A₂ C₂ 𝓕 P ∧ ∀ ω, Monotone (C₂ · ω) :=
    ⟨_, hA₂_sub.isCompensator_predictablePart hA₂_cadlag,
      hA₂_sub.monotone_predictablePart hA₂_cadlag⟩
  have hC : ∀ᵐ ω ∂P, ∀ t, compensator A 𝓕 P t ω = C₁ t ω - C₂ t ω := by
    refine IsCompensator.compensator_ae_eq (C := C₁ - C₂)
      ⟨hC₁.isStronglyPredictable.sub hC₂.isStronglyPredictable,
      hC₁.hasFiniteVariation.sub hC₂.hasFiniteVariation,
      hC₁.hasLocallyIntegrableVariation.sub hC₂.hasLocallyIntegrableVariation
        hC₁.isStronglyPredictable.stronglyAdapted hC₁.hasFiniteVariation.isRightContinuous,
      by rw [Pi.sub_apply, hC₁.bot_eq_zero, hC₂.bot_eq_zero, sub_zero], ?_⟩
    have h_eq : A - (C₁ - C₂) = (A₁ - C₁) - (A₂ - C₂) + fun _ ↦ A ⊥ := by
      ext s ω
      have := h_sub ω s
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
    rw [h_eq]
    exact (hC₁.isLocalMartingale_sub.sub hC₂.isLocalMartingale_sub).add
      (isLocalMartingale_const_of_stronglyMeasurable (hA ⊥))
  -- pathwise decompositions of the integrals
  have hSI_A (ω : Ω) :
      stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t
        = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A₁ · ω) t
          - stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A₂ · ω) t :=
    stieltjesIntegral_eq_sub_of_sub_eq (hA₁_iv.1.locallyBoundedVariationOn ω) (hA₁_rc ω)
      (hA₂_iv.1.locallyBoundedVariationOn ω) (hA₂_rc ω) (hA_fv.locallyBoundedVariationOn ω)
      (hA_fv.isRightContinuous ω) (h_sub ω) (hHω ω) (fun s ↦ hHC s ω) t
  have hSI_C : ∀ᵐ ω ∂P,
      stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω)
          (compensator A 𝓕 P · ω) t
        = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (C₁ · ω) t
          - stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (C₂ · ω) t := by
    filter_upwards [hC] with ω hω
    refine stieltjesIntegral_eq_sub_of_sub_eq
      ((hC₁_mono ω).monotoneOn univ).locallyBoundedVariationOn
      (hC₁.hasFiniteVariation.isRightContinuous ω)
      ((hC₂_mono ω).monotoneOn univ).locallyBoundedVariationOn
      (hC₂.hasFiniteVariation.isRightContinuous ω)
      (hasFiniteVariation_compensator.locallyBoundedVariationOn ω)
      (hasFiniteVariation_compensator.isRightContinuous ω) (fun s ↦ ?_) (hHω ω)
      (fun s ↦ hHC s ω) t
    rw [hω s, compensator_bot_apply]
    ring
  obtain ⟨k₁A, k₁C, k₁⟩ := integral_stieltjesIntegral_of_isCompensator_of_monotone hA₁_iv hA₁
    hA₁_rc hA₁_mono hC₁ hC₁_mono hH hHC t
  obtain ⟨k₂A, k₂C, k₂⟩ := integral_stieltjesIntegral_of_isCompensator_of_monotone hA₂_iv hA₂
    hA₂_rc hA₂_mono hC₂ hC₂_mono hH hHC t
  simp_rw [hSI_A]
  rw [integral_congr_ae hSI_C, integral_sub k₁A k₂A, integral_sub k₁C k₂C, k₁, k₂]

end Compensator

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A H : ℕ → Ω → ℝ} {C : ℝ}
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ t ω, |H t ω| ≤ C) (t : ℕ) :
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t ∂P
      = ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω)
          (compensator A 𝓕 P · ω) t ∂P :=
  hA_iv.integral_stieltjesIntegral_compensator hA hH hHC t

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A H : ℝ≥0 → Ω → ℝ}
    {C : ℝ} (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hH : IsStronglyPredictable 𝓕 H) (hHC : ∀ t ω, |H t ω| ≤ C) (t : ℝ≥0) :
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω) (A · ω) t ∂P
      = ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (H · ω)
          (compensator A 𝓕 P · ω) t ∂P :=
  hA_iv.integral_stieltjesIntegral_compensator hA hH hHC t

end Examples
