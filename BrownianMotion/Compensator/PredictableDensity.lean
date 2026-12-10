/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Doleans
public import BrownianMotion.Compensator.FiniteVariation
public import BrownianMotion.Compensator.PredictableLocallyIntegrable
public import BrownianMotion.Integral.ControlFiniteVariation
public import BrownianMotion.Integral.ControlProcess
public import BrownianMotion.Semimartingale.Special
public import BrownianMotion.SquareIntegrable.DoobMeyerLocalUnique

/-! # Predictable density of a predictable process with finite variation

Let `A` be a real predictable process with finite variation and let `|A|` be its variation process.
There is a predictable process `h` with `|h| ≤ 1` such that `A - A_⊥ = ∫ h d|A|` up to
indistinguishability (Jacod-Shiryaev I.3.13). The density of the positive variation `A⁺` with
respect to `|A|` is the Radon-Nikodym derivative of the Doléans measures on the predictable
σ-algebra, on which the Doléans measure of `|A|` is σ-finite; the processes `A⁺` and `∫ h⁺ d|A|`
are then two predictable increasing processes with the same Doléans measure on predictable sets,
hence indistinguishable.

## Main statements

* `ProbabilityTheory.doleansMeasureOfMono_le_of_monotone_sub`: comparison of Doléans measures.
* `ProbabilityTheory.HasLocallyIntegrableVariation.sigmaFinite_trim_doleansMeasureOfMono`: the
  Doléans measure of a process with locally integrable variation is σ-finite on the predictable
  σ-algebra.
* `ProbabilityTheory.stieltjesMeasureOfMono_stieltjesIntegralProcess`,
  `ProbabilityTheory.doleansMeasureOfMono_stieltjesIntegralProcess`: the Stieltjes and Doléans
  measures of `∫ h dR` are those of `R` with density `h`.
* `ProbabilityTheory.IsStronglyPredictable.exists_posVariationProcess_eq`: the positive variation of
  a predictable process `A` with finite variation is `∫ h d|A|` for a predictable `h ∈ [0, 1]`.
* `ProbabilityTheory.IsStronglyPredictable.exists_stieltjesIntegralProcess_eq_variationProcess`:
  **predictable sign**: there is a predictable `K` with `|K| ≤ 1` and `∫ K dA = |A|`.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, I.3.13.
-/

@[expose] public section

open MeasureTheory Filter Set Function StieltjesFunction
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A R C : ι → Ω → ℝ}

/-- **Comparison of Doléans measures**: if `C - A` has nondecreasing paths, then the Doléans
measure of `A` is at most that of `C`. -/
lemma doleansMeasureOfMono_le_of_monotone_sub [SFinite P] (hA : Adapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hC : Adapted 𝓕 C) (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_mono : ∀ ω, Monotone (C · ω))
    (h_mono : ∀ ω, Monotone (fun t ↦ C t ω - A t ω)) :
    doleansMeasureOfMono P A hA hA_rc hA_mono ≤ doleansMeasureOfMono P C hC hC_rc hC_mono := by
  refine Measure.le_iff.2 fun S hS ↦ ?_
  have h_ind : Measurable (S.indicator (1 : ι × Ω → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_doleansMeasureOfMono _ _ _ h_ind, lintegral_doleansMeasureOfMono _ _ _ h_ind]
  refine lintegral_mono fun ω ↦ lintegral_mono' ?_ le_rfl
  rw [kernelOfRightContAdaptedMono_apply, kernelOfRightContAdaptedMono_apply,
    measure_rightContMono, measure_rightContMono]
  have h_eq : (C · ω) = fun t ↦ A t ω + (C t ω - A t ω) := funext fun t ↦ by ring
  rw [h_eq, stieltjesMeasureOfMono_add (hA_mono ω) (hA_rc ω) (h_mono ω)
    ((hC_rc ω).sub (hA_rc ω))]
  exact Measure.le_add_right le_rfl

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

omit [𝓕.IsRightContinuous] in
/-- The Doléans measure of an adapted process `R` with nondecreasing right-continuous paths,
vanishing at `⊥`, with locally integrable variation, is σ-finite on the predictable σ-algebra. -/
lemma HasLocallyIntegrableVariation.sigmaFinite_trim_doleansMeasureOfMono
    (hR_liv : HasLocallyIntegrableVariation R 𝓕 P) (hR : Adapted 𝓕 R)
    (hR_rc : ∀ ω, IsRightContinuous (R · ω)) (hR_mono : ∀ ω, Monotone (R · ω))
    (hR_bot : ∀ ω, R ⊥ ω = 0) :
    SigmaFinite ((doleansMeasureOfMono P R hR hR_rc hR_mono).trim 𝓕.predictable_le_prod) := by
  obtain ⟨τ, hτ, hτR⟩ := hR_liv
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτR
  set ν := doleansMeasureOfMono P R hR hR_rc hR_mono with hν_def
  -- the null set on which `τ` does not tend to `⊤`
  obtain ⟨N₀, hN₀_sub, -, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hτ.tendsto_top)
  have hN₀_bot : MeasurableSet[𝓕 ⊥] N₀ := Filtration.IsComplete.measurableSet_of_null hN₀ ⊥
  have hJ (j : ℕ) : MeasurableSet[𝓕.predictable] {p : ι × Ω | (p.1 : WithTop ι) ≤ τ j p.2} :=
    (hτ.isStoppingTime j).measurableSet_predictable_setOf_le
  -- the stochastic intervals `[[⊥, τ j]]` have finite measure
  have hJ_fin (j : ℕ) : ν {p : ι × Ω | (p.1 : WithTop ι) ≤ τ j p.2} < ∞ := by
    have hJ_meas : MeasurableSet {p : ι × Ω | (p.1 : WithTop ι) ≤ τ j p.2} :=
      𝓕.predictable_le_prod _ (hJ j)
    rw [← lintegral_indicator_one hJ_meas,
      lintegral_doleansMeasureOfMono _ _ _ (measurable_one.indicator hJ_meas)]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (hτR j).2
    rw [kernelOfRightContAdaptedMono_apply, measure_rightContMono]
    change ∫⁻ s, {s : ι | (s : WithTop ι) ≤ τ j ω}.indicator 1 s ∂_ ≤ _
    rw [lintegral_indicator (measurableSet_le WithTop.measurable_coe measurable_const)]
    refine setLIntegral_le_eVariationOn fun t ht ↦ ?_
    rw [Pi.one_def, setLIntegral_const, one_mul, stieltjesMeasureOfMono_Ioc (hR_mono ω) (hR_rc ω),
      hR_bot, sub_zero, stopIndicator_apply]
    split_ifs with h_pos
    · rw [min_eq_left ht, WithTop.untopA_coe]
    · have ht_bot : t = ⊥ := by
        have h_bot : τ j ω = ⊥ := not_bot_lt_iff.1 h_pos
        rw [h_bot] at ht
        simpa using ht
      simp [ht_bot, hR_bot]
  have hN_null : ν (univ ×ˢ N₀) = 0 := by
    rw [hν_def, doleansMeasureOfMono_prod hR hR_rc hR_mono MeasurableSet.univ (𝓕.le ⊥ _ hN₀_bot)]
    exact setLIntegral_measure_zero _ _ hN₀
  set S : ℕ → Set (ι × Ω) := fun k ↦ (⋃ j ∈ Finset.range (k + 1),
    {p : ι × Ω | (p.1 : WithTop ι) ≤ τ j p.2}) ∪ univ ×ˢ N₀ with hS_def
  have hS_meas (k : ℕ) : MeasurableSet[𝓕.predictable] (S k) :=
    (Finset.measurableSet_biUnion _ fun j _ ↦ hJ j).union
      (measurableSet_predictable_univ_prod hN₀_bot)
  refine ⟨⟨⟨S, fun _ ↦ mem_univ _, fun k ↦ ?_, ?_⟩⟩⟩
  · rw [trim_measurableSet_eq _ (hS_meas k)]
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, by simp [hN_null]⟩)
    exact (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ ↦ hJ_fin j)
  · refine eq_univ_of_forall fun ⟨t, ω⟩ ↦ ?_
    simp only [hS_def, mem_iUnion, mem_union, mem_prod, mem_univ, true_and, Finset.mem_range]
    by_cases hω : ω ∈ N₀
    · exact ⟨0, Or.inr hω⟩
    · have h_tend : Tendsto (τ · ω) atTop (𝓝 ⊤) := not_not.1 fun h ↦ hω (hN₀_sub h)
      obtain ⟨j, hj⟩ := (h_tend.eventually_const_lt (WithTop.coe_lt_top t)).exists
      exact ⟨j, Or.inl ⟨j, lt_add_one j, hj.le⟩⟩

/-- For a nonnegative bounded measurable integrand `h`, `ofReal (∫_{(⊥, t]} h dR)` is the lower
integral of `h` against `dR` on `(⊥, t]`. -/
lemma ofReal_stieltjesIntegralProcess_eq_setLIntegral (hR_rc : ∀ ω, IsRightContinuous (R · ω))
    (hR_mono : ∀ ω, Monotone (R · ω)) {h : ι → Ω → ℝ} (hh : ∀ ω, Measurable (h · ω))
    (hh_nonneg : ∀ t ω, 0 ≤ h t ω) {c : ℝ} (hh_le : ∀ t ω, h t ω ≤ c) (t : ι) (ω : Ω) :
    ENNReal.ofReal (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R t ω)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (h s ω) ∂(stieltjesMeasureOfMono (R · ω)) := by
  have : IsFiniteMeasure ((stieltjesMeasureOfMono (R · ω)).restrict (Ioc ⊥ t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have h_int : IntegrableOn (h · ω) (Ioc ⊥ t) (stieltjesMeasureOfMono (R · ω)) := by
    refine Integrable.of_bound (hh ω).aestronglyMeasurable c (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hh_nonneg s ω)]
    exact hh_le s ω
  rw [stieltjesIntegralProcess_apply, stieltjesIntegral_eq_setIntegral_of_monotone hR_rc hR_mono,
    measure_rightContMono,
    ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun s ↦ hh_nonneg s ω)]

/-- The Stieltjes integral of a nonnegative process against a process with nondecreasing paths is
nonnegative. -/
lemma stieltjesIntegralProcess_lsmul_flip_nonneg (hR_rc : ∀ ω, IsRightContinuous (R · ω))
    (hR_mono : ∀ ω, Monotone (R · ω)) {h : ι → Ω → ℝ} (hh_nonneg : ∀ t ω, 0 ≤ h t ω) (t : ι)
    (ω : Ω) : 0 ≤ stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R t ω := by
  rw [stieltjesIntegralProcess_apply, stieltjesIntegral_eq_setIntegral_of_monotone hR_rc hR_mono]
  exact integral_nonneg fun s ↦ hh_nonneg s ω

/-- For a measurable integrand `h` with `0 ≤ h ≤ 1` integrable against `dR`, the Stieltjes
measure of a path of `∫_{(⊥, ·]} h dR` is the Stieltjes measure of the path of `R` with density
`h`. -/
lemma stieltjesMeasureOfMono_stieltjesIntegralProcess (hR_fv : HasFiniteVariation R)
    (hR_mono : ∀ ω, Monotone (R · ω)) {h : ι → Ω → ℝ} (hh : ∀ ω, Measurable (h · ω))
    (hh_nonneg : ∀ t ω, 0 ≤ h t ω) (hh_le : ∀ t ω, h t ω ≤ 1) (hhR : StieltjesIntegrable h R)
    (ω : Ω) :
    stieltjesMeasureOfMono (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R · ω)
      = (stieltjesMeasureOfMono (R · ω)).withDensity (fun s ↦ ENNReal.ofReal (h s ω)) := by
  have hR_rc := hR_fv.isRightContinuous
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R with hC_def
  have hC_eq (t : ι) : ENNReal.ofReal (C t ω)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (h s ω) ∂(stieltjesMeasureOfMono (R · ω)) :=
    ofReal_stieltjesIntegralProcess_eq_setLIntegral hR_rc hR_mono hh hh_nonneg hh_le t ω
  have hC_nonneg (t : ι) : 0 ≤ C t ω :=
    stieltjesIntegralProcess_lsmul_flip_nonneg hR_rc hR_mono hh_nonneg t ω
  have hC_mono : Monotone (C · ω) := monotone_of_ofReal_eq_setLIntegral_Ioc hC_eq hC_nonneg
  have hC_rc : IsRightContinuous (C · ω) :=
    (isCadlag_stieltjesIntegralProcess hR_fv hhR ω).isRightContinuous
  rw [stieltjesMeasureOfMono_eq hC_mono hC_rc]
  refine (StieltjesFunction.eq_measure_of_measure_Ioc _ (fun a b hab ↦ ?_) ?_).symm
  · rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_sub_eq_setLIntegral_Ioc hC_eq hC_nonneg hab.le]
    rfl
  · exact withDensity_absolutelyContinuous _ _ stieltjesMeasureOfMono_botSet

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The Doléans measure of `∫ h dR`, for a measurable integrand `h` with `0 ≤ h ≤ 1` integrable
against `dR`, is the Doléans measure of `R` with density `h`. -/
lemma doleansMeasureOfMono_stieltjesIntegralProcess (hR : Adapted 𝓕 R)
    (hR_fv : HasFiniteVariation R) (hR_mono : ∀ ω, Monotone (R · ω)) {h : ι → Ω → ℝ}
    (hh : Measurable (uncurry h)) (hh_nonneg : ∀ t ω, 0 ≤ h t ω) (hh_le : ∀ t ω, h t ω ≤ 1)
    (hhR : StieltjesIntegrable h R)
    (hC : Adapted 𝓕 (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R))
    (hC_rc : ∀ ω, IsRightContinuous
      (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R · ω))
    (hC_mono : ∀ ω, Monotone
      (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R · ω))
    {S : Set (ι × Ω)} (hS : MeasurableSet S) :
    doleansMeasureOfMono P (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R)
        hC hC_rc hC_mono S
      = ∫⁻ p in S, ENNReal.ofReal (h p.1 p.2)
        ∂(doleansMeasureOfMono P R hR hR_fv.isRightContinuous hR_mono) := by
  have hh_meas : Measurable fun p : ι × Ω ↦ ENNReal.ofReal (h p.1 p.2) := hh.ennreal_ofReal
  have hh_path (ω : Ω) : Measurable (h · ω) := hh.comp measurable_prodMk_right
  rw [← lintegral_indicator_one hS,
    lintegral_doleansMeasureOfMono _ _ _ (measurable_one.indicator hS), ← lintegral_indicator hS,
    lintegral_doleansMeasureOfMono _ _ _ (hh_meas.indicator hS)]
  refine lintegral_congr fun ω ↦ ?_
  rw [kernelOfRightContAdaptedMono_apply, kernelOfRightContAdaptedMono_apply,
    measure_rightContMono, measure_rightContMono,
    stieltjesMeasureOfMono_stieltjesIntegralProcess hR_fv hR_mono hh_path hh_nonneg hh_le hhR ω,
    lintegral_withDensity_eq_lintegral_mul _ (hh_path ω).ennreal_ofReal
      (g := fun s ↦ S.indicator 1 (s, ω))
      ((measurable_one.indicator hS).comp measurable_prodMk_right)]
  congr with s
  by_cases hs : (s, ω) ∈ S <;> simp [hs]

/-- **Density of the positive variation**: for a real predictable process `A` with finite
variation, there is a predictable process `h` with values in `[0, 1]` such that the positive
variation `A⁺ = (|A| + A - A_⊥) / 2` is indistinguishable from `∫ h d|A|`. The process `h` is the
Radon-Nikodym derivative of the Doléans measure of `A⁺` with respect to that of `|A|` on the
predictable σ-algebra. -/
theorem IsStronglyPredictable.exists_posVariationProcess_eq (hA : IsStronglyPredictable 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    ∃ h : ι → Ω → ℝ, IsStronglyPredictable 𝓕 h ∧ (∀ t ω, 0 ≤ h t ω) ∧ (∀ t ω, h t ω ≤ 1) ∧
      ∀ᵐ ω ∂P, ∀ t, posVariationProcess A t ω = stieltjesIntegralProcess
        (ContinuousLinearMap.lsmul ℝ ℝ).flip h (variationProcess A ⊥) t ω := by
  -- the variation `R` and the positive variation `A⁺`
  set R := variationProcess A ⊥ with hR_def
  have hR_fv : HasFiniteVariation R := hA_fv.hasFiniteVariation_variationProcess
  have hR_pred : IsStronglyPredictable 𝓕 R := hA_fv.isStronglyPredictable_variationProcess hA
  have hR_mono : ∀ ω, Monotone (R · ω) := hA_fv.monotone_variationProcess
  have hR_rc := hR_fv.isRightContinuous
  have hR_bot (ω : Ω) : R ⊥ ω = 0 := variationProcess_self _ _ _
  have hR_liv : HasLocallyIntegrableVariation R 𝓕 P :=
    ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation hR_pred hR_fv
  set Ap := posVariationProcess A with hAp_def
  have hAp_pred : IsStronglyPredictable 𝓕 Ap := hA_fv.isStronglyPredictable_posVariationProcess hA
  have hAp_mono (ω : Ω) : Monotone (Ap · ω) :=
    monotone_posVariationProcess (hA_fv.locallyBoundedVariationOn ω)
  have hAp_rc := hA_fv.isRightContinuous_posVariationProcess
  have hAp_fv : HasFiniteVariation Ap := hasFiniteVariation_of_monotone hAp_rc hAp_mono
  -- the Doléans measures of `R` and `A⁺`, and the Radon-Nikodym derivative on predictable sets
  set νR := doleansMeasureOfMono P R hR_pred.stronglyAdapted.adapted hR_rc hR_mono
  set νp := doleansMeasureOfMono P Ap hAp_pred.stronglyAdapted.adapted hAp_rc hAp_mono
   
  have h_le : νp ≤ νR := doleansMeasureOfMono_le_of_monotone_sub _ _ _ _ _ _ fun ω ↦ by
    have h_eq : (fun t ↦ R t ω - Ap t ω) = (negVariationProcess A · ω) := funext fun t ↦ by
      simp only [hR_def, hAp_def, posVariationProcess, negVariationProcess]
      ring
    rw [h_eq]
    exact monotone_negVariationProcess (hA_fv.locallyBoundedVariationOn ω)
  have hσR := hR_liv.sigmaFinite_trim_doleansMeasureOfMono hR_pred.stronglyAdapted.adapted hR_rc
    hR_mono hR_bot
  have h_le_trim : νp.trim 𝓕.predictable_le_prod ≤ νR.trim 𝓕.predictable_le_prod :=
    Measure.le_iff.2 fun S hS ↦ by
      rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS]
      exact h_le S
  have hσp : SigmaFinite (νp.trim 𝓕.predictable_le_prod) := Measure.sigmaFinite_of_le _ h_le_trim
  set g := (νp.trim 𝓕.predictable_le_prod).rnDeriv (νR.trim 𝓕.predictable_le_prod)
  have hg_meas : Measurable[𝓕.predictable] g := Measure.measurable_rnDeriv _ _
  have hg_le : g ≤ᵐ[νR.trim 𝓕.predictable_le_prod] 1 := Measure.rnDeriv_le_one_of_le h_le_trim
  -- the density `h = min g 1`
  set h : ι → Ω → ℝ := fun t ω ↦ (min (g (t, ω)) 1).toReal with hh_def
  have hh_meas : Measurable[𝓕.predictable] (uncurry h) :=
    (hg_meas.min measurable_const).ennreal_toReal
  have hh_pred : IsStronglyPredictable 𝓕 h := hh_meas.stronglyMeasurable
  have hh_nonneg (t : ι) (ω : Ω) : 0 ≤ h t ω := ENNReal.toReal_nonneg
  have hh_le (t : ι) (ω : Ω) : h t ω ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  have hh_ofReal (p : ι × Ω) : ENNReal.ofReal (h p.1 p.2) = min (g p) 1 :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  -- the process `C = ∫ h dR`
  have hhR : StieltjesIntegrable h R := hh_pred.isStronglyProgressive.stieltjesIntegrable hR_fv
    fun ω t ↦ ⟨1, fun s _ ↦ by rw [Real.norm_of_nonneg (hh_nonneg s ω)]; exact hh_le s ω⟩
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R with hC_def
  have hh_path (ω : Ω) : Measurable (h · ω) :=
    (hh_meas.mono 𝓕.predictable_le_prod le_rfl).comp measurable_prodMk_right
  have hC_pred : IsStronglyPredictable 𝓕 C :=
    hR_fv.isStronglyPredictable_stieltjesIntegralProcess hR_pred hh_pred hhR
  have hC_fv : HasFiniteVariation C := hasFiniteVariation_stieltjesIntegralProcess hR_fv hhR
  have hC_mono (ω : Ω) : Monotone (C · ω) := monotone_of_ofReal_eq_setLIntegral_Ioc
    (fun t ↦ ofReal_stieltjesIntegralProcess_eq_setLIntegral hR_rc hR_mono hh_path hh_nonneg
      hh_le t ω)
    (fun t ↦ stieltjesIntegralProcess_lsmul_flip_nonneg hR_rc hR_mono hh_nonneg t ω)
  have hC_rc := hC_fv.isRightContinuous
  have hC_bot : C ⊥ = 0 := by
    ext ω
    simp [hC_def]
  -- the Doléans measures of `A⁺` and `C` agree on predictable sets
  have h_eq (S : Set (ι × Ω)) (hS : MeasurableSet[𝓕.predictable] S) :
      νp S = doleansMeasureOfMono P C hC_pred.stronglyAdapted.adapted hC_rc hC_mono S := by
    rw [doleansMeasureOfMono_stieltjesIntegralProcess hR_pred.stronglyAdapted.adapted hR_fv hR_mono
      (hh_meas.mono 𝓕.predictable_le_prod le_rfl) hh_nonneg hh_le hhR _ _ _
      (𝓕.predictable_le_prod _ hS)]
    have h_ac : νp.trim 𝓕.predictable_le_prod ≪ νR.trim 𝓕.predictable_le_prod :=
      Measure.absolutelyContinuous_of_le h_le_trim
    calc νp S = νp.trim 𝓕.predictable_le_prod S := (trim_measurableSet_eq _ hS).symm
      _ = ∫⁻ p in S, g p ∂(νR.trim 𝓕.predictable_le_prod) :=
          (Measure.setLIntegral_rnDeriv h_ac S).symm
      _ = ∫⁻ p in S, ENNReal.ofReal (h p.1 p.2) ∂(νR.trim 𝓕.predictable_le_prod) := by
          refine setLIntegral_congr_fun_ae hS ?_
          filter_upwards [hg_le] with p hp _
          rw [hh_ofReal, min_eq_left (show g p ≤ 1 from hp)]
      _ = ∫⁻ p in S, ENNReal.ofReal (h p.1 p.2) ∂νR := by
          rw [restrict_trim _ _ hS, lintegral_trim _
            (f := fun p : ι × Ω ↦ ENNReal.ofReal (h p.1 p.2)) hh_meas.ennreal_ofReal]
  -- hence `A⁺ - C` is a local martingale, and `A⁺ = C`
  have hAp_sup : HasLocallyIntegrableSup Ap 𝓕 P :=
    (ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation (P := P) hAp_pred
      hAp_fv).hasLocallyIntegrableSup hAp_pred.stronglyAdapted hAp_rc posVariationProcess_bot
  have hC_sup : HasLocallyIntegrableSup C 𝓕 P :=
    (ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation (P := P) hC_pred
      hC_fv).hasLocallyIntegrableSup hC_pred.stronglyAdapted hC_rc hC_bot
  have h_loc := isLocalMartingale_sub_of_doleansMeasureOfMono_eq _ _ _ _ _ _ hAp_sup hC_sup h_eq
  refine ⟨h, hh_pred, hh_nonneg, hh_le, ?_⟩
  exact indistinguishable_of_isLocalMartingale_sub hAp_pred hAp_rc hAp_mono hAp_sup hC_pred
    hC_rc hC_mono hC_sup (ae_of_all _ fun ω ↦ by simp [hAp_def, posVariationProcess_bot])
    h_loc

/-- **Predictable sign of a predictable process with finite variation** (Jacod-Shiryaev I.3.13):
for a real predictable process `A` with finite variation vanishing at `⊥`, there is a predictable
process `K` with `|K| ≤ 1` such that `∫ K dA = |A|` up to indistinguishability.

With the density `g` of `IsStronglyPredictable.exists_posVariationProcess_eq`, `A = ∫ h d|A|` for
`h = 2 g - 1`, and `K` is the sign of `h`. Then `∫ K dA = ∫ |h| d|A| ≤ |A|`, and the variation of
`A = ∫ h d|A|` is at most `∫ |h| d|A|`, so that `∫ |h| d|A| = |A|`. -/
theorem IsStronglyPredictable.exists_stieltjesIntegralProcess_eq_variationProcess
    (hA : IsStronglyPredictable 𝓕 A) (hA_fv : HasFiniteVariation A) (hA_bot : ∀ ω, A ⊥ ω = 0) :
    ∃ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K ∧ (∀ t ω, |K t ω| ≤ 1) ∧
      ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip K A t ω
        = variationProcess A ⊥ t ω := by
  obtain ⟨g, hg, hg_nonneg, hg_le, hg_eq⟩ :=
    ProbabilityTheory.IsStronglyPredictable.exists_posVariationProcess_eq (P := P) hA hA_fv
  set R := variationProcess A ⊥ with hR_def
  have hR_fv : HasFiniteVariation R := hA_fv.hasFiniteVariation_variationProcess
  have hR_mono : ∀ ω, Monotone (R · ω) := hA_fv.monotone_variationProcess
  have hR_rc := hR_fv.isRightContinuous
  have hR_bot (ω : Ω) : R ⊥ ω = 0 := variationProcess_self _ _ _
  -- the density `h = 2 g - 1` of `A` with respect to `|A|`, and its sign `K`
  set h : ι → Ω → ℝ := fun t ω ↦ 2 * g t ω - 1 with hh_def
  set K : ι → Ω → ℝ := fun t ω ↦ if 1 / 2 ≤ g t ω then 1 else -1 with hK_def
  have hg_meas : Measurable (uncurry g) := hg.measurable.mono 𝓕.predictable_le_prod le_rfl
  have hK_pred : IsStronglyPredictable 𝓕 K :=
    (Measurable.ite (measurableSet_le measurable_const hg.measurable) measurable_const
      measurable_const).stronglyMeasurable
  have hK_abs (t : ι) (ω : Ω) : |K t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hKh (t : ι) (ω : Ω) : K t ω * h t ω = |h t ω| := by
    simp only [hK_def, hh_def]
    split_ifs with h1
    · rw [one_mul, abs_of_nonneg (by linarith)]
    · rw [abs_of_neg (by linarith)]
      ring
  have hh_abs (t : ι) (ω : Ω) : |h t ω| ≤ 1 :=
    abs_le.2 ⟨by linarith [hg_nonneg t ω], by linarith [hg_le t ω]⟩
  refine ⟨K, hK_pred, hK_abs, ?_⟩
  filter_upwards [hg_eq] with ω hω t
  -- objects along the path of `ω`
  have hr : LocallyBoundedVariationOn (R · ω) univ := hR_fv.locallyBoundedVariationOn ω
  have hr_rc : IsRightContinuous (R · ω) := hR_rc ω
  have h_int {v : ι → ℝ} (hv : Measurable v) {c : ℝ} (hv1 : ∀ s, |v s| ≤ c) (s : ι) :
      (stieltjesMeasureIic (R · ω) s).Integrable v :=
    (integrable_const c).mono' hv.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hv1 x))
  have hg_path : Measurable (g · ω) := hg_meas.comp measurable_prodMk_right
  have hg1 (s : ι) : |g s ω| ≤ 1 := abs_le.2 ⟨by linarith [hg_nonneg s ω], hg_le s ω⟩
  have hh_path : Measurable (h · ω) := (hg_path.const_mul 2).sub_const 1
  -- `A = ∫ h d|A|` along the path
  have hA_eq :
      (A · ω) = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (h · ω) (R · ω) := by
    funext s
    have h1 : A s ω = 2 * posVariationProcess A s ω - R s ω := by
      simp only [posVariationProcess, hR_def, hA_bot]
      ring
    have h2 : (h · ω) = (2 : ℝ) • (g · ω) - fun _ ↦ (1 : ℝ) := by
      funext x
      simp [hh_def]
    rw [h1, hω s, stieltjesIntegralProcess_apply, h2,
      stieltjesIntegral_sub (h_int (v := (2 : ℝ) • (g · ω)) (hg_path.const_smul 2) (c := 2)
        (fun x ↦ by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_two]
          linarith [hg1 x]) s)
        (h_int (v := fun _ ↦ (1 : ℝ)) measurable_const (c := 1) (fun _ ↦ by simp) s),
      stieltjesIntegral_smul, stieltjesIntegral_const hr hr_rc]
    simp [hR_bot]
  -- `∫ K dA = ∫ |h| d|A|` along the path
  have hB (x y z : ℝ) : (ContinuousLinearMap.lsmul ℝ ℝ).flip x
      ((ContinuousLinearMap.lsmul ℝ ℝ).flip y z)
      = (ContinuousLinearMap.lsmul ℝ ℝ).flip (ContinuousLinearMap.lsmul ℝ ℝ x y) z := by
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    ring
  have hK_path : Measurable (K · ω) :=
    (Measurable.ite (measurableSet_le measurable_const hg_path) measurable_const measurable_const)
  have hKA : stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (K · ω) (A · ω) t
      = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun s ↦ |h s ω|) (R · ω) t := by
    rw [hA_eq, stieltjesIntegral_assoc (B₃ := ContinuousLinearMap.lsmul ℝ ℝ) hB hr hr_rc
      (h_int hh_path (fun s ↦ hh_abs s ω)) hK_path.aestronglyMeasurable
      ((integrable_const (1 : ℝ)).mono' (hK_path.norm.mul hh_path.norm).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul,
            hKh, abs_abs]
          exact hh_abs x ω))]
    congr 1
    funext s
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hKh]
  -- `∫ |h| d|A| = |A|` along the path
  set μ := stieltjesMeasureOfMono (R · ω) with hμ_def
  have habs_path (ω' : Ω) : Measurable fun s ↦ |h s ω'| :=
    continuous_abs.measurable.comp ((((hg_meas.comp measurable_prodMk_right).const_mul 2).sub_const
      1 : Measurable fun s ↦ 2 * g s ω' - 1))
  have h_ofReal : ENNReal.ofReal
      (stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun s ↦ |h s ω|) (R · ω) t)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal |h s ω| ∂μ := by
    have := ofReal_stieltjesIntegralProcess_eq_setLIntegral (h := fun t ω ↦ |h t ω|) hR_rc hR_mono
      habs_path (fun _ _ ↦ abs_nonneg _) hh_abs t ω
    rwa [stieltjesIntegralProcess_apply] at this
  have h_nonneg : 0 ≤ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun s ↦ |h s ω|)
      (R · ω) t := by
    have := stieltjesIntegralProcess_lsmul_flip_nonneg (h := fun t ω ↦ |h t ω|) hR_rc hR_mono
      (fun _ _ ↦ abs_nonneg _) t ω
    rwa [stieltjesIntegralProcess_apply] at this
  have h_upper : ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal |h s ω| ∂μ ≤ ENNReal.ofReal (R t ω) := by
    calc ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal |h s ω| ∂μ ≤ ∫⁻ s in Ioc ⊥ t, 1 ∂μ :=
          lintegral_mono fun s ↦ ENNReal.ofReal_le_one.2 (hh_abs s ω)
      _ = ENNReal.ofReal (R t ω) := by
          rw [setLIntegral_const, one_mul, hμ_def,
            stieltjesMeasureOfMono_Ioc (hR_mono ω) (hR_rc ω), hR_bot, sub_zero]
  have h_var : (stieltjesMeasureIic (R · ω) t).variation = μ.restrict (Iic t) := by
    rw [hR_fv.variation_stieltjesMeasureIic_eq ω t, hμ_def]
    congr 2
    funext s
    rw [variationProcess_of_monotone (hR_mono ω), hR_bot, sub_zero]
  have h_lower : ENNReal.ofReal (R t ω) ≤ ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal |h s ω| ∂μ := by
    have hA_var : ENNReal.ofReal (R t ω) = eVariationOn (A · ω) (Icc ⊥ t) := by
      have h_fin : eVariationOn (A · ω) (Icc ⊥ t) ≠ ∞ := by
        have := hA_fv.locallyBoundedVariationOn ω ⊥ t (mem_univ _) (mem_univ _)
        rwa [univ_inter] at this
      rw [hR_def, variationProcess_eq_toReal_eVariationOn_Icc A bot_le ω,
        ENNReal.ofReal_toReal h_fin]
    have h_B : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one, ContinuousLinearMap.opNorm_flip]
      exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
    rw [hA_var, hA_eq]
    refine (eVariationOn_stieltjesIntegral_Icc_le hr hr_rc (h_int hh_path (fun s ↦ hh_abs s ω) t)
      le_rfl).trans ?_
    rw [h_var, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 Ioc_subset_Iic_self]
    calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ₑ
          * ∫⁻ x in Ioc ⊥ t, ‖h x ω‖ₑ ∂μ
        ≤ 1 * ∫⁻ x in Ioc ⊥ t, ‖h x ω‖ₑ ∂μ := by gcongr
      _ = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal |h s ω| ∂μ := by
          rw [one_mul]
          exact lintegral_congr fun s ↦ Real.eNorm_eq_ofReal_abs _
  have h_eq : stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun s ↦ |h s ω|) (R · ω) t
      = R t ω :=
    (ENNReal.ofReal_eq_ofReal_iff h_nonneg (variationProcess_nonneg _ bot_le _)).1
      (h_ofReal.trans (le_antisymm h_upper h_lower))
  rw [stieltjesIntegralProcess_apply, hKA, h_eq]

end ProbabilityTheory
