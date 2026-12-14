/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Banach
public import BrownianMotion.Compensator.Doleans
public import BrownianMotion.Compensator.FiniteVariation
public import BrownianMotion.Compensator.PredictableLocallyIntegrable
public import BrownianMotion.Integral.ControlFiniteVariation
public import BrownianMotion.Integral.ControlProcess
public import BrownianMotion.Semimartingale.Special
public import BrownianMotion.SquareIntegrable.DoobMeyerLocalUnique

/-! # Predictable density of a predictable process with finite variation

Let `A` be a predictable process with finite variation, vanishing at `⊥`, with values in a Banach
space with the Radon-Nikodym property, and let `|A|` be its variation process. There is a
predictable process `g` with `‖g‖ ≤ 1` such that `A = ∫ g d|A|` up to indistinguishability
(Jacod-Shiryaev I.3.13). The construction of the compensator in `BrownianMotion.Compensator.Banach`
gives a predictable `g` with `‖g‖ ≤ 1` such that `A - ∫ g d|A|` is a local martingale, since `|A|`
is predictable; this predictable local martingale with finite variation vanishes. For real `A`, the
sign `K` of `g` then satisfies `∫ K dA = |A|`.

## Main statements

* `ProbabilityTheory.ofReal_stieltjesIntegralProcess_eq_setLIntegral`: for `0 ≤ h ≤ c`,
  `ofReal (∫_{(⊥, t]} h dR)` is the lower integral of `h` against `dR` on `(⊥, t]`.
* `ProbabilityTheory.IsStronglyPredictable.exists_eq_stieltjesIntegralProcess_variationProcess`:
  a predictable process `A` with finite variation vanishing at `⊥` is `∫ g d|A|` for a predictable
  `g` with `‖g‖ ≤ 1`.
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
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A R : ι → Ω → ℝ}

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
  rw [stieltjesIntegralProcess_apply,
    stieltjesIntegral_eq_setIntegral_of_monotone (hR_mono ω) (hR_rc ω),
    ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun s ↦ hh_nonneg s ω)]

/-- The Stieltjes integral of a nonnegative process against a process with nondecreasing paths is
nonnegative. -/
lemma stieltjesIntegralProcess_lsmul_flip_nonneg (hR_rc : ∀ ω, IsRightContinuous (R · ω))
    (hR_mono : ∀ ω, Monotone (R · ω)) {h : ι → Ω → ℝ} (hh_nonneg : ∀ t ω, 0 ≤ h t ω) (t : ι)
    (ω : Ω) : 0 ≤ stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip h R t ω := by
  rw [stieltjesIntegralProcess_apply,
    stieltjesIntegral_eq_setIntegral_of_monotone (hR_mono ω) (hR_rc ω)]
  exact integral_nonneg fun s ↦ hh_nonneg s ω

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Predictable density of a predictable process with finite variation** with respect to its
variation process (Jacod-Shiryaev I.3.13): a predictable process `A` with finite variation
vanishing at `⊥`, with values in a space with the Radon-Nikodym property, is indistinguishable from
`∫ g d|A|` for a predictable `g` with `‖g‖ ≤ 1`. The process `A - ∫ g d|A|` given by the
construction of the compensator is a predictable local martingale with finite variation, hence
vanishes. -/
theorem IsStronglyPredictable.exists_eq_stieltjesIntegralProcess_variationProcess {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [HasRadonNikodymProp F] {A : ι → Ω → F}
    (hA : IsStronglyPredictable 𝓕 A) (hA_fv : HasFiniteVariation A) (hA_bot : A ⊥ = 0) :
    ∃ g : ι → Ω → F, IsStronglyPredictable 𝓕 g ∧ (∀ t ω, ‖g t ω‖ ≤ 1) ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip g
        (variationProcess A ⊥) t ω := by
  have := HasRadonNikodymProp.completeSpace F
  set V := variationProcess A ⊥ with hV_def
  have hV_pred : IsStronglyPredictable 𝓕 V := hA_fv.isStronglyPredictable_variationProcess hA
  have hV_fv : HasFiniteVariation V := hA_fv.hasFiniteVariation_variationProcess
  have hV_rc : ∀ ω, IsRightContinuous (V · ω) := hV_fv.isRightContinuous
  have hV_mono : ∀ ω, Monotone (V · ω) := hA_fv.monotone_variationProcess
  have hA_int : HasLocallyIntegrableVariation A 𝓕 P :=
    ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation hA hA_fv
  -- `A - ∫ g dV` is a local martingale, for `W = V` in the construction of the compensator
  obtain ⟨g, hg_meas, hg_le, h_mart⟩ :=
    hA_int.exists_isLocalMartingale_sub_stieltjesIntegralProcess hA.stronglyAdapted hA_fv hA_bot
      hV_pred.stronglyAdapted.adapted hV_rc hV_mono hV_pred hV_rc hV_mono fun _ _ ↦ rfl
  have hg_pred : IsStronglyPredictable 𝓕 (fun t ω ↦ g (t, ω)) := hg_meas
  have hg_path (ω : Ω) : StronglyMeasurable fun t ↦ g (t, ω) :=
    (hg_meas.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hgV : StieltjesIntegrable (fun t ω ↦ g (t, ω)) V :=
    stieltjesIntegrable_of_norm_le_one hg_path fun t ω ↦ hg_le _
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ g (t, ω)) V
    with hC_def
  have hC_pred : IsStronglyPredictable 𝓕 C :=
    hV_fv.isStronglyPredictable_stieltjesIntegralProcess hV_pred hg_pred hgV
  have hC_fv : HasFiniteVariation C := hasFiniteVariation_stieltjesIntegralProcess hV_fv hgV
  have hV_int : HasLocallyIntegrableVariation V 𝓕 P :=
    hA_int.hasLocallyIntegrableVariation_variationProcess
  have hC_int : HasLocallyIntegrableVariation C 𝓕 P :=
    hV_int.hasLocallyIntegrableVariation_stieltjesIntegralProcess hV_fv hg_path fun t ω ↦ hg_le _
  -- the predictable local martingale `A - ∫ g dV` with finite variation vanishes
  have h_zero := h_mart.ae_eq_zero_of_isStronglyPredictable (hA.sub hC_pred) (hA_fv.sub hC_fv)
    (hA_int.sub hC_int hA.stronglyAdapted hA_fv.isRightContinuous)
    (ae_of_all _ fun ω ↦ by simp [hA_bot, hC_def])
  refine ⟨fun t ω ↦ g (t, ω), hg_pred, fun t ω ↦ hg_le _, ?_⟩
  filter_upwards [h_zero] with ω hω t
  simpa [sub_eq_zero] using hω t

/-- **Predictable sign of a predictable process with finite variation** (Jacod-Shiryaev I.3.13):
for a real predictable process `A` with finite variation vanishing at `⊥`, there is a predictable
process `K` with `|K| ≤ 1` such that `∫ K dA = |A|` up to indistinguishability.

With the density `h` of `IsStronglyPredictable.exists_eq_stieltjesIntegralProcess_variationProcess`,
`A = ∫ h d|A|`, and `K` is the sign of `h`. Then `∫ K dA = ∫ |h| d|A| ≤ |A|`, and the variation of
`A = ∫ h d|A|` is at most `∫ |h| d|A|`, so that `∫ |h| d|A| = |A|`. -/
theorem IsStronglyPredictable.exists_stieltjesIntegralProcess_eq_variationProcess
    (hA : IsStronglyPredictable 𝓕 A) (hA_fv : HasFiniteVariation A) (hA_bot : ∀ ω, A ⊥ ω = 0) :
    ∃ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K ∧ (∀ t ω, |K t ω| ≤ 1) ∧
      ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip K A t ω
        = variationProcess A ⊥ t ω := by
  obtain ⟨h, hh, hh_le, hh_eq⟩ :=
    IsStronglyPredictable.exists_eq_stieltjesIntegralProcess_variationProcess (P := P) hA hA_fv
      (funext hA_bot)
  set R := variationProcess A ⊥ with hR_def
  have hR_fv : HasFiniteVariation R := hA_fv.hasFiniteVariation_variationProcess
  have hR_mono : ∀ ω, Monotone (R · ω) := hA_fv.monotone_variationProcess
  have hR_rc := hR_fv.isRightContinuous
  have hR_bot (ω : Ω) : R ⊥ ω = 0 := variationProcess_self _ _ _
  -- the sign `K` of the density `h` of `A` with respect to `|A|`
  set K : ι → Ω → ℝ := fun t ω ↦ if 0 ≤ h t ω then 1 else -1 with hK_def
  have hh_meas : Measurable (uncurry h) := hh.measurable.mono 𝓕.predictable_le_prod le_rfl
  have hK_pred : IsStronglyPredictable 𝓕 K :=
    (Measurable.ite (measurableSet_le measurable_const hh.measurable) measurable_const
      measurable_const).stronglyMeasurable
  have hK_abs (t : ι) (ω : Ω) : |K t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hKh (t : ι) (ω : Ω) : K t ω * h t ω = |h t ω| := by
    simp only [hK_def]
    split_ifs with h1
    · rw [one_mul, abs_of_nonneg h1]
    · rw [abs_of_neg (not_le.1 h1)]
      ring
  have hh_abs (t : ι) (ω : Ω) : |h t ω| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le (hh_le t ω)
  refine ⟨K, hK_pred, hK_abs, ?_⟩
  filter_upwards [hh_eq] with ω hω t
  -- objects along the path of `ω`
  have hr : LocallyBoundedVariationOn (R · ω) univ := hR_fv.locallyBoundedVariationOn ω
  have hr_rc : IsRightContinuous (R · ω) := hR_rc ω
  have h_int {v : ι → ℝ} (hv : Measurable v) {c : ℝ} (hv1 : ∀ s, |v s| ≤ c) (s : ι) :
      (stieltjesMeasureIic (R · ω) s).Integrable v :=
    (integrable_const c).mono' hv.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hv1 x))
  have hh_path : Measurable (h · ω) := hh_meas.comp measurable_prodMk_right
  -- `A = ∫ h d|A|` along the path
  have hA_eq :
      (A · ω) = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (h · ω) (R · ω) :=
    funext hω
  -- `∫ K dA = ∫ |h| d|A|` along the path
  have hB (x y z : ℝ) : (ContinuousLinearMap.lsmul ℝ ℝ).flip x
      ((ContinuousLinearMap.lsmul ℝ ℝ).flip y z)
      = (ContinuousLinearMap.lsmul ℝ ℝ).flip (ContinuousLinearMap.lsmul ℝ ℝ x y) z := by
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    ring
  have hK_path : Measurable (K · ω) :=
    (Measurable.ite (measurableSet_le measurable_const hh_path) measurable_const measurable_const)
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
    continuous_abs.measurable.comp (hh_meas.comp measurable_prodMk_right)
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
