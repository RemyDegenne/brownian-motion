/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.HasRadonNikodymProp
public import BrownianMotion.FiniteVariation.StieltjesIntegral
public import BrownianMotion.SquareIntegrable.Covariation

/-! # The Kunita-Watanabe inequality

Let `M` and `N` be locally square-integrable processes with càdlàg paths, with values in a Hilbert
space. Their predictable quadratic covariation satisfies, almost surely, for all `s ≤ t`,
`(⟨M, N⟩_t - ⟨M, N⟩_s)² ≤ (⟨M⟩_t - ⟨M⟩_s) (⟨N⟩_t - ⟨N⟩_s)`. We deduce the Kunita-Watanabe
inequality: almost surely, for all measurable `H, K ≥ 0`,
`∫ H K d|⟨M, N⟩| ≤ (∫ H² d⟨M⟩)^{1/2} (∫ K² d⟨N⟩)^{1/2}`.

The second statement follows from a deterministic Cauchy-Schwarz inequality for Stieltjes
measures: if `f` and `h` are increasing right-continuous functions and `g` is a right-continuous
function of locally bounded variation such that `(g t - g s)² ≤ (f t - f s) (h t - h s)` for all
`s ≤ t`, then `∫ H K d|dg| ≤ (∫ H² df)^{1/2} (∫ K² dh)^{1/2}`.

## Main statements

* `StieltjesFunction.stieltjesMeasureIic_eq_toSignedMeasure`: the Stieltjes measure on `Iic t` of
  an increasing right-continuous function is the restriction to `Iic t` of its Stieltjes measure.
* `lintegral_mul_variation_stieltjesMeasureIic_le`: the deterministic Cauchy-Schwarz inequality
  for Stieltjes measures.
* `ProbabilityTheory.predQuadVariation_add_smul`: `⟨M + r N⟩ = ⟨M⟩ + 2 r ⟨M, N⟩ + r² ⟨N⟩`, up to
  indistinguishability.
* `ProbabilityTheory.predQuadCovariation_sub_sq_le`: the inequality on increments.
* `ProbabilityTheory.lintegral_mul_variation_predQuadCovariation_le`: the **Kunita-Watanabe
  inequality**.

## Implementation notes

The measure `|d⟨M, N⟩|` on `Iic T` is the variation of the vector measure
`stieltjesMeasureIic (⟨M, N⟩ · ω) T`, as in the definition of the pathwise Stieltjes integral
`stieltjesIntegral`. The measures `d⟨M⟩` and `d⟨N⟩` are given by `predQuadVariationKernel`.

The proof of the deterministic inequality goes through densities with respect to
`m = df + dh` on `Iic T`: with `df = α m`, `dg = β m` and `dh = γ m`, the measure
`df + 2 x dg + x² dh` is nonnegative for all real `x`, hence `β² ≤ α γ` `m`-almost everywhere, and
`∫ H K d|dg| ≤ ∫ H K |β| dm ≤ ∫ (H √α) (K √γ) dm` is bounded by Hölder's inequality.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §6.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §18.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal

section Quadratic

-- TODO: move to `Mathlib/Algebra/QuadraticDiscriminant.lean`
/-- If `a, c ≥ 0` and `b² ≤ a c`, then `a + 2 x b + x² c ≥ 0` for all real `x`. -/
lemma add_two_mul_mul_add_sq_mul_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ a * c) (x : ℝ) :
    0 ≤ a + 2 * x * b + x ^ 2 * c := by
  rcases (add_nonneg ha hc).eq_or_lt with h0 | h0
  · have ha0 : a = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have hb : b = 0 := by
      rw [ha0, zero_mul] at h
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h (sq_nonneg b))
    simp [ha0, hb, hc0]
  · have hd : 0 ≤ a * c - b ^ 2 := by linarith
    have key : (a + c) * (a + 2 * x * b + x ^ 2 * c)
        = (a + x * b) ^ 2 + x ^ 2 * (a * c - b ^ 2) + (x * c + b) ^ 2 + (a * c - b ^ 2) := by
      ring
    have : 0 ≤ (a + c) * (a + 2 * x * b + x ^ 2 * c) := by
      rw [key]
      have := mul_nonneg (sq_nonneg x) hd
      positivity
    exact (mul_nonneg_iff_of_pos_left h0).1 this

-- TODO: move to `Mathlib/Algebra/QuadraticDiscriminant.lean`
/-- If `a + 2 q b + q² c ≥ 0` for all rational numbers `q`, then `b² ≤ a c`. -/
lemma sq_le_mul_of_forall_rat {a b c : ℝ} (h : ∀ q : ℚ, 0 ≤ a + 2 * q * b + q ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have h' (x : ℝ) : 0 ≤ c * (x * x) + 2 * b * x + a := by
    have hclosed : IsClosed {x : ℝ | 0 ≤ c * (x * x) + 2 * b * x + a} :=
      isClosed_le continuous_const (by fun_prop)
    refine hclosed.closure_subset_iff.2 (range_subset_iff.2 fun q ↦ ?_) (Rat.denseRange_cast x)
    have := h q
    simp only [mem_ofPred_eq]
    linarith
  have := discrim_le_zero h'
  rw [discrim] at this
  linarith

end Quadratic

section Deterministic

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]

namespace StieltjesFunction

omit [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] in
/-- A Stieltjes function has locally bounded variation. -/
lemma locallyBoundedVariationOn (f : StieltjesFunction ι) :
    LocallyBoundedVariationOn f univ :=
  (f.mono.monotoneOn univ).locallyBoundedVariationOn

omit [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] in
/-- A Stieltjes function is right-continuous. -/
lemma isRightContinuous (f : StieltjesFunction ι) : IsRightContinuous f :=
  fun x ↦ continuousWithinAt_Ioi_iff_Ici.2 (f.right_continuous x)

-- TODO: `ProbabilityTheory.stieltjesMeasureIic_eq_toSignedMeasure` in
-- `BrownianMotion/Compensator/FiniteVariation.lean` is the version for the paths of a process.
/-- The Stieltjes measure on `Iic t` of an increasing right-continuous function `f` is the
restriction to `Iic t` of the Stieltjes measure of `f`. -/
lemma stieltjesMeasureIic_eq_toSignedMeasure (f : StieltjesFunction ι) (t : ι) :
    stieltjesMeasureIic f t = (f.measure.restrict (Iic t)).toSignedMeasure := by
  refine VectorMeasure.ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [stieltjesMeasureIic_Ioc f.locallyBoundedVariationOn f.isRightContinuous hab,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic, measure_Ioc]
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat, ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono (le_min hab hat)))]
    · rw [min_eq_right hta, min_eq_right (hta.trans hab), sub_self,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (f.mono hta)), ENNReal.toReal_zero]
  · rw [stieltjesMeasureIic_botSet f.locallyBoundedVariationOn f.isRightContinuous,
      Measure.toSignedMeasure_apply_measurable measurableSet_botSet, measureReal_def,
      Measure.restrict_apply measurableSet_botSet,
      measure_mono_null inter_subset_left (measure_botSet _), ENNReal.toReal_zero]

end StieltjesFunction

variable {f h : StieltjesFunction ι} {g : ι → ℝ}

/-- If `(g t - g s)² ≤ (f t - f s) (h t - h s)` for all `s ≤ t`, then for every real `x` the signed
measure `df + 2 x dg + x² dh` on `Iic T` is nonnegative. -/
lemma measureReal_add_two_mul_stieltjesMeasureIic_add_nonneg
    (hg : LocallyBoundedVariationOn g univ) (hg_rc : IsRightContinuous g)
    (hfgh : ∀ s t, s ≤ t → (g t - g s) ^ 2 ≤ (f t - f s) * (h t - h s)) (T : ι) (x : ℝ)
    {S : Set ι} (hS : MeasurableSet S) :
    0 ≤ (f.measure.restrict (Iic T)).real S + 2 * x * stieltjesMeasureIic g T S
      + x ^ 2 * (h.measure.restrict (Iic T)).real S := by
  -- the function `f + 2 x g + x² h` is monotone and right-continuous
  set G : ι → ℝ := ⇑f + (2 * x) • g + x ^ 2 • ⇑h with hG_def
  have hG_mono : Monotone G := fun s t hst ↦ by
    have := add_two_mul_mul_add_sq_mul_nonneg (sub_nonneg.2 (f.mono hst))
      (sub_nonneg.2 (h.mono hst)) (hfgh s t hst) x
    simp only [hG_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hG_rc : IsRightContinuous G :=
    (f.isRightContinuous.add (hg_rc.const_smul _)).add (h.isRightContinuous.const_smul _)
  let G' : StieltjesFunction ι :=
    ⟨G, hG_mono, fun s ↦ continuousWithinAt_Ioi_iff_Ici.1 (hG_rc s)⟩
  have hG_eq : stieltjesMeasureIic G T = stieltjesMeasureIic f T
      + (2 * x) • stieltjesMeasureIic g T + x ^ 2 • stieltjesMeasureIic h T := by
    have hgx : LocallyBoundedVariationOn ((2 * x) • g) univ :=
      (lipschitzWith_smul (2 * x)).comp_locallyBoundedVariationOn hg
    have hhx : LocallyBoundedVariationOn (x ^ 2 • ⇑h) univ :=
      (lipschitzWith_smul (x ^ 2)).comp_locallyBoundedVariationOn h.locallyBoundedVariationOn
    rw [hG_def, stieltjesMeasureIic_add (f.locallyBoundedVariationOn.add hgx)
      (f.isRightContinuous.add (hg_rc.const_smul _)) hhx (h.isRightContinuous.const_smul _),
      stieltjesMeasureIic_add f.locallyBoundedVariationOn f.isRightContinuous hgx
      (hg_rc.const_smul _), stieltjesMeasureIic_smul _ hg hg_rc,
      stieltjesMeasureIic_smul _ h.locallyBoundedVariationOn h.isRightContinuous]
  have h_apply := congrArg (fun μ : VectorMeasure ι ℝ ↦ μ S) hG_eq
  simp only [add_apply, smul_apply, smul_eq_mul] at h_apply
  rw [show G = ⇑G' from rfl, StieltjesFunction.stieltjesMeasureIic_eq_toSignedMeasure,
    StieltjesFunction.stieltjesMeasureIic_eq_toSignedMeasure,
    StieltjesFunction.stieltjesMeasureIic_eq_toSignedMeasure,
    Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS,
    Measure.toSignedMeasure_apply_measurable hS] at h_apply
  rw [← h_apply]
  exact measureReal_nonneg

-- TODO: move to `Mathlib/Analysis/SpecialFunctions/Pow/NNReal.lean`
/-- If `b² ≤ a c` for finite `a, c ≥ 0`, then `‖b‖ₑ ≤ a ^ (1 / 2) * c ^ (1 / 2)`. -/
lemma enorm_le_rpow_mul_rpow_of_sq_le {b : ℝ} {a c : ℝ≥0∞} (ha : a ≠ ∞) (hc : c ≠ ∞)
    (h : b ^ 2 ≤ a.toReal * c.toReal) :
    ‖b‖ₑ ≤ a ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hc,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- **Cauchy-Schwarz inequality for Stieltjes measures.** Let `f` and `h` be Stieltjes functions
(increasing and right-continuous) and `g` a right-continuous function of locally bounded variation
such that `(g t - g s)² ≤ (f t - f s) (h t - h s)` for all `s ≤ t`. Then for all measurable
`H, K ≥ 0` and all `T`, `∫ H K d|dg| ≤ (∫ H² df)^{1/2} (∫ K² dh)^{1/2}` on `Iic T`. -/
theorem lintegral_mul_variation_stieltjesMeasureIic_le
    (hg : LocallyBoundedVariationOn g univ) (hg_rc : IsRightContinuous g)
    (hfgh : ∀ s t, s ≤ t → (g t - g s) ^ 2 ≤ (f t - f s) * (h t - h s)) (T : ι)
    {H K : ι → ℝ≥0∞} (hH : Measurable H) (hK : Measurable K) :
    ∫⁻ s, H s * K s ∂(stieltjesMeasureIic g T).variation
      ≤ (∫⁻ s in Iic T, H s ^ 2 ∂f.measure) ^ (1 / 2 : ℝ)
        * (∫⁻ s in Iic T, K s ^ 2 ∂h.measure) ^ (1 / 2 : ℝ) := by
  set μf := f.measure.restrict (Iic T) with hμf
  set μh := h.measure.restrict (Iic T) with hμh
  set ν := stieltjesMeasureIic g T with hν
  set m := μf + μh with hm
  have hpos := measureReal_add_two_mul_stieltjesMeasureIic_add_nonneg hg hg_rc hfgh T
  -- `ν` is dominated by `m`, hence has a density `β` with respect to `m`
  have hνm (S : Set ι) (hS : MeasurableSet S) : ‖ν S‖ₑ ≤ m S := by
    have h1 := hpos 1 hS
    have h2 := hpos (-1) hS
    have h_abs : |ν S| ≤ m.real S := by
      rw [hm, measureReal_add_apply]
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [measureReal_nonneg (μ := μf) (s := S),
        measureReal_nonneg (μ := μh) (s := S)]
    rw [Real.eNorm_eq_ofReal_abs, ← ofReal_measureReal (measure_ne_top m S)]
    exact ENNReal.ofReal_le_ofReal h_abs
  obtain ⟨β, hβ_meas, hβ_le, hβ_eq⟩ :=
    HasRadonNikodymProp.exists_withDensityᵥ_eq_of_forall_enorm_le m ν hνm
  have hβ_int : Integrable β m :=
    (integrable_const (1 : ℝ)).mono' hβ_meas.aestronglyMeasurable
      (ae_of_all _ fun s ↦ hβ_le s)
  -- the densities `α` and `γ` of `μf` and `μh` with respect to `m`
  have hfm : μf ≪ m := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hhm : μh ≪ m := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set α := μf.rnDeriv m with hα
  set γ := μh.rnDeriv m with hγ
  have hα_int : Integrable (fun s ↦ (α s).toReal) m :=
    integrableOn_univ.1 (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μf univ))
  have hγ_int : Integrable (fun s ↦ (γ s).toReal) m :=
    integrableOn_univ.1 (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μh univ))
  -- for all rational `q`, `α + 2 q β + q² γ ≥ 0` almost everywhere
  have hdens (q : ℚ) : ∀ᵐ s ∂m, 0 ≤ (α s).toReal + 2 * q * β s + q ^ 2 * (γ s).toReal := by
    have hi₁ : Integrable (fun s ↦ (α s).toReal + 2 * q * β s) m :=
      hα_int.add (hβ_int.const_mul _)
    have hi₂ : Integrable (fun s ↦ (q : ℝ) ^ 2 * (γ s).toReal) m := hγ_int.const_mul _
    refine ae_nonneg_of_forall_setIntegral_nonneg (hi₁.add hi₂) fun S hS _ ↦ ?_
    rw [integral_add hi₁.integrableOn hi₂.integrableOn,
      integral_add hα_int.integrableOn (hβ_int.const_mul _).integrableOn, integral_const_mul,
      integral_const_mul, Measure.setIntegral_toReal_rnDeriv hfm,
      Measure.setIntegral_toReal_rnDeriv hhm, ← withDensityᵥ_apply hβ_int hS, hβ_eq]
    exact hpos q hS
  have hβ_sq : ∀ᵐ s ∂m, β s ^ 2 ≤ (α s).toReal * (γ s).toReal := by
    filter_upwards [ae_all_iff.2 hdens] with s hs
    exact sq_le_mul_of_forall_rat hs
  -- the variation of `ν` is dominated by `|β| m`
  have hνvar : ν.variation ≤ m.withDensity fun s ↦ ‖β s‖ₑ := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun S hS ↦ ?_
    rw [← hβ_eq, withDensityᵥ_apply hβ_int hS, withDensity_apply _ hS]
    exact eNorm_integral_le_lintegral_eNorm _
  have hHα : AEMeasurable (fun s ↦ H s * α s ^ (1 / 2 : ℝ)) m :=
    (hH.mul ((Measure.measurable_rnDeriv μf m).pow_const _)).aemeasurable
  have hKγ : AEMeasurable (fun s ↦ K s * γ s ^ (1 / 2 : ℝ)) m :=
    (hK.mul ((Measure.measurable_rnDeriv μh m).pow_const _)).aemeasurable
  have h_sq (F : ι → ℝ≥0∞) (μ : Measure ι) (hμm : μ ≪ m) [IsFiniteMeasure μ]
      (hF : Measurable F) :
      ∫⁻ s, (F s * μ.rnDeriv m s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂m = ∫⁻ s, F s ^ 2 ∂μ := by
    have h_eq (s : ι) : (F s * μ.rnDeriv m s ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
        = μ.rnDeriv m s * F s ^ 2 := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num
      ring
    simp_rw [h_eq]
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ m hμm]
    rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv μ m)
      (hF.pow_const 2)]
    rfl
  calc ∫⁻ s, H s * K s ∂ν.variation
      ≤ ∫⁻ s, H s * K s ∂(m.withDensity fun s ↦ ‖β s‖ₑ) := lintegral_mono' hνvar le_rfl
    _ = ∫⁻ s, ‖β s‖ₑ * (H s * K s) ∂m :=
      lintegral_withDensity_eq_lintegral_mul _ hβ_meas.measurable.eNorm (hH.mul hK)
    _ ≤ ∫⁻ s, (H s * α s ^ (1 / 2 : ℝ)) * (K s * γ s ^ (1 / 2 : ℝ)) ∂m := by
      refine lintegral_mono_ae ?_
      filter_upwards [hβ_sq, Measure.rnDeriv_lt_top μf m, Measure.rnDeriv_lt_top μh m]
        with s hs hαs hγs
      calc ‖β s‖ₑ * (H s * K s) ≤ (α s ^ (1 / 2 : ℝ) * γ s ^ (1 / 2 : ℝ)) * (H s * K s) := by
            gcongr
            exact enorm_le_rpow_mul_rpow_of_sq_le hαs.ne hγs.ne hs
        _ = (H s * α s ^ (1 / 2 : ℝ)) * (K s * γ s ^ (1 / 2 : ℝ)) := by ring
    _ ≤ (∫⁻ s, (H s * α s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ)
        * (∫⁻ s, (K s * γ s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two hHα hKγ
    _ = (∫⁻ s in Iic T, H s ^ 2 ∂f.measure) ^ (1 / 2 : ℝ)
        * (∫⁻ s in Iic T, K s ^ 2 ∂h.measure) ^ (1 / 2 : ℝ) := by
      rw [h_sq H μf hfm hH, h_sq K μh hhm hK]

end Deterministic

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {M N : ι → Ω → F}

/-- The paths of the predictable quadratic covariation have locally bounded variation: they are
differences of increasing paths. -/
lemma locallyBoundedVariationOn_predQuadCovariation (ω : Ω) :
    LocallyBoundedVariationOn (⟨M, N; P, 𝓕⟩ₘ · ω) univ := by
  have h_mono (Z : ι → Ω → F) : LocallyBoundedVariationOn (⟨Z; P, 𝓕⟩ₘ · ω) univ :=
    ((monotone_predQuadVariation ω).monotoneOn univ).locallyBoundedVariationOn
  have h := ((h_mono (M + N)).sub (h_mono M)).sub (h_mono N)
  have h_eq : (⟨M, N; P, 𝓕⟩ₘ · ω) = (2⁻¹ : ℝ) • fun t ↦
      ⟨M + N; P, 𝓕⟩ₘ t ω - ⟨M; P, 𝓕⟩ₘ t ω - ⟨N; P, 𝓕⟩ₘ t ω := by
    ext t
    simp only [predQuadCovariation, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [h_eq]
  exact (lipschitzWith_smul (2⁻¹ : ℝ)).comp_locallyBoundedVariationOn h

variable (hM : IsLocallySquareIntegrable M 𝓕 P) (hN : IsLocallySquareIntegrable N 𝓕 P)
  (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
include hM hN hM_cadlag hN_cadlag

/-- `⟨M + r N⟩ = ⟨M⟩ + 2 r ⟨M, N⟩ + r² ⟨N⟩`, up to indistinguishability. -/
lemma predQuadVariation_add_smul (r : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M + r • N; P, 𝓕⟩ₘ t ω
      = ⟨M; P, 𝓕⟩ₘ t ω + 2 * r * ⟨M, N; P, 𝓕⟩ₘ t ω + r ^ 2 * ⟨N; P, 𝓕⟩ₘ t ω := by
  filter_upwards [predQuadCovariation_const_smul_right hM hN hM_cadlag hN_cadlag r,
    predQuadVariation_const_smul hN hN_cadlag r] with ω h₁ h₂ t
  have h : ⟨M, r • N; P, 𝓕⟩ₘ t ω
      = (⟨M + r • N; P, 𝓕⟩ₘ t ω - ⟨M; P, 𝓕⟩ₘ t ω - ⟨r • N; P, 𝓕⟩ₘ t ω) / 2 := rfl
  rw [h₁ t, h₂ t] at h
  linarith

/-- **Kunita-Watanabe inequality for increments**: almost surely, for all `s ≤ t`,
`(⟨M, N⟩_t - ⟨M, N⟩_s)² ≤ (⟨M⟩_t - ⟨M⟩_s) (⟨N⟩_t - ⟨N⟩_s)`. -/
theorem predQuadCovariation_sub_sq_le :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → (⟨M, N; P, 𝓕⟩ₘ t ω - ⟨M, N; P, 𝓕⟩ₘ s ω) ^ 2
      ≤ (⟨M; P, 𝓕⟩ₘ t ω - ⟨M; P, 𝓕⟩ₘ s ω) * (⟨N; P, 𝓕⟩ₘ t ω - ⟨N; P, 𝓕⟩ₘ s ω) := by
  have h (q : ℚ) := predQuadVariation_add_smul hM hN hM_cadlag hN_cadlag q
  filter_upwards [ae_all_iff.2 h] with ω hω s t hst
  refine sq_le_mul_of_forall_rat fun q ↦ ?_
  have h_mono := monotone_predQuadVariation (X := M + (q : ℝ) • N) (P := P) (𝓕 := 𝓕) ω hst
  simp only [hω q s, hω q t] at h_mono
  linarith

/-- **Kunita-Watanabe inequality**: almost surely, for all `T` and all measurable `H, K ≥ 0`,
`∫_{Iic T} H K d|⟨M, N⟩| ≤ (∫_{Iic T} H² d⟨M⟩)^{1/2} (∫_{Iic T} K² d⟨N⟩)^{1/2}`, where `|⟨M, N⟩|`
is the variation of the Stieltjes measure of the path of `⟨M, N⟩`. -/
theorem lintegral_mul_variation_predQuadCovariation_le :
    ∀ᵐ ω ∂P, ∀ (T : ι) {H K : ι → ℝ≥0∞}, Measurable H → Measurable K →
      ∫⁻ s, H s * K s ∂(stieltjesMeasureIic (⟨M, N; P, 𝓕⟩ₘ · ω) T).variation
        ≤ (∫⁻ s in Iic T, H s ^ 2 ∂(predQuadVariationKernel M P 𝓕 ω)) ^ (1 / 2 : ℝ)
          * (∫⁻ s in Iic T, K s ^ 2 ∂(predQuadVariationKernel N P 𝓕 ω)) ^ (1 / 2 : ℝ) := by
  filter_upwards [predQuadCovariation_sub_sq_le hM hN hM_cadlag hN_cadlag] with ω hω T H K hH hK
  rw [predQuadVariationKernel, predQuadVariationKernel,
    StieltjesFunction.kernelOfRightContAdaptedMono_apply,
    StieltjesFunction.kernelOfRightContAdaptedMono_apply]
  exact lintegral_mul_variation_stieltjesMeasureIic_le
    (locallyBoundedVariationOn_predQuadCovariation ω)
    (isCadlag_predQuadCovariation ω).isRightContinuous hω T hH hK

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {f h : StieltjesFunction ℝ≥0} {g : ℝ≥0 → ℝ} (hg : LocallyBoundedVariationOn g univ)
    (hg_rc : IsRightContinuous g)
    (hfgh : ∀ s t, s ≤ t → (g t - g s) ^ 2 ≤ (f t - f s) * (h t - h s)) (T : ℝ≥0)
    {H K : ℝ≥0 → ℝ≥0∞} (hH : Measurable H) (hK : Measurable K) :
    ∫⁻ s, H s * K s ∂(stieltjesMeasureIic g T).variation
      ≤ (∫⁻ s in Iic T, H s ^ 2 ∂f.measure) ^ (1 / 2 : ℝ)
        * (∫⁻ s in Iic T, K s ^ 2 ∂h.measure) ^ (1 / 2 : ℝ) :=
  lintegral_mul_variation_stieltjesMeasureIic_le hg hg_rc hfgh T hH hK

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M N : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hN_cadlag : ∀ ω, IsCadlag (N · ω)) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → (⟨M, N; P, 𝓕⟩ₘ t ω - ⟨M, N; P, 𝓕⟩ₘ s ω) ^ 2
      ≤ (⟨M; P, 𝓕⟩ₘ t ω - ⟨M; P, 𝓕⟩ₘ s ω) * (⟨N; P, 𝓕⟩ₘ t ω - ⟨N; P, 𝓕⟩ₘ s ω) :=
  predQuadCovariation_sub_sq_le hM hN hM_cadlag hN_cadlag

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M N : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hN_cadlag : ∀ ω, IsCadlag (N · ω)) :
    ∀ᵐ ω ∂P, ∀ (T : ℕ) {H K : ℕ → ℝ≥0∞}, Measurable H → Measurable K →
      ∫⁻ s, H s * K s ∂(stieltjesMeasureIic (⟨M, N; P, 𝓕⟩ₘ · ω) T).variation
        ≤ (∫⁻ s in Iic T, H s ^ 2 ∂(predQuadVariationKernel M P 𝓕 ω)) ^ (1 / 2 : ℝ)
          * (∫⁻ s in Iic T, K s ^ 2 ∂(predQuadVariationKernel N P 𝓕 ω)) ^ (1 / 2 : ℝ) :=
  lintegral_mul_variation_predQuadCovariation_le hM hN hM_cadlag hN_cadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M N : ℝ≥0 → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hN_cadlag : ∀ ω, IsCadlag (N · ω)) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0) {H K : ℝ≥0 → ℝ≥0∞}, Measurable H → Measurable K →
      ∫⁻ s, H s * K s ∂(stieltjesMeasureIic (⟨M, N; P, 𝓕⟩ₘ · ω) T).variation
        ≤ (∫⁻ s in Iic T, H s ^ 2 ∂(predQuadVariationKernel M P 𝓕 ω)) ^ (1 / 2 : ℝ)
          * (∫⁻ s in Iic T, K s ^ 2 ∂(predQuadVariationKernel N P 𝓕 ω)) ^ (1 / 2 : ℝ) :=
  lintegral_mul_variation_predQuadCovariation_le hM hN hM_cadlag hN_cadlag

end Examples
