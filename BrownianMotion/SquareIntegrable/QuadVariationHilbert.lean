/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.L2M

/-! # Predictable quadratic variation of square-integrable martingales

For a square-integrable martingale `X` (with values in a Banach space), the predictable quadratic
variation `⟨X⟩` is the compensator of `‖X‖²`: the process `‖X‖² - ⟨X⟩` is a uniformly integrable
martingale. If `X` takes values in a Hilbert space, then the conditional expectation of the squared
norm of an increment of `X` is the conditional expectation of the increment of `⟨X⟩`:
`E[‖X_t - X_s‖² | 𝓕_s] = E[⟨X⟩_t - ⟨X⟩_s | 𝓕_s]`.

## Main statements

* `ProbabilityTheory.IsSquareIntegrable.classD_sq_norm`: the squared norm of a square-integrable
  martingale is of class D.
* `ProbabilityTheory.IsSquareIntegrable.martingale_sq_norm_sub_predQuadVariation`: `‖X‖² - ⟨X⟩` is a
  martingale.
* `ProbabilityTheory.IsSquareIntegrable.uniformIntegrable_sq_norm_sub_predQuadVariation`:
  `‖X‖² - ⟨X⟩` is uniformly integrable.
* `ProbabilityTheory.IsSquareIntegrable.condExp_norm_sub_sq`: for a Hilbert-valued square-integrable
  martingale, `E[‖X_t - X_s‖² | 𝓕_s] = E[⟨X⟩_t - ⟨X⟩_s | 𝓕_s]`.
* `ProbabilityTheory.IsSquareIntegrable.isFiniteMeasure_predQuadVariationMeasure`: the Doléans
  measure of `⟨X⟩` is finite.
* `ProbabilityTheory.IsSquareIntegrable.predQuadVariationMeasure_Ioc_prod`: the Doléans measure of
  `⟨X⟩` gives mass `E[1_A (‖X_t‖² - ‖X_s‖²)]` to `(s, t] × A` for `A ∈ 𝓕 s`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §16 and §18.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §2.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section Banach

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → E}

namespace IsSquareIntegrable

omit [OrderTopology ι] [CompleteSpace E] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- The supremum over time of the second moments of a square-integrable martingale is finite. -/
lemma iSup_lintegral_sq_lt_top (hX : IsSquareIntegrable X 𝓕 P) :
    ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ (2 : ℝ) ∂P < ∞ := by
  have h_eq (t : ι) : ∫⁻ ω, ‖X t ω‖ₑ ^ (2 : ℝ) ∂P = eLpNorm (X t) 2 P ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := X t) (μ := P) (p := 2) (by simp)
      ((hX.martingale.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
    simp_rw [ENNReal.rpow_two]
    exact h.symm
  simp_rw [h_eq]
  exact lt_of_le_of_lt
    (iSup_le fun t ↦ pow_le_pow_left' (le_iSup (fun t ↦ eLpNorm (X t) 2 P) t) 2)
    (ENNReal.pow_lt_top hX.bounded)

omit [OrderTopology ι] [CompleteSpace E] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- The second moments of a square-integrable martingale are bounded. -/
lemma integral_sq_norm_le (hX : IsSquareIntegrable X 𝓕 P) (t : ι) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ (⨆ s, ∫⁻ ω, ‖X s ω‖ₑ ^ (2 : ℝ) ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by positivity)
    (hX.integrable_sq t).aestronglyMeasurable]
  refine ENNReal.toReal_mono hX.iSup_lintegral_sq_lt_top.ne ?_
  refine le_iSup_of_le t (le_of_eq (lintegral_congr fun ω ↦ ?_))
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **Doob's `L²` inequality**: the square of the supremum of the norm of a square-integrable
martingale has finite integral. -/
lemma lintegral_iSup_sq_lt_top [SecondCountableTopology ι] (hX : IsSquareIntegrable X 𝓕 P) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ (2 : ℝ) ∂P < ∞ :=
  (integral_iSup_norm_rpow_le hX.martingale hX.isRightContinuous (by norm_num)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX.iSup_lintegral_sq_lt_top)

/-- The squared norm of a square-integrable martingale is of class D: `sup_t ‖X_t‖²` is integrable
by Doob's `L²` inequality. -/
lemma classD_sq_norm (hX : IsSquareIntegrable X 𝓕 P) :
    ClassD (fun t ω ↦ ‖X t ω‖ ^ 2) 𝓕 P := by
  refine classD_of_lintegral_iSup_lt_top
    (fun t ↦ (hX.martingale.stronglyAdapted t).norm.pow 2)
    (fun ω ↦ (hX.cadlag ω).norm_sq.isRightContinuous)
    (lt_of_le_of_lt (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_) hX.lintegral_iSup_sq_lt_top)
  simp only [eNorm_pow, eNorm_norm, ENNReal.rpow_ofNat]
  exact pow_le_pow_left' (le_iSup (fun t ↦ ‖X t ω‖ₑ) t) 2

variable [Approximable 𝓕 P]

/-- For a square-integrable martingale `X`, the predictable quadratic variation `⟨X⟩` is
indistinguishable from the predictable part of the Doob-Meyer decomposition of the submartingale
`‖X‖²` of class D: there is a martingale `N` such that `‖X‖² = N + ⟨X⟩` up to
indistinguishability. -/
lemma exists_martingale_sq_norm_eq_add_predQuadVariation (hX : IsSquareIntegrable X 𝓕 P) :
    ∃ N : ι → Ω → ℝ, Martingale N 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ^ 2 = N t ω + ⟨X; P, 𝓕⟩ₘ t ω := by
  obtain ⟨N, A, hSA, hN, hNc, hA, hAc, hAm, hA0⟩ := ClassDL.doob_meyer hX.classD_sq_norm.classDL
    hX.submartingale_sq_norm fun ω ↦ (hX.cadlag ω).norm_sq
  have hSA' (t : ι) (ω : Ω) : ‖X t ω‖ ^ 2 = N t ω + A t ω := congr_fun (congr_fun hSA t) ω
  have hA_int (t : ι) : Integrable (A t) P := by
    have h_eq : A t = fun ω ↦ ‖X t ω‖ ^ 2 - N t ω := by
      ext ω
      rw [hSA' t ω]
      ring
    rw [h_eq]
    exact (hX.integrable_sq t).sub (hN.integrable t)
  have hA_nonneg : 0 ≤ A := fun t ω ↦ by simpa [hA0] using hAm ω (bot_le (a := t))
  have hA_sup : HasLocallyIntegrableSup A 𝓕 P :=
    .of_prop (hasIntegrableSup_of_monotone (hA.mono 𝓕.predictable_le_prod) hAm hA_nonneg hA_int)
  have hN_loc : IsLocalMartingale (fun t ω ↦ ‖X t ω‖ ^ 2 - A t ω) 𝓕 P := by
    have h_eq : (fun t ω ↦ ‖X t ω‖ ^ 2 - A t ω) = N := by
      ext t ω
      rw [hSA' t ω]
      ring
    rw [h_eq]
    exact Martingale.IsLocalMartingale hN hNc
  have h := predQuadVariation_eq_of_isLocalMartingale hX.isLocallySquareIntegrable hX.cadlag hN_loc
    hA (fun ω ↦ (hAc ω).isRightContinuous) hAm hA_sup (by simp [hA0])
  refine ⟨N, hN, ?_⟩
  filter_upwards [h] with ω hω t
  rw [hω t, hSA' t ω]

/-- For a square-integrable martingale `X`, `‖X‖² - ⟨X⟩` is a martingale. -/
theorem martingale_sq_norm_sub_predQuadVariation (hX : IsSquareIntegrable X 𝓕 P) :
    Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 𝓕 P := by
  obtain ⟨N, hN, h⟩ := hX.exists_martingale_sq_norm_eq_add_predQuadVariation
  refine hN.congr (fun t ↦ ((hX.martingale.stronglyAdapted t).norm.pow 2).sub
    (isStronglyPredictable_predQuadVariation.stronglyAdapted t)) fun t ↦ ?_
  filter_upwards [h] with ω hω
  rw [hω t]
  ring

/-- The predictable quadratic variation of a square-integrable martingale is integrable. -/
lemma integrable_predQuadVariation (hX : IsSquareIntegrable X 𝓕 P) (t : ι) :
    Integrable (⟨X; P, 𝓕⟩ₘ t) P := by
  have h_eq : ⟨X; P, 𝓕⟩ₘ t = fun ω ↦ ‖X t ω‖ ^ 2 - (‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) := by
    ext ω
    ring
  rw [h_eq]
  exact (hX.integrable_sq t).sub (hX.martingale_sq_norm_sub_predQuadVariation.integrable t)

/-- For a square-integrable martingale `X` and `A ∈ 𝓕 s` with `s ≤ t`,
`E[1_A (⟨X⟩_t - ⟨X⟩_s)] = E[1_A (‖X_t‖² - ‖X_s‖²)]`. -/
lemma setIntegral_predQuadVariation_sub (hX : IsSquareIntegrable X 𝓕 P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, (⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω) ∂P
      = ∫ ω in A, (‖X t ω‖ ^ 2 - ‖X s ω‖ ^ 2) ∂P := by
  have hN := hX.martingale_sq_norm_sub_predQuadVariation
  have h := hN.setIntegral_eq hst hA
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  rw [integral_sub (hX.integrable_predQuadVariation t).integrableOn
    (hX.integrable_predQuadVariation s).integrableOn,
    integral_sub (hX.integrable_sq t).integrableOn (hX.integrable_sq s).integrableOn]
  rw [integral_sub (hX.integrable_sq s).integrableOn
    (hX.integrable_predQuadVariation s).integrableOn, integral_sub (hX.integrable_sq t).integrableOn
      (hX.integrable_predQuadVariation t).integrableOn] at h
  linarith

/-- For a square-integrable martingale `X`, `E[⟨X⟩_t] = E[‖X_t‖²] - E[‖X_⊥‖²]`. -/
lemma integral_predQuadVariation (hX : IsSquareIntegrable X 𝓕 P) (t : ι) :
    ∫ ω, ⟨X; P, 𝓕⟩ₘ t ω ∂P = ∫ ω, ‖X t ω‖ ^ 2 ∂P - ∫ ω, ‖X ⊥ ω‖ ^ 2 ∂P := by
  have h := hX.setIntegral_predQuadVariation_sub (bot_le (a := t)) MeasurableSet.univ
  simp only [Measure.restrict_univ, predQuadVariation_bot_apply, sub_zero] at h
  rw [h, integral_sub (hX.integrable_sq t) (hX.integrable_sq ⊥)]

/-- For a square-integrable martingale `X`, `E[⟨X⟩_t] ≤ E[‖X_t‖²]`. -/
lemma integral_predQuadVariation_le (hX : IsSquareIntegrable X 𝓕 P) (t : ι) :
    ∫ ω, ⟨X; P, 𝓕⟩ₘ t ω ∂P ≤ ∫ ω, ‖X t ω‖ ^ 2 ∂P := by
  rw [hX.integral_predQuadVariation t, sub_le_self_iff]
  exact integral_nonneg fun ω ↦ by positivity

/-- The terminal value `⟨X⟩_∞ = sup_t ⟨X⟩_t` of the predictable quadratic variation of a
square-integrable martingale has finite integral. -/
lemma lintegral_iSup_predQuadVariation_lt_top (hX : IsSquareIntegrable X 𝓕 P) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) ∂P < ∞ := by
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_mono (ω : Ω) : Monotone fun t ↦ ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (monotone_predQuadVariation ω h)
  have h_meas (t : ι) : Measurable fun ω ↦ ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) :=
    ((isStronglyPredictable_predQuadVariation.stronglyAdapted t).mono
      (𝓕.le t)).measurable.ennreal_ofReal
  simp_rw [← fun ω ↦ (h_mono ω).iSup_comp_tendsto_atTop hu]
  rw [lintegral_iSup (fun n ↦ h_meas (u n)) fun n m hnm ω ↦ h_mono ω (hu_mono hnm)]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
    (ENNReal.ofReal_lt_top (r := (⨆ s, ∫⁻ ω, ‖X s ω‖ₑ ^ (2 : ℝ) ∂P).toReal))
  rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_predQuadVariation (u n))
    (ae_of_all _ fun ω ↦ predQuadVariation_nonneg _ ω)]
  exact ENNReal.ofReal_le_ofReal
    ((hX.integral_predQuadVariation_le (u n)).trans (hX.integral_sq_norm_le (u n)))

/-- For a square-integrable martingale `X`, the martingale `‖X‖² - ⟨X⟩` is of class D. -/
lemma classD_sq_norm_sub_predQuadVariation (hX : IsSquareIntegrable X 𝓕 P) :
    ClassD (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 𝓕 P := by
  have hN := hX.martingale_sq_norm_sub_predQuadVariation
  refine classD_of_lintegral_iSup_lt_top hN.stronglyAdapted
    (fun ω ↦ ((hX.cadlag ω).norm_sq.sub (isCadlag_predQuadVariation ω)).isRightContinuous) ?_
  have h_sq : ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂P < ∞ := by
    simpa only [ENNReal.rpow_two] using hX.lintegral_iSup_sq_lt_top
  have h_meas : AEMeasurable (fun ω ↦ (⨆ t, ‖X t ω‖ₑ) ^ 2) P :=
    ((measurable_iSup_enorm P hX.martingale.stronglyAdapted hX.isRightContinuous).pow_const
      2).aemeasurable
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_)
    ((lintegral_add_left' h_meas _).trans_lt
      (ENNReal.add_lt_top.2 ⟨h_sq, hX.lintegral_iSup_predQuadVariation_lt_top⟩))
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · rw [eNorm_pow, eNorm_norm]
    exact pow_le_pow_left' (le_iSup (fun t ↦ ‖X t ω‖ₑ) t) 2
  · rw [Real.eNorm_of_nonneg (predQuadVariation_nonneg t ω)]
    exact le_iSup (fun t ↦ ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω)) t

/-- For a square-integrable martingale `X`, the martingale `‖X‖² - ⟨X⟩` is uniformly
integrable. -/
lemma uniformIntegrable_sq_norm_sub_predQuadVariation (hX : IsSquareIntegrable X 𝓕 P) :
    UniformIntegrable (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 1 P :=
  hX.classD_sq_norm_sub_predQuadVariation.uniformIntegrable'

/-- The Doléans measure of the predictable quadratic variation of a square-integrable martingale is
finite. -/
lemma isFiniteMeasure_predQuadVariationMeasure (hX : IsSquareIntegrable X 𝓕 P) :
    IsFiniteMeasure (predQuadVariationMeasure X P 𝓕) :=
  ProbabilityTheory.isFiniteMeasure_predQuadVariationMeasure hX.integrable_predQuadVariation
    fun t ↦ by
    simpa using (hX.integral_predQuadVariation_le t).trans (hX.integral_sq_norm_le t)

/-- The Doléans measure of the predictable quadratic variation of a square-integrable martingale
`X` gives mass `E[1_A (‖X_t‖² - ‖X_s‖²)]` to `(s, t] × A` for `A ∈ 𝓕 s`. -/
lemma predQuadVariationMeasure_Ioc_prod (hX : IsSquareIntegrable X 𝓕 P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    predQuadVariationMeasure X P 𝓕 (Set.Ioc s t ×ˢ A)
      = ENNReal.ofReal (∫ ω in A, (‖X t ω‖ ^ 2 - ‖X s ω‖ ^ 2) ∂P) := by
  rw [ProbabilityTheory.predQuadVariationMeasure_Ioc_prod hX.integrable_predQuadVariation hst
    (𝓕.le s _ hA), hX.setIntegral_predQuadVariation_sub hst hA]

end IsSquareIntegrable

end Banach

section InnerProduct

variable {ι Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω}

/-- The pointwise inner product of two square-integrable functions is integrable. -/
lemma _root_.MeasureTheory.MemLp.integrable_inner {f g : Ω → F} (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) P := by
  refine ((hf.integrable_norm_pow two_ne_zero).add (hg.integrable_norm_pow two_ne_zero)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

variable [Preorder ι] [CompleteSpace F] {𝓕 : Filtration ι mΩ} {X : ι → Ω → F}

/-- For a martingale `X` with square-integrable values and `s ≤ t`, `E[⟪X_s, X_t⟫ | 𝓕_s] = ‖X_s‖²`.
-/
lemma _root_.MeasureTheory.Martingale.condExp_inner (hX : Martingale X 𝓕 P)
    (hX2 : ∀ t, MemLp (X t) 2 P) {s t : ι} (hst : s ≤ t) :
    P[fun ω ↦ ⟪X s ω, X t ω⟫ | 𝓕 s] =ᵐ[P] fun ω ↦ ‖X s ω‖ ^ 2 := by
  have h := condExp_bilin_of_stronglyMeasurable_left (B := innerSL ℝ (E := F)) (m := 𝓕 s)
    (hX.stronglyAdapted s) ((hX2 s).integrable_inner (hX2 t)) (hX.integrable t)
  filter_upwards [h, hX.condExp_ae_eq hst] with ω h1 h2
  change P[fun ω ↦ innerSL ℝ (X s ω) (X t ω) | 𝓕 s] ω = _
  rw [h1, h2]
  exact real_inner_self_eq_norm_sq _

/-- **Orthogonality of martingale increments**: for a martingale `X` with square-integrable values
in a Hilbert space and `s ≤ t`, `E[‖X_t‖²] = E[‖X_s‖²] + E[‖X_t - X_s‖²]`. -/
lemma _root_.MeasureTheory.Martingale.integral_norm_sq_eq_add [IsFiniteMeasure P]
    (hX : Martingale X 𝓕 P) (hX2 : ∀ t, MemLp (X t) 2 P) {s t : ι} (hst : s ≤ t) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P = ∫ ω, ‖X s ω‖ ^ 2 ∂P + ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P := by
  have h_int_sq (t : ι) : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) P :=
    (hX2 t).integrable_norm_pow two_ne_zero
  have h_int_inner : Integrable (fun ω ↦ ⟪X s ω, X t ω⟫) P := (hX2 s).integrable_inner (hX2 t)
  have h_inner : ∫ ω, ⟪X s ω, X t ω⟫ ∂P = ∫ ω, ‖X s ω‖ ^ 2 ∂P := by
    rw [← integral_condExp (𝓕.le s)]
    exact integral_congr_ae (hX.condExp_inner hX2 hst)
  have h_eq : (fun ω ↦ ‖X t ω - X s ω‖ ^ 2)
      = fun ω ↦ ‖X t ω‖ ^ 2 - 2 * ⟪X s ω, X t ω⟫ + ‖X s ω‖ ^ 2 := by
    ext ω
    rw [norm_sub_sq_real, real_inner_comm]
  have h_int : Integrable (fun ω ↦ ‖X t ω‖ ^ 2 - 2 * ⟪X s ω, X t ω⟫) P :=
    (h_int_sq t).sub (h_int_inner.const_mul 2)
  rw [h_eq, integral_add h_int (h_int_sq s), integral_sub (h_int_sq t) (h_int_inner.const_mul 2),
    integral_const_mul, h_inner]
  ring

end InnerProduct

section Hilbert

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {X : ι → Ω → F}

namespace IsSquareIntegrable

/-- For a square-integrable martingale `X` with values in a Hilbert space and `s ≤ t`,
`E[‖X_t - X_s‖² | 𝓕_s] = E[⟨X⟩_t - ⟨X⟩_s | 𝓕_s]`. -/
theorem condExp_norm_sub_sq (hX : IsSquareIntegrable X 𝓕 P) {s t : ι} (hst : s ≤ t) :
    P[fun ω ↦ ‖X t ω - X s ω‖ ^ 2 | 𝓕 s]
      =ᵐ[P] P[fun ω ↦ ⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω | 𝓕 s] := by
  set N : ι → Ω → ℝ := fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω with hN_def
  have hN : Martingale N 𝓕 P := hX.martingale_sq_norm_sub_predQuadVariation
  have hXs : StronglyMeasurable[𝓕 s] (fun ω ↦ ‖X s ω‖ ^ 2) :=
    (hX.martingale.stronglyAdapted s).norm.pow 2
  set A : Ω → ℝ := ⟨X; P, 𝓕⟩ₘ t - ⟨X; P, 𝓕⟩ₘ s with hA_def
  set C : Ω → ℝ := (fun ω ↦ ⟪X s ω, X t ω⟫) - fun ω ↦ ‖X s ω‖ ^ 2 with hC_def
  have h_eq : (fun ω ↦ ‖X t ω - X s ω‖ ^ 2) = A + (N t - N s) - (2 : ℝ) • C := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hN_def, hA_def, hC_def]
    rw [norm_sub_sq_real, real_inner_comm]
    ring
  have h_int_A : Integrable A P :=
    (hX.integrable_predQuadVariation t).sub (hX.integrable_predQuadVariation s)
  have h_int_N : Integrable (N t - N s) P := (hN.integrable t).sub (hN.integrable s)
  have h_int_C : Integrable C P :=
    ((hX.memLp_two s).integrable_inner (hX.memLp_two t)).sub (hX.integrable_sq s)
  -- the conditional expectations of the martingale increment and of the cross term vanish
  have hN_zero : P[N t - N s | 𝓕 s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hN.integrable t) (hN.integrable s) (𝓕 s),
      hN.condExp_ae_eq hst] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, condExp_of_stronglyMeasurable (𝓕.le s) (hN.stronglyAdapted s)
      (hN.integrable s), sub_self, Pi.zero_apply]
  have hC_zero : P[C | 𝓕 s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub ((hX.memLp_two s).integrable_inner (hX.memLp_two t))
      (hX.integrable_sq s) (𝓕 s),
      hX.martingale.condExp_inner hX.memLp_two hst] with ω h1 h2
    rw [h1, Pi.sub_apply, h2, condExp_of_stronglyMeasurable (𝓕.le s) hXs
      (hX.integrable_sq s), sub_self, Pi.zero_apply]
  rw [h_eq]
  filter_upwards [condExp_sub (h_int_A.add h_int_N) (h_int_C.smul (2 : ℝ)) (𝓕 s),
    condExp_add h_int_A h_int_N (𝓕 s), condExp_smul (μ := P) (2 : ℝ) C (𝓕 s), hN_zero,
    hC_zero] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, Pi.add_apply, Pi.smul_apply, h4, h5]
  simp only [Pi.zero_apply, add_zero, smul_zero, sub_zero]
  rfl

/-- For a square-integrable martingale `X` with values in a Hilbert space, `s ≤ t` and
`A ∈ 𝓕 s`, `E[1_A ‖X_t - X_s‖²] = E[1_A (⟨X⟩_t - ⟨X⟩_s)]`. -/
theorem setIntegral_norm_sub_sq (hX : IsSquareIntegrable X 𝓕 P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, ‖X t ω - X s ω‖ ^ 2 ∂P = ∫ ω in A, (⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω) ∂P := by
  have h_int : Integrable (fun ω ↦ ‖X t ω - X s ω‖ ^ 2) P :=
    ((hX.memLp_two t).sub (hX.memLp_two s)).integrable_norm_pow two_ne_zero
  rw [← setIntegral_condExp (𝓕.le s) h_int hA,
    ← setIntegral_condExp (𝓕.le s) (f := fun ω ↦ ⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω)
      ((hX.integrable_predQuadVariation t).sub (hX.integrable_predQuadVariation s)) hA]
  exact setIntegral_congr_ae (𝓕.le s _ hA) ((hX.condExp_norm_sub_sq hst).mono fun ω h _ ↦ h)

/-- The Doléans measure of the predictable quadratic variation of a square-integrable martingale
`X` with values in a Hilbert space gives mass `E[1_A ‖X_t - X_s‖²]` to `(s, t] × A` for
`A ∈ 𝓕 s`. -/
lemma predQuadVariationMeasure_Ioc_prod_eq_norm_sub_sq (hX : IsSquareIntegrable X 𝓕 P) {s t : ι}
    (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    predQuadVariationMeasure X P 𝓕 (Set.Ioc s t ×ˢ A)
      = ENNReal.ofReal (∫ ω in A, ‖X t ω - X s ω‖ ^ 2 ∂P) := by
  rw [ProbabilityTheory.predQuadVariationMeasure_Ioc_prod hX.integrable_predQuadVariation hst
    (𝓕.le s _ hA), hX.setIntegral_norm_sub_sq hst hA]

/-- For a square-integrable martingale `X` with values in a Hilbert space, `s ≤ t` and a bounded
`𝓕 s`-measurable `g`, `E[g ‖X_t - X_s‖²] = E[g (⟨X⟩_t - ⟨X⟩_s)]`. -/
theorem integral_mul_norm_sub_sq (hX : IsSquareIntegrable X 𝓕 P) {s t : ι} (hst : s ≤ t)
    {g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 s] g) {C : ℝ} (hgC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω * ‖X t ω - X s ω‖ ^ 2 ∂P
      = ∫ ω, g ω * (⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω) ∂P := by
  have hg_bdd : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C := ae_of_all _ fun ω ↦ by simpa using hgC ω
  have hg_meas : AEStronglyMeasurable g P := (hg.mono (𝓕.le s)).aestronglyMeasurable
  have h_int₁ : Integrable (fun ω ↦ ‖X t ω - X s ω‖ ^ 2) P :=
    ((hX.memLp_two t).sub (hX.memLp_two s)).integrable_norm_pow two_ne_zero
  have h_int₂ : Integrable (fun ω ↦ ⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω) P :=
    (hX.integrable_predQuadVariation t).sub (hX.integrable_predQuadVariation s)
  rw [← integral_condExp (𝓕.le s), ← integral_condExp (𝓕.le s)
    (f := fun ω ↦ g ω * (⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω))]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg (h_int₁.bdd_mul hg_meas hg_bdd) h_int₁,
    condExp_mul_of_stronglyMeasurable_left hg (h_int₂.bdd_mul hg_meas hg_bdd) h_int₂,
    hX.condExp_norm_sub_sq hst] with ω h1 h2 h3
  change P[g * fun ω ↦ ‖X t ω - X s ω‖ ^ 2 | 𝓕 s] ω
    = P[g * fun ω ↦ ⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω | 𝓕 s] ω
  rw [h1, h2, Pi.mul_apply, Pi.mul_apply, h3]

end IsSquareIntegrable

/-! ### Predictable quadratic covariation -/

section Covariation

variable {X' Y : ι → Ω → F}

/-- For locally square-integrable processes `X` and `Y` with càdlàg paths in a Hilbert space,
`⟪X, Y⟫ - ⟨X, Y⟩` is a local martingale: the predictable quadratic covariation is the compensator of
the inner product. -/
theorem isLocalMartingale_inner_sub_predQuadCovariation (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    IsLocalMartingale (fun t ω ↦ ⟪X t ω, Y t ω⟫ - ⟨X, Y; P, 𝓕⟩ₘ t ω) 𝓕 P := by
  have h := (((isLocalMartingale_sq_norm_sub_predQuadVariation (hX.add hY)
    fun ω ↦ (hX_cadlag ω).add (hY_cadlag ω)).sub
    (isLocalMartingale_sq_norm_sub_predQuadVariation hX hX_cadlag)).sub
    (isLocalMartingale_sq_norm_sub_predQuadVariation hY hY_cadlag)).const_smul (2⁻¹ : ℝ)
  convert h using 1
  ext t ω
  simp only [predQuadCovariation, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
    smul_eq_mul, Pi.ofNat_apply]
  rw [norm_add_sq_real]
  ring

/-- The properties of the predictable quadratic variation used to compare compensators: it is
predictable, with càdlàg monotone paths and locally integrable supremum. -/
lemma isCompensator_predQuadVariation (Z : ι → Ω → F) :
    IsStronglyPredictable 𝓕 ⟨Z; P, 𝓕⟩ₘ ∧ (∀ ω, IsCadlag (⟨Z; P, 𝓕⟩ₘ · ω)) ∧
      (∀ ω, Monotone (⟨Z; P, 𝓕⟩ₘ · ω)) ∧ HasLocallyIntegrableSup ⟨Z; P, 𝓕⟩ₘ 𝓕 P :=
  ⟨isStronglyPredictable_predQuadVariation, isCadlag_predQuadVariation,
    monotone_predQuadVariation, hasLocallyIntegrableSup_predQuadVariation⟩

omit [Approximable 𝓕 P] in
/-- The sum of two predictable processes with càdlàg monotone paths and locally integrable supremum
is a predictable process with càdlàg monotone paths and locally integrable supremum. -/
lemma isCompensator_add {A B : ι → Ω → ℝ}
    (hA : IsStronglyPredictable 𝓕 A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧
      HasLocallyIntegrableSup A 𝓕 P)
    (hB : IsStronglyPredictable 𝓕 B ∧ (∀ ω, IsCadlag (B · ω)) ∧ (∀ ω, Monotone (B · ω)) ∧
      HasLocallyIntegrableSup B 𝓕 P) :
    IsStronglyPredictable 𝓕 (A + B) ∧ (∀ ω, IsCadlag ((A + B) · ω)) ∧
      (∀ ω, Monotone ((A + B) · ω)) ∧ HasLocallyIntegrableSup (A + B) 𝓕 P :=
  ⟨hA.1.add hB.1, fun ω ↦ (hA.2.1 ω).add (hB.2.1 ω), fun ω ↦ (hA.2.2.1 ω).add (hB.2.2.1 ω),
    hA.2.2.2.add hB.2.2.2 hA.1.stronglyAdapted (fun ω ↦ (hA.2.1 ω).isRightContinuous)
      hB.1.stronglyAdapted (fun ω ↦ (hB.2.1 ω).isRightContinuous)⟩

omit [Approximable 𝓕 P] in
/-- A nonnegative multiple of a predictable process with càdlàg monotone paths and locally
integrable supremum is a predictable process with càdlàg monotone paths and locally integrable
supremum. -/
lemma isCompensator_const_smul {A : ι → Ω → ℝ}
    (hA : IsStronglyPredictable 𝓕 A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧
      HasLocallyIntegrableSup A 𝓕 P) {c : ℝ} (hc : 0 ≤ c) :
    IsStronglyPredictable 𝓕 (c • A) ∧ (∀ ω, IsCadlag ((c • A) · ω)) ∧
      (∀ ω, Monotone ((c • A) · ω)) ∧ HasLocallyIntegrableSup (c • A) 𝓕 P :=
  ⟨hA.1.const_smul c, fun ω ↦ (hA.2.1 ω).const_smul c,
    fun ω _ _ h ↦ smul_le_smul_of_nonneg_left (hA.2.2.1 ω h) hc,
    hA.2.2.2.const_smul hA.1.stronglyAdapted (fun ω ↦ (hA.2.1 ω).isRightContinuous) c⟩

/-- The predictable quadratic covariation is additive in its first argument, up to
indistinguishability. -/
theorem predQuadCovariation_add_left (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX' : IsLocallySquareIntegrable X' 𝓕 P) (hY : IsLocallySquareIntegrable Y 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX'_cadlag : ∀ ω, IsCadlag (X' · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X + X', Y; P, 𝓕⟩ₘ t ω = ⟨X, Y; P, 𝓕⟩ₘ t ω + ⟨X', Y; P, 𝓕⟩ₘ t ω := by
  have hXX'_cadlag (ω : Ω) : IsCadlag ((X + X') · ω) := (hX_cadlag ω).add (hX'_cadlag ω)
  -- `⟨X + X', Y⟩ - ⟨X, Y⟩ - ⟨X', Y⟩ = A₁ - A₂` for two compensators `A₁` and `A₂`
  set A₁ := (2⁻¹ : ℝ) • (⟨X + X' + Y; P, 𝓕⟩ₘ + ⟨X; P, 𝓕⟩ₘ + ⟨X'; P, 𝓕⟩ₘ + ⟨Y; P, 𝓕⟩ₘ)
  set A₂ := (2⁻¹ : ℝ) • (⟨X + X'; P, 𝓕⟩ₘ + ⟨X + Y; P, 𝓕⟩ₘ + ⟨X' + Y; P, 𝓕⟩ₘ)
  have h_eq : A₁ - A₂ = ⟨X + X', Y; P, 𝓕⟩ₘ - (⟨X, Y; P, 𝓕⟩ₘ + ⟨X', Y; P, 𝓕⟩ₘ) := by
    ext t ω
    simp only [A₁, A₂, predQuadCovariation, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      Pi.div_apply, smul_eq_mul, Pi.ofNat_apply]
    ring
  have h_mart : IsLocalMartingale (A₁ - A₂) 𝓕 P := by
    have h := ((isLocalMartingale_inner_sub_predQuadCovariation hX hY hX_cadlag hY_cadlag).add
      (isLocalMartingale_inner_sub_predQuadCovariation hX' hY hX'_cadlag hY_cadlag)).sub
      (isLocalMartingale_inner_sub_predQuadCovariation (hX.add hX') hY hXX'_cadlag hY_cadlag)
    rw [h_eq]
    convert h using 1
    ext t ω
    simp only [Pi.sub_apply, Pi.add_apply, inner_add_left]
    ring
  have hA₁ := isCompensator_const_smul (P := P) (𝓕 := 𝓕) (c := 2⁻¹) (isCompensator_add
    (isCompensator_add (isCompensator_add (isCompensator_predQuadVariation (X + X' + Y))
    (isCompensator_predQuadVariation X)) (isCompensator_predQuadVariation X'))
    (isCompensator_predQuadVariation Y)) (by norm_num)
  have hA₂ := isCompensator_const_smul (P := P) (𝓕 := 𝓕) (c := 2⁻¹) (isCompensator_add
    (isCompensator_add (isCompensator_predQuadVariation (X + X'))
    (isCompensator_predQuadVariation (X + Y))) (isCompensator_predQuadVariation (X' + Y)))
    (by norm_num)
  have h := indistinguishable_of_isLocalMartingale_sub hA₁.1
    (fun ω ↦ (hA₁.2.1 ω).isRightContinuous) hA₁.2.2.1 hA₁.2.2.2 hA₂.1
    (fun ω ↦ (hA₂.2.1 ω).isRightContinuous) hA₂.2.2.1 hA₂.2.2.2
    (ae_of_all _ fun ω ↦ by simp) h_mart
  filter_upwards [h] with ω hω t
  have h₁ : A₁ t ω = A₂ t ω := hω t
  have h₂ := congr_fun (congr_fun h_eq t) ω
  simp only [Pi.sub_apply, Pi.add_apply] at h₂
  linarith

end Covariation

end Hilbert

section Examples

/-! The results apply to discrete and continuous time. -/

open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSquareIntegrable X 𝓕 P) :
    Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 𝓕 P ∧
      UniformIntegrable (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 1 P :=
  ⟨hX.martingale_sq_norm_sub_predQuadVariation,
    hX.uniformIntegrable_sq_norm_sub_predQuadVariation⟩

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSquareIntegrable X 𝓕 P) :
    Martingale (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 𝓕 P ∧
      UniformIntegrable (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 1 P :=
  ⟨hX.martingale_sq_norm_sub_predQuadVariation,
    hX.uniformIntegrable_sq_norm_sub_predQuadVariation⟩

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSquareIntegrable X 𝓕 P) {s t : ℕ} (hst : s ≤ t) :
    P[fun ω ↦ ‖X t ω - X s ω‖ ^ 2 | 𝓕 s]
      =ᵐ[P] P[fun ω ↦ ⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω | 𝓕 s] :=
  hX.condExp_norm_sub_sq hst

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSquareIntegrable X 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ ‖X t ω - X s ω‖ ^ 2 | 𝓕 s]
      =ᵐ[P] P[fun ω ↦ ⟨X; P, 𝓕⟩ₘ t ω - ⟨X; P, 𝓕⟩ₘ s ω | 𝓕 s] :=
  hX.condExp_norm_sub_sq hst

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X Y : ℝ≥0 → Ω → F}
    (hX : IsLocallySquareIntegrable X 𝓕 P) (hY : IsLocallySquareIntegrable Y 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    IsLocalMartingale (fun t ω ↦ ⟪X t ω, Y t ω⟫ - ⟨X, Y; P, 𝓕⟩ₘ t ω) 𝓕 P :=
  isLocalMartingale_inner_sub_predQuadCovariation hX hY hX_cadlag hY_cadlag

end Examples

end ProbabilityTheory
