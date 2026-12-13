/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.HilbertSemimartingale.Decomposition
public import BrownianMotion.Ito.ContinuousPart

/-!
# The quadratic variation of a semimartingale and its continuous part

For a semimartingale `X` with values in a Hilbert space, we show that the quadratic variation
`[X] = ‖X‖² - ‖X_⊥‖² - 2 ∫ ⟪X₋, dX⟫` is `⟨Xᶜ⟩ + ∑_{s ≤ ·} ‖ΔX_s‖²`, where `Xᶜ` is the continuous
martingale part of `X` (Métivier, 26.5). In particular, the continuous part `[X] - ∑ ‖ΔX‖²` of
`[X]` is the predictable quadratic variation `⟨Xᶜ⟩`, and the three definitions of the quadratic
variation of a martingale agree: `semimartQuadVariation` (for semimartingales), `quadVariation`
(for square-integrable martingales) and `localQuadVariation` (for locally square-integrable
martingales).

The proof goes through the structure of purely discontinuous martingales.

1. For a square-integrable martingale `A`, `E [A]_t = E ‖A_t‖² - E ‖A_⊥‖²`.
2. **Jump detection**: a square-integrable martingale orthogonal to all square-integrable
   martingales of finite variation has no jumps. Jumps at predictable times are detected by
   single centered jumps, jumps at totally inaccessible times by compensated single jumps.
3. Hence the square-integrable martingales of finite variation are dense among the purely
   discontinuous ones. The continuous nondecreasing process `[K] - ∑ ‖ΔK‖²` does not change when a
   process of finite variation is subtracted from `K`, and its expectation is bounded by
   `4 ‖K - C‖²` for every martingale `C` of finite variation: `[K] = ∑ ‖ΔK‖²` for a purely
   discontinuous `K`.
4. For a square-integrable martingale `M = Mᶜ + Mᵈ`, `‖Mᶜ‖² - ([M] - ∑ ‖ΔM‖²)` is a local
   martingale, hence `[M] - ∑ ‖ΔM‖² = ⟨Mᶜ⟩`. Localization and the locality of `[·]` extend this to
   locally square-integrable martingales, and then to semimartingales.

## Main statements

* `IsSquareIntegrable.integral_semimartQuadVariation`: `E [A]_t = E ‖A_t‖² - E ‖A_⊥‖²`.
* `IsSquareIntegrable.integral_semimartCovariation`:
  `E [A, C]_t = E ⟪A_t, C_t⟫ - E ⟪A_⊥, C_⊥⟫`.
* `IsSquareIntegrable.ae_jump_eq_zero_of_forall_hasFiniteVariation`: jump detection.
* `IsPurelyDiscontinuous.exists_hasFiniteVariation_norm_sub_lt`: density of the martingales of
  finite variation among the purely discontinuous martingales.
* `IsSquareIntegrable.ae_semimartQuadVariation_eq_jumpSqSum_of_isPurelyDiscontinuous`:
  `[K] = ∑ ‖ΔK‖²` for a purely discontinuous square-integrable martingale `K`.
* `IsSquareIntegrable.semimartQuadVariation_indistinguishable`: `[M] = quadVariation M` for a
  square-integrable martingale.
* `IsSquareIntegrable.martingale_sq_norm_sub_quadVariation`,
  `IsSquareIntegrable.martingale_quadVariation_sub_predQuadVariation`: `‖M‖² - [M]` and
  `[M] - ⟨M⟩` are martingales.
* `IsLocallySquareIntegrable.semimartQuadVariation_indistinguishable`: `[M] = localQuadVariation M`
  for a locally square-integrable martingale.
* `IsSemimartingale.ae_semimartQuadVariation_eq`: `[X] = ⟨Xᶜ⟩ + ∑ ‖ΔX‖²` for a semimartingale.
* `IsSemimartingale.ae_semimartQuadVariation_eq_of_forall_le`: locality of `[·]`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 18.6, 25.2, 26.5.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, Chapter I, §4.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

section Expectation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {A C : ι → Ω → F}

/-- **Expectation of the quadratic variation** of a square-integrable martingale: `[A]_t` is
integrable and `E [A]_t = E ‖A_t‖² - E ‖A_⊥‖²`. The process `‖A‖² - ‖A_⊥‖² - [A] = 2 ∫ ⟪A₋, dA⟫` is
a local martingale vanishing at `⊥`; we localize and pass to the limit, by dominated convergence
for `‖A‖²` (Doob's inequality) and by monotone convergence for `[A]`. -/
theorem IsSquareIntegrable.integral_semimartQuadVariation (hA : IsSquareIntegrable A 𝓕 P)
    (t : ι) :
    Integrable (semimartQuadVariation A 𝓕 P t) P ∧
      ∫ ω, semimartQuadVariation A 𝓕 P t ω ∂P
        = ∫ ω, ‖A t ω‖ ^ 2 ∂P - ∫ ω, ‖A ⊥ ω‖ ^ 2 ∂P := by
  classical
  have hA_ad : StronglyAdapted 𝓕 A := hA.martingale.stronglyAdapted
  have hAs : IsSemimartingale A 𝓕 P := hA.martingale.isSemimartingale hA.cadlag
  set Q := semimartQuadVariation A 𝓕 P
  -- the stochastic integral `∫ ⟪A₋, dA⟫`, as a locally square-integrable martingale
  obtain ⟨Z, hZ, -, -, hZI⟩ :=
    hA.isLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_leftLimProcess
      hA_ad hA.cadlag hA_ad hA.cadlag (innerSL ℝ)
  obtain ⟨τ, hτ, hτ_mono, hτZ⟩ := isStable_isSquareIntegrable.exists_monotone_localSeq hZ
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτZ
  -- `Q = R - 2 Z`
  set R : ι → Ω → ℝ := fun s ω ↦ ‖A s ω‖ ^ 2 - ‖A ⊥ ω‖ ^ 2
  have hQRZ : ∀ᵐ ω ∂P, ∀ s, Q s ω = R s ω - 2 * Z s ω := by
    filter_upwards [hZI] with ω hω s
    simp only [Q, R, semimartQuadVariation, hω s]
  have hZ_bot : ∀ᵐ ω ∂P, Z ⊥ ω = 0 := by
    filter_upwards [hZI] with ω hω
    rw [hω ⊥, stochIntegral_bot, Pi.zero_apply]
  have hR_ad : StronglyAdapted 𝓕 R := fun s ↦ ((hA_ad s).norm.pow 2).sub
    (((hA_ad ⊥).mono (𝓕.mono bot_le)).norm.pow 2)
  have hR_rc (ω : Ω) : IsRightContinuous (R · ω) := fun s ↦
    (((hA.cadlag ω).isRightContinuous s).norm.pow 2).sub continuousWithinAt_const
  -- the integrable bound of `R` given by Doob's inequality
  have h_sup_meas : Measurable fun ω ↦ ⨆ s, ‖A s ω‖ₑ :=
    measurable_iSup_enorm P hA_ad hA.isRightContinuous
  have h_sup_fin : ∫⁻ ω, (⨆ s, ‖A s ω‖ₑ) ^ 2 ∂P ≠ ∞ :=
    (hA.lintegral_iSup_sq_le_enorm_mk.trans_lt (by finiteness)).ne
  have h_sup_ae : ∀ᵐ ω ∂P, (⨆ s, ‖A s ω‖ₑ) ≠ ∞ := by
    filter_upwards [ae_lt_top (h_sup_meas.pow_const 2) h_sup_fin] with ω hω h_top
    rw [h_top, ENNReal.top_pow two_ne_zero] at hω
    exact lt_irrefl _ hω
  set G : Ω → ℝ := fun ω ↦ ((⨆ s, ‖A s ω‖ₑ) ^ 2).toReal + ‖A ⊥ ω‖ ^ 2
  have hG_int : Integrable G P :=
    (integrable_toReal_of_lintegral_ne_top (h_sup_meas.pow_const 2).aemeasurable h_sup_fin).add
      (hA.integrable_sq ⊥)
  have hRG : ∀ᵐ ω ∂P, ∀ s, ‖R s ω‖ ≤ G ω := by
    filter_upwards [h_sup_ae] with ω hω s
    have h1 : ‖A s ω‖ ≤ (⨆ s, ‖A s ω‖ₑ).toReal := by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hω (le_iSup (fun s ↦ ‖A s ω‖ₑ) s)
    have h2 : ‖A s ω‖ ^ 2 ≤ ((⨆ s, ‖A s ω‖ₑ) ^ 2).toReal := by
      rw [ENNReal.toReal_pow]
      gcongr
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖A s ω‖, sq_nonneg ‖A ⊥ ω‖]
  -- the stopped processes
  set f : ℕ → Ω → ℝ := fun n ↦ stopIndicator (τ n) Q t
  set g : ℕ → Ω → ℝ := fun n ↦ stopIndicator (τ n) R t
  have hg_meas (n : ℕ) : AEStronglyMeasurable (g n) P :=
    ((stronglyAdapted_stopIndicator hR_ad hR_rc (hτ.isStoppingTime n) t).mono
      (𝓕.le t)).aestronglyMeasurable
  have hg_le (n : ℕ) : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ G ω := by
    filter_upwards [hRG] with ω hω
    simp only [g, stopIndicator_apply]
    split_ifs
    · exact hω _
    · simpa using (norm_nonneg _).trans (hω ⊥)
  have hg_int (n : ℕ) : Integrable (g n) P := hG_int.mono' (hg_meas n) (hg_le n)
  have hfg (n : ℕ) : f n =ᵐ[P] fun ω ↦ g n ω - 2 * stopIndicator (τ n) Z t ω := by
    filter_upwards [hQRZ] with ω hω
    simp only [f, g, stopIndicator_apply]
    split_ifs
    · exact hω _
    · simp
  have hS_int (n : ℕ) : ∫ ω, stopIndicator (τ n) Z t ω ∂P = 0 := by
    have h := (hτZ n).martingale.setIntegral_eq (bot_le (a := t)) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [← h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hZ_bot] with ω hω
    simp [stopIndicator_bot_apply, hω]
  have hf_int (n : ℕ) : Integrable (f n) P :=
    ((hg_int n).sub (((hτZ n).martingale.integrable t).const_mul 2)).congr (hfg n).symm
  have hf_eq (n : ℕ) : ∫ ω, f n ω ∂P = ∫ ω, g n ω ∂P := by
    rw [integral_congr_ae (hfg n), integral_sub (hg_int n)
      (((hτZ n).martingale.integrable t).const_mul 2), integral_const_mul, hS_int n, mul_zero,
      sub_zero]
  -- the limits along the localizing sequence
  have h_event : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (t : WithTop ι) < τ n ω := by
    filter_upwards [hτ.tendsto_top] with ω hω
    exact hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))
  have hg_lim : Tendsto (fun n ↦ ∫ ω, g n ω ∂P) atTop (𝓝 (∫ ω, R t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence G hg_meas hG_int hg_le ?_
    filter_upwards [h_event] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    exact (stopIndicator_apply_of_lt (X := R) hn).symm
  -- monotonicity and nonnegativity of `f n`
  have hf_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ f n ω := by
    filter_upwards [hAs.ae_monotone_semimartQuadVariation,
      hAs.ae_semimartQuadVariation_nonneg] with ω hm h0 n m hnm
    simp only [f, stopIndicator_apply]
    split_ifs with h1 h2 h2
    · refine hm ?_
      have hle : min (t : WithTop ι) (τ n ω) ≤ min (t : WithTop ι) (τ m ω) :=
        min_le_min_left _ (hτ_mono ω hnm)
      have hn' : min (t : WithTop ι) (τ n ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top
        (min_le_left _ _)
      have hm' : min (t : WithTop ι) (τ m ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top
        (min_le_left _ _)
      rw [← WithTop.coe_le_coe, WithTop.coe_untopA hn', WithTop.coe_untopA hm']
      exact hle
    · exact absurd (h1.trans_le (hτ_mono ω hnm)) h2
    · exact h0 _
    · exact le_rfl
  have hf_nonneg (n : ℕ) : 0 ≤ᵐ[P] f n := by
    filter_upwards [hAs.ae_semimartQuadVariation_nonneg] with ω h0
    simp only [f, stopIndicator_apply, Pi.zero_apply]
    split_ifs
    · exact h0 _
    · exact le_rfl
  have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (Q t ω)) := by
    filter_upwards [h_event] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    exact (stopIndicator_apply_of_lt (X := Q) hn).symm
  -- monotone convergence for `f n`
  have h_lint : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Q t ω) ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hf_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (hf_mono.mono fun ω h n m hnm ↦ ENNReal.ofReal_le_ofReal (h hnm))
      (hf_lim.mono fun ω h ↦ (ENNReal.continuous_ofReal.tendsto _).comp h)
  have h_lint' : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, R t ω ∂P))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hg_lim).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [← hf_eq n, ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_nonneg n)]
  have h_eq := tendsto_nhds_unique h_lint h_lint'
  have hQ_nonneg : 0 ≤ᵐ[P] Q t := hAs.ae_semimartQuadVariation_nonneg.mono fun ω h ↦ h t
  have hQ_meas : AEStronglyMeasurable (Q t) P :=
    ((hAs.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  have hQ_int : Integrable (Q t) P := by
    refine ⟨hQ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hQ_nonneg, h_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hQ_int, ?_⟩
  have hR_int_nonneg : 0 ≤ ∫ ω, R t ω ∂P := by
    refine ge_of_tendsto hg_lim (Eventually.of_forall fun n ↦ ?_)
    rw [← hf_eq n]
    exact integral_nonneg_of_ae (hf_nonneg n)
  rw [integral_eq_lintegral_of_nonneg_ae hQ_nonneg hQ_meas, h_eq,
    ENNReal.toReal_ofReal hR_int_nonneg]
  exact integral_sub (hA.integrable_sq t) (hA.integrable_sq ⊥)

/-- **Expectation of the covariation** of square-integrable martingales: `[A, C]_t` is integrable
and `E [A, C]_t = E ⟪A_t, C_t⟫ - E ⟪A_⊥, C_⊥⟫`, by polarization. -/
theorem IsSquareIntegrable.integral_semimartCovariation (hA : IsSquareIntegrable A 𝓕 P)
    (hC : IsSquareIntegrable C 𝓕 P) (t : ι) :
    Integrable (semimartCovariation A C 𝓕 P t) P ∧
      ∫ ω, semimartCovariation A C 𝓕 P t ω ∂P
        = ∫ ω, ⟪A t ω, C t ω⟫ ∂P - ∫ ω, ⟪A ⊥ ω, C ⊥ ω⟫ ∂P := by
  have hAs : IsSemimartingale A 𝓕 P := hA.martingale.isSemimartingale hA.cadlag
  have hCs : IsSemimartingale C 𝓕 P := hC.martingale.isSemimartingale hC.cadlag
  obtain ⟨hAC_int, hAC_eq⟩ := (hA.add hC).integral_semimartQuadVariation t
  obtain ⟨hA_int, hA_eq⟩ := hA.integral_semimartQuadVariation t
  obtain ⟨hC_int, hC_eq⟩ := hC.integral_semimartQuadVariation t
  have h_ae : semimartCovariation A C 𝓕 P t =ᵐ[P] fun ω ↦ (semimartQuadVariation (A + C) 𝓕 P t ω
      - semimartQuadVariation A 𝓕 P t ω - semimartQuadVariation C 𝓕 P t ω) / 2 := by
    filter_upwards [hAs.ae_semimartQuadVariation_add hCs] with ω hω
    rw [hω t]
    ring
  have h_int : Integrable (semimartCovariation A C 𝓕 P t) P :=
    (((hAC_int.sub hA_int).sub hC_int).div_const 2).congr h_ae.symm
  refine ⟨h_int, ?_⟩
  have hsq (X : ι → Ω → F) (hX : IsSquareIntegrable X 𝓕 P) (u : ι) :
      Integrable (fun ω ↦ ‖X u ω‖ ^ 2) P := hX.integrable_sq u
  have hin (u : ι) : Integrable (fun ω ↦ ⟪A u ω, C u ω⟫) P := integrable_inner hA hC u
  have h_norm (u : ι) : (fun ω ↦ ‖(A + C) u ω‖ ^ 2)
      = fun ω ↦ ‖A u ω‖ ^ 2 + 2 * ⟪A u ω, C u ω⟫ + ‖C u ω‖ ^ 2 := by
    ext ω
    rw [Pi.add_apply, Pi.add_apply, norm_add_sq_real]
  rw [integral_congr_ae h_ae, integral_div,
    integral_sub (f := fun ω ↦ semimartQuadVariation (A + C) 𝓕 P t ω
      - semimartQuadVariation A 𝓕 P t ω) (hAC_int.sub hA_int) hC_int,
    integral_sub hAC_int hA_int, hAC_eq, hA_eq, hC_eq, h_norm t, h_norm ⊥,
    integral_add (f := fun ω ↦ ‖A t ω‖ ^ 2 + 2 * ⟪A t ω, C t ω⟫)
      ((hsq A hA t).add ((hin t).const_mul 2)) (hsq C hC t),
    integral_add (hsq A hA t) ((hin t).const_mul 2),
    integral_add (f := fun ω ↦ ‖A ⊥ ω‖ ^ 2 + 2 * ⟪A ⊥ ω, C ⊥ ω⟫)
      ((hsq A hA ⊥).add ((hin ⊥).const_mul 2)) (hsq C hC ⊥),
    integral_add (hsq A hA ⊥) ((hin ⊥).const_mul 2), integral_const_mul, integral_const_mul]
  ring

end Expectation

section JumpDetection

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {A C R : ι → Ω → F}

-- TODO: move to `BrownianMotion/MartingaleStructure/CompensatorJump.lean`
omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A predictable càdlàg process which does not jump at predictable times has no jumps. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.ae_jump_eq_zero_of_forall_jumpAt
    (hC : IsStronglyPredictable 𝓕 C) (hC_cadlag : ∀ ω, IsCadlag (C · ω))
    (h : ∀ S, IsPredictableTime 𝓕 S → jumpAt C S =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t = 0 := by
  obtain ⟨S, hS, -, hS_eq⟩ := exists_isPredictableTime_jumpSet_eq P hC hC_cadlag
  filter_upwards [ae_all_iff.2 fun n ↦ h (S n) (hS n)] with ω hω t
  by_contra ht
  have hmem : (t, ω) ∈ ⋃ n, stochGraph (S n) := by
    rw [hS_eq]
    exact ht
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hmem
  have h0 := hω n
  rw [Pi.zero_apply, jumpAt_of_eq_coe (mem_stochGraph.1 hn).symm] at h0
  exact ht h0

-- TODO: move to `BrownianMotion/MartingaleStructure/CompensatorJump.lean`
/-- The compensator of a process which does not jump at predictable times has no jumps. -/
theorem IsCompensator.ae_jump_eq_zero (hC : IsCompensator A C 𝓕 P)
    (hA : ∀ S, IsPredictableTime 𝓕 S → jumpAt A S =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t = 0 := by
  refine hC.isStronglyPredictable.ae_jump_eq_zero_of_forall_jumpAt
    hC.hasFiniteVariation.isCadlag fun S hS ↦ ?_
  have h_int : Integrable (jumpAt A S) P := (integrable_zero _ _ P).congr (hA S hS).symm
  exact (hC.jumpAt_ae_eq_condExp hS h_int).trans
    ((condExp_congr_ae (hA S hS)).trans (Eq.eventuallyEq condExp_zero))

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Orthogonality to the square-integrable martingales of finite variation vanishing at `⊥` and
jumping only on a set `J`, in the Hilbert space of square-integrable martingales, gives the
orthogonality at every finite time. -/
lemma IsSquareIntegrable.integral_inner_eq_zero_of_forall_hasFiniteVariation
    (hR : IsSquareIntegrable R 𝓕 P) {J : Set (ι × Ω)}
    (h : ∀ C, IsSquareIntegrable C 𝓕 P → HasFiniteVariation C →
      (∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t ≠ 0 → (t, ω) ∈ J) → (∀ᵐ ω ∂P, C ⊥ ω = 0) →
      ∫ ω, ⟪𝓕.limitProcess R P ω, 𝓕.limitProcess C P ω⟫ ∂P = 0)
    {C : ι → Ω → F} (hC : IsSquareIntegrable C 𝓕 P) (hC_fv : HasFiniteVariation C)
    (hC_jump : ∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t ≠ 0 → (t, ω) ∈ J)
    (hC_bot : ∀ᵐ ω ∂P, C ⊥ ω = 0) (t : ι) :
    ∫ ω, ⟪R t ω, C t ω⟫ ∂P = 0 := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [hC_bot] with ω hω
    simp [hω]
  have ht' : (⊥ : WithTop ι) < (t : WithTop ι) := by
    rw [← WithTop.coe_bot]
    exact WithTop.coe_lt_coe.2 (bot_lt_iff_ne_bot.2 ht)
  have hτ := isStoppingTime_const' 𝓕 (t : WithTop ι)
  set C' := MeasureTheory.stopIndicator (fun _ ↦ (t : WithTop ι)) C
  have hC' : IsSquareIntegrable C' 𝓕 P := by
    have := isStable_isSquareIntegrable C hC _ hτ
    rwa [stoppedProcess_indicator_eq_stopIndicator] at this
  have hC'_fv : HasFiniteVariation C' := by
    have := isStable_hasFiniteVariation C hC_fv _ hτ
    rwa [stoppedProcess_indicator_eq_stopIndicator] at this
  have h_lim : 𝓕.limitProcess C' P =ᵐ[P] C t := by
    filter_upwards [hC'.ae_tendsto_limitProcess] with ω hω
    refine tendsto_nhds_unique hω (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop t] with s hs
    dsimp only [C']
    rw [stopIndicator_apply, ite_eq_left ht', min_eq_right (WithTop.coe_le_coe.2 hs),
      WithTop.untopA_coe]
  have hC'_jump : ∀ᵐ ω ∂P, ∀ s, Δ (C' · ω) s ≠ 0 → (s, ω) ∈ J := by
    filter_upwards [hC_jump] with ω hω s hs
    refine hω s fun h0 ↦ hs ?_
    simp only [C', jump_stopIndicator, h0, ite_self]
  have hC'_bot : ∀ᵐ ω ∂P, C' ⊥ ω = 0 := by
    filter_upwards [hC_bot] with ω hω
    simp only [C', stopIndicator_bot_apply, hω]
    split_ifs <;> rfl
  have h1 := h C' hC' hC'_fv hC'_jump hC'_bot
  rw [integral_congr_ae (h_lim.mono fun ω hω ↦ by rw [hω])] at h1
  have h2 := hC.integral_inner_stoppedValue_limitProcess hR hτ (n := t) fun _ ↦ le_rfl
  simp only [stoppedValue, WithTop.untopA_coe] at h2
  calc ∫ ω, ⟪R t ω, C t ω⟫ ∂P = ∫ ω, ⟪C t ω, R t ω⟫ ∂P := by simp_rw [real_inner_comm]
    _ = ∫ ω, ⟪𝓕.limitProcess R P ω, C t ω⟫ ∂P := by rw [← h2]; simp_rw [real_inner_comm]
    _ = 0 := h1

/-- **Jump detection at a totally inaccessible time**: a square-integrable martingale `R` such that
`E ⟪R_t, C_t⟫ = 0` for every `t` and every square-integrable martingale `C` of finite variation
vanishing at `⊥` and jumping only on the graph of `T` does not jump at the totally inaccessible
time `T`. The jump `ΔR_T`, truncated at
level `k`, is the jump of the compensated single jump `C = ξ 1_{[[T, ∞[[} - Ã`, whose compensator
`Ã` is continuous, and `E ⟪R_t, C_t⟫ = E [R, C]_t = E [⟪ΔR_T, ξ⟫; T ≤ t]` after localization. -/
theorem IsSquareIntegrable.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime
    (hR : IsSquareIntegrable R 𝓕 P) {T : Ω → WithTop ι} (hT : IsTotallyInaccessibleTime 𝓕 T P)
    (h_t : ∀ C, IsSquareIntegrable C 𝓕 P → HasFiniteVariation C →
      (∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t ≠ 0 → T ω = t) → (∀ᵐ ω ∂P, C ⊥ ω = 0) →
      ∀ t, ∫ ω, ⟪R t ω, C t ω⟫ ∂P = 0) :
    jumpAt R T =ᵐ[P] 0 := by
  classical
  have hR_ad : StronglyAdapted 𝓕 R := hR.martingale.stronglyAdapted
  have hT_st := hT.isStoppingTime
  have hT_bot : ∀ᵐ ω ∂P, T ω ≠ ⊥ := by
    have := hT.measure_eq_lt_top_eq_zero (fun _ ↦ ⊥) (IsPredictableTime.const 𝓕 ⊥)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω h_eq
    exact hω ⟨h_eq, bot_lt_top⟩
  have hjR : StronglyMeasurable[hT_st.measurableSpace] (jumpAt R T) :=
    hR_ad.stronglyMeasurable_jumpAt P hR.cadlag hT_st
  suffices h_k : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖jumpAt R T ω‖ ≤ k → jumpAt R T ω = 0 by
    filter_upwards [ae_all_iff.2 h_k] with ω hω
    obtain ⟨k, hk⟩ := exists_nat_ge ‖jumpAt R T ω‖
    exact hω k hk
  intro k
  -- the truncated jump `ξ = ΔR_T 1_{‖ΔR_T‖ ≤ k}`
  set ξ : Ω → F := {ω | ‖jumpAt R T ω‖ ≤ k}.indicator (jumpAt R T)
  have hξ_meas : StronglyMeasurable[hT_st.measurableSpace] ξ :=
    hjR.indicator (measurableSet_le hjR.norm.measurable measurable_const)
  have hξ_le (ω : Ω) : ‖ξ ω‖ ≤ k := by
    simp only [ξ, Set.indicator_apply]
    split_ifs with h
    · exact h
    · simp
  -- the single jump `J = ξ 1_{[[T, ∞[[}` and its compensator `Ã`
  set J := singleJump T ξ
  have hJ_ad : StronglyAdapted 𝓕 J := stronglyAdapted_singleJump hT_st hξ_meas
  have hJ_fv : HasFiniteVariation J := hasFiniteVariation_singleJump T ξ
  have hJ_jump (ω : Ω) (t : ι) : Δ (J · ω) t = if T ω = t ∧ t ≠ ⊥ then ξ ω else 0 := by
    rcases eq_or_ne t ⊥ with rfl | ht
    · simp
    · rw [jump_singleJump T ξ ht]
      simp [ht]
  have hJ_jump_le : ∀ᵐ ω ∂P, ∀ t, ‖Δ (J · ω) t‖ ≤ k := ae_of_all _ fun ω t ↦ by
    rw [hJ_jump]
    split_ifs
    · exact hξ_le ω
    · simp
  obtain ⟨Ã, hÃ⟩ := (hJ_fv.hasLocallyIntegrableVariation_of_jump_le hJ_ad hJ_jump_le
    ).exists_isCompensator hJ_ad hJ_fv
  have hÃ_jump : ∀ᵐ ω ∂P, ∀ t, Δ (Ã · ω) t = 0 := by
    refine hÃ.ae_jump_eq_zero fun S hS ↦ ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hT.measure_eq_lt_top_eq_zero S hS)]
      with ω hω
    cases hSω : S ω with
    | top => simp [jumpAt_of_eq_top hSω]
    | coe t =>
      rw [jumpAt_of_eq_coe hSω, hJ_jump, Pi.zero_apply, ite_eq_right_iff]
      intro h'
      exfalso
      revert h'
      rintro ⟨hT_eq, -⟩
      exact hω ⟨hT_eq.trans hSω.symm, by rw [hSω]; exact WithTop.coe_lt_top t⟩
  -- the compensated single jump `M = J - Ã`, a local martingale with bounded jumps
  set M := J - Ã
  have hM_fv : HasFiniteVariation M := hJ_fv.sub hÃ.hasFiniteVariation
  have hM_jump : ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = if T ω = t ∧ t ≠ ⊥ then ξ ω else 0 := by
    filter_upwards [hÃ_jump] with ω hω t
    change Δ ((J · ω) - (Ã · ω)) t = _
    rw [jump_sub ((hJ_fv.isCadlag ω).tendsto_nhdsLT t)
      ((hÃ.hasFiniteVariation.isCadlag ω).tendsto_nhdsLT t), hω t, sub_zero, hJ_jump]
  have hM_lsi : IsLocallySquareIntegrable M 𝓕 P :=
    hÃ.isLocalMartingale_sub.isLocallySquareIntegrable_of_jump_le (Nat.cast_nonneg k)
      (hM_jump.mono fun ω hω t ↦ by
        rw [hω t]
        split_ifs
        · exact hξ_le ω
        · simp)
  obtain ⟨σ, hσ, -, hσM⟩ := isStable_isSquareIntegrable.exists_monotone_localSeq hM_lsi
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hσM
  -- `E[1_{T ≤ t, ⊥ < σ n, T ≤ σ n} ⟪ΔR_T, ξ⟫] = 0`
  set f : Ω → ℝ := fun ω ↦ ⟪jumpAt R T ω, ξ ω⟫
  have hf_nonneg (ω : Ω) : 0 ≤ f ω := by
    simp only [f, ξ, Set.indicator_apply]
    split_ifs
    · exact real_inner_self_nonneg
    · simp
  have h_event (n : ℕ) (t : ι) :
      ∀ᵐ ω ∂P, (T ω ≤ t ∧ ⊥ < σ n ω ∧ T ω ≤ σ n ω) → f ω = 0 := by
    set Cn := MeasureTheory.stopIndicator (σ n) M
    have hCn := hσM n
    have hCn_fv : HasFiniteVariation Cn := by
      have := isStable_hasFiniteVariation M hM_fv _ (hσ.isStoppingTime n)
      rwa [stoppedProcess_indicator_eq_stopIndicator] at this
    have hCn_bot : ∀ᵐ ω ∂P, Cn ⊥ ω = 0 := by
      filter_upwards [hT_bot] with ω hω
      dsimp only [Cn]
      rw [stopIndicator_bot_apply]
      split_ifs
      · change J ⊥ ω - Ã ⊥ ω = 0
        rw [hÃ.bot_eq_zero, Pi.zero_apply, sub_zero]
        refine singleJump_of_lt ?_
        rw [WithTop.coe_bot]
        exact bot_lt_iff_ne_bot.2 hω
      · rfl
    have hCn_jump : ∀ᵐ ω ∂P, ∀ s, Δ (Cn · ω) s ≠ 0 → T ω = s := by
      filter_upwards [hM_jump] with ω hωM s hs
      by_contra hTs
      refine hs ?_
      rw [jump_stopIndicator, hωM s]
      simp [hTs]
    obtain ⟨h_int, h_eq⟩ := hR.integral_semimartCovariation hCn t
    rw [h_t Cn hCn hCn_fv hCn_jump hCn_bot t, h_t Cn hCn hCn_fv hCn_jump hCn_bot ⊥, sub_zero]
      at h_eq
    set G := {ω | T ω ≤ t ∧ ⊥ < σ n ω ∧ T ω ≤ σ n ω}
    have h_sum : semimartCovariation R Cn 𝓕 P t =ᵐ[P] G.indicator f := by
      filter_upwards [(hR.martingale.isSemimartingale hR.cadlag).ae_semimartCovariation_eq_tsum
        hCn.martingale.stronglyAdapted hCn_fv t, hM_jump, hT_bot] with ω hω hωM hωT
      rw [hω]
      have hj (s : ι) : Δ (Cn · ω) s
          = if T ω = s ∧ s ≠ ⊥ ∧ ⊥ < σ n ω ∧ (s : WithTop ι) ≤ σ n ω then ξ ω else 0 := by
        rw [jump_stopIndicator, hωM s]
        by_cases h1 : T ω = s <;> by_cases h2 : s = ⊥ <;>
          by_cases h3 : ⊥ < σ n ω <;> by_cases h4 : (s : WithTop ι) ≤ σ n ω <;> simp [*]
      by_cases hG : ω ∈ G
      · rw [Set.indicator_of_mem hG]
        obtain ⟨hTt, hσ_bot, hTσ⟩ := hG
        obtain ⟨s₀, hs₀⟩ :=
          WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hTt)
        have hs₀t : s₀ ≤ t := WithTop.coe_le_coe.1 (hs₀ ▸ hTt)
        rw [tsum_eq_single ⟨s₀, hs₀t⟩]
        · rw [hj, ite_eq_left ⟨hs₀.symm,
            fun h ↦ hωT (by rw [← hs₀, show s₀ = ⊥ from h, WithTop.coe_bot]), hσ_bot,
            hs₀ ▸ hTσ⟩, ← jumpAt_of_eq_coe hs₀.symm]
        · intro b hb
          rw [hj, ite_eq_right, inner_zero_right]
          rintro ⟨h1, -⟩
          exact hb (Subtype.ext (WithTop.coe_injective (hs₀.trans h1)).symm)
      · rw [Set.indicator_of_notMem hG]
        refine (tsum_congr fun b ↦ ?_).trans tsum_zero
        rw [hj, ite_eq_right, inner_zero_right]
        rintro ⟨h1, -, h3, h4⟩
        exact hG ⟨h1 ▸ WithTop.coe_le_coe.2 b.property, h3, h1 ▸ h4⟩
    have h0 := (integral_eq_zero_iff_of_nonneg (Set.indicator_nonneg fun ω _ ↦ hf_nonneg ω)
      (h_int.congr h_sum)).1 (by rw [← integral_congr_ae h_sum]; exact h_eq)
    filter_upwards [h0] with ω hω hG
    rwa [Pi.zero_apply, Set.indicator_of_mem hG] at hω
  -- letting `t → ∞` and `n → ∞`
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ h_event n (u m), hσ.tendsto_top]
    with ω hω hσω hle
  cases hTω : T ω with
  | top => exact jumpAt_of_eq_top hTω
  | coe s =>
    obtain ⟨m, hm⟩ := (hu.eventually (eventually_ge_atTop s)).exists
    obtain ⟨n, hn⟩ := (hσω.eventually (lt_mem_nhds (WithTop.coe_lt_top s))).exists
    have hf0 : f ω = 0 := hω n m ⟨by rw [hTω]; exact WithTop.coe_le_coe.2 hm,
      lt_of_le_of_lt bot_le hn, by rw [hTω]; exact hn.le⟩
    have hf : f ω = ‖jumpAt R T ω‖ ^ 2 := by
      simp only [f, ξ]
      rw [Set.indicator_of_mem (show ω ∈ {ω | ‖jumpAt R T ω‖ ≤ k} from hle)]
      exact real_inner_self_eq_norm_sq _
    rw [hf, sq_eq_zero_iff, norm_eq_zero] at hf0
    exact hf0

/-- **Jump detection**: a square-integrable martingale which is orthogonal, in the Hilbert space of
square-integrable martingales, to every square-integrable martingale of finite variation has no
jumps. The jumps at predictable times are detected by single centered jumps, the jumps at totally
inaccessible times by compensated single jumps. -/
theorem IsSquareIntegrable.ae_jump_eq_zero_of_forall_hasFiniteVariation
    (hR : IsSquareIntegrable R 𝓕 P)
    (h : ∀ C, IsSquareIntegrable C 𝓕 P → HasFiniteVariation C →
      ∫ ω, ⟪𝓕.limitProcess R P ω, 𝓕.limitProcess C P ω⟫ ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ t, Δ (R · ω) t = 0 := by
  have hR_ad : StronglyAdapted 𝓕 R := hR.martingale.stronglyAdapted
  have h_t (C : ι → Ω → F) (hC : IsSquareIntegrable C 𝓕 P) (hC_fv : HasFiniteVariation C)
      (hC_bot : ∀ᵐ ω ∂P, C ⊥ ω = 0) (t : ι) : ∫ ω, ⟪R t ω, C t ω⟫ ∂P = 0 :=
    hR.integral_inner_eq_zero_of_forall_hasFiniteVariation (J := Set.univ)
      (fun C hC hC_fv _ _ ↦ h C hC hC_fv) hC hC_fv (ae_of_all _ fun _ _ _ ↦ trivial) hC_bot t
  -- jumps at predictable times
  have h_pred (S : Ω → WithTop ι) (hS : IsPredictableTime 𝓕 S) : jumpAt R S =ᵐ[P] 0 := by
    have hc := hR.isCenteredJump_jumpAt hS
    have h1 := h _ hc.isSquareIntegrable (hasFiniteVariation_singleJump S _)
    rw [hR.integral_inner_limitProcess_singleJump hS.isStoppingTime hc.stronglyMeasurable hc.memLp
      hc.setIntegral_eq_zero] at h1
    have h2 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ real_inner_self_nonneg)
      (hc.memLp.integrable_inner hc.memLp)).1 h1
    filter_upwards [h2] with ω hω
    exact inner_self_eq_zero.1 hω
  -- every jump happens at a predictable or a totally inaccessible time
  obtain ⟨S, T, hS, hT, -, -, -, -, h_cover⟩ :=
    exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet P hR_ad hR.cadlag
  filter_upwards [ae_all_iff.2 fun n ↦ h_pred (S n) (hS n),
    ae_all_iff.2 fun n ↦ hR.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime (hT n)
      fun C hC hC_fv _ hC_bot t ↦ h_t C hC hC_fv hC_bot t]
    with ω hωS hωT t
  by_contra ht
  rcases h_cover (show (t, ω) ∈ {p : ι × Ω | Δ (R · p.2) p.1 ≠ 0} from ht) with h | h
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
    have h0 := hωS n
    rw [Pi.zero_apply, jumpAt_of_eq_coe (mem_stochGraph.1 hn).symm] at h0
    exact ht h0
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
    have h0 := hωT n
    rw [Pi.zero_apply, jumpAt_of_eq_coe (mem_stochGraph.1 hn).symm] at h0
    exact ht h0

end JumpDetection

section PurelyDiscontinuous

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {K X : ι → Ω → F}

-- TODO: move to `BrownianMotion/StochasticIntegral/SquareIntegrable.lean`
omit [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
/-- A square-integrable martingale minus its initial value is a square-integrable martingale. -/
lemma IsSquareIntegrable.sub_bot (hX : IsSquareIntegrable X 𝓕 P) :
    IsSquareIntegrable (X - fun _ ↦ X ⊥) 𝓕 P :=
  hX.sub ⟨martingale_const_fun 𝓕 P (hX.martingale.stronglyAdapted ⊥) (hX.martingale.integrable ⊥),
    fun _ ↦ IsCadlag.const, by simpa using (hX.memLp_two ⊥).eLpNorm_lt_top⟩

-- TODO: move to `BrownianMotion/MartingaleStructure/Orthogonality.lean`
omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- For a square-integrable martingale `X`, `E ‖X_t‖² ≤ ‖X‖²` in the Hilbert space of
square-integrable martingales. -/
lemma IsSquareIntegrable.integral_norm_sq_le (hX : IsSquareIntegrable X 𝓕 P) (t : ι) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ ‖SquareIntegrable.mk X hX.isAESquareIntegrable‖ ^ 2 := by
  have hτ := isStoppingTime_const' 𝓕 (t : WithTop ι)
  have h1 := hX.integral_inner_stoppedValue_limitProcess hX hτ (n := t) fun _ ↦ le_rfl
  simp only [stoppedValue, WithTop.untopA_coe] at h1
  rw [← real_inner_self_eq_norm_sq,
    ← hX.isAESquareIntegrable.inner_limitProcess_eq hX.isAESquareIntegrable]
  set L := 𝓕.limitProcess X P
  have hL := hX.memLp_limitProcess
  have hXt := hX.memLp_two t
  have h_exp (ω : Ω) : ⟪L ω - X t ω, L ω - X t ω⟫
      = ⟪L ω, L ω⟫ - 2 * ⟪X t ω, L ω⟫ + ⟪X t ω, X t ω⟫ := by
    rw [inner_sub_sub_self, real_inner_comm (X t ω) (L ω)]
    ring
  have h0 : 0 ≤ ∫ ω, ⟪L ω - X t ω, L ω - X t ω⟫ ∂P :=
    integral_nonneg fun ω ↦ real_inner_self_nonneg
  simp_rw [h_exp] at h0
  rw [integral_add (f := fun ω ↦ ⟪L ω, L ω⟫ - 2 * ⟪X t ω, L ω⟫)
    ((hL.integrable_inner hL).sub ((hXt.integrable_inner hL).const_mul 2))
    (hXt.integrable_inner hXt), integral_sub (hL.integrable_inner hL)
    ((hXt.integrable_inner hL).const_mul 2), integral_const_mul, h1] at h0
  simp_rw [real_inner_self_eq_norm_sq] at h0 ⊢
  linarith

/-- **Density of the martingales of finite variation**: a purely discontinuous square-integrable
martingale is a limit, in the Hilbert space of square-integrable martingales, of square-integrable
martingales of finite variation. An element orthogonal to all of them has no jumps
(`IsSquareIntegrable.ae_jump_eq_zero_of_forall_hasFiniteVariation`). -/
theorem IsPurelyDiscontinuous.exists_hasFiniteVariation_norm_sub_lt
    (hK : IsPurelyDiscontinuous K 𝓕 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∃ hC : IsSquareIntegrable C 𝓕 P, HasFiniteVariation C ∧
      ‖SquareIntegrable.mk K hK.1 - SquareIntegrable.mk C hC.isAESquareIntegrable‖ < ε := by
  set S : Set (SquareIntegrable F P 𝓕) := {x | ∃ C, ∃ hC : IsSquareIntegrable C 𝓕 P,
    HasFiniteVariation C ∧ x = SquareIntegrable.mk C hC.isAESquareIntegrable}
  set V := Submodule.span ℝ S
  have hV : ∀ x ∈ V, x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      have h0 : IsSquareIntegrable (0 : ι → Ω → F) 𝓕 P :=
        ⟨martingale_zero _ _ _, fun _ ↦ IsCadlag.const, by simp⟩
      refine ⟨0, h0, hasFiniteVariation_const 0, ?_⟩
      ext
      grw [SquareIntegrable.coe_zero, SquareIntegrable.mk_indist]
    | add x y _ _ hx hy =>
      obtain ⟨C₁, hC₁, hfv₁, rfl⟩ := hx
      obtain ⟨C₂, hC₂, hfv₂, rfl⟩ := hy
      exact ⟨C₁ + C₂, hC₁.add hC₂, hfv₁.add hfv₂, SquareIntegrable.mk_add.symm⟩
    | smul c x _ hx =>
      obtain ⟨C, hC, hfv, rfl⟩ := hx
      refine ⟨c • C, hC.smul c, hfv.smul c, ?_⟩
      ext
      grw [SquareIntegrable.coe_smul, SquareIntegrable.mk_indist, SquareIntegrable.mk_indist]
  have h_mem : SquareIntegrable.mk K hK.1 ∈ V.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro q hq
    -- `q` is orthogonal to the martingales of finite variation, hence has no jumps
    have hq_jump : ∀ᵐ ω ∂P, ∀ t, Δ ((q : ι → Ω → F) · ω) t = 0 := by
      refine q.isSquareIntegrable_coe.ae_jump_eq_zero_of_forall_hasFiniteVariation
        fun C hC hC_fv ↦ ?_
      have h1 := (Submodule.mem_orthogonal V q).1 hq _
        (Submodule.subset_span ⟨C, hC, hC_fv, rfl⟩)
      have hq_mk : SquareIntegrable.mk (q : ι → Ω → F) q.isAESquareIntegrable_coe = q := by
        ext
        exact SquareIntegrable.mk_indist _
      rw [q.isAESquareIntegrable_coe.inner_limitProcess_eq hC.isAESquareIntegrable, hq_mk,
        real_inner_comm]
      exact h1
    have h := hK.mk_mem_discontinuousSquareIntegrable
    rw [discontinuousSquareIntegrable, Submodule.mem_orthogonal] at h
    exact h q (mem_continuousSquareIntegrable hq_jump)
  have h_cl : SquareIntegrable.mk K hK.1 ∈ closure (V : Set (SquareIntegrable F P 𝓕)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨y, hyV, hy⟩ := Metric.mem_closure_iff.1 h_cl ε hε
  obtain ⟨C, hC, hC_fv, rfl⟩ := hV y hyV
  exact ⟨C, hC, hC_fv, by rwa [dist_eq_norm] at hy⟩

/-- **The quadratic variation of a purely discontinuous martingale is the sum of its squared
jumps**: for a purely discontinuous square-integrable martingale `K`,
`[K]_t = ∑_{s ≤ t} ‖ΔK_s‖²` almost surely. The continuous nondecreasing process
`D = [K] - ∑ ‖ΔK‖²` is unchanged when a process of finite variation is subtracted from `K`, and
`E D_t ≤ E [K - C]_t ≤ 4 ‖K - C‖²` is small for a well-chosen martingale `C` of finite variation. -/
theorem IsSquareIntegrable.ae_semimartQuadVariation_eq_jumpSqSum_of_isPurelyDiscontinuous
    (hK : IsSquareIntegrable K 𝓕 P) (hK_pd : IsPurelyDiscontinuous K 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, semimartQuadVariation K 𝓕 P t ω = (jumpSqSum K t ω).toReal := by
  have hKs : IsSemimartingale K 𝓕 P := hK.martingale.isSemimartingale hK.cadlag
  have hK_ad : StronglyAdapted 𝓕 K := hK.martingale.stronglyAdapted
  have h_t (t : ι) : ∀ᵐ ω ∂P, semimartQuadVariation K 𝓕 P t ω = (jumpSqSum K t ω).toReal := by
    set D : Ω → ℝ := fun ω ↦ semimartQuadVariation K 𝓕 P t ω - (jumpSqSum K t ω).toReal
    have hD_nonneg : 0 ≤ᵐ[P] D := by
      filter_upwards [hKs.ae_monotone_semimartQuadVariation_sub_jumpSqSum] with ω hω
      have h := hω.1 (bot_le (a := t))
      simp only [semimartQuadVariation_bot, jumpSqSum_bot, Pi.zero_apply, ENNReal.toReal_zero,
        sub_zero] at h
      exact h
    have hD_meas : AEStronglyMeasurable D P :=
      (((hKs.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).sub
        ((hK_ad.measurable_jumpSqSum P hK.cadlag t).ennreal_toReal.stronglyMeasurable.mono
          (𝓕.le t))).aestronglyMeasurable
    have hD_int : Integrable D P := by
      refine (hK.integral_semimartQuadVariation t).1.mono' hD_meas ?_
      filter_upwards [hD_nonneg] with ω h0
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact sub_le_self _ ENNReal.toReal_nonneg
    -- `E D ≤ δ` for every `δ > 0`
    have hD_le (δ : ℝ) (hδ : 0 < δ) : ∫ ω, D ω ∂P ≤ δ := by
      obtain ⟨C, hC, hC_fv, hKC⟩ :=
        hK_pd.exists_hasFiniteVariation_norm_sub_lt (half_pos (Real.sqrt_pos.2 hδ))
      have hKC_sq : IsSquareIntegrable (K - C) 𝓕 P := hK.sub hC
      set N : ι → Ω → F := (K - C) - fun _ ↦ (K - C) ⊥
      have hN : IsSquareIntegrable N 𝓕 P := hKC_sq.sub_bot
      have hNs : IsSemimartingale N 𝓕 P := hN.martingale.isSemimartingale hN.cadlag
      have hD_eq := hKs.ae_semimartQuadVariation_sub_jumpSqSum_eq hNs (A := C - fun _ ↦ C ⊥)
        (hC.martingale.stronglyAdapted.sub fun _ ↦
          (hC.martingale.stronglyAdapted ⊥).mono (𝓕.mono bot_le))
        hC_fv.sub_bot (ae_of_all _ fun ω s ↦ by simp only [N, Pi.sub_apply]; abel) t
      have hN_int := (hN.integral_semimartQuadVariation t)
      have h_sq (u : ι) := hKC_sq.integrable_sq u
      have h_norm : ‖SquareIntegrable.mk (K - C) hKC_sq.isAESquareIntegrable‖ < √δ / 2 := by
        rwa [SquareIntegrable.mk_sub (hX := hK_pd.1) (hY := hC.isAESquareIntegrable)]
      have h_norm_sq : ‖SquareIntegrable.mk (K - C) hKC_sq.isAESquareIntegrable‖ ^ 2 < δ / 4 := by
        calc _ < (√δ / 2) ^ 2 := by gcongr
          _ = δ / 4 := by rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
      calc ∫ ω, D ω ∂P
          = ∫ ω, (semimartQuadVariation N 𝓕 P t ω - (jumpSqSum N t ω).toReal) ∂P :=
            integral_congr_ae hD_eq
        _ ≤ ∫ ω, semimartQuadVariation N 𝓕 P t ω ∂P :=
            integral_mono_ae (hD_int.congr hD_eq) hN_int.1
              (ae_of_all _ fun ω ↦ sub_le_self _ ENNReal.toReal_nonneg)
        _ = ∫ ω, ‖N t ω‖ ^ 2 ∂P - ∫ ω, ‖N ⊥ ω‖ ^ 2 ∂P := hN_int.2
        _ ≤ ∫ ω, ‖N t ω‖ ^ 2 ∂P := sub_le_self _ (integral_nonneg fun ω ↦ sq_nonneg _)
        _ ≤ ∫ ω, (2 * ‖(K - C) t ω‖ ^ 2 + 2 * ‖(K - C) ⊥ ω‖ ^ 2) ∂P := by
            refine integral_mono (hN.integrable_sq t) (((h_sq t).const_mul 2).add
              ((h_sq ⊥).const_mul 2)) fun ω ↦ ?_
            have key (a b : F) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
              nlinarith [norm_sub_le a b, norm_nonneg a, norm_nonneg b, norm_nonneg (a - b),
                sq_nonneg (‖a‖ - ‖b‖)]
            exact key ((K - C) t ω) ((K - C) ⊥ ω)
        _ = 2 * ∫ ω, ‖(K - C) t ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖(K - C) ⊥ ω‖ ^ 2 ∂P := by
            rw [integral_add ((h_sq t).const_mul 2) ((h_sq ⊥).const_mul 2), integral_const_mul,
              integral_const_mul]
        _ ≤ 4 * ‖SquareIntegrable.mk (K - C) hKC_sq.isAESquareIntegrable‖ ^ 2 := by
            linarith [hKC_sq.integral_norm_sq_le t, hKC_sq.integral_norm_sq_le ⊥]
        _ ≤ δ := by linarith
    have hD_zero : ∫ ω, D ω ∂P = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using hD_le δ hδ)
        (integral_nonneg_of_ae hD_nonneg)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hD_nonneg hD_int).1 hD_zero] with ω hω
    exact sub_eq_zero.1 hω
  filter_upwards [(ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦ h_t d,
    hKs.ae_isCadlag_semimartQuadVariation, hKs.ae_jumpSqSum_lt_top] with ω hω hc hfin t
  exact eq_of_forall_mem_denseSet (fun t ↦ hc.isRightContinuous t)
    (continuousWithinAt_jumpSqSum_toReal K ω hfin) hω t

end PurelyDiscontinuous

section QuadVariation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M : ι → Ω → F}

/-- **The quadratic variation of a square-integrable martingale** (Métivier, 26.5):
`[M] = ⟨Mᶜ⟩ + ∑_{s ≤ ·} ‖ΔM_s‖²` up to indistinguishability, where `Mᶜ` is the continuous part
of `M`. The continuous nondecreasing process `[M] - ∑ ‖ΔM‖²` makes
`‖Mᶜ‖² - ([M] - ∑ ‖ΔM‖²)` a local martingale, since `[Mᵈ] = ∑ ‖ΔMᵈ‖²` for the purely
discontinuous part `Mᵈ` and `⟪Mᶜ, Mᵈ⟫` is a martingale; it is therefore `⟨Mᶜ⟩`. -/
theorem IsSquareIntegrable.semimartQuadVariation_indistinguishable
    (hM : IsSquareIntegrable M 𝓕 P) :
    semimartQuadVariation M 𝓕 P ≡ᵐ[P] quadVariation M P 𝓕 := by
  classical
  have hMs : IsSemimartingale M 𝓕 P := hM.martingale.isSemimartingale hM.cadlag
  have hM_ad : StronglyAdapted 𝓕 M := hM.martingale.stronglyAdapted
  set Mc := continuousPart M 𝓕 P
  set Md := discontinuousPart M 𝓕 P
  have hMc : IsSquareIntegrable Mc 𝓕 P := isSquareIntegrable_continuousPart
  have hMd : IsSquareIntegrable Md 𝓕 P := hM.sub hMc
  have hMc_ad : StronglyAdapted 𝓕 Mc := hMc.martingale.stronglyAdapted
  have hMd_ad : StronglyAdapted 𝓕 Md := hMd.martingale.stronglyAdapted
  have hMds : IsSemimartingale Md 𝓕 P := hMd.martingale.isSemimartingale hMd.cadlag
  have hMd_pd : IsPurelyDiscontinuous Md 𝓕 P :=
    isPurelyDiscontinuous_discontinuousPart hM.isAESquareIntegrable
  have hMc_jump : ∀ᵐ ω ∂P, ∀ t, Δ (Mc · ω) t = 0 := ae_jump_continuousPart_eq_zero M
  -- the process `D = [M] - ∑ ‖ΔM‖²` and a version `A` with nondecreasing paths without jumps
  set D : ι → Ω → ℝ := fun t ω ↦ semimartQuadVariation M 𝓕 P t ω - (jumpSqSum M t ω).toReal
  have hD_ad : StronglyAdapted 𝓕 D := fun t ↦ (hMs.stronglyAdapted_semimartQuadVariation t).sub
    (hM_ad.measurable_jumpSqSum P hM.cadlag t).ennreal_toReal.stronglyMeasurable
  have hD_good : ∀ᵐ ω ∂P, Monotone (D · ω) ∧ IsRightContinuous (D · ω) ∧
      ∀ t, Δ (D · ω) t = 0 := by
    filter_upwards [hMs.ae_monotone_semimartQuadVariation_sub_jumpSqSum,
      hMs.ae_isCadlag_semimartQuadVariation, hMs.ae_jumpSqSum_lt_top] with ω hm hc hfin
    exact ⟨hm.1, fun t ↦ (hc.isRightContinuous t).sub
      (continuousWithinAt_jumpSqSum_toReal M ω hfin t), hm.2⟩
  obtain ⟨N, hN_sub, -, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hD_good)
  set A : ι → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else D t ω
  have hA_ad : StronglyAdapted 𝓕 A := fun t ↦ stronglyMeasurable_const.ite
    (Filtration.IsComplete.measurableSet_of_null hN0 t) (hD_ad t)
  have hA_path (ω : Ω) : Monotone (A · ω) ∧ IsRightContinuous (A · ω) ∧
      ∀ t, Δ (A · ω) t = 0 := by
    by_cases hω : ω ∈ N
    · simp only [A, hω, ite_true]
      exact ⟨monotone_const, fun _ ↦ continuousWithinAt_const, fun _ ↦ jump_zero⟩
    · simp only [A, hω, ite_false]
      exact not_not.1 fun h ↦ hω (hN_sub h)
  have hA_cadlag (ω : Ω) : IsCadlag (A · ω) :=
    ⟨(hA_path ω).2.1, fun t ↦ ⟨_, (hA_path ω).1.tendsto_nhdsLT t⟩⟩
  have hAD : ∀ᵐ ω ∂P, ∀ t, A t ω = D t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp [A, hω]
  have hA_pred : IsStronglyPredictable 𝓕 A := by
    have h := hA_ad.isStronglyPredictable_leftLimProcess_of_isCadlag hA_cadlag
    have h_eq : leftLimProcess A = A := by
      ext t ω
      rw [leftLimProcess_apply, (hA_path ω).2.2 t, sub_zero]
    rwa [h_eq] at h
  have hA_sup : HasLocallyIntegrableSup A 𝓕 P :=
    hasLocallyIntegrableSup_of_jump_le hA_ad hA_cadlag (C := 0)
      (ae_of_all _ fun ω t ↦ by rw [(hA_path ω).2.2 t, norm_zero])
  have hA_bot : A ⊥ =ᵐ[P] 0 := ae_of_all _ fun ω ↦ by
    simp [A, D, semimartQuadVariation_bot, jumpSqSum_bot]
  -- `[Mᵈ] = ∑ ‖ΔMᵈ‖² = ∑ ‖ΔM‖²`
  have hMd_qv := hMd.ae_semimartQuadVariation_eq_jumpSqSum_of_isPurelyDiscontinuous hMd_pd
  have hJ : ∀ᵐ ω ∂P, ∀ t, jumpSqSum Md t ω = jumpSqSum M t ω := by
    filter_upwards [hMc_jump] with ω hω t
    simp only [jumpSqSum]
    refine tsum_congr fun s ↦ ?_
    change ‖Δ ((M · ω) - (Mc · ω)) s‖ₑ ^ 2 = _
    rw [jump_sub ((hM.cadlag ω).tendsto_nhdsLT s) ((hMc.cadlag ω).tendsto_nhdsLT s), hω s,
      sub_zero]
  -- `‖Mᶜ‖² - A` is a local martingale
  obtain ⟨Z, hZ, -, -, hZI⟩ :=
    hM.isLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_leftLimProcess
      hM_ad hM.cadlag hM_ad hM.cadlag (innerSL ℝ)
  obtain ⟨Zd, hZd, -, -, hZdI⟩ :=
    hMd.isLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_leftLimProcess
      hMd_ad hMd.cadlag hMd_ad hMd.cadlag (innerSL ℝ)
  have h_orth := isStronglyOrthogonal_of_isPurelyDiscontinuous hMc hMc_jump hMd hMd_pd
  have hZl : IsLocalMartingale Z 𝓕 P := hZ.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have hZdl : IsLocalMartingale Zd 𝓕 P := hZd.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have hIl : IsLocalMartingale (fun t ω ↦ ⟪Mc t ω, Md t ω⟫) 𝓕 P :=
    Martingale.IsLocalMartingale h_orth.martingale (hMc.isCadlag_inner hMd)
  have hΛ : IsLocalMartingale ((((fun _ ω ↦ ‖M ⊥ ω‖ ^ 2 - ‖Md ⊥ ω‖ ^ 2) + (2 : ℝ) • Z)
      - (2 : ℝ) • Zd) - (2 : ℝ) • fun t ω ↦ ⟪Mc t ω, Md t ω⟫) 𝓕 P :=
    (((isLocalMartingale_const_of_stronglyMeasurable
      (((hM_ad ⊥).norm.pow 2).sub ((hMd_ad ⊥).norm.pow 2))).add (hZl.const_smul 2)).sub
      (hZdl.const_smul 2)).sub (hIl.const_smul 2)
  have hXA : IsLocalMartingale (fun t ω ↦ ‖Mc t ω‖ ^ 2 - A t ω) 𝓕 P := by
    refine hΛ.congr (fun t ↦ ((hMc_ad t).norm.pow 2).sub (hA_ad t))
      (fun ω ↦ (hMc.cadlag ω).norm_sq.sub (hA_cadlag ω)) ?_
    filter_upwards [hAD, hZI, hZdI, hMd_qv, hJ] with ω hωA hωZ hωZd hωq hωJ t
    have hM_eq : M t ω = Mc t ω + Md t ω := by
      change M t ω = Mc t ω + (M t ω - Mc t ω)
      abel
    have h1 := hωq t
    rw [hωJ t] at h1
    simp only [semimartQuadVariation] at h1
    rw [← hωZd t] at h1
    simp only [hωA t, D, semimartQuadVariation, hωZ t, ← h1, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hM_eq, norm_add_sq_real]
    ring
  -- the characterization of `⟨Mᶜ⟩`
  have h_pqv := predQuadVariation_eq_of_isLocalMartingale hMc.isLocallySquareIntegrable hMc.cadlag
    hXA hA_pred (fun ω ↦ (hA_path ω).2.1) (fun ω ↦ (hA_path ω).1) hA_sup hA_bot
  filter_upwards [h_pqv, hAD] with ω h1 h2 t
  rw [quadVariation_apply, h1 t, h2 t]
  ring

/-- **`‖M‖² - [M]` is a martingale** for a square-integrable martingale `M` (Métivier, 18.6). It is
the local martingale `‖M_⊥‖² + 2 ∫ ⟪M₋, dM⟫`, dominated on `[⊥, t]` by `sup_s ‖M_s‖² + [M]_t`. -/
theorem IsSquareIntegrable.martingale_sq_norm_sub_quadVariation (hM : IsSquareIntegrable M 𝓕 P) :
    Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - quadVariation M P 𝓕 t ω) 𝓕 P := by
  classical
  have hM_ad : StronglyAdapted 𝓕 M := hM.martingale.stronglyAdapted
  have h_qv := hM.semimartQuadVariation_indistinguishable
  set Q := quadVariation M P 𝓕
  obtain ⟨Z, hZ, hZ_ad, hZ_cadlag, hZI⟩ :=
    hM.isLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_leftLimProcess
      hM_ad hM.cadlag hM_ad hM.cadlag (innerSL ℝ)
  have hZl : IsLocalMartingale Z 𝓕 P := hZ.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  -- the local martingale `‖M_⊥‖² + 2 Z`
  have hL : IsLocalMartingale ((fun _ ω ↦ ‖M ⊥ ω‖ ^ 2) + (2 : ℝ) • Z) 𝓕 P :=
    (isLocalMartingale_const_of_stronglyMeasurable ((hM_ad ⊥).norm.pow 2)).add
      (hZl.const_smul 2)
  -- the bound `sup_s ‖M_s‖² + [M]_t`
  have h_sup_meas : Measurable fun ω ↦ ⨆ s, ‖M s ω‖ₑ :=
    measurable_iSup_enorm P hM_ad hM.isRightContinuous
  have h_sup_fin : ∫⁻ ω, (⨆ s, ‖M s ω‖ₑ) ^ 2 ∂P ≠ ∞ :=
    (hM.lintegral_iSup_sq_le_enorm_mk.trans_lt (by finiteness)).ne
  have h_sup_ae : ∀ᵐ ω ∂P, (⨆ s, ‖M s ω‖ₑ) ≠ ∞ := by
    filter_upwards [ae_lt_top (h_sup_meas.pow_const 2) h_sup_fin] with ω hω h_top
    rw [h_top, ENNReal.top_pow two_ne_zero] at hω
    exact lt_irrefl _ hω
  have h_good : ∀ᵐ ω ∂P, (∀ t, ‖M ⊥ ω‖ ^ 2 + 2 * Z t ω = ‖M t ω‖ ^ 2 - Q t ω) ∧
      Monotone (Q · ω) ∧ (⨆ s, ‖M s ω‖ₑ) ≠ ∞ := by
    filter_upwards [hZI, h_qv, hM.ae_monotone_quadVariation, h_sup_ae] with ω h1 h2 h3 h4
    refine ⟨fun t ↦ ?_, h3, h4⟩
    rw [← h2 t]
    simp only [semimartQuadVariation, h1 t]
    ring
  obtain ⟨N, hN_sub, -, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h_good)
  have hN_meas (t : ι) : MeasurableSet[𝓕 t] N := Filtration.IsComplete.measurableSet_of_null hN0 t
  have hN_good (ω : Ω) (hω : ω ∉ N) := not_not.1 fun h ↦ hω (hN_sub h)
  -- a version `L` of `‖M_⊥‖² + 2 Z`, dominated everywhere
  set L : ι → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else ‖M ⊥ ω‖ ^ 2 + 2 * Z t ω
  have hL_ad : StronglyAdapted 𝓕 L := fun t ↦ stronglyMeasurable_const.ite (hN_meas t)
    ((((hM_ad ⊥).mono (𝓕.mono bot_le)).norm.pow 2).add ((hZ_ad t).const_mul 2))
  have hL_cadlag (ω : Ω) : IsCadlag (L · ω) := by
    by_cases hω : ω ∈ N
    · simp [L, hω]
    · simp only [L, hω, ite_false]
      exact (hZ_cadlag ω).continuous_comp (g := fun x ↦ ‖M ⊥ ω‖ ^ 2 + 2 * x) (by fun_prop)
  have hL' : IsLocalMartingale L 𝓕 P := by
    refine hL.congr hL_ad hL_cadlag ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp [L, hω]
  have hQ_int (t : ι) : Integrable (Q t) P :=
    (hM.integral_semimartQuadVariation t).1.congr (h_qv.mono fun ω hω ↦ hω t)
  have hL_mart : Martingale L 𝓕 P := by
    refine hL'.martingale_of_norm_le hL_ad fun t ↦
      ⟨fun ω ↦ if ω ∈ N then 0 else ((⨆ s, ‖M s ω‖ₑ) ^ 2).toReal + Q t ω, ?_, ?_⟩
    · refine ((integrable_toReal_of_lintegral_ne_top (h_sup_meas.pow_const 2).aemeasurable
        h_sup_fin).add (hQ_int t)).congr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
      simp [hω]
    · intro s hst ω
      by_cases hω : ω ∈ N
      · simp [L, hω]
      obtain ⟨h1, h2, h3⟩ := hN_good ω hω
      simp only [L, hω, ite_false]
      rw [h1 s, Real.norm_eq_abs]
      have hM_le : ‖M s ω‖ ^ 2 ≤ ((⨆ s, ‖M s ω‖ₑ) ^ 2).toReal := by
        rw [ENNReal.toReal_pow]
        gcongr
        rw [← toReal_eNorm]
        exact ENNReal.toReal_mono h3 (le_iSup (fun s ↦ ‖M s ω‖ₑ) s)
      have hQ_le := h2 hst
      have hQ_nonneg := quadVariation_nonneg (M := M) (P := P) (𝓕 := 𝓕) s ω
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ‖M s ω‖]
  refine hL_mart.congr (fun t ↦ ((hM_ad t).norm.pow 2).sub (hM.stronglyAdapted_quadVariation t))
    fun t ↦ ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
  simp only [L, hω, ite_false]
  exact (hN_good ω hω).1 t

/-- **`[M] - ⟨M⟩` is a martingale** for a square-integrable martingale `M` (Métivier, 18.6). -/
theorem IsSquareIntegrable.martingale_quadVariation_sub_predQuadVariation
    (hM : IsSquareIntegrable M 𝓕 P) :
    Martingale (fun t ω ↦ quadVariation M P 𝓕 t ω - predQuadVariation M P 𝓕 t ω) 𝓕 P :=
  (hM.martingale_sq_norm_sub_predQuadVariation.sub hM.martingale_sq_norm_sub_quadVariation).congr
    (fun t ↦ (hM.stronglyAdapted_quadVariation t).sub
      (isStronglyPredictable_predQuadVariation.stronglyAdapted t))
    fun t ↦ ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring

-- TODO: move to `BrownianMotion/Ito/QuadVariation.lean`
/-- **Locality of the quadratic variation**: if two semimartingales `X` and `Y` have the same paths
on `[⊥, t]` on an event `G`, then `[X]_t = [Y]_t` almost surely on `G`. -/
theorem IsSemimartingale.ae_semimartQuadVariation_eq_of_forall_le {X Y : ι → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {G : Set Ω} {t : ι}
    (h : ∀ ω ∈ G, ∀ s ≤ t, X s ω = Y s ω) :
    ∀ᵐ ω ∂P, ω ∈ G → semimartQuadVariation X 𝓕 P t ω = semimartQuadVariation Y 𝓕 P t ω := by
  obtain ⟨ns, hns, h1⟩ := (hX.tendstoInMeasure_sum_sq t).exists_seq_tendsto_ae'
  obtain ⟨ns', hns', h2⟩ := ((hY.tendstoInMeasure_sum_sq t).comp hns).exists_seq_tendsto_ae'
  filter_upwards [h1, h2] with ω h1 h2 hω
  refine tendsto_nhds_unique (h1.comp hns') (h2.congr fun n ↦ ?_)
  simp only [Function.comp_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdt := le_of_mem_partitionIic hd
  rw [h ω hω d hdt, h ω hω _ ((leftStep_le_self _ d).trans hdt)]

-- TODO: move to `BrownianMotion/MartingaleStructure/LocalQuadVariation.lean`
omit [MeasurableSpace ι] [BorelSpace ι] in
/-- A continuous martingale part of `M` is a continuous martingale part of `M - M_⊥`. -/
lemma IsLocalContinuousPart.sub_bot {Y : ι → Ω → F} (hY : IsLocalContinuousPart M Y 𝓕 P) :
    IsLocalContinuousPart (M - fun _ ↦ M ⊥) Y 𝓕 P := by
  have h : (M - fun _ ↦ M ⊥) - (fun _ ↦ (M - fun _ ↦ M ⊥ : ι → Ω → F) ⊥)
      = M - fun _ ↦ M ⊥ := by
    ext t ω
    simp
  refine ⟨hY.stronglyAdapted, hY.isCadlag, fun τ hτ hK ↦ ?_⟩
  rw [h] at hK ⊢
  exact hY.stopIndicator_eq τ hτ hK

/-- **The quadratic variation of a locally square-integrable martingale** (Métivier, 26.5): the
quadratic variation `[M]` of `M` as a semimartingale is indistinguishable from
`localQuadVariation M = ⟨Mᶜ⟩ + ∑_{s ≤ ·} ‖ΔM_s‖²`. -/
theorem IsLocallySquareIntegrable.semimartQuadVariation_indistinguishable
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    semimartQuadVariation M 𝓕 P ≡ᵐ[P] localQuadVariation M P 𝓕 := by
  set M₀ : ι → Ω → F := M - fun _ ↦ M ⊥
  have hM₀ : IsLocallySquareIntegrable M₀ 𝓕 P := hM.sub_bot hM_ad
  have hM₀_ad : StronglyAdapted 𝓕 M₀ := hM_ad.sub fun _ ↦ (hM_ad ⊥).mono (𝓕.mono bot_le)
  have hM₀_cadlag (ω : Ω) : IsCadlag (M₀ · ω) := (hM_cadlag ω).sub IsCadlag.const
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hM_ad
      hM_cadlag
  have hM₀s : IsSemimartingale M₀ 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hM₀.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hM₀_ad
      hM₀_cadlag
  -- the jumps of `M₀` are those of `M`
  have hJ (t : ι) (ω : Ω) : jumpSqSum M₀ t ω = jumpSqSum M t ω := by
    simp only [jumpSqSum]
    refine tsum_congr fun s ↦ ?_
    change ‖Δ ((M · ω) - fun _ : ι ↦ M ⊥ ω) (s : ι)‖ₑ ^ 2 = _
    rw [jump_sub ((hM_cadlag ω).tendsto_nhdsLT s) ⟨_, tendsto_const_nhds⟩, jump_const, sub_zero]
  -- `[M] = [M₀]`
  have h_shift (t : ι) : ∀ᵐ ω ∂P,
      semimartQuadVariation M 𝓕 P t ω = semimartQuadVariation M₀ 𝓕 P t ω := by
    filter_upwards [hMs.ae_semimartQuadVariation_sub_jumpSqSum_eq hM₀s (A := 0)
      (stronglyAdapted_zero F 𝓕) (hasFiniteVariation_const 0)
      (ae_of_all _ fun ω s ↦ by simp [M₀]) t] with ω hω
    rw [hJ] at hω
    linarith
  -- `localQuadVariation M = localQuadVariation M₀`
  have hY := hM.isLocalContinuousPart_localContinuousPart hM_ad
  have hY₀ := hM₀.isLocalContinuousPart_localContinuousPart hM₀_ad
  have h_part := hY₀.indistinguishable hY.sub_bot hM₀ hM₀_ad
  have h_pred := predQuadVariation_congr (hY₀.isLocallySquareIntegrable hM₀ hM₀_ad) hY₀.isCadlag
    hY.stronglyAdapted hY.isCadlag h_part
  -- `[M₀]_t = localQuadVariation M₀ t`, by localization
  obtain ⟨τ, hτ, hτK⟩ := id hM₀
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτK
  have h_loc (t : ι) : ∀ᵐ ω ∂P,
      semimartQuadVariation M₀ 𝓕 P t ω = localQuadVariation M₀ P 𝓕 t ω := by
    have h_n (n : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ι) < τ n ω →
        semimartQuadVariation M₀ 𝓕 P t ω = localQuadVariation M₀ P 𝓕 t ω := by
      set K := MeasureTheory.stopIndicator (τ n) M₀
      have hK := hτK n
      have hKs : IsSemimartingale K 𝓕 P := hK.martingale.isSemimartingale hK.cadlag
      have h1 := hM₀s.ae_semimartQuadVariation_eq_of_forall_le hKs
        (G := {ω | (t : WithTop ι) < τ n ω}) fun ω hω s hs ↦
          (stopIndicator_apply_of_lt (X := M₀) ((WithTop.coe_le_coe.2 hs).trans_lt hω)).symm
      have h2 := hK.semimartQuadVariation_indistinguishable
      have h3 := hK.localQuadVariation_indistinguishable (stopIndicator_sub_bot_bot (τ n) M)
      filter_upwards [h1, h2, h3, hM₀.localQuadVariation_stopIndicator hM₀_ad hM₀_cadlag
        (hτ.isStoppingTime n)] with ω h1 h2 h3 h4 hω
      rw [h1 hω, h2 t, ← h3 t, h4 t, stopIndicator_apply_of_lt hω]
    filter_upwards [ae_all_iff.2 h_n, hτ.tendsto_top] with ω hω hω_top
    obtain ⟨n, hn⟩ := (hω_top.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    exact hω n hn
  -- conclusion, for every `t` by right-continuity
  have h_t (t : ι) : ∀ᵐ ω ∂P,
      semimartQuadVariation M 𝓕 P t ω = localQuadVariation M P 𝓕 t ω := by
    filter_upwards [h_shift t, h_loc t, h_pred] with ω h1 h2 h3
    rw [h1, h2, localQuadVariation_apply, localQuadVariation_apply, h3 t, hJ]
  filter_upwards [(ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦ h_t d,
    hMs.ae_isCadlag_semimartQuadVariation, hM.ae_isCadlag_localQuadVariation] with ω hω hc hc'
  exact eq_of_forall_mem_denseSet (fun t ↦ hc.isRightContinuous t)
    (fun t ↦ hc'.isRightContinuous t) hω

/-- **The quadratic variation of a semimartingale** (Métivier, 26.5): for a semimartingale `X`
with values in a Hilbert space, `[X] = ⟨Xᶜ⟩ + ∑_{s ≤ ·} ‖ΔX_s‖²` up to indistinguishability, where
`Xᶜ` is the continuous martingale part of `X`. In other words, the continuous part
`[X] - ∑ ‖ΔX‖²` of `[X]` is `⟨Xᶜ⟩`. -/
theorem IsSemimartingale.ae_semimartQuadVariation_eq {X : ι → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, semimartQuadVariation X 𝓕 P t ω
      = predQuadVariation (semimartContinuousPart X 𝓕 P) P 𝓕 t ω
        + (jumpSqSum X t ω).toReal := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA, hA_fv, hXNA⟩ := hX.exists_decomposition
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  have hY := hN.isLocalContinuousPart_localContinuousPart hN_ad
  have hc := hX.isLocallySquareIntegrable_semimartContinuousPart
  have h_pred := predQuadVariation_congr hc.1 hc.2.2.1 hY.stronglyAdapted hY.isCadlag
    (IsSemimartingale.semimartContinuousPart_indistinguishable hN hN_ad hN_cadlag hA hA_fv hXNA)
  have h_t (t : ι) : ∀ᵐ ω ∂P, semimartQuadVariation X 𝓕 P t ω
      = predQuadVariation (semimartContinuousPart X 𝓕 P) P 𝓕 t ω
        + (jumpSqSum X t ω).toReal := by
    filter_upwards [hX.ae_semimartQuadVariation_sub_jumpSqSum_eq hNs hA hA_fv hXNA t,
      hN.semimartQuadVariation_indistinguishable hN_ad hN_cadlag, h_pred] with ω h1 h2 h3
    rw [h2 t, localQuadVariation_apply, ← h3 t] at h1
    linarith
  filter_upwards [(ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦ h_t d,
    hX.ae_isCadlag_semimartQuadVariation, hX.ae_jumpSqSum_lt_top] with ω hω hc hfin
  exact eq_of_forall_mem_denseSet (fun t ↦ hc.isRightContinuous t)
    (fun t ↦ ((isCadlag_predQuadVariation ω).isRightContinuous t).add
      (continuousWithinAt_jumpSqSum_toReal X ω hfin t)) hω

end QuadVariation

end ProbabilityTheory
