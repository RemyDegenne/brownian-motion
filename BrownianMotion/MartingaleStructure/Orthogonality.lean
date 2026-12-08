/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SquareIntegrable.Covariation
public import BrownianMotion.StochasticIntegral.ContinuousSquareIntegrable

/-! # Strong orthogonality of square-integrable martingales

Two square-integrable martingales `M` and `N` with values in a Hilbert space are *strongly
orthogonal* if the real process `⟪M, N⟫` is a martingale. This is equivalent to the vanishing of
the predictable quadratic covariation `⟨M, N⟩`, and to `E⟪M_τ, N_τ⟫ = E⟪M_⊥, N_⊥⟫` for every
bounded stopping time `τ`. Strongly orthogonal martingales are orthogonal in the Hilbert space of
square-integrable martingales as soon as `E⟪M_⊥, N_⊥⟫ = 0`, and the predictable quadratic variation
is additive on strongly orthogonal martingales.

A continuous square-integrable martingale (a martingale without jumps) and a purely discontinuous
one are strongly orthogonal, not only orthogonal.

## Main definitions

* `ProbabilityTheory.IsStronglyOrthogonal M N 𝓕 P`: `⟪M, N⟫` is a martingale.

## Main statements

* `ProbabilityTheory.IsSquareIntegrable.martingale_inner_sub_predQuadCovariation`: `⟪M, N⟫ - ⟨M, N⟩`
  is a martingale.
* `ProbabilityTheory.isStronglyOrthogonal_iff_predQuadCovariation`: `M` and `N` are strongly
  orthogonal iff `⟨M, N⟩ = 0`.
* `ProbabilityTheory.isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue`: `M` and `N`
  are strongly orthogonal iff `E⟪M_τ, N_τ⟫ = E⟪M_⊥, N_⊥⟫` for all bounded stopping times `τ`.
* `ProbabilityTheory.IsStronglyOrthogonal.inner_mk_eq_zero`: strongly orthogonal martingales with
  `E⟪M_⊥, N_⊥⟫ = 0` are orthogonal in the Hilbert space of square-integrable martingales.
* `ProbabilityTheory.predQuadVariation_add_of_isLocalMartingale_inner`: if `⟪M, N⟫` is a local
  martingale, then `⟨M + N⟩ = ⟨M⟩ + ⟨N⟩`.
* `ProbabilityTheory.isStronglyOrthogonal_of_isPurelyDiscontinuous`: a martingale without jumps
  and a purely discontinuous martingale are strongly orthogonal.
* `ProbabilityTheory.predQuadVariation_eq_continuousPart_add_discontinuousPart`:
  `⟨M⟩ = ⟨Mᶜ⟩ + ⟨Mᵈ⟩`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 17.1-17.4 and 20.1.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §2.
-/

@[expose] public section

open MeasureTheory Filter Function
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {M N : ι → Ω → F}

/-- Two processes `M` and `N` with values in a Hilbert space are *strongly orthogonal* if the real
process `⟪M, N⟫` is a martingale. For square-integrable martingales, this is equivalent to the
vanishing of the predictable quadratic covariation `⟨M, N⟩`
(`isStronglyOrthogonal_iff_predQuadCovariation`). -/
def IsStronglyOrthogonal (M N : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  Martingale (fun t ω ↦ ⟪M t ω, N t ω⟫) 𝓕 P

omit [TopologicalSpace ι] [OrderTopology ι] [CompleteSpace F] in
lemma IsStronglyOrthogonal.martingale (h : IsStronglyOrthogonal M N 𝓕 P) :
    Martingale (fun t ω ↦ ⟪M t ω, N t ω⟫) 𝓕 P := h

omit [TopologicalSpace ι] [OrderTopology ι] [CompleteSpace F] in
lemma IsStronglyOrthogonal.symm (h : IsStronglyOrthogonal M N 𝓕 P) :
    IsStronglyOrthogonal N M 𝓕 P := by
  unfold IsStronglyOrthogonal at h ⊢
  simpa only [real_inner_comm] using h

omit [TopologicalSpace ι] [OrderTopology ι] [CompleteSpace F] in
lemma isStronglyOrthogonal_comm : IsStronglyOrthogonal M N 𝓕 P ↔ IsStronglyOrthogonal N M 𝓕 P :=
  ⟨.symm, .symm⟩

section SquareIntegrable

namespace IsSquareIntegrable

omit [CompleteSpace F] [OrderTopology ι] in
/-- The inner product of two square-integrable martingales is integrable at every time. -/
lemma integrable_inner (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) (t : ι) :
    Integrable (fun ω ↦ ⟪M t ω, N t ω⟫) P :=
  (hM.memLp_two t).integrable_inner (hN.memLp_two t)

omit [CompleteSpace F] [OrderTopology ι] in
/-- The inner product of two square-integrable martingales is adapted. -/
lemma stronglyAdapted_inner (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    StronglyAdapted 𝓕 (fun t ω ↦ ⟪M t ω, N t ω⟫) :=
  fun t ↦ (hM.martingale.stronglyAdapted t).inner (hN.martingale.stronglyAdapted t)

omit [CompleteSpace F] [OrderTopology ι] in
/-- The inner product of two square-integrable martingales has càdlàg paths. -/
lemma isCadlag_inner (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) (ω : Ω) :
    IsCadlag (fun t ↦ ⟪M t ω, N t ω⟫) :=
  (hM.cadlag ω).continuous_comp₂ (hN.cadlag ω) continuous_inner

end IsSquareIntegrable

variable [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

/-- For two square-integrable martingales `M` and `N` with values in a Hilbert space,
`⟪M, N⟫ - ⟨M, N⟩` is a martingale. -/
theorem IsSquareIntegrable.martingale_inner_sub_predQuadCovariation
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    Martingale (fun t ω ↦ ⟪M t ω, N t ω⟫ - ⟨M, N; P, 𝓕⟩ₘ t ω) 𝓕 P := by
  have h := (((hM.add hN).martingale_sq_norm_sub_predQuadVariation.sub
    hM.martingale_sq_norm_sub_predQuadVariation).sub
    hN.martingale_sq_norm_sub_predQuadVariation).smul (2⁻¹ : ℝ)
  convert h using 1
  ext t ω
  simp only [predQuadCovariation, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
    smul_eq_mul, Pi.ofNat_apply]
  rw [norm_add_sq_real]
  ring

/-- If `⟪M, N⟫` is a local martingale for two locally square-integrable processes `M` and `N` with
càdlàg paths, then `⟨M + N⟩ = ⟨M⟩ + ⟨N⟩` up to indistinguishability. -/
theorem predQuadVariation_add_of_isLocalMartingale_inner
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (h : IsLocalMartingale (fun t ω ↦ ⟪M t ω, N t ω⟫) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M + N; P, 𝓕⟩ₘ t ω = ⟨M; P, 𝓕⟩ₘ t ω + ⟨N; P, 𝓕⟩ₘ t ω := by
  have hA (X : ι → Ω → F) (ω : Ω) : IsRightContinuous (⟨X; P, 𝓕⟩ₘ · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  refine predQuadVariation_eq_of_isLocalMartingale (hM.add hN)
    (fun ω ↦ (hM_cadlag ω).add (hN_cadlag ω)) ?_
    (isStronglyPredictable_predQuadVariation.add isStronglyPredictable_predQuadVariation)
    (fun ω ↦ (hA M ω).add (hA N ω))
    (fun ω ↦ (monotone_predQuadVariation ω).add (monotone_predQuadVariation ω))
    (hasLocallyIntegrableSup_predQuadVariation.add hasLocallyIntegrableSup_predQuadVariation
      isStronglyPredictable_predQuadVariation.stronglyAdapted (hA M)
      isStronglyPredictable_predQuadVariation.stronglyAdapted (hA N))
    (ae_of_all _ fun ω ↦ by simp)
  have h' := ((isLocalMartingale_sq_norm_sub_predQuadVariation hM hM_cadlag).add
    (isLocalMartingale_sq_norm_sub_predQuadVariation hN hN_cadlag)).add (h.const_smul 2)
  convert h' using 1
  ext t ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [norm_add_sq_real]
  ring

/-- If `⟪M, N⟫` is a local martingale for two locally square-integrable processes `M` and `N` with
càdlàg paths, then `⟨M, N⟩ = 0` up to indistinguishability. -/
theorem predQuadCovariation_eq_zero_of_isLocalMartingale_inner
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (h : IsLocalMartingale (fun t ω ↦ ⟪M t ω, N t ω⟫) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M, N; P, 𝓕⟩ₘ t ω = 0 := by
  filter_upwards [predQuadVariation_add_of_isLocalMartingale_inner hM hN hM_cadlag hN_cadlag h]
    with ω hω t
  simp [predQuadCovariation, hω t]

/-- Two square-integrable martingales are strongly orthogonal iff their predictable quadratic
covariation vanishes, up to indistinguishability (Métivier, Proposition 17.4). -/
theorem isStronglyOrthogonal_iff_predQuadCovariation (hM : IsSquareIntegrable M 𝓕 P)
    (hN : IsSquareIntegrable N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P ↔ ∀ᵐ ω ∂P, ∀ t, ⟨M, N; P, 𝓕⟩ₘ t ω = 0 := by
  refine ⟨fun h ↦ predQuadCovariation_eq_zero_of_isLocalMartingale_inner
    hM.isLocallySquareIntegrable hN.isLocallySquareIntegrable hM.cadlag hN.cadlag
    (Martingale.IsLocalMartingale h (hM.isCadlag_inner hN)), fun h ↦ ?_⟩
  refine (hM.martingale_inner_sub_predQuadCovariation hN).congr (hM.stronglyAdapted_inner hN)
    fun t ↦ ?_
  filter_upwards [h] with ω hω
  simp [hω t]

/-- If two square-integrable martingales are strongly orthogonal, then the predictable quadratic
variation of their sum is the sum of their predictable quadratic variations. -/
theorem IsStronglyOrthogonal.predQuadVariation_add (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M + N; P, 𝓕⟩ₘ t ω = ⟨M; P, 𝓕⟩ₘ t ω + ⟨N; P, 𝓕⟩ₘ t ω :=
  predQuadVariation_add_of_isLocalMartingale_inner hM.isLocallySquareIntegrable
    hN.isLocallySquareIntegrable hM.cadlag hN.cadlag
    (Martingale.IsLocalMartingale h (hM.isCadlag_inner hN))

/-! ### Strong orthogonality and stopping times -/

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- The integrals `E⟪M_t, N_t⟫` converge to `E⟪M_∞, N_∞⟫` for square-integrable martingales `M` and
`N`. -/
lemma IsSquareIntegrable.tendsto_integral_inner (hM : IsSquareIntegrable M 𝓕 P)
    (hN : IsSquareIntegrable N 𝓕 P) :
    Tendsto (fun t ↦ ∫ ω, ⟪M t ω, N t ω⟫ ∂P) atTop
      (nhds (∫ ω, ⟪𝓕.limitProcess M P ω, 𝓕.limitProcess N P ω⟫ ∂P)) := by
  have h_tendsto {X : ι → Ω → F} (hX : IsSquareIntegrable X 𝓕 P) :
      Tendsto (fun t ↦ (hX.memLp_two t).toLp) atTop (nhds hX.memLp_limitProcess.toLp) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hX.tendsto_eLpNorm_two_limitProcess.congr fun t ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hX.memLp_two t).coeFn_toLp, hX.memLp_limitProcess.coeFn_toLp] with ω h1 h2
    simp [h1, h2]
  have h := (h_tendsto hM).inner (𝕜 := ℝ) (h_tendsto hN)
  simp_rw [L2.inner_def] at h
  rw [integral_congr_ae (g := fun ω ↦ ⟪𝓕.limitProcess M P ω, 𝓕.limitProcess N P ω⟫) (by
    filter_upwards [hM.memLp_limitProcess.coeFn_toLp, hN.memLp_limitProcess.coeFn_toLp]
      with ω h1 h2
    simp [h1, h2])] at h
  refine h.congr fun t ↦ integral_congr_ae ?_
  filter_upwards [(hM.memLp_two t).coeFn_toLp, (hN.memLp_two t).coeFn_toLp] with ω h1 h2
  simp [h1, h2]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- For strongly orthogonal square-integrable martingales, `E⟪M_∞, N_∞⟫ = E⟪M_⊥, N_⊥⟫`. -/
lemma IsStronglyOrthogonal.integral_inner_limitProcess (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    ∫ ω, ⟪𝓕.limitProcess M P ω, 𝓕.limitProcess N P ω⟫ ∂P = ∫ ω, ⟪M ⊥ ω, N ⊥ ω⟫ ∂P := by
  refine tendsto_nhds_unique (hM.tendsto_integral_inner hN) (tendsto_const_nhds.congr fun t ↦ ?_)
  simpa using h.martingale.setIntegral_eq (bot_le (a := t)) MeasurableSet.univ

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- Strongly orthogonal square-integrable martingales `M` and `N` satisfy
`⟪M, N⟫ = E⟪M_⊥, N_⊥⟫` in the Hilbert space of square-integrable martingales. -/
lemma IsStronglyOrthogonal.inner_mk (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    ⟪SquareIntegrable.mk M hM.isAESquareIntegrable, SquareIntegrable.mk N hN.isAESquareIntegrable⟫
      = ∫ ω, ⟪M ⊥ ω, N ⊥ ω⟫ ∂P := by
  rw [← IsAESquareIntegrable.inner_limitProcess_eq, h.integral_inner_limitProcess hM hN]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- **Strong orthogonality implies orthogonality** (Métivier, Proposition 17.4): strongly
orthogonal square-integrable martingales with `E⟪M_⊥, N_⊥⟫ = 0` (for example with `M_⊥ = 0`) are
orthogonal in the Hilbert space of square-integrable martingales. -/
lemma IsStronglyOrthogonal.inner_mk_eq_zero (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P)
    (h_bot : ∫ ω, ⟪M ⊥ ω, N ⊥ ω⟫ ∂P = 0) :
    ⟪SquareIntegrable.mk M hM.isAESquareIntegrable,
      SquareIntegrable.mk N hN.isAESquareIntegrable⟫ = 0 := by
  rw [h.inner_mk hM hN, h_bot]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The value of a square-integrable martingale at a bounded stopping time is square-integrable. -/
lemma IsSquareIntegrable.memLp_two_stoppedValue (hM : IsSquareIntegrable M 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) {n : ι} (hτn : ∀ ω, τ ω ≤ n) :
    MemLp (stoppedValue M τ) 2 P :=
  ((hM.memLp_two n).condExp one_le_two).ae_eq
    (hM.martingale.stoppedValue_ae_eq_condExp_of_le_const' hM.isRightContinuous hτ hτn).symm

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] [CompleteSpace F] [IsFiniteMeasure P] in
/-- The value of a square-integrable martingale at a bounded stopping time `τ` is
`𝓕_τ`-measurable. -/
lemma IsSquareIntegrable.stronglyMeasurable_stoppedValue (hM : IsSquareIntegrable M 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) {n : ι} (hτn : ∀ ω, τ ω ≤ n) :
    StronglyMeasurable[hτ.measurableSpace] (stoppedValue M τ) := by
  convert hM.stronglyMeasurable_stoppedValue' hτ using 1
  ext ω
  rw [Filtration.stoppedValue'_eq_stoppedValue]
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (hτn ω)

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- For square-integrable martingales `M` and `N` and a bounded stopping time `τ`,
`E⟪M_τ, N_∞⟫ = E⟪M_τ, N_τ⟫`. -/
lemma IsSquareIntegrable.integral_inner_stoppedValue_limitProcess (hM : IsSquareIntegrable M 𝓕 P)
    (hN : IsSquareIntegrable N 𝓕 P) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) {n : ι}
    (hτn : ∀ ω, τ ω ≤ n) :
    ∫ ω, ⟪stoppedValue M τ ω, 𝓕.limitProcess N P ω⟫ ∂P
      = ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P := by
  have hM_τ : MemLp (stoppedValue M τ) 2 P := hM.memLp_two_stoppedValue hτ hτn
  have hM_meas : StronglyMeasurable[hτ.measurableSpace] (stoppedValue M τ) :=
    hM.stronglyMeasurable_stoppedValue hτ hτn
  have h_int := hM_τ.integrable_inner hN.memLp_limitProcess
  rw [← integral_condExp hτ.measurableSpace_le (f := fun ω ↦ ⟪_, _⟫)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_inner_of_aestronglyMeasurable_left (m := hτ.measurableSpace)
    hM_meas.aestronglyMeasurable h_int (hN.memLp_limitProcess.integrable one_le_two),
    hN.condExp_limitProcess_ae_eq' hτ] with ω h1 h2
  rw [h1, h2, Filtration.stoppedValue'_eq_stoppedValue]
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (hτn ω)

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [CompleteSpace F] in
/-- For strongly orthogonal square-integrable martingales `M` and `N` and a bounded stopping time
`τ`, `E⟪M_τ, N_τ⟫ = E⟪M_⊥, N_⊥⟫`. -/
lemma IsStronglyOrthogonal.integral_inner_stoppedValue (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) {n : ι} (hτn : ∀ ω, τ ω ≤ n) :
    ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M ⊥ ω, N ⊥ ω⟫ ∂P := by
  have h_os := h.martingale.stoppedValue_ae_eq_condExp_of_le_const'
    (fun ω ↦ (hM.isCadlag_inner hN ω).isRightContinuous) hτ hτn
  rw [show (fun ω ↦ ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫)
      = stoppedValue (fun t ω ↦ ⟪M t ω, N t ω⟫) τ from rfl,
    integral_congr_ae h_os, integral_condExp hτ.measurableSpace_le]
  simpa using (h.martingale.setIntegral_eq (bot_le (a := n)) MeasurableSet.univ).symm

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] [OrderTopology ι] [CompleteSpace F] [PolishSpace ι] in
/-- Two square-integrable martingales `M` and `N` such that `E⟪M_τ, N_τ⟫ = E⟪M_⊥, N_⊥⟫` for every
bounded stopping time `τ` are strongly orthogonal. It suffices to consider stopping times with two
values. -/
theorem isStronglyOrthogonal_of_forall_integral_inner_stoppedValue
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P)
    (h : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∃ n : ι, ∀ ω, τ ω ≤ n) →
      ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M ⊥ ω, N ⊥ ω⟫ ∂P) :
    IsStronglyOrthogonal M N 𝓕 P := by
  classical
  refine ⟨hM.stronglyAdapted_inner hN, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hM.integrable_inner hN t)
    (fun A _ _ ↦ (hM.integrable_inner hN s).integrableOn) (fun A hA _ ↦ ?_)
    (show StronglyMeasurable[𝓕 s] (fun ω ↦ ⟪M s ω, N s ω⟫) from
      hM.stronglyAdapted_inner hN s).aestronglyMeasurable).symm
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  have h₁ := h (A.piecewise (fun _ ↦ (s : WithTop ι)) fun _ ↦ (t : WithTop ι))
    (isStoppingTime_piecewise_const hst hA)
    ⟨t, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω, hst]⟩
  have h₂ := h (fun _ ↦ (t : WithTop ι)) (isStoppingTime_const 𝓕 t) ⟨t, fun _ ↦ le_rfl⟩
  have h_pw : (fun ω ↦ ⟪stoppedValue M (A.piecewise (fun _ ↦ (s : WithTop ι))
      fun _ ↦ (t : WithTop ι)) ω, stoppedValue N (A.piecewise (fun _ ↦ (s : WithTop ι))
      fun _ ↦ (t : WithTop ι)) ω⟫)
      = A.piecewise (fun ω ↦ ⟪M s ω, N s ω⟫) (fun ω ↦ ⟪M t ω, N t ω⟫) := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, stoppedValue]
  rw [h_pw, integral_piecewise hA' (hM.integrable_inner hN s).integrableOn
    (hM.integrable_inner hN t).integrableOn] at h₁
  simp only [stoppedValue, WithTop.untopA_coe] at h₂
  rw [← integral_add_compl hA' (hM.integrable_inner hN t)] at h₂
  linarith

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [CompleteSpace F] in
/-- Two square-integrable martingales `M` and `N` are strongly orthogonal iff
`E⟪M_τ, N_τ⟫ = E⟪M_⊥, N_⊥⟫` for every bounded stopping time `τ` (Métivier, Proposition 17.4). -/
theorem isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P ↔ ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ →
      (∃ n : ι, ∀ ω, τ ω ≤ n) →
      ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M ⊥ ω, N ⊥ ω⟫ ∂P :=
  ⟨fun h _ hτ ⟨_, hτn⟩ ↦ h.integral_inner_stoppedValue hM hN hτ hτn,
    isStronglyOrthogonal_of_forall_integral_inner_stoppedValue hM hN⟩

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [CompleteSpace F] in
/-- Strong orthogonality is preserved by stopping. -/
lemma IsStronglyOrthogonal.stoppedProcess (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyOrthogonal (stoppedProcess M τ) (stoppedProcess N τ) 𝓕 P :=
  h.martingale.stoppedProcess (fun ω ↦ (hM.isCadlag_inner hN ω).isRightContinuous) hτ

/-! ### Continuous and purely discontinuous martingales -/

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **Continuous and purely discontinuous martingales are strongly orthogonal** (Métivier 17.5,
He-Wang-Yan 6.17): a square-integrable martingale without jumps and a purely discontinuous
square-integrable martingale are strongly orthogonal. -/
theorem isStronglyOrthogonal_of_isPurelyDiscontinuous (hM : IsSquareIntegrable M 𝓕 P)
    (hM_jump : ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = 0) (hN : IsSquareIntegrable N 𝓕 P)
    (hN_pd : IsPurelyDiscontinuous N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P := by
  have h_zero (τ : Ω → WithTop ι) (hτ : IsStoppingTime 𝓕 τ) {n : ι} (hτn : ∀ ω, τ ω ≤ n) :
      ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = 0 := by
    rw [← hM.integral_inner_stoppedValue_limitProcess hN hτ hτn]
    have h := hN_pd.2 (stoppedProcess M τ) (hM.stoppedProcess hτ).isAESquareIntegrable
      (by filter_upwards [hM_jump] with ω h t using jump_stoppedProcess_eq_zero h τ t)
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hM.limitProcess_stoppedProcess hτ] with ω hω
    rw [real_inner_comm, hω, Filtration.stoppedValue'_eq_stoppedValue]
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hτn ω)
  refine isStronglyOrthogonal_of_forall_integral_inner_stoppedValue hM hN
    fun τ hτ ⟨n, hτn⟩ ↦ ?_
  rw [h_zero τ hτ hτn]
  have := h_zero (fun _ ↦ ((⊥ : ι) : WithTop ι)) (isStoppingTime_const 𝓕 ⊥) (n := ⊥)
    fun _ ↦ le_rfl
  simpa only [stoppedValue, WithTop.untopA_coe] using this.symm

/-- The predictable quadratic variation of a square-integrable martingale is the sum of the
predictable quadratic variations of its continuous and purely discontinuous parts:
`⟨M⟩ = ⟨Mᶜ⟩ + ⟨Mᵈ⟩`. -/
theorem predQuadVariation_eq_continuousPart_add_discontinuousPart
    (hM : IsSquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M; P, 𝓕⟩ₘ t ω
      = ⟨continuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω + ⟨discontinuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω := by
  have hc : IsSquareIntegrable (continuousPart M 𝓕 P) 𝓕 P := isSquareIntegrable_continuousPart
  have hd : IsSquareIntegrable (discontinuousPart M 𝓕 P) 𝓕 P := hM.sub hc
  have h := (isStronglyOrthogonal_of_isPurelyDiscontinuous hc
    (ae_jump_continuousPart_eq_zero M) hd
    (isPurelyDiscontinuous_discontinuousPart hM.isAESquareIntegrable)).predQuadVariation_add hc hd
  rwa [continuousPart_add_discontinuousPart] at h

end SquareIntegrable

end ProbabilityTheory

section Examples

/-! The results apply to discrete and continuous time. On `ℕ`, the continuous square-integrable
martingales are the constant ones, and the purely discontinuous ones vanish at `0`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M N : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P ↔ ∀ᵐ ω ∂P, ∀ t, ⟨M, N; P, 𝓕⟩ₘ t ω = 0 :=
  isStronglyOrthogonal_iff_predQuadCovariation hM hN

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M N : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P ↔ ∀ᵐ ω ∂P, ∀ t, ⟨M, N; P, 𝓕⟩ₘ t ω = 0 :=
  isStronglyOrthogonal_iff_predQuadCovariation hM hN

example {𝓕 : Filtration ℕ mΩ} {M N : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P ↔ ∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝓕 τ →
      (∃ n : ℕ, ∀ ω, τ ω ≤ n) →
      ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M 0 ω, N 0 ω⟫ ∂P :=
  isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue hM hN

example {𝓕 : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P ↔ ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ →
      (∃ n : ℝ≥0, ∀ ω, τ ω ≤ n) →
      ∫ ω, ⟪stoppedValue M τ ω, stoppedValue N τ ω⟫ ∂P = ∫ ω, ⟪M 0 ω, N 0 ω⟫ ∂P :=
  isStronglyOrthogonal_iff_forall_integral_inner_stoppedValue hM hN

example {𝓕 : Filtration ℕ mΩ} {M N : ℕ → Ω → F} (h : IsStronglyOrthogonal M N 𝓕 P)
    (hM : IsSquareIntegrable M 𝓕 P) (hN : IsSquareIntegrable N 𝓕 P) (hM0 : M 0 = 0) :
    ⟪SquareIntegrable.mk M hM.isAESquareIntegrable,
      SquareIntegrable.mk N hN.isAESquareIntegrable⟫ = 0 :=
  h.inner_mk_eq_zero hM hN (by simp [hM0])

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M N : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM_jump : ∀ᵐ ω ∂P, ∀ t, Function.jump (M · ω) t = 0)
    (hN : IsSquareIntegrable N 𝓕 P) (hN_pd : IsPurelyDiscontinuous N 𝓕 P) :
    IsStronglyOrthogonal M N 𝓕 P :=
  isStronglyOrthogonal_of_isPurelyDiscontinuous hM hM_jump hN hN_pd

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M; P, 𝓕⟩ₘ t ω
      = ⟨continuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω + ⟨discontinuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω :=
  predQuadVariation_eq_continuousPart_add_discontinuousPart hM

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M; P, 𝓕⟩ₘ t ω
      = ⟨continuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω + ⟨discontinuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω :=
  predQuadVariation_eq_continuousPart_add_discontinuousPart hM

end Examples
