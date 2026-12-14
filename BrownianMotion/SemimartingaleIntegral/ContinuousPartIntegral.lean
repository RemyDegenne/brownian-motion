/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.QuadVariationMartingale
public import BrownianMotion.SemimartingaleIntegral.BracketUnbounded

/-!
# The continuous martingale part of a stochastic integral

For a semimartingale `X` with values in a Hilbert space and a real process `V ∈ L(X)`, the
continuous martingale part of `∫ V dX` is `∫ V dXᶜ`.

## Main statements

* `ProbabilityTheory.IsSemimartIntegrable.semimartContinuousPart_semimartIntegral`: for a real
  `V ∈ L(X)`, `V ∈ L(Xᶜ)` and `(∫ V dX)ᶜ = ∫ V dXᶜ`.
* `ProbabilityTheory.IsLocallySquareIntegrable.ae_eq_zero_of_predQuadVariation`: a locally
  square-integrable martingale vanishing at `⊥` with `⟨M⟩ = 0` is indistinguishable from `0`.
* `ProbabilityTheory.IsSemimartingale.semimartContinuousPart_add`: the continuous martingale part is
  additive, and `ProbabilityTheory.IsSemimartingale.semimartContinuousPart_congr`: it only depends
  on the process up to indistinguishability.
* `ProbabilityTheory.IsLocallySquareIntegrable.semimartContinuousPart_of_jump_eq_zero`: a locally
  square-integrable martingale without jumps, vanishing at `⊥`, is its own continuous part.
* `ProbabilityTheory.IsSemimartingale.semimartContinuousPart_eq_zero`: a semimartingale with
  `[Y] = ∑ ‖ΔY‖²` has no continuous martingale part.
* `ProbabilityTheory.IsSemimartingale.semimartContinuousPart_sub_semimartContinuousPart_eq_zero`:
  `(X - Xᶜ)ᶜ = 0`.
* `ProbabilityTheory.IsSemimartingale.semimartContinuousPart_eq_of_ae_eq_add`: if `Y = C + R` with
  `Cᶜ = C` and `Rᶜ = 0`, then `Yᶜ = C`.

## Implementation notes

For `Z = X - Xᶜ`, which has no continuous martingale part, `[Z] = ∑ ‖ΔZ‖²`, so that
`R = ∫ V dZ` satisfies `[R] = ∫ V² d[Z] = ∑ V² ‖ΔZ‖² = ∑ ‖ΔR‖²`, hence has no continuous martingale
part. The integral `∫ V dXᶜ` is a locally square-integrable martingale without jumps, its own
continuous part, and `∫ V dX = ∫ V dXᶜ + R`.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M X Y Z : ι → Ω → F}

/-- **A locally square-integrable martingale with zero predictable quadratic variation is zero**:
if `M` vanishes at `⊥` and `⟨M⟩_t = 0` almost surely for every `t`, then `M` is indistinguishable
from `0`. Along a localizing sequence, `‖M^τ‖² - ⟨M^τ⟩` is a martingale, so that
`E ‖M_{t ∧ τ}‖² = 0`. -/
theorem IsLocallySquareIntegrable.ae_eq_zero_of_predQuadVariation
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hM_bot : ∀ᵐ ω ∂P, M ⊥ ω = 0) (h : ∀ t, ∀ᵐ ω ∂P, predQuadVariation M P 𝓕 t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = 0 := by
  obtain ⟨τ, hτ, hτM⟩ := locally_iff_stopIndicator.1 hM
  -- the stopped processes vanish at each time
  have h_n (n : ℕ) (t : ι) : ∀ᵐ ω ∂P, stopIndicator (τ n) M t ω = 0 := by
    have hX := hτM n
    have hq := predQuadVariation_stopIndicator hM hM_cadlag (hτ.isStoppingTime n)
    have hmart := hX.martingale_sq_norm_sub_predQuadVariation
    -- the predictable quadratic variation of the stopped process vanishes at `⊥` and `t`
    have hq_zero (s : ι) : ∀ᵐ ω ∂P, predQuadVariation (stopIndicator (τ n) M) P 𝓕 s ω = 0 := by
      filter_upwards [hq, h s] with ω hω hs
      rw [hω s]
      refine le_antisymm ?_ ?_
      · rw [stopIndicator_apply]
        split_ifs
        · have hle : (min (s : WithTop ι) (τ n ω)).untopA ≤ s := by
            cases τ n ω with
            | top => simp
            | coe r =>
              rw [← WithTop.coe_min, WithTop.untopA_coe]
              exact min_le_left _ _
          exact (monotone_predQuadVariation ω hle).trans hs.le
        · exact le_rfl
      · rw [stopIndicator_apply]
        split_ifs
        · exact predQuadVariation_nonneg _ _
        · exact le_rfl
    have h_int := hmart.setIntegral_eq (bot_le : ⊥ ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h_int
    have h_bot_zero : (fun ω ↦ ‖stopIndicator (τ n) M ⊥ ω‖ ^ 2
        - predQuadVariation (stopIndicator (τ n) M) P 𝓕 ⊥ ω) =ᵐ[P] 0 := by
      filter_upwards [hM_bot] with ω hω
      simp [stopIndicator_bot_apply, hω]
    rw [integral_congr_ae h_bot_zero] at h_int
    simp only [Pi.zero_apply, integral_zero] at h_int
    have h_t : (fun ω ↦ ‖stopIndicator (τ n) M t ω‖ ^ 2
        - predQuadVariation (stopIndicator (τ n) M) P 𝓕 t ω)
          =ᵐ[P] fun ω ↦ ‖stopIndicator (τ n) M t ω‖ ^ 2 := by
      filter_upwards [hq_zero t] with ω hω
      rw [hω, sub_zero]
    rw [integral_congr_ae h_t] at h_int
    have h_integrable : Integrable (fun ω ↦ ‖stopIndicator (τ n) M t ω‖ ^ 2) P :=
      ((hmart.integrable t).congr h_t)
    have h_zero := (integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity) h_integrable).1
      h_int.symm
    filter_upwards [h_zero] with ω hω
    simpa using hω
  -- pass to the limit along the localizing sequence
  have h_t (t : ι) : ∀ᵐ ω ∂P, M t ω = 0 := by
    filter_upwards [ae_all_iff.2 fun n ↦ h_n n t, hτ.tendsto_top] with ω hω h_lim
    obtain ⟨n, hn⟩ := (h_lim.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    rw [← stopIndicator_apply_of_lt (X := M) hn]
    exact hω n
  filter_upwards [(ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦ h_t d] with ω hω t
  exact eq_of_forall_mem_denseSet (f := (M · ω)) (g := fun _ ↦ 0)
    (hM_cadlag ω).isRightContinuous (fun _ ↦ continuousWithinAt_const) hω t

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The continuous part of a square-integrable martingale without jumps is itself. -/
lemma IsAESquareIntegrable.continuousPart_of_jump_eq_zero (hY : IsAESquareIntegrable Y 𝓕 P)
    (hY_jump : ∀ᵐ ω ∂P, ∀ t, Δ (Y · ω) t = 0) : continuousPart Y 𝓕 P ≡ᵐ[P] Y := by
  have h_mem := hY.mk_mem_continuousSquareIntegrable hY_jump
  rw [continuousPart, dite_eq_left hY, Submodule.starProjection_eq_self_iff.2 h_mem]
  exact SquareIntegrable.mk_indist hY

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- A process without jumps, vanishing at `⊥`, is its own continuous martingale part. -/
lemma isLocalContinuousPart_self (hC_ad : StronglyAdapted 𝓕 M)
    (hC_cadlag : ∀ ω, IsCadlag (M · ω)) (hC_jump : ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = 0)
    (hC_bot : ∀ᵐ ω ∂P, M ⊥ ω = 0) : IsLocalContinuousPart M M 𝓕 P where
  stronglyAdapted := hC_ad
  isCadlag := hC_cadlag
  stopIndicator_eq τ hτ hSq := by
    set Y := stopIndicator τ (M - fun _ ↦ M ⊥) with hY_def
    have hY_jump : ∀ᵐ ω ∂P, ∀ t, Δ (Y · ω) t = 0 := by
      filter_upwards [hC_jump] with ω hω t
      rw [hY_def, jump_stopIndicator]
      split_ifs
      · have h_eq : (fun x ↦ (M - fun _ ↦ M ⊥ : ι → Ω → F) x ω) = (M · ω) - fun _ ↦ M ⊥ ω :=
          rfl
        rw [h_eq, jump_sub ((hC_cadlag ω).tendsto_nhdsLT t) ⟨_, tendsto_const_nhds⟩, jump_const,
          hω t, sub_zero]
      · rfl
    have h_cp := hSq.isAESquareIntegrable.continuousPart_of_jump_eq_zero hY_jump
    filter_upwards [h_cp, hC_bot] with ω h₁ h₂ t
    have e₁ : stopIndicator τ (continuousPart Y 𝓕 P) t ω = stopIndicator τ Y t ω := by
      simp only [stopIndicator_apply]
      split_ifs
      · exact h₁ _
      · rfl
    rw [e₁, hY_def, stopIndicator_stopIndicator, inf_idem]
    simp only [stopIndicator_apply, Pi.sub_apply, h₂, sub_zero]

/-- **The continuous martingale part only depends on the process up to indistinguishability.** -/
theorem IsSemimartingale.semimartContinuousPart_congr (hY : IsSemimartingale Y 𝓕 P)
    (hYZ : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) :
    semimartContinuousPart Y 𝓕 P ≡ᵐ[P] semimartContinuousPart Z 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA, hA_fv, hYNA⟩ := hY.exists_decomposition
  have hZNA : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z ⊥ ω + N t ω + A t ω := by
    filter_upwards [hYZ, hYNA] with ω h₁ h₂ t
    rw [← h₁ t, ← h₁ ⊥, h₂ t]
  exact (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart hN hN_ad hN_cadlag hA
    hA_fv hYNA).indistinguishable (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart
      hN hN_ad hN_cadlag hA hA_fv hZNA) hN hN_ad

/-- **The continuous martingale part is additive.** -/
theorem IsSemimartingale.semimartContinuousPart_add (hY : IsSemimartingale Y 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) :
    semimartContinuousPart (Y + Z) 𝓕 P
      ≡ᵐ[P] semimartContinuousPart Y 𝓕 P + semimartContinuousPart Z 𝓕 P := by
  obtain ⟨N₁, A₁, hN₁, hN₁_ad, hN₁_cadlag, hA₁, hA₁_fv, hY₁⟩ := hY.exists_decomposition
  obtain ⟨N₂, A₂, hN₂, hN₂_ad, hN₂_cadlag, hA₂, hA₂_fv, hY₂⟩ := hZ.exists_decomposition
  have h_sum := (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart hN₁ hN₁_ad
    hN₁_cadlag hA₁ hA₁_fv hY₁).add (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart
      hN₂ hN₂_ad hN₂_cadlag hA₂ hA₂_fv hY₂) hN₁ hN₁_ad hN₂ hN₂_ad
  have hYZ : ∀ᵐ ω ∂P, ∀ t, (Y + Z) t ω = (Y + Z) ⊥ ω + (N₁ + N₂) t ω + (A₁ + A₂) t ω := by
    filter_upwards [hY₁, hY₂] with ω h₁ h₂ t
    simp only [Pi.add_apply]
    rw [h₁ t, h₂ t]
    abel
  exact (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart (hN₁.add hN₂)
    (hN₁_ad.add hN₂_ad) (fun ω ↦ (hN₁_cadlag ω).add (hN₂_cadlag ω)) (hA₁.add hA₂)
    (hA₁_fv.add hA₂_fv) hYZ).indistinguishable h_sum (hN₁.add hN₂) (hN₁_ad.add hN₂_ad)

/-- **A locally square-integrable martingale without jumps is its own continuous part**: if `M`
vanishes at `⊥` and has no jumps, `Mᶜ = M` up to indistinguishability. -/
theorem IsLocallySquareIntegrable.semimartContinuousPart_of_jump_eq_zero
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_jump : ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = 0)
    (hM_bot : ∀ᵐ ω ∂P, M ⊥ ω = 0) :
    semimartContinuousPart M 𝓕 P ≡ᵐ[P] M := by
  have hdec : ∀ᵐ ω ∂P, ∀ t, M t ω = M ⊥ ω + M t ω + (0 : ι → Ω → F) t ω := by
    filter_upwards [hM_bot] with ω hω t
    simp [hω]
  exact (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart hM hM_ad hM_cadlag
    (stronglyAdapted_zero F 𝓕) (hasFiniteVariation_const 0) hdec).indistinguishable
    (isLocalContinuousPart_self hM_ad hM_cadlag hM_jump hM_bot) hM hM_ad

/-- **A semimartingale whose quadratic variation is the sum of its squared jumps has no continuous
martingale part**: if `[Y]_t = ∑_{s ≤ t} ‖ΔY_s‖²` almost surely for every `t`, then `Yᶜ = 0`. By
`[Y] = ⟨Yᶜ⟩ + ∑ ‖ΔY‖²`, `⟨Yᶜ⟩ = 0`. -/
theorem IsSemimartingale.semimartContinuousPart_eq_zero (hY : IsSemimartingale Y 𝓕 P)
    (h : ∀ t, ∀ᵐ ω ∂P, semimartQuadVariation Y 𝓕 P t ω = (jumpSqSum Y t ω).toReal) :
    ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart Y 𝓕 P t ω = 0 := by
  obtain ⟨hc, -, hc_cadlag, -, hc_bot⟩ := hY.isLocallySquareIntegrable_semimartContinuousPart
  refine hc.ae_eq_zero_of_predQuadVariation hc_cadlag
    (by filter_upwards [hc_bot] with ω hω using hω) fun t ↦ ?_
  filter_upwards [hY.ae_semimartQuadVariation_eq, h t] with ω h₁ h₂
  linarith [h₁ t]

/-- **The continuous martingale part is a semimartingale**, being a local martingale. -/
theorem IsSemimartingale.isSemimartingale_semimartContinuousPart (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartingale (semimartContinuousPart X 𝓕 P) 𝓕 P := by
  obtain ⟨hc, hc_ad, hc_cadlag, -, -⟩ := hX.isLocallySquareIntegrable_semimartContinuousPart
  exact IsLocalMartingale.isSemimartingale (hc.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hc_ad
    hc_cadlag

/-- **A semimartingale minus its continuous martingale part has no continuous martingale part**:
`(X - Xᶜ)ᶜ = 0` up to indistinguishability. The process `Xᶜ` is its own continuous part, and the
continuous part is additive. -/
theorem IsSemimartingale.semimartContinuousPart_sub_semimartContinuousPart_eq_zero
    (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart (X - semimartContinuousPart X 𝓕 P) 𝓕 P t ω = 0 := by
  obtain ⟨hc, hc_ad, hc_cadlag, hc_jump, hc_bot⟩ :=
    hX.isLocallySquareIntegrable_semimartContinuousPart
  have hcc := hc.semimartContinuousPart_of_jump_eq_zero hc_ad hc_cadlag hc_jump
    (by filter_upwards [hc_bot] with ω hω using hω)
  have hXcs := hX.isSemimartingale_semimartContinuousPart
  -- an opaque name for `Xᶜ`
  obtain ⟨Xc, hXc_def⟩ : ∃ Xc, Xc = semimartContinuousPart X 𝓕 P := ⟨_, rfl⟩
  rw [← hXc_def] at hcc hXcs ⊢
  have h_add := (hX.sub hXcs).semimartContinuousPart_add hXcs
  rw [sub_add_cancel, ← hXc_def] at h_add
  filter_upwards [h_add, hcc] with ω h₁ h₂ t
  have := h₁ t
  rw [Pi.add_apply, Pi.add_apply, h₂ t] at this
  linear_combination (norm := abel_nf) -this

/-- **The continuous martingale part of a sum**: if `Y` is indistinguishable from `C + R`, where `C`
is its own continuous martingale part and `R` has none, then `Yᶜ = C` up to indistinguishability. -/
theorem IsSemimartingale.semimartContinuousPart_eq_of_ae_eq_add (hY : IsSemimartingale Y 𝓕 P)
    {C R : ι → Ω → F} (hC : IsSemimartingale C 𝓕 P) (hR : IsSemimartingale R 𝓕 P)
    (hYCR : ∀ᵐ ω ∂P, ∀ t, Y t ω = C t ω + R t ω) (hCc : semimartContinuousPart C 𝓕 P ≡ᵐ[P] C)
    (hRc : ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart R 𝓕 P t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart Y 𝓕 P t ω = C t ω := by
  filter_upwards [hY.semimartContinuousPart_congr (Z := C + R) hYCR,
    hC.semimartContinuousPart_add hR, hCc, hRc] with ω e₁ e₂ e₃ e₄ t
  rw [e₁ t, e₂ t, Pi.add_apply, Pi.add_apply, e₃ t, e₄ t, add_zero]

/-- **The continuous martingale part of a stochastic integral**: for a real process `V ∈ L(X)`,
`V ∈ L(Xᶜ)` and `(∫ V dX)ᶜ = ∫ V dXᶜ` up to indistinguishability. The integral `∫ V dXᶜ` is a
locally square-integrable martingale without jumps, since `∫ V² d⟨Xᶜ⟩ ≤ ∫ V² d[X] < ∞`, hence its
own continuous part. The rest `∫ V d(X - Xᶜ)` has quadratic variation
`∫ V² d[X - Xᶜ] = ∑ V² ‖ΔX‖²`, the sum of its squared jumps, hence no continuous part. -/
theorem IsSemimartIntegrable.semimartContinuousPart_semimartIntegral (hX : IsSemimartingale X 𝓕 P)
    {V : ι → Ω → ℝ} (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V (semimartContinuousPart X 𝓕 P) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart (V ●[𝓕, P] X) 𝓕 P t ω
        = (V ●[𝓕, P] semimartContinuousPart X 𝓕 P) t ω := by
  obtain ⟨hc, hc_ad, hc_cadlag, hc_jump, -⟩ :=
    hX.isLocallySquareIntegrable_semimartContinuousPart
  have hXcs := hX.isSemimartingale_semimartContinuousPart
  have hZc := hX.semimartContinuousPart_sub_semimartContinuousPart_eq_zero
  have hq := hX.ae_semimartQuadVariation_eq
  -- an opaque name for `Xᶜ`
  obtain ⟨Xc, hXc_def⟩ : ∃ Xc, Xc = semimartContinuousPart X 𝓕 P := ⟨_, rfl⟩
  rw [← hXc_def] at hc hc_ad hc_cadlag hc_jump hXcs hZc hq ⊢
  have hV_pred := hV.isStronglyPredictable
  -- `∫ V² d⟨Xᶜ⟩ ≤ ∫ V² d[X] < ∞`
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hVc : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation Xc P 𝓕 · ω)) ≠ ∞ := by
    filter_upwards [hq, hX.ae_jumpSqSum_lt_top,
      ae_all_iff.2 fun k ↦ hX.ae_ofReal_semimartQuadVariation_semimartIntegral hV (u k)]
      with ω h₁ h₃ h₄ t
    have h_fun : (semimartQuadVariation X 𝓕 P · ω)
        = fun s ↦ predQuadVariation Xc P 𝓕 s ω + jumpSqSumReal X s ω := by
      funext s
      rw [h₁ s, jumpSqSumReal_of_ne_top (fun s ↦ (h₃ s).ne) s]
    have h_meas := stieltjesMeasureOfMono_add (monotone_predQuadVariation (X := Xc) (P := P)
      (𝓕 := 𝓕) ω) (isCadlag_predQuadVariation ω).isRightContinuous
      (monotone_jumpSqSumReal (M := X) ω) (isRightContinuous_jumpSqSumReal ω)
    obtain ⟨k, hk⟩ := (hu.eventually (eventually_ge_atTop t)).exists
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal
      (semimartQuadVariation (V ●[𝓕, P] X) 𝓕 P (u k) ω)) ENNReal.ofReal_ne_top ?_
    have h₄k := h₄ k
    rw [h_fun, h_meas] at h₄k
    rw [h₄k, Measure.restrict_add, lintegral_add_measure]
    refine le_trans ?_ le_self_add
    refine (lintegral_mono_set (Ioc_subset_Ioc_right hk)).trans (le_of_eq ?_)
    refine lintegral_congr fun s ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  -- `V ∈ L(Xᶜ)`, and `∫ V dXᶜ` is a locally square-integrable martingale without jumps
  obtain ⟨hVcI, hVc_eq⟩ := hc.isSemimartIntegrable (B := ContinuousLinearMap.lsmul ℝ ℝ) hc_ad
    hc_cadlag hV_pred hVc
  refine ⟨hVcI, ?_⟩
  have hC_jump₀ := hVcI.ae_jump_semimartIntegral hXcs
  obtain ⟨Y, hY, -, -, -, hY_eq⟩ := hc.exists_isLocallySquareIntegrable_stochIntegral_of_ae
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hc_ad hc_cadlag hV_pred hVc
  have hCs₀ : IsSemimartingale (V ●[𝓕, P] Xc) 𝓕 P := isSemimartingale_semimartIntegral
  obtain ⟨C, hC_def⟩ : ∃ C, C = (V ●[𝓕, P] Xc) := ⟨_, rfl⟩
  rw [← hC_def] at hC_jump₀ hVc_eq hCs₀ ⊢
  have hC_loc : IsLocallySquareIntegrable C 𝓕 P := by
    refine hY.congr_of_ae hCs₀.stronglyAdapted hCs₀.isCadlag ?_
    filter_upwards [hY_eq, hVc_eq] with ω e₁ e₂ t
    rw [e₁ t, e₂ t]
  have hC_jump : ∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t = 0 := by
    filter_upwards [hC_jump₀, hc_jump] with ω h₁ h₂ t
    rw [h₁ t, h₂ t, map_zero]
  have hCc := hC_loc.semimartContinuousPart_of_jump_eq_zero hCs₀.stronglyAdapted hCs₀.isCadlag
    hC_jump (ae_of_all _ fun ω ↦ by rw [hC_def, semimartIntegral_bot, Pi.zero_apply])
  -- `Z = X - Xᶜ` has no continuous part, and `V ∈ L(Z)`
  have hZs : IsSemimartingale (X - Xc) 𝓕 P := hX.sub hXcs
  obtain ⟨hVZ, hVZ_eq⟩ := hV.add_right hX (hXcs.const_smul (-1)) (hVcI.smul_right hXcs (-1)).1
  have hVZ_smul := (hVcI.smul_right hXcs (-1)).2
  have hXZ : X + (-1 : ℝ) • Xc = X - Xc := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hXZ] at hVZ hVZ_eq
  obtain ⟨Z, hZ_def⟩ : ∃ Z, Z = X - Xc := ⟨_, rfl⟩
  rw [← hZ_def] at hZs hZc hVZ hVZ_eq
  rw [← hC_def] at hVZ_smul
  -- `[Z] = ∑ ‖ΔZ‖²`
  have hZq : ∀ᵐ ω ∂P, ∀ t, semimartQuadVariation Z 𝓕 P t ω = (jumpSqSum Z t ω).toReal := by
    obtain ⟨hZc_loc, -, hZc_cadlag, -, -⟩ := hZs.isLocallySquareIntegrable_semimartContinuousPart
    have h0 := predQuadVariation_congr hZc_loc hZc_cadlag (stronglyAdapted_zero F 𝓕)
      (fun _ ↦ IsCadlag.const) hZc
    filter_upwards [hZs.ae_semimartQuadVariation_eq, h0,
      ae_predQuadVariation_zero (E := F) (P := P) (𝓕 := 𝓕)] with ω h₁ h₂ h₃ t
    rw [h₁ t, h₂ t, h₃ t, zero_add]
  -- `R = ∫ V dZ` has no continuous part
  have hRs₀ : IsSemimartingale (V ●[𝓕, P] Z) 𝓕 P := isSemimartingale_semimartIntegral
  have hR_jump₀ := hVZ.ae_jump_semimartIntegral hZs
  have hRq₀ (t : ι) := hZs.ae_ofReal_semimartQuadVariation_semimartIntegral hVZ t
  obtain ⟨R, hR_def⟩ : ∃ R, R = (V ●[𝓕, P] Z) := ⟨_, rfl⟩
  rw [← hR_def] at hRs₀ hR_jump₀ hVZ_eq
  simp only [← hR_def] at hRq₀
  have hRq (t : ι) : ∀ᵐ ω ∂P, semimartQuadVariation R 𝓕 P t ω = (jumpSqSum R t ω).toReal := by
    filter_upwards [hRq₀ t, hZq, hZs.ae_jumpSqSum_lt_top, hR_jump₀,
      hRs₀.ae_semimartQuadVariation_nonneg] with ω h₁ h₂ h₃ h₄ h₅
    have h_fun : (semimartQuadVariation Z 𝓕 P · ω) = (jumpSqSumReal Z · ω) := by
      funext s
      rw [h₂ s, jumpSqSumReal_of_ne_top (fun s ↦ (h₃ s).ne) s]
    rw [h_fun, setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal (fun s ↦ (h₃ s).ne)] at h₁
    have h_sum : ∑' s : Iic t, ENNReal.ofReal (V s.val ω ^ 2) * ‖Δ (Z · ω) s.val‖ₑ ^ 2
        = jumpSqSum R t ω := by
      refine tsum_congr fun s ↦ ?_
      rw [h₄ s.val, ContinuousLinearMap.lsmul_apply, eNorm_smul, mul_pow]
      congr 1
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [h_sum] at h₁
    rw [← h₁, ENNReal.toReal_ofReal (h₅ t)]
  have hRc := hRs₀.semimartContinuousPart_eq_zero hRq
  -- `∫ V dX = ∫ V dXᶜ + R`
  refine isSemimartingale_semimartIntegral.semimartContinuousPart_eq_of_ae_eq_add hCs₀ hRs₀ ?_ hCc
    hRc
  filter_upwards [hVZ_eq, hVZ_smul] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]
  simp

end ProbabilityTheory
