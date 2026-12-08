/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.CompensatorJump
public import BrownianMotion.MartingaleStructure.QuadraticVariation

/-! # The quadratic variation of a locally square-integrable martingale

Let `M` be a locally square-integrable martingale with values in a Hilbert space, with càdlàg
paths. Following Métivier (23.3), we define its continuous martingale part `Mᶜ` and its quadratic
variation `[M] = ⟨Mᶜ⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²` by localization.

The continuous part of a square-integrable martingale commutes with stopping
(`ProbabilityTheory.continuousPart_stoppedProcess`). Hence, along a localizing sequence `τ n`
such that the processes `1_{τ n > ⊥} (M - M_⊥)^{τ n}` are square-integrable martingales, their
continuous parts are compatible, and can be glued into a single process `Mᶜ`. We characterize `Mᶜ`
without reference to a localizing sequence: `Y` is a local continuous part of `M`
(`ProbabilityTheory.IsLocalContinuousPart`) if it is adapted with càdlàg paths and, for every
stopping time `τ` such that `1_{τ > ⊥} (M - M_⊥)^τ` is a square-integrable martingale,
`1_{τ > ⊥} Y^τ` is indistinguishable from the stopped continuous part of
`1_{τ > ⊥} (M - M_⊥)^τ`. Such a process exists and is unique up to indistinguishability.

## Main definitions

* `ProbabilityTheory.IsLocalContinuousPart M Y 𝓕 P`: `Y` is a continuous martingale part of `M`.
* `ProbabilityTheory.localContinuousPart M 𝓕 P`: the continuous martingale part `Mᶜ` of a
  locally square-integrable martingale `M`.
* `ProbabilityTheory.localQuadVariation M P 𝓕`: the quadratic variation
  `[M] = ⟨Mᶜ⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²`.

## Main statements

* `ProbabilityTheory.IsLocallySquareIntegrable.exists_isLocalContinuousPart`: existence of the
  continuous martingale part.
* `ProbabilityTheory.IsLocalContinuousPart.indistinguishable`: uniqueness of the continuous
  martingale part, up to indistinguishability.
* `ProbabilityTheory.IsLocalContinuousPart.isLocallySquareIntegrable`,
  `ProbabilityTheory.IsLocalContinuousPart.ae_jump_eq_zero`,
  `ProbabilityTheory.IsLocalContinuousPart.ae_bot_eq_zero`: the continuous part is a locally
  square-integrable martingale without jumps, vanishing at `⊥`.
* `ProbabilityTheory.IsLocalContinuousPart.stopIndicator`: the continuous part commutes with
  stopping.
* `ProbabilityTheory.IsPurelyDiscontinuous.ae_bot_eq_zero`,
  `ProbabilityTheory.continuousPart_bot_ae_eq`: a purely discontinuous square-integrable
  martingale vanishes at `⊥`, and the continuous part of a square-integrable martingale has the
  same value at `⊥`.
* `ProbabilityTheory.IsLocallySquareIntegrable.ae_jumpSqSum_lt_top`: the sum of the squared jumps
  of a locally square-integrable martingale is almost surely finite.
* `ProbabilityTheory.stronglyAdapted_localQuadVariation`,
  `ProbabilityTheory.IsLocallySquareIntegrable.ae_monotone_localQuadVariation`,
  `ProbabilityTheory.IsLocallySquareIntegrable.ae_isCadlag_localQuadVariation`: `[M]` is an
  adapted increasing process with càdlàg paths, vanishing at `⊥`.
* `ProbabilityTheory.IsLocallySquareIntegrable.ae_jump_localQuadVariation`: `Δ[M] = ‖ΔM‖²`.
* `ProbabilityTheory.IsLocallySquareIntegrable.localQuadVariation_stopIndicator`:
  `[1_{σ > ⊥} M^σ] = 1_{σ > ⊥} [M]^σ`.
* `ProbabilityTheory.IsSquareIntegrable.localQuadVariation_indistinguishable`: for a
  square-integrable martingale vanishing at `⊥`, `[M]` agrees with
  `ProbabilityTheory.quadVariation`.

## Implementation notes

The continuous part of a square-integrable martingale `N` is the projection of `N` on the closed
subspace of continuous square-integrable martingales, which contains the processes constant in time.
We define the continuous part of `M` as the glued continuous parts of the stopped processes of
`M - M_⊥`, which vanish at `⊥`: the continuous part of a square-integrable martingale has the same
value at `⊥` as the martingale, and is not affected by the integrability of `M_⊥`.

The martingale property of `‖M‖² - [M]` (Métivier 23.4) requires the structure of purely
discontinuous martingales (the compensated jumps at totally inaccessible times, Métivier 17.7), and
is not proved here.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.3 and 23.4.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII, §3.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Auxiliary results on stopped processes -/

section Stopping

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω}

-- TODO: move to `BrownianMotion/Auxiliary/StoppedProcess.lean`
/-- Stopping a stopped process at the same time does not change it: `1_{σ > ⊥} (X^σ)^σ` is
`1_{σ > ⊥} X^σ`. -/
lemma stopIndicator_stoppedProcess [Zero E] (σ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator σ (stoppedProcess X σ) = stopIndicator σ X := by
  ext t ω
  simp only [stopIndicator_apply, stoppedProcess]
  split_ifs
  · congr 2
    rcases le_total (t : WithTop ι) (σ ω) with h | h
    · rw [min_eq_left h, WithTop.untopA_coe, min_eq_left h]
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      rw [min_eq_right h, ← hu, WithTop.untopA_coe, min_self]
  · rfl

-- TODO: move to `BrownianMotion/Auxiliary/StoppedProcess.lean`
/-- Stopping preserves indistinguishability. -/
lemma _root_.ProbabilityTheory.Indistinguishable.stopIndicator [Zero E] {X Y : ι → Ω → E}
    (h : X ≡ᵐ[P] Y) (σ : Ω → WithTop ι) :
    stopIndicator σ X ≡ᵐ[P] stopIndicator σ Y := by
  filter_upwards [h] with ω hω t
  exact stopIndicator_apply_congr rfl fun s _ ↦ hω s

/-- The process `1_{σ > ⊥} (X - X_⊥)^σ` vanishes at `⊥`. -/
lemma stopIndicator_sub_bot_bot [AddGroup E] (σ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator σ (X - fun _ ↦ X ⊥) ⊥ = 0 := by
  ext ω
  simp [stopIndicator_bot_apply]

end Stopping

/-! ### The continuous martingale part of a locally square-integrable martingale -/

section ContinuousPart

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {M N Y Y' : ι → Ω → F}

-- TODO: move to `BrownianMotion/StochasticIntegral/SquareIntegrable.lean`
omit [OrderTopology ι] [PolishSpace ι] [IsFiniteMeasure P]
  [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P] [InnerProductSpace ℝ F]
  [CompleteSpace F] in
/-- An adapted process with càdlàg paths indistinguishable from a square-integrable martingale is
a square-integrable martingale. -/
lemma IsSquareIntegrable.congr [NormedSpace ℝ F] [CompleteSpace F]
    (hN : IsSquareIntegrable N 𝓕 P) (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (hNY : N ≡ᵐ[P] Y) :
    IsSquareIntegrable Y 𝓕 P where
  martingale := hN.martingale.congr_ae hY hNY.ae_eq_eval
  cadlag := hY_cadlag
  bounded := by
    simp_rw [← eLpNorm_congr_ae (hNY.ae_eq_eval _)]
    exact hN.bounded

/-- The continuous part of a square-integrable martingale `N` vanishing at `⊥` commutes with
stopping: `1_{σ > ⊥} (Nᶜ)^σ` and `1_{σ > ⊥} ((1_{σ > ⊥} N^σ)ᶜ)^σ` are indistinguishable. -/
lemma stopIndicator_continuousPart (hN : IsAESquareIntegrable N 𝓕 P) (hN_bot : N ⊥ = 0)
    {σ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ) :
    stopIndicator σ (continuousPart N 𝓕 P)
      ≡ᵐ[P] stopIndicator σ (continuousPart (stopIndicator σ N) 𝓕 P) := by
  rw [← stoppedProcess_eq_stopIndicator_of_bot_eq_zero hN_bot,
    ← stopIndicator_stoppedProcess σ (continuousPart N 𝓕 P)]
  exact (continuousPart_stoppedProcess hN hσ).symm.stopIndicator σ

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P] in
/-- A purely discontinuous square-integrable martingale almost surely vanishes at `⊥`: it is
orthogonal to the processes constant in time. -/
lemma IsPurelyDiscontinuous.ae_bot_eq_zero (hN : IsPurelyDiscontinuous N 𝓕 P) :
    N ⊥ =ᵐ[P] 0 := by
  obtain ⟨N', hN', hNN'⟩ := hN.1
  set ξ := N' ⊥ with hξ_def
  have hξ_meas : StronglyMeasurable[𝓕 ⊥] ξ := hN'.martingale.stronglyAdapted ⊥
  have hξ_L2 : MemLp ξ 2 P := hN'.memLp_two ⊥
  -- the process constant in time equal to `ξ` is a continuous square-integrable martingale
  have hZ : IsSquareIntegrable (fun _ : ι ↦ ξ) 𝓕 P := by
    refine ⟨martingale_const_fun 𝓕 P hξ_meas (hξ_L2.integrable one_le_two),
      fun _ ↦ IsCadlag.const, ?_⟩
    rw [iSup_const]
    exact hξ_L2.eLpNorm_lt_top
  have h_orth := hN.2 _ hZ.isAESquareIntegrable (ae_of_all _ fun ω t ↦ jump_const _ t)
  have hZ_lim : 𝓕.limitProcess (fun _ : ι ↦ ξ) P =ᵐ[P] ξ :=
    Filtration.limitProcess_ae_eq (hξ_meas.mono (le_iSup (fun t ↦ (𝓕 t : MeasurableSpace Ω)) ⊥))
      (ae_of_all _ fun ω ↦ tendsto_const_nhds)
  have hN_lim := hN.1.memLp_limitProcess
  have h_int : Integrable (fun ω ↦ inner ℝ (𝓕.limitProcess N P ω) (ξ ω)) P :=
    integrable_inner hN_lim hξ_L2
  -- `E ⟪N_∞, ξ⟫ = E ⟪N_⊥, ξ⟫ = E ‖ξ‖²`
  have h_eq : ∫ ω, ‖ξ ω‖ ^ 2 ∂P = 0 := by
    calc ∫ ω, ‖ξ ω‖ ^ 2 ∂P
        = ∫ ω, P[fun ω ↦ inner ℝ (𝓕.limitProcess N P ω) (ξ ω) | 𝓕 ⊥] ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [condExp_inner_of_aestronglyMeasurable_right
            hξ_meas.aestronglyMeasurable h_int (hN_lim.integrable one_le_two),
            hN.1.condExp_limitProcess_ae_eq ⊥, hNN'.ae_eq_eval ⊥] with ω h1 h2 h3
          rw [h1, h2, h3]
          exact (real_inner_self_eq_norm_sq (ξ ω)).symm
      _ = ∫ ω, inner ℝ (𝓕.limitProcess N P ω) (ξ ω) ∂P := integral_condExp (𝓕.le ⊥)
      _ = 0 := by
          rw [← h_orth]
          refine integral_congr_ae ?_
          filter_upwards [hZ_lim] with ω hω
          rw [hω]
  have h_sq : (fun ω ↦ ‖ξ ω‖ ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity)
      (hξ_L2.integrable_norm_pow two_ne_zero)).1 h_eq
  filter_upwards [h_sq, hNN'.ae_eq_eval ⊥] with ω hω hω'
  rw [hω', Pi.zero_apply]
  simpa using hω

omit [Approximable 𝓕 P] in
/-- The continuous part of a square-integrable martingale has almost surely the same value at `⊥`
as the martingale. -/
lemma continuousPart_bot_ae_eq (hN : IsAESquareIntegrable N 𝓕 P) :
    continuousPart N 𝓕 P ⊥ =ᵐ[P] N ⊥ := by
  filter_upwards [(isPurelyDiscontinuous_discontinuousPart hN).ae_bot_eq_zero] with ω hω
  rw [discontinuousPart_def, Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hω
  exact hω.symm

/-- The continuous part of a square-integrable martingale `K` vanishing at `⊥` and stopped at a
stopping time `ρ` (that is, `1_{ρ > ⊥} K^ρ = K`) is stopped at `ρ`. -/
lemma continuousPart_ae_eq_stopIndicator (hK : IsAESquareIntegrable N 𝓕 P) (hK_bot : N ⊥ = 0)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (hKρ : stopIndicator ρ N = N) :
    continuousPart N 𝓕 P ≡ᵐ[P] stopIndicator ρ (continuousPart N 𝓕 P) := by
  have h1 : continuousPart N 𝓕 P ≡ᵐ[P] stoppedProcess (continuousPart N 𝓕 P) ρ := by
    have h := continuousPart_stoppedProcess hK hρ
    rwa [stoppedProcess_eq_stopIndicator_of_bot_eq_zero hK_bot, hKρ] at h
  refine h1.trans ?_
  filter_upwards [continuousPart_bot_ae_eq hK] with ω hω t
  rw [stoppedProcess_eq_stopIndicator_add, Pi.add_apply, Pi.add_apply]
  simp [indicator_apply, hω, hK_bot]

/-- `Y` is a **continuous martingale part** of `M`: `Y` is adapted with càdlàg paths and, for
every stopping time `τ` such that `1_{τ > ⊥} (M - M_⊥)^τ` is a square-integrable martingale,
`1_{τ > ⊥} Y^τ` is indistinguishable from `1_{τ > ⊥}` times the stopped continuous part of
`1_{τ > ⊥} (M - M_⊥)^τ`. A locally square-integrable martingale has a continuous martingale part
(`ProbabilityTheory.IsLocallySquareIntegrable.exists_isLocalContinuousPart`), unique up to
indistinguishability (`ProbabilityTheory.IsLocalContinuousPart.indistinguishable`). -/
structure IsLocalContinuousPart (M Y : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 Y
  isCadlag : ∀ ω, IsCadlag (Y · ω)
  stopIndicator_eq : ∀ τ, IsStoppingTime 𝓕 τ →
    IsSquareIntegrable (stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P →
    stopIndicator τ Y
      ≡ᵐ[P] stopIndicator τ (continuousPart (stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P)

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- A locally square-integrable process `M` with an adapted initial value: `M - M_⊥` is locally
square integrable. -/
lemma IsLocallySquareIntegrable.sub_bot (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) :
    IsLocallySquareIntegrable (M - fun _ ↦ M ⊥) 𝓕 P :=
  hM.sub (isLocallySquareIntegrable_const_of_stronglyMeasurable (hM_adapted ⊥))

/-- **Existence of the continuous martingale part** of a locally square-integrable martingale
(Métivier 23.3). -/
theorem IsLocallySquareIntegrable.exists_isLocalContinuousPart
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    ∃ Y, IsLocalContinuousPart M Y 𝓕 P := by
  set M₀ : ι → Ω → F := M - fun _ ↦ M ⊥ with hM₀_def
  obtain ⟨τ, hτ, hτ_mono, hτM⟩ :=
    isStable_isSquareIntegrable.exists_monotone_localSeq (hM.sub_bot hM_adapted)
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτM
  -- the continuous parts of the stopped processes, stopped
  set C : ℕ → ι → Ω → F := fun n ↦ continuousPart (stopIndicator (τ n) M₀) 𝓕 P with hC_def
  set X : ℕ → ι → Ω → F := fun n ↦ stopIndicator (τ n) (C n) with hX_def
  have hC (n : ℕ) : IsSquareIntegrable (C n) 𝓕 P := isSquareIntegrable_continuousPart
  have hX_adapted (n : ℕ) : StronglyAdapted 𝓕 (X n) :=
    stronglyAdapted_stopIndicator (hC n).martingale.stronglyAdapted (hC n).isRightContinuous
      (hτ.isStoppingTime n)
  have hX_cadlag (n : ℕ) (ω : Ω) : IsCadlag (X n · ω) :=
    isCadlag_stopIndicator (hC n).cadlag (hτ.isStoppingTime n) ω
  -- the key compatibility property
  have h_key (ρ σ : Ω → WithTop ι) (hρ : IsSquareIntegrable (stopIndicator ρ M₀) 𝓕 P)
      (hσ : IsStoppingTime 𝓕 σ) :
      stopIndicator σ (continuousPart (stopIndicator ρ M₀) 𝓕 P)
        ≡ᵐ[P] stopIndicator σ (continuousPart (stopIndicator (σ ⊓ ρ) M₀) 𝓕 P) := by
    have h := stopIndicator_continuousPart hρ.isAESquareIntegrable
      (stopIndicator_sub_bot_bot ρ M) hσ
    rwa [stopIndicator_stopIndicator] at h
  have h_cons (n m : ℕ) (hnm : n ≤ m) :
      ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (X m) t ω = X n t ω := by
    have h_inf : τ n ⊓ τ m = τ n := funext fun ω ↦ inf_eq_left.2 (hτ_mono ω hnm)
    have h := h_key (τ m) (τ n) (hτM m) (hτ.isStoppingTime n)
    rw [h_inf] at h
    simp only [hX_def, stopIndicator_stopIndicator, h_inf]
    exact h
  obtain ⟨Y, hY, hY_cadlag, hYX⟩ :=
    exists_stopIndicator_eq_of_compatible hτ.tendsto_top hX_adapted hX_cadlag h_cons
  refine ⟨Y, hY, hY_cadlag, fun σ hσ hσM ↦ ?_⟩
  refine indistinguishable_of_stopIndicator hτ.tendsto_top fun n ↦ ?_
  have hσn : IsStoppingTime 𝓕 (σ ⊓ τ n) := hσ.min (hτ.isStoppingTime n)
  have h_inf₁ : σ ⊓ τ n ⊓ τ n = σ ⊓ τ n := by rw [inf_assoc, inf_idem]
  have h_inf₂ : σ ⊓ τ n ⊓ σ = σ ⊓ τ n := by rw [inf_comm, ← inf_assoc, inf_idem]
  calc stopIndicator (τ n) (stopIndicator σ Y)
      = stopIndicator σ (stopIndicator (τ n) Y) := by
        rw [stopIndicator_stopIndicator, stopIndicator_stopIndicator, inf_comm]
    _ ≡ᵐ[P] stopIndicator σ (X n) := Indistinguishable.stopIndicator (hYX n) σ
    _ = stopIndicator (σ ⊓ τ n) (C n) := by rw [hX_def, stopIndicator_stopIndicator]
    _ ≡ᵐ[P] stopIndicator (σ ⊓ τ n) (continuousPart (stopIndicator (σ ⊓ τ n) M₀) 𝓕 P) := by
        have h := h_key (τ n) (σ ⊓ τ n) (hτM n) hσn
        rwa [h_inf₁] at h
    _ ≡ᵐ[P] stopIndicator (σ ⊓ τ n) (continuousPart (stopIndicator σ M₀) 𝓕 P) := by
        have h := h_key σ (σ ⊓ τ n) hσM hσn
        rw [h_inf₂] at h
        exact h.symm
    _ = stopIndicator (τ n) (stopIndicator σ (continuousPart (stopIndicator σ M₀) 𝓕 P)) := by
        rw [stopIndicator_stopIndicator, inf_comm]

/-- **Uniqueness of the continuous martingale part**: two continuous martingale parts of a locally
square-integrable martingale are indistinguishable. -/
theorem IsLocalContinuousPart.indistinguishable (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hY' : IsLocalContinuousPart M Y' 𝓕 P) (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) :
    Y ≡ᵐ[P] Y' := by
  obtain ⟨τ, hτ, hτM⟩ := hM.sub_bot hM_adapted
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτM
  exact indistinguishable_of_stopIndicator hτ.tendsto_top fun n ↦
    (hY.stopIndicator_eq _ (hτ.isStoppingTime n) (hτM n)).trans
      (hY'.stopIndicator_eq _ (hτ.isStoppingTime n) (hτM n)).symm

/-- The continuous martingale part of a locally square-integrable martingale is locally square
integrable. -/
theorem IsLocalContinuousPart.isLocallySquareIntegrable (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    IsLocallySquareIntegrable Y 𝓕 P := by
  obtain ⟨τ, hτ, hτM⟩ := hM.sub_bot hM_adapted
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτM
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator]
  refine (isStable_isSquareIntegrable _ isSquareIntegrable_continuousPart _
    (hτ.isStoppingTime n)).congr
    (stronglyAdapted_stopIndicator hY.stronglyAdapted (fun ω ↦ (hY.isCadlag ω).isRightContinuous)
      (hτ.isStoppingTime n))
    (isCadlag_stopIndicator hY.isCadlag (hτ.isStoppingTime n))
    (hY.stopIndicator_eq _ (hτ.isStoppingTime n) (hτM n)).symm

/-- The continuous martingale part of a locally square-integrable martingale almost surely has no
jumps. -/
theorem IsLocalContinuousPart.ae_jump_eq_zero (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ t, Δ (Y · ω) t = 0 := by
  obtain ⟨τ, hτ, hτM⟩ := hM.sub_bot hM_adapted
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτM
  have h_jump (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Δ (stopIndicator (τ n) Y · ω) t = 0 := by
    filter_upwards [hY.stopIndicator_eq _ (hτ.isStoppingTime n) (hτM n),
      ae_jump_continuousPart_eq_zero (𝓕 := 𝓕) (P := P)
        (stopIndicator (τ n) (M - fun _ ↦ M ⊥))] with ω hω h_zero t
    rw [show (stopIndicator (τ n) Y · ω) = _ from funext hω, jump_stopIndicator, h_zero t]
    simp
  filter_upwards [ae_all_iff.2 h_jump, hτ.tendsto_top] with ω hω hω' t
  obtain ⟨n, hn⟩ := (hω'.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have h := hω n t
  rwa [jump_stopIndicator, ite_eq_left ⟨bot_le.trans_lt hn, hn.le⟩] at h

/-- The continuous martingale part of a locally square-integrable martingale almost surely vanishes
at `⊥`. -/
theorem IsLocalContinuousPart.ae_bot_eq_zero (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    Y ⊥ =ᵐ[P] 0 := by
  obtain ⟨τ, hτ, hτM⟩ := hM.sub_bot hM_adapted
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτM
  have h_n (n : ℕ) : ∀ᵐ ω ∂P, stopIndicator (τ n) Y ⊥ ω = 0 := by
    filter_upwards [hY.stopIndicator_eq _ (hτ.isStoppingTime n) (hτM n),
      continuousPart_bot_ae_eq (hτM n).isAESquareIntegrable] with ω hω h_bot
    rw [hω ⊥, stopIndicator_bot_apply, h_bot, stopIndicator_sub_bot_bot]
    simp
  filter_upwards [ae_all_iff.2 h_n, hτ.tendsto_top] with ω hω hω'
  obtain ⟨n, hn⟩ := (hω'.eventually (lt_mem_nhds (WithTop.coe_lt_top (⊥ : ι)))).exists
  have h := hω n
  rwa [stopIndicator_bot_apply, ite_eq_left (WithTop.coe_bot (α := ι) ▸ hn)] at h

/-- **Stopping the continuous martingale part**: if `Y` is a continuous martingale part of `M`,
then `1_{σ > ⊥} Y^σ` is a continuous martingale part of `1_{σ > ⊥} M^σ`. -/
theorem IsLocalContinuousPart.stopIndicator (hY : IsLocalContinuousPart M Y 𝓕 P)
    {σ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ) :
    IsLocalContinuousPart (MeasureTheory.stopIndicator σ M) (MeasureTheory.stopIndicator σ Y)
      𝓕 P := by
  refine ⟨stronglyAdapted_stopIndicator hY.stronglyAdapted
    (fun ω ↦ (hY.isCadlag ω).isRightContinuous) hσ, isCadlag_stopIndicator hY.isCadlag hσ,
    fun τ hτ hK ↦ ?_⟩
  have h_eq : MeasureTheory.stopIndicator σ (M - fun _ ↦ M ⊥)
      = MeasureTheory.stopIndicator σ M - fun _ ↦ MeasureTheory.stopIndicator σ M ⊥ := by
    rw [stopIndicator_sub, stopIndicator_const_bot]
  have hρ : IsStoppingTime 𝓕 (τ ⊓ σ) := hτ.min hσ
  rw [← h_eq, stopIndicator_stopIndicator] at hK ⊢
  rw [stopIndicator_stopIndicator]
  refine (hY.stopIndicator_eq _ hρ hK).trans ?_
  have h := (continuousPart_ae_eq_stopIndicator hK.isAESquareIntegrable
    (stopIndicator_sub_bot_bot _ M) hρ
    (by rw [stopIndicator_stopIndicator, inf_idem])).stopIndicator τ
  rw [stopIndicator_stopIndicator, ← inf_assoc, inf_idem] at h
  exact h.symm

/-- For a square-integrable martingale vanishing at `⊥`, the continuous part
`ProbabilityTheory.continuousPart` is a continuous martingale part. -/
lemma IsSquareIntegrable.isLocalContinuousPart_continuousPart (hM : IsSquareIntegrable M 𝓕 P)
    (hM_bot : M ⊥ = 0) :
    IsLocalContinuousPart M (continuousPart M 𝓕 P) 𝓕 P where
  stronglyAdapted := isSquareIntegrable_continuousPart.martingale.stronglyAdapted
  isCadlag := isSquareIntegrable_continuousPart.cadlag
  stopIndicator_eq τ hτ _ := by
    have h_eq : (M - fun _ ↦ M ⊥) = M := by
      rw [hM_bot]
      ext t ω
      simp
    rw [h_eq]
    exact stopIndicator_continuousPart hM.isAESquareIntegrable hM_bot hτ

open Classical in
/-- The **continuous martingale part** `Mᶜ` of a locally square-integrable martingale `M`
(Métivier 23.3): a process satisfying `ProbabilityTheory.IsLocalContinuousPart`, if one exists,
and `0` otherwise. -/
noncomputable def localContinuousPart (M : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] : ι → Ω → F :=
  if h : ∃ Y, IsLocalContinuousPart M Y 𝓕 P then h.choose else 0

/-- The process `localContinuousPart M 𝓕 P` is a continuous martingale part of a locally
square-integrable martingale `M`. -/
theorem IsLocallySquareIntegrable.isLocalContinuousPart_localContinuousPart
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    IsLocalContinuousPart M (localContinuousPart M 𝓕 P) 𝓕 P := by
  have h := hM.exists_isLocalContinuousPart hM_adapted
  rw [localContinuousPart, dite_eq_left h]
  exact h.choose_spec

end ContinuousPart

/-! ### Sums of squared jumps -/

section JumpSqSum

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup F]

/-- Before a time `τ`, the sum of the squared jumps of `1_{τ > ⊥} X^τ` is that of `X`. -/
lemma jumpSqSum_stopIndicator_of_lt (X : ι → Ω → F) {τ : Ω → WithTop ι} {t : ι} {ω : Ω}
    (ht : (t : WithTop ι) < τ ω) :
    jumpSqSum (stopIndicator τ X) t ω = jumpSqSum X t ω := by
  simp only [jumpSqSum]
  refine tsum_congr fun s ↦ ?_
  rw [jump_stopIndicator,
    ite_eq_left ⟨bot_le.trans_lt ht, (WithTop.coe_le_coe.2 s.property).trans ht.le⟩]

/-- The sum of the squared jumps of `1_{σ > ⊥} X^σ` is the stopped sum of the squared jumps of
`X`. -/
lemma jumpSqSum_stopIndicator (X : ι → Ω → F) (σ : Ω → WithTop ι) (t : ι) (ω : Ω) :
    jumpSqSum (stopIndicator σ X) t ω = stopIndicator σ (jumpSqSum X) t ω := by
  rw [stopIndicator_apply]
  split_ifs with hσ
  · have hut : (min (t : WithTop ι) (σ ω)).untopA ≤ t := WithTop.untopA_le (min_le_left _ _)
    rw [jumpSqSum_eq_tsum_indicator X ω hut]
    simp only [jumpSqSum]
    refine tsum_congr fun s ↦ ?_
    rw [jump_stopIndicator, indicator_apply]
    have hs : (s : ι) ≤ t := s.property
    have h_iff : (s : WithTop ι) ≤ σ ω ↔ (s : ι) ∈ Iic (min (t : WithTop ι) (σ ω)).untopA := by
      cases hσω : σ ω with
      | top => simp
      | coe r =>
        rw [← WithTop.coe_min, WithTop.untopA_coe, mem_Iic, le_min_iff, WithTop.coe_le_coe]
        exact ⟨fun h ↦ ⟨hs, h⟩, fun h ↦ h.2⟩
    by_cases h : (s : WithTop ι) ≤ σ ω
    · rw [ite_eq_left ⟨hσ, h⟩, ite_eq_left (h_iff.1 h)]
    · rw [ite_eq_right fun h' ↦ h h'.2, ite_eq_right fun h' ↦ h (h_iff.2 h')]
      simp
  · simp only [jumpSqSum]
    refine tsum_eq_zero_iff.2 fun s ↦ ?_
    rw [jump_stopIndicator, ite_eq_right fun h ↦ hσ h.1]
    simp

/-- The sum of the squared jumps up to `⊥` is `0`. -/
@[simp]
lemma jumpSqSum_bot (X : ι → Ω → F) (ω : Ω) : jumpSqSum X ⊥ ω = 0 := by
  simp only [jumpSqSum]
  refine tsum_eq_zero_iff.2 fun s ↦ ?_
  rw [show (s : ι) = ⊥ from le_bot_iff.1 s.property, jump_bot]
  simp

/-- The jump at `t` of the sum of the squared jumps of a path is the squared norm of its jump at
`t`, if the sums are finite. -/
lemma jump_jumpSqSum_toReal (X : ι → Ω → F) (ω : Ω) (h_fin : ∀ t, jumpSqSum X t ω < ∞)
    (t : ι) :
    Δ (fun s ↦ (jumpSqSum X s ω).toReal) t = ‖Δ (X · ω) t‖ ^ 2 := by
  set a : ι → ℝ := fun s ↦ (‖Δ (X · ω) s‖ₑ ^ 2).toReal with ha
  have ha_eq (s : ι) : a s = ‖Δ (X · ω) s‖ ^ 2 := by simp [ha]
  have ha_nonneg (s : ι) : 0 ≤ a s := ENNReal.toReal_nonneg
  have ha_sum : Summable fun s : Iic t ↦ a s := ENNReal.summable_toReal (by
    simpa [jumpSqSum] using (h_fin t).ne)
  -- the sums up to `v ≤ t`, as sums over `Iic t`
  have h_eq {v : ι} (hvt : v ≤ t) : (jumpSqSum X v ω).toReal
      = ∑' s : Iic t, (Iic v).indicator a s := by
    rw [jumpSqSum_eq_tsum_indicator X ω hvt, ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun s ↦ ?_
      by_cases hs : (s : ι) ∈ Iic v <;> simp [hs, ha]
    · intro s
      by_cases hs : (s : ι) ∈ Iic v <;> simp [hs]
  have hsum_ind (S : Set ι) : Summable fun s : Iic t ↦ S.indicator a s :=
    ha_sum.of_nonneg_of_le (fun s ↦ indicator_nonneg (fun s _ ↦ ha_nonneg s) _)
      fun s ↦ indicator_le_self' (fun s _ ↦ ha_nonneg s) _
  have h_single : ∑' s : Iic t, ({t} : Set ι).indicator a s = a t := by
    rw [tsum_eq_single ⟨t, le_rfl⟩]
    · simp
    · intro u hu
      rw [indicator_of_notMem]
      intro h'
      exact hu (Subtype.ext h')
  -- the sum over `Iic t` is the sum over `Iio t` plus the term at `t`
  have h_split : ∑' s : Iic t, (Iic t).indicator a s
      = ∑' s : Iic t, (Iio t).indicator a s + a t := by
    have h : (fun s : Iic t ↦ (Iic t).indicator a s)
        = fun s : Iic t ↦ (Iio t).indicator a s + ({t} : Set ι).indicator a s := by
      ext s
      rw [indicator_of_mem s.property]
      rcases (s.property : (s : ι) ≤ t).lt_or_eq with hs | hs
      · simp [indicator_of_mem (show (s : ι) ∈ Iio t from hs), hs.ne]
      · simp [hs]
    rw [h, (hsum_ind _).tsum_add (hsum_ind _), h_single]
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, h_eq le_rfl, h_eq hs.le, ← ha_eq]
    have h_ind : (Iic t).indicator a = (Iic s).indicator a + ({t} : Set ι).indicator a := by
      ext u
      by_cases hut : u ≤ t
      · rcases hut.lt_or_eq with hu | hu
        · have hus : u ≤ s := not_lt.1 fun h' ↦ hs.2 h' hu
          simp [indicator_of_mem (show u ∈ Iic t from hut), hus, hu.ne]
        · subst hu
          simp [not_le.2 hs.lt]
      · have hus : ¬ u ≤ s := fun h' ↦ hut (h'.trans hs.le)
        simp [hut, hus, show u ≠ t from fun h' ↦ hut h'.le]
    simp_rw [h_ind, Pi.add_apply]
    rw [(hsum_ind _).tsum_add (hsum_ind _), add_sub_cancel_left, h_single]
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rw [jump_of_isBot hb, hb.eq_bot, jump_bot]
    simp
  -- the left limit is the sum over `Iio t`
  have h_lim : Tendsto (fun v ↦ (jumpSqSum X v ω).toReal) (𝓝[<] t)
      (𝓝 (∑' s : Iic t, (Iio t).indicator a s)) := by
    refine Tendsto.congr' (f₁ := fun v ↦ ∑' s : Iic t, (Iic v).indicator a s) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact (h_eq (le_of_lt hv)).symm
    refine tendsto_tsum_of_dominated_convergence ha_sum (fun s ↦ ?_)
      (.of_forall fun v s ↦ ?_)
    · rcases (s.property : (s : ι) ≤ t).lt_or_eq with hs | hs
      · rw [indicator_of_mem (show (s : ι) ∈ Iio t from hs)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hs] with v hv
        rw [indicator_of_mem (show (s : ι) ∈ Iic v from hv.1.le)]
      · rw [indicator_of_notMem (show (s : ι) ∉ Iio t from fun h' ↦ (hs ▸ h').false)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        rw [indicator_of_notMem (show (s : ι) ∉ Iic v from
          fun h' ↦ (hs ▸ (lt_of_le_of_lt h' hv)).false)]
    · by_cases hs : (s : ι) ∈ Iic v
      · rw [indicator_of_mem hs, Real.norm_of_nonneg (ha_nonneg _)]
      · rw [indicator_of_notMem hs, norm_zero]
        exact ha_nonneg _
  rw [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto h_lim, h_eq le_rfl, h_split,
    add_sub_cancel_left, ha_eq]

end JumpSqSum

/-! ### The quadratic variation of a locally square-integrable martingale -/

section QuadVariation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [Approximable 𝓕 P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {M : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  [Approximable 𝓕 P] in
/-- The sum of the squared jumps of a locally square-integrable martingale up to any time is almost
surely finite. -/
lemma IsLocallySquareIntegrable.ae_jumpSqSum_lt_top (hM : IsLocallySquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, jumpSqSum M t ω < ∞ := by
  obtain ⟨τ, hτ, hτM⟩ := hM
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτM
  filter_upwards [ae_all_iff.2 fun n ↦ (hτM n).ae_jumpSqSum_lt_top, hτ.tendsto_top]
    with ω hω hω' t
  obtain ⟨n, hn⟩ := (hω'.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  rw [← jumpSqSum_stopIndicator_of_lt M hn]
  exact hω n t

/-- The **quadratic variation** `[M] = ⟨Mᶜ⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²` of a locally square-integrable
martingale `M` (Métivier 23.3), where `Mᶜ` is the continuous martingale part of `M`. The sum of the
squared jumps is almost surely finite (`IsLocallySquareIntegrable.ae_jumpSqSum_lt_top`); where it
is infinite, it is replaced by `0`. -/
noncomputable def localQuadVariation (M : ι → Ω → F) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ι mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] :
    ι → Ω → ℝ :=
  fun t ω ↦ ⟨localContinuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω + (jumpSqSum M t ω).toReal

lemma localQuadVariation_apply (t : ι) (ω : Ω) :
    localQuadVariation M P 𝓕 t ω
      = ⟨localContinuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω + (jumpSqSum M t ω).toReal :=
  rfl

lemma localQuadVariation_nonneg (t : ι) (ω : Ω) : 0 ≤ localQuadVariation M P 𝓕 t ω :=
  add_nonneg (predQuadVariation_nonneg t ω) ENNReal.toReal_nonneg

/-- The quadratic variation vanishes at `⊥`. -/
@[simp]
lemma localQuadVariation_bot : localQuadVariation M P 𝓕 ⊥ = 0 := by
  ext ω
  simp [localQuadVariation_apply]

/-- The quadratic variation of a locally square-integrable martingale has almost surely monotone
paths. -/
lemma IsLocallySquareIntegrable.ae_monotone_localQuadVariation
    (hM : IsLocallySquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, Monotone (localQuadVariation M P 𝓕 · ω) := by
  filter_upwards [hM.ae_jumpSqSum_lt_top] with ω hω s t hst
  exact add_le_add (monotone_predQuadVariation ω hst)
    ((ENNReal.toReal_le_toReal (hω s).ne (hω t).ne).2 (jumpSqSum_mono M ω hst))

/-- The quadratic variation of an adapted process with càdlàg paths is adapted. -/
lemma stronglyAdapted_localQuadVariation (hM : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    StronglyAdapted 𝓕 (localQuadVariation M P 𝓕) := fun t ↦
  (isStronglyPredictable_predQuadVariation.stronglyAdapted t).add
    (hM.measurable_jumpSqSum P hM_cadlag t).ennreal_toReal.stronglyMeasurable

/-- The quadratic variation of a locally square-integrable martingale has almost surely càdlàg
paths. -/
lemma IsLocallySquareIntegrable.ae_isCadlag_localQuadVariation
    (hM : IsLocallySquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (localQuadVariation M P 𝓕 · ω) := by
  filter_upwards [hM.ae_jumpSqSum_lt_top, hM.ae_monotone_localQuadVariation] with ω hω h_mono
  exact ⟨fun t ↦ ((isCadlag_predQuadVariation ω).isRightContinuous t).add
    (continuousWithinAt_jumpSqSum_toReal M ω hω t), fun t ↦ ⟨_, h_mono.tendsto_leftLim t⟩⟩


/-- The predictable quadratic variation of a locally square-integrable martingale without jumps
almost surely has no jumps. -/
lemma IsLocallySquareIntegrable.ae_jump_predQuadVariation_eq_zero {Y : ι → Ω → F}
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hY_cadlag : ∀ ω, IsCadlag (Y · ω))
    (h_jump : ∀ᵐ ω ∂P, ∀ t, Δ (Y · ω) t = 0) :
    ∀ᵐ ω ∂P, ∀ t, Δ (⟨Y; P, 𝓕⟩ₘ · ω) t = 0 := by
  obtain ⟨τ, hτ, hτY⟩ := id hY
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτY
  have h_n (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Δ (stopIndicator (τ n) ⟨Y; P, 𝓕⟩ₘ · ω) t = 0 := by
    have h1 := (hτY n).ae_jump_predQuadVariation_eq_zero fun S _ ↦ by
      filter_upwards [h_jump] with ω hω
      cases hS : S ω with
      | top => simp [jumpAt_of_eq_top hS]
      | coe t =>
        rw [jumpAt_of_eq_coe hS, jump_stopIndicator, hω t]
        simp
    filter_upwards [h1, predQuadVariation_stopIndicator hY hY_cadlag (hτ.isStoppingTime n)]
      with ω hω hω' t
    rw [show (stopIndicator (τ n) ⟨Y; P, 𝓕⟩ₘ · ω) = _ from (funext hω').symm]
    exact hω t
  filter_upwards [ae_all_iff.2 h_n, hτ.tendsto_top] with ω hω hω' t
  obtain ⟨n, hn⟩ := (hω'.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have h := hω n t
  rwa [jump_stopIndicator, ite_eq_left ⟨bot_le.trans_lt hn, hn.le⟩] at h

/-- The quadratic variation of a locally square-integrable martingale `M` almost surely jumps by
`‖ΔM‖²`: `Δ[M] = ‖ΔM‖²`. -/
theorem IsLocallySquareIntegrable.ae_jump_localQuadVariation (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ t, Δ (localQuadVariation M P 𝓕 · ω) t = ‖Δ (M · ω) t‖ ^ 2 := by
  have hY := hM.isLocalContinuousPart_localContinuousPart hM_adapted
  filter_upwards [hM.ae_jumpSqSum_lt_top, (hY.isLocallySquareIntegrable hM
    hM_adapted).ae_jump_predQuadVariation_eq_zero hY.isCadlag (hY.ae_jump_eq_zero hM hM_adapted)]
    with ω h_fin h_jump t
  have h_mono : Monotone fun s ↦ (jumpSqSum M s ω).toReal := fun s u hsu ↦
    (ENNReal.toReal_le_toReal (h_fin s).ne (h_fin u).ne).2 (jumpSqSum_mono M ω hsu)
  change Δ ((⟨localContinuousPart M 𝓕 P; P, 𝓕⟩ₘ · ω) + fun s ↦ (jumpSqSum M s ω).toReal) t = _
  rw [jump_add ((isCadlag_predQuadVariation ω).tendsto_nhdsLT t) ⟨_, h_mono.tendsto_leftLim t⟩,
    h_jump t, zero_add, jump_jumpSqSum_toReal M ω h_fin t]

/-- Indistinguishable processes have indistinguishable predictable quadratic variations. -/
lemma predQuadVariation_congr {X Y : ι → Ω → F} (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (hXY : X ≡ᵐ[P] Y) :
    ⟨X; P, 𝓕⟩ₘ ≡ᵐ[P] ⟨Y; P, 𝓕⟩ₘ := by
  have hY_loc : IsLocallySquareIntegrable Y 𝓕 P := by
    obtain ⟨τ, hτ, hτX⟩ := hX
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    simp only [stoppedProcess_indicator_eq_stopIndicator] at hτX ⊢
    exact (hτX n).congr (stronglyAdapted_stopIndicator hY
      (fun ω ↦ (hY_cadlag ω).isRightContinuous) (hτ.isStoppingTime n))
      (isCadlag_stopIndicator hY_cadlag (hτ.isStoppingTime n)) (hXY.stopIndicator _)
  have h_mart : IsLocalMartingale (fun t ω ↦ ‖Y t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 𝓕 P := by
    refine (isLocalMartingale_sq_norm_sub_predQuadVariation hX hX_cadlag).congr
      (fun t ↦ ((hY t).norm.pow 2).sub
        (isStronglyPredictable_predQuadVariation.stronglyAdapted t))
      (fun ω ↦ (hY_cadlag ω).norm_sq.sub (isCadlag_predQuadVariation ω)) ?_
    filter_upwards [hXY] with ω hω t
    rw [hω t]
  have h := predQuadVariation_eq_of_isLocalMartingale hY_loc hY_cadlag h_mart
    isStronglyPredictable_predQuadVariation
    (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous) monotone_predQuadVariation
    hasLocallyIntegrableSup_predQuadVariation (ae_of_all _ fun ω ↦ by simp)
  filter_upwards [h] with ω hω t
  exact (hω t).symm

/-- For a square-integrable martingale vanishing at `⊥`, the quadratic variation
`localQuadVariation` is indistinguishable from `ProbabilityTheory.quadVariation`. -/
theorem IsSquareIntegrable.localQuadVariation_indistinguishable
    (hM : IsSquareIntegrable M 𝓕 P) (hM_bot : M ⊥ = 0) :
    localQuadVariation M P 𝓕 ≡ᵐ[P] quadVariation M P 𝓕 := by
  have hM_loc := hM.isLocallySquareIntegrable
  have hM_adapted := hM.martingale.stronglyAdapted
  have hY := hM_loc.isLocalContinuousPart_localContinuousPart hM_adapted
  have h_part := hY.indistinguishable (hM.isLocalContinuousPart_continuousPart hM_bot) hM_loc
    hM_adapted
  have h := predQuadVariation_congr isSquareIntegrable_continuousPart.isLocallySquareIntegrable
    isSquareIntegrable_continuousPart.cadlag hY.stronglyAdapted hY.isCadlag h_part.symm
  filter_upwards [h] with ω hω t
  rw [localQuadVariation_apply, quadVariation_apply, hω t]

/-- **Stopping the quadratic variation**: for a locally square-integrable martingale `M` with
càdlàg paths and a stopping time `σ`, `[1_{σ > ⊥} M^σ]` and `1_{σ > ⊥} [M]^σ` are
indistinguishable. -/
theorem IsLocallySquareIntegrable.localQuadVariation_stopIndicator
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {σ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ) :
    localQuadVariation (stopIndicator σ M) P 𝓕
      ≡ᵐ[P] stopIndicator σ (localQuadVariation M P 𝓕) := by
  have hY := hM.isLocalContinuousPart_localContinuousPart hM_adapted
  have hY_loc := hY.isLocallySquareIntegrable hM hM_adapted
  have hMσ : IsLocallySquareIntegrable (stopIndicator σ M) 𝓕 P :=
    isStable_isSquareIntegrable.locally M hM σ hσ
  have hMσ_adapted : StronglyAdapted 𝓕 (stopIndicator σ M) :=
    stronglyAdapted_stopIndicator hM_adapted (fun ω ↦ (hM_cadlag ω).isRightContinuous) hσ
  have hYσ := hMσ.isLocalContinuousPart_localContinuousPart hMσ_adapted
  -- the continuous part of the stopped process is the stopped continuous part
  have h_part := hYσ.indistinguishable (hY.stopIndicator hσ) hMσ hMσ_adapted
  have hYσ_loc : IsLocallySquareIntegrable (stopIndicator σ (localContinuousPart M 𝓕 P)) 𝓕 P :=
    isStable_isSquareIntegrable.locally _ hY_loc σ hσ
  have h_pred := predQuadVariation_congr hYσ_loc (isCadlag_stopIndicator hY.isCadlag hσ)
    hYσ.stronglyAdapted hYσ.isCadlag h_part.symm
  filter_upwards [h_pred, predQuadVariation_stopIndicator hY_loc hY.isCadlag hσ]
    with ω h_pred h_stop t
  rw [localQuadVariation_apply, ← h_pred t, h_stop t, jumpSqSum_stopIndicator]
  simp only [stopIndicator_apply, localQuadVariation_apply]
  split_ifs <;> simp

end QuadVariation

end ProbabilityTheory

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    IsLocalContinuousPart M (localContinuousPart M 𝓕 P) 𝓕 P :=
  hM.isLocalContinuousPart_localContinuousPart hM_adapted

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ t, Δ (localContinuousPart M 𝓕 P · ω) t = 0 :=
  (hM.isLocalContinuousPart_localContinuousPart hM_adapted).ae_jump_eq_zero hM hM_adapted

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ t, Δ (localQuadVariation M P 𝓕 · ω) t = ‖Δ (M · ω) t‖ ^ 2 :=
  hM.ae_jump_localQuadVariation hM_adapted

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    StronglyAdapted 𝓕 (localQuadVariation M P 𝓕) ∧
      (∀ᵐ ω ∂P, Monotone (localQuadVariation M P 𝓕 · ω)) ∧
      ∀ᵐ ω ∂P, IsCadlag (localQuadVariation M P 𝓕 · ω) :=
  ⟨stronglyAdapted_localQuadVariation hM_adapted hM_cadlag, hM.ae_monotone_localQuadVariation,
    hM.ae_isCadlag_localQuadVariation⟩

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime 𝓕 σ) :
    localQuadVariation (stopIndicator σ M) P 𝓕 ≡ᵐ[P] stopIndicator σ (localQuadVariation M P 𝓕) :=
  hM.localQuadVariation_stopIndicator hM_adapted (fun _ ↦ isCadlag_of_locallyFiniteOrder _) hσ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM_bot : M ⊥ = 0) :
    localQuadVariation M P 𝓕 ≡ᵐ[P] quadVariation M P 𝓕 :=
  hM.localQuadVariation_indistinguishable hM_bot

end Examples
