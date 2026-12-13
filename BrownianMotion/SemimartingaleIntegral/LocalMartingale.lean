/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.FiniteVariation
public import BrownianMotion.MartingaleStructure.Decomposition
public import BrownianMotion.SemimartingaleIntegral.IntegralProperties

/-!
# Integrals against local martingales and σ-martingales

The integral `∫ B(K, dM)` of a bounded predictable process `K` against a local martingale `M`
with values in a Hilbert space is a local martingale, for a continuous bilinear map `B` with values
in a Hilbert space. For a predictable process `V ∈ L(M)`, the integral `∫ B(V, dM)` need not be a
local martingale, but it is a σ-martingale: for the predictable real process
`H = (1 + ‖V‖)⁻¹ > 0`, `∫ H d(∫ B(V, dM)) = ∫ B(H V, dM)` is a local martingale.

## Main definitions

* `ProbabilityTheory.IsSigmaMartingale X 𝓕 P`: `X` is a semimartingale and `∫ H dX` is a local
  martingale for some predictable real process `H > 0` in `L(X)`.

## Main statements

* `ProbabilityTheory.HasIntegrableVariation.integral_stieltjesIntegral_eq_zero`: for a local
  martingale `A` with integrable variation, `E[∫_{(⊥, t]} B(H, dA)] = 0` for every bounded
  predictable `H`.
* `ProbabilityTheory.HasLocallyIntegrableVariation.isLocalMartingale_stieltjesIntegralProcess`: the
  Stieltjes integral of a bounded predictable process against a local martingale with
  locally integrable variation is a local martingale.
* `ProbabilityTheory.IsLocalMartingale.isLocalMartingale_semimartIntegral`,
  `ProbabilityTheory.IsLocalMartingale.isLocalMartingale_semimartIntegral_of_isLocalizingSequence`:
  the integral of a bounded, or locally bounded, predictable process against a local martingale is
  a local martingale.
* `ProbabilityTheory.IsLocalMartingale.isSigmaMartingale_semimartIntegral`: the integral of a
  predictable process `V ∈ L(M)` against a local martingale `M` is a σ-martingale.
* `ProbabilityTheory.IsSigmaMartingale.isSigmaMartingale_semimartIntegral`: the integral of a
  predictable real process against a σ-martingale is a σ-martingale.
* `ProbabilityTheory.isSigmaMartingale_iff_exists_isLocalMartingale`: the σ-martingales are the
  integrals `X_⊥ + ∫ V dM` against local martingales `M`.

## Implementation notes

A local martingale is `M = N + A` with `N` locally square integrable and `A` a local martingale
with finite variation and locally integrable variation (He-Wang-Yan 7.17). The integral against `N`
is locally square integrable. For `A` with integrable variation, `E[∫_{(⊥, t]} H dA]` is the same
expectation for the compensator of `A`, which vanishes, for every bounded predictable `H`
(`HasIntegrableVariation.integral_stieltjesIntegral_compensator`); with `H = 1_{(s, t] × D} K`,
`D ∈ 𝓕 s`, this is the martingale property of `∫ K dA`. In a Hilbert space, the expectations are
tested against the continuous linear forms `φ`, and `φ (∫ K dA) = ∫ K d(φ ∘ A)`. A vector
integrand `H` is the limit of predictable simple processes `∑_y 1_{S_y} y`, with
`∫ B(1_S y, dA) = B y (∫ 1_S dA)`, and the expectations converge by dominated convergence.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, 7.17.
* J. Jacod, A. Shiryaev, *Limit Theorems for Stochastic Processes*, III.6e (σ-martingales).
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-! ### Integrals against local martingales with finite variation -/

section FiniteVariation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

omit [CompleteSpace G] in
/-- The Stieltjes integral of a predictable process bounded by `1` against an adapted process with
integrable variation is integrable. -/
lemma HasIntegrableVariation.integrable_stieltjesIntegral {A : ι → Ω → F}
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A) {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) (t : ι) :
    Integrable (fun ω ↦ stieltjesIntegral B (V · ω) (A · ω) t) P := by
  have hV_path (ω : Ω) : StronglyMeasurable (V · ω) :=
    (hV.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hX_ad := stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable (B := B) hA
    hA_iv.hasFiniteVariation hV (stieltjesIntegrable_of_norm_le_one hV_path hV_le)
  exact (hA_iv.hasIntegrableVariation_stieltjesIntegralProcess (B := B) hV_path hV_le
    ).integrable_of_bot_eq_zero hX_ad stieltjesIntegralProcess_bot t

/-- For a local martingale `A` with integrable variation and values in a Hilbert space and a
predictable real `H` with `|H| ≤ 1`, `E[∫_{(⊥, t]} H dA] = 0`.

For a real `A`, it is the same expectation for the compensator of `A`, which vanishes
(`HasIntegrableVariation.integral_stieltjesIntegral_compensator`). In general, a continuous linear
form `φ` maps it to `E[∫_{(⊥, t]} H d(φ ∘ A)] = 0`. See
`HasIntegrableVariation.integral_stieltjesIntegral_eq_zero` for vector integrands. -/
lemma HasIntegrableVariation.integral_stieltjesIntegral_lsmul_eq_zero {A : ι → Ω → F}
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hA_mart : IsLocalMartingale A 𝓕 P) {H : ι → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H)
    (hH_le : ∀ t ω, |H t ω| ≤ 1) (t : ι) :
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω) (A · ω) t ∂P = 0 := by
  have hA_fv := hA_iv.hasFiniteVariation
  have hAs : IsSemimartingale A 𝓕 P := hA_fv.isSemimartingale hA
  have hH_norm (t : ι) (ω : Ω) : ‖H t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hH_le t ω)
  have hH_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖H s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hH_norm s ω⟩
  have hX_int := hA_iv.integrable_stieltjesIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) hA hH
    hH_norm t
  set v := ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω) (A · ω) t ∂P with hv_def
  suffices h : ∀ φ : F →L[ℝ] ℝ, φ v = 0 by
    have := h (innerSL ℝ v)
    rwa [innerSL_apply_apply, inner_self_eq_zero] at this
  intro φ
  -- the real process `φ ∘ A`
  set A' : ι → Ω → ℝ := fun t ω ↦ φ (A t ω) with hA'_def
  have hA'_iv : HasIntegrableVariation A' P := hA_iv.continuousLinearMap_comp φ
  have hA'_ad : StronglyAdapted 𝓕 A' := fun t ↦ φ.continuous.comp_stronglyMeasurable (hA t)
  have hA'_fv := hA'_iv.hasFiniteVariation
  have hA'_mart : IsLocalMartingale A' 𝓕 P := hA_mart.continuousLinearMap_comp φ
  -- `φ (∫ H dA) = ∫ H d(φ ∘ A)`, through the integral with respect to control processes
  have hB : ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip.comp φ).flip
      = (ContinuousLinearMap.compL ℝ F F ℝ φ).comp (ContinuousLinearMap.lsmul ℝ ℝ) := by
    ext r
    simp
  have e₁ := hA_fv.stochIntegral_ae_eq_stieltjesIntegralProcess (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (P := P) hA hH (IsControlIntegrable.of_bddAbove (A := variationProcess A ⊥) hH
      hH_bdd).lintegral_ne_top
  have e₂ := hA'_fv.stochIntegral_ae_eq_stieltjesIntegralProcess
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (P := P) hA'_ad hH
    (IsControlIntegrable.of_bddAbove (A := variationProcess A' ⊥) hH hH_bdd).lintegral_ne_top
  have e₃ := hAs.ae_stochIntegral_compL_comp_of_norm_le (B := ContinuousLinearMap.lsmul ℝ ℝ) φ hH
    hH_norm
  have e₄ := hAs.ae_stochIntegral_continuousLinearMap_comp_right_of_norm_le φ
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hH hH_norm
  rw [hB] at e₄
  have h_comm : (fun ω ↦ φ (stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω) (A · ω) t))
      =ᵐ[P] fun ω ↦ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω) (A' · ω) t := by
    filter_upwards [e₁, e₂, e₃, e₄] with ω h₁ h₂ h₃ h₄
    rw [← stieltjesIntegralProcess_apply, ← stieltjesIntegralProcess_apply, ← h₁ t, ← h₂ t,
      ← h₃ t, h₄ t]
  rw [hv_def, ← φ.integral_comp_comm hX_int, integral_congr_ae h_comm]
  -- the real case: the compensator of `φ ∘ A` vanishes
  have hB' : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  rw [hB', hA'_iv.integral_stieltjesIntegral_compensator hA'_ad hH hH_le t]
  have h0 := (hA'_iv.hasLocallyIntegrableVariation.isCompensator_compensator hA'_ad
    hA'_fv).ae_eq hA'_mart.isCompensator_zero
  refine (integral_congr_ae ?_).trans (integral_zero Ω ℝ)
  filter_upwards [h0] with ω hω
  rw [show (compensator A' 𝓕 P · ω) = fun _ ↦ (0 : ℝ) from funext hω]
  exact stieltjesIntegral_const_right 0

/-- For a local martingale `A` with integrable variation and values in a Hilbert space and a
predictable process `H` with `‖H‖ ≤ 1`, `E[∫_{(⊥, t]} B(H, dA)] = 0`.

`H` is the limit of predictable simple processes `Hₙ = ∑_y 1_{Hₙ = y} y` with `‖Hₙ‖ ≤ 1`, and
`∫ B(1_S y, dA) = B y (∫ 1_S dA)` has zero expectation
(`HasIntegrableVariation.integral_stieltjesIntegral_lsmul_eq_zero`). The integrals converge in
`L¹` by dominated convergence, with the bound `2 ‖B‖` times the variation of `A`. -/
lemma HasIntegrableVariation.integral_stieltjesIntegral_eq_zero {A : ι → Ω → F}
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hA_mart : IsLocalMartingale A 𝓕 P) {H : ι → Ω → E} (hH : IsStronglyPredictable 𝓕 H)
    (hH_le : ∀ t ω, ‖H t ω‖ ≤ 1) (t : ι) :
    ∫ ω, stieltjesIntegral B (H · ω) (A · ω) t ∂P = 0 := by
  classical
  have hA_fv := hA_iv.hasFiniteVariation
  -- predictable simple processes `Hₙ = ∑_y 1_{S n y} y` with `‖Hₙ‖ ≤ 1`, converging to `H`
  obtain ⟨R, S', hS'_meas, hHn_le', hHn_lim'⟩ :=
    StronglyMeasurable.exists_sum_indicator_smul_tendsto (m := 𝓕.predictable) hH zero_le_one
  set S : ℕ → E → ι → Ω → ℝ := fun n y s ω ↦ (S' n y).indicator 1 (s, ω) with hS_def
  set Hn : ℕ → ι → Ω → E := fun n s ω ↦ ∑ y ∈ R n, S n y s ω • y with hHn_def
  have hS (n : ℕ) (y : E) : IsStronglyPredictable 𝓕 (S n y) :=
    stronglyMeasurable_one.indicator (hS'_meas n y)
  have hHn (n : ℕ) : IsStronglyPredictable 𝓕 (Hn n) :=
    Finset.stronglyMeasurable_fun_sum _ fun y _ ↦ (hS n y).smul_const y
  have hHn_le (n : ℕ) (s : ι) (ω : Ω) : ‖Hn n s ω‖ ≤ 1 := hHn_le' n (s, ω)
  have hHn_lim (s : ι) (ω : Ω) : Tendsto (fun n ↦ Hn n s ω) atTop (𝓝 (H s ω)) :=
    hHn_lim' (s, ω) (hH_le s ω)
  have h_path_meas {K : ι → Ω → E} (hK : IsStronglyPredictable 𝓕 K) (ω : Ω) :
      StronglyMeasurable (K · ω) :=
    (hK.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  -- `E[∫ B(Hₙ, dA)] = 0`
  have h_zero (n : ℕ) : ∫ ω, stieltjesIntegral B (Hn n · ω) (A · ω) t ∂P = 0 := by
    have hS_le (y : E) (s : ι) (ω : Ω) : |S n y s ω| ≤ 1 := by
      simp only [hS_def, Set.indicator_apply]
      split_ifs <;> simp
    have hS_norm (y : E) (s : ι) (ω : Ω) : ‖S n y s ω‖ ≤ 1 :=
      (Real.norm_eq_abs _).trans_le (hS_le y s ω)
    have hS_int (y : E) (ω : Ω) : (stieltjesMeasureIic (A · ω) t).Integrable (S n y · ω) :=
      stieltjesIntegrable_of_norm_le_one
        (fun ω ↦ ((hS n y).mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right)
        (hS_norm y) ω t
    have h_path (ω : Ω) : stieltjesIntegral B (Hn n · ω) (A · ω) t
        = ∑ y ∈ R n,
          B y (stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (S n y · ω) (A · ω) t) := by
      rw [hHn_def, stieltjesIntegral_finsetSum _ fun y _ ↦ (hS_int y ω).smul_const y]
      exact Finset.sum_congr rfl fun y _ ↦ stieltjesIntegral_smul_const (hS_int y ω) y
    have h_int (y : E) := hA_iv.integrable_stieltjesIntegral
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hA (hS n y) (hS_norm y) t
    simp_rw [h_path]
    rw [integral_finsetSum _ fun y _ ↦ (B y).integrable_comp (h_int y)]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [(B y).integral_comp_comm (h_int y),
      hA_iv.integral_stieltjesIntegral_lsmul_eq_zero hA hA_mart (hS n y) (hS_le y) t, map_zero]
  -- `E[∫ B(Hₙ, dA)] → E[∫ B(H, dA)]`
  have h_int := hA_iv.integrable_stieltjesIntegral (B := B) hA hH hH_le t
  have h_int_n (n : ℕ) := hA_iv.integrable_stieltjesIntegral (B := B) hA (hHn n) (hHn_le n) t
  have h_lim (ω : Ω) : Tendsto (fun n ↦ stieltjesIntegral B (Hn n · ω) (A · ω) t) atTop
      (𝓝 (stieltjesIntegral B (H · ω) (A · ω) t)) :=
    tendsto_stieltjesIntegral_of_dominated_convergence (hA_fv.locallyBoundedVariationOn ω)
      (hA_fv.isRightContinuous ω) (fun _ ↦ 1)
      (fun n ↦ (h_path_meas (hHn n) ω).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun s ↦ hHn_le n s ω) (ae_of_all _ fun s ↦ hHn_lim s ω)
  have h_L1 : Tendsto (fun n ↦ ∫⁻ ω, ‖stieltjesIntegral B (Hn n · ω) (A · ω) t
      - stieltjesIntegral B (H · ω) (A · ω) t‖ₑ ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence'
      (fun ω ↦ 2 * (‖B‖ₑ * eVariationOn (A · ω) univ))
      (fun n ↦ ((h_int_n n).sub h_int).aestronglyMeasurable.eNorm)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_ (ae_of_all _ fun ω ↦ ((h_lim ω).sub_const _).eNorm)
    · simpa using h
    · refine eNorm_sub_le.trans ?_
      beta_reduce
      rw [two_mul]
      exact add_le_add (hA_fv.enorm_stieltjesIntegral_le (h_path_meas (hHn n)) (hHn_le n) ω t)
        (hA_fv.enorm_stieltjesIntegral_le (h_path_meas hH) hH_le ω t)
    · rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hA_iv.2.ne)
  refine tendsto_nhds_unique (tendsto_integral_of_L1 _ h_int.aestronglyMeasurable
    (Eventually.of_forall h_int_n) h_L1) ?_
  simp only [h_zero, tendsto_const_nhds]

/-- **The integral of a bounded predictable process against a process with integrable variation
whose integrals have zero expectation is a martingale**: let `A` be an adapted process with
integrable variation such that `E[∫_{(⊥, t]} B(H, dA)] = 0` for every predictable `H` with
`‖H‖ ≤ 1`. For a predictable process `K` with `‖K‖ ≤ 1`, `∫ B(K, dA)` is a martingale. -/
lemma HasIntegrableVariation.martingale_stieltjesIntegralProcess_of_integral_eq_zero
    {A : ι → Ω → F} (hA_iv : HasIntegrableVariation A P)
    (hA : StronglyAdapted 𝓕 A)
    (h_zero : ∀ H : ι → Ω → E, IsStronglyPredictable 𝓕 H → (∀ t ω, ‖H t ω‖ ≤ 1) → ∀ t,
      ∫ ω, stieltjesIntegral B (H · ω) (A · ω) t ∂P = 0)
    {K : ι → Ω → E} (hK : IsStronglyPredictable 𝓕 K) (hK_le : ∀ t ω, ‖K t ω‖ ≤ 1) :
    Martingale (stieltjesIntegralProcess B K A) 𝓕 P := by
  classical
  have hA_fv := hA_iv.hasFiniteVariation
  have hKA : StieltjesIntegrable K A :=
    hK.isStronglyProgressive.stieltjesIntegrable hA_fv fun ω t ↦ ⟨1, fun s _ ↦ hK_le s ω⟩
  set X := stieltjesIntegralProcess B K A with hX_def
  have hX_ad : StronglyAdapted 𝓕 X :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA hA_fv hK hKA
  have hX_int (t : ι) : Integrable (X t) P :=
    hA_iv.integrable_stieltjesIntegral hA hK hK_le t
  refine ⟨hX_ad, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hX_int t)
    (fun D _ _ ↦ (hX_int s).integrableOn) (fun D hD _ ↦ ?_) (hX_ad s).aestronglyMeasurable).symm
  -- the integrand `H = 1_{(s, t] × D} K`
  set H : ι → Ω → E := fun u ω ↦ (Ioc s t ×ˢ D).indicator (fun p ↦ K p.1 p.2) (u, ω) with hH_def
  have hH : IsStronglyPredictable 𝓕 H :=
    hK.indicator (measurableSet_predictable_Ioc_prod s t hD)
  have hH_le (u : ι) (ω : Ω) : ‖H u ω‖ ≤ 1 := by
    simp only [hH_def, Set.indicator_apply]
    split_ifs
    · exact hK_le u ω
    · simp
  have h_path (ω : Ω) : stieltjesIntegral B (H · ω) (A · ω) t
      = D.indicator (fun ω ↦ X t ω - X s ω) ω := by
    by_cases hω : ω ∈ D
    · have hHω : (H · ω) = (Ioc s t).indicator (K · ω) := by
        ext u
        simp only [hH_def, Set.indicator_apply, mem_prod, hω, and_true]
      rw [Set.indicator_of_mem hω, hHω, hX_def, stieltjesIntegralProcess_apply,
        stieltjesIntegralProcess_apply, stieltjesIntegral_sub_stieltjesIntegral
          (hA_fv.locallyBoundedVariationOn ω) (hA_fv.isRightContinuous ω) hst (hKA ω t),
        stieltjesIntegral, VectorMeasure.setIntegral_indicator measurableSet_Ioc measurableSet_Ioc,
        Ioc_inter_Ioc, bot_sup_eq, inf_idem]
    · have hHω : (H · ω) = fun _ ↦ 0 := by
        ext u
        simp [hH_def, hω]
      rw [Set.indicator_of_notMem hω, hHω]
      exact stieltjesIntegral_zero_left
  have hD' : MeasurableSet D := 𝓕.le s _ hD
  have h := h_zero H hH hH_le t
  simp_rw [h_path] at h
  rw [integral_indicator hD', integral_sub (hX_int t).integrableOn (hX_int s).integrableOn,
    sub_eq_zero] at h
  exact h.symm

/-- **The integral of a bounded predictable process against a local martingale with integrable
variation is a martingale**: for a local martingale `A` with integrable variation and values in a
Hilbert space, and a predictable process `K` with `‖K‖ ≤ 1`, `∫ B(K, dA)` is a martingale. -/
theorem HasIntegrableVariation.martingale_stieltjesIntegralProcess {A : ι → Ω → F}
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hA_mart : IsLocalMartingale A 𝓕 P) {K : ι → Ω → E} (hK : IsStronglyPredictable 𝓕 K)
    (hK_le : ∀ t ω, ‖K t ω‖ ≤ 1) :
    Martingale (stieltjesIntegralProcess B K A) 𝓕 P :=
  hA_iv.martingale_stieltjesIntegralProcess_of_integral_eq_zero hA
    (fun _ hH hH_le t ↦ hA_iv.integral_stieltjesIntegral_eq_zero hA hA_mart hH hH_le t) hK hK_le

/-- **The integral of a bounded predictable process against a local martingale with finite
variation is a local martingale**: for a local martingale `A` with finite variation and locally
integrable variation, with values in a Hilbert space, and a predictable process `K` with
`‖K‖ ≤ 1`, `∫ B(K, dA)` is a local martingale. -/
theorem HasLocallyIntegrableVariation.isLocalMartingale_stieltjesIntegralProcess {A : ι → Ω → F}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hA_mart : IsLocalMartingale A 𝓕 P) {K : ι → Ω → E}
    (hK : IsStronglyPredictable 𝓕 K) (hK_le : ∀ t ω, ‖K t ω‖ ≤ 1) :
    IsLocalMartingale (stieltjesIntegralProcess B K A) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hA_int
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h ⊢
  rw [stopIndicator_stieltjesIntegralProcess hA_fv]
  have hτn := hτ.isStoppingTime n
  have hAn : StronglyAdapted 𝓕 (stopIndicator (τ n) A) :=
    stronglyAdapted_stopIndicator hA hA_fv.isRightContinuous hτn
  exact ⟨HasIntegrableVariation.martingale_stieltjesIntegralProcess (h n) hAn
    (hA_mart.stopIndicator hτn) hK hK_le,
    isCadlag_stieltjesIntegralProcess (h n).1 (hK.isStronglyProgressive.stieltjesIntegrable (h n).1
      fun ω t ↦ ⟨1, fun s _ ↦ hK_le s ω⟩)⟩

end FiniteVariation

/-! ### Integrals against local martingales -/

section LocalMartingale

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

/-- **The integral of a bounded predictable process against a local martingale is a local
martingale**, up to indistinguishability: for a local martingale `M` with values in a Hilbert space
and a predictable process `K` with `‖K‖ ≤ 1`, `∫ B(K, dM)` is indistinguishable from a local
martingale.

`M = N + A` with `N` locally square integrable and `A` a local martingale with locally integrable
variation (`IsLocalMartingale.exists_isLocallySquareIntegrable_add`): `∫ B(K, dN)` is locally
square integrable and `∫ B(K, dA)` is a local martingale
(`HasLocallyIntegrableVariation.isLocalMartingale_stieltjesIntegralProcess`). -/
theorem IsLocalMartingale.exists_isLocalMartingale_stochIntegral {M : ι → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {K : ι → Ω → E} (hK : IsStronglyPredictable 𝓕 K)
    (hK_le : ∀ t ω, ‖K t ω‖ ≤ 1) :
    ∃ Y : ι → Ω → G, IsLocalMartingale Y 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B K M 𝓕 P t ω := by
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, -, hA_mart, hA_ad, hA_fv, hA_int, -, hMNA⟩ :=
    hM.exists_isLocallySquareIntegrable_add hM_ad hM_cadlag one_pos
  -- the integral against `N`
  obtain ⟨Y, hY, -, -, -, hY_eq⟩ := hN.exists_isLocallySquareIntegrable_stochIntegral (B := B)
    hN_ad hN_cadlag hK hK_le
  have hY_mart : IsLocalMartingale Y 𝓕 P := hY.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  -- the integral against `A`
  have hS_mart := hA_int.isLocalMartingale_stieltjesIntegralProcess (B := B) hA_ad hA_fv hA_mart hK
    hK_le
  have hS_eq := hA_fv.stochIntegral_ae_eq_stieltjesIntegralProcess (B := B) (P := P) hA_ad hK
    (IsControlIntegrable.of_bddAbove (A := variationProcess A ⊥) hK hK_bdd).lintegral_ne_top
  -- additivity in the integrator
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  have h_add := hNs.stochIntegral_add_right (B := B) (hA_fv.isSemimartingale hA_ad) hK hK_bdd
  refine ⟨Y + stieltjesIntegralProcess B K A, hY_mart.add hS_mart, ?_⟩
  rw [hMNA]
  filter_upwards [hY_eq, hS_eq, h_add] with ω h₁ h₂ h₃ t
  simp only [Pi.add_apply]
  rw [h₁ t, ← h₂ t, h₃ t]

/-- **The integral of a bounded predictable process against a local martingale is a local
martingale**: for a local martingale `M` with values in a Hilbert space and a bounded predictable
process `K`, `∫ B(K, dM)` is a local martingale. -/
theorem IsLocalMartingale.isLocalMartingale_semimartIntegral {M : ι → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {K : ι → Ω → E} (hK : IsStronglyPredictable 𝓕 K) {C : ℝ}
    (hK_le : ∀ t ω, ‖K t ω‖ ≤ C) :
    IsLocalMartingale (K ●[B; 𝓕, P] M) 𝓕 P := by
  have hMs : IsSemimartingale M 𝓕 P := hM.isSemimartingale hM_ad hM_cadlag
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := K) (X := M) (𝓕 := 𝓕) (P := P)
  -- `K = c K'` with `‖K'‖ ≤ 1`
  set c : ℝ := max C 1 with hc_def
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K' : ι → Ω → E := fun t ω ↦ c⁻¹ • K t ω with hK'_def
  have hK' : IsStronglyPredictable 𝓕 K' := hK.const_smul c⁻¹
  have hK'_le (t : ι) (ω : Ω) : ‖K' t ω‖ ≤ 1 := by
    rw [hK'_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
    exact (hK_le t ω).trans (le_max_left _ _)
  have hcK' : c • K' = K := by
    ext t ω
    simp [hK'_def, smul_smul, mul_inv_cancel₀ hc.ne']
  obtain ⟨Y, hY, hY_eq⟩ := hM.exists_isLocalMartingale_stochIntegral (B := B) hM_ad hM_cadlag hK'
    hK'_le
  have h_smul := hMs.stochIntegral_smul (B := B) hK'
    (fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK'_le s ω⟩) c
  rw [hcK'] at h_smul
  refine (hY.const_smul c).congr hJ.stronglyAdapted hJ.isCadlag ?_
  filter_upwards [hY_eq, h_smul, hMs.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hK
    fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩] with ω h₁ h₂ h₃ t
  rw [Pi.smul_apply, Pi.smul_apply, h₁ t, h₃ t, h₂ t]

/-- **The integral of a locally bounded predictable process against a local martingale is a local
martingale**: for a local martingale `M` with values in a Hilbert space and a predictable process
`K` bounded by `C n` on the stochastic intervals `(⊥, τ n]` of a localizing sequence, `∫ B(K, dM)`
is a local martingale. Stopped at `τ n`, it is the integral of the bounded process
`1_{(⊥, τ n]} K`. -/
theorem IsLocalMartingale.isLocalMartingale_semimartIntegral_of_isLocalizingSequence
    {M : ι → Ω → F} (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {K : ι → Ω → E} (hK : IsStronglyPredictable 𝓕 K)
    {τ : ℕ → Ω → WithTop ι} (hτ : IsLocalizingSequence 𝓕 τ P) {C : ℕ → ℝ}
    (hK_le : ∀ n (t : ι) ω, (t : WithTop ι) ≤ τ n ω → ‖K t ω‖ ≤ C n) :
    IsLocalMartingale (K ●[B; 𝓕, P] M) 𝓕 P := by
  have hMs : IsSemimartingale M 𝓕 P := hM.isSemimartingale hM_ad hM_cadlag
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := K) (X := M) (𝓕 := 𝓕) (P := P)
  by_cases hKM : IsSemimartIntegrable B K M 𝓕 P
  swap
  · have h0 : (K ●[B; 𝓕, P] M) = 0 := by
      unfold semimartIntegral
      rw [dite_eq_right hKM]
    rw [h0]
    exact isLocalMartingale_zero
  refine (isStable_martingale.locally_locally_iff' (𝓕 := 𝓕) (P := P)).1 ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator]
  have hτn := hτ.isStoppingTime n
  -- stopped at `τ n`, the integral is the integral of the bounded process `1_{(⊥, τ n]} K`
  obtain ⟨-, h_stop⟩ := hKM.ite_le hMs hτn
  have hKn := hM.isLocalMartingale_semimartIntegral (B := B) hM_ad hM_cadlag
    (hK.ite_le hτn) (C := max (C n) 0) fun t ω ↦ by
      split_ifs with h
      · exact le_max_of_le_left (hK_le n t ω h)
      · simp
  refine hKn.stopIndicator hτn |>.congr (stronglyAdapted_stopIndicator hJ.stronglyAdapted
    (fun ω ↦ (hJ.isCadlag ω).isRightContinuous) hτn) (isCadlag_stopIndicator hJ.isCadlag hτn) ?_
  rw [← stopIndicator_stoppedProcess (τ n) (K ●[B; 𝓕, P] M)]
  have h_ind := Indistinguishable.stopIndicator (P := P) h_stop (τ n)
  filter_upwards [h_ind] with ω hω t using (hω t).symm

end LocalMartingale

/-! ### σ-martingales -/

section SigmaMartingale

/-- A process `X` is a **σ-martingale** if it is a semimartingale and `∫ H dX` is a local
martingale for some predictable real process `H > 0` in `L(X)`. -/
def IsSigmaMartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  IsSemimartingale X 𝓕 P ∧ ∃ H : ι → Ω → ℝ, (∀ t ω, 0 < H t ω) ∧
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P ∧
    IsLocalMartingale (H ●[𝓕, P] X) 𝓕 P

omit [IsFiniteMeasure P] [CompleteSpace F] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
lemma IsSigmaMartingale.isSemimartingale {X : ι → Ω → F} (hX : IsSigmaMartingale X 𝓕 P) :
    IsSemimartingale X 𝓕 P := hX.1

/-- **A local martingale is a σ-martingale**, with `H = 1`. -/
theorem IsLocalMartingale.isSigmaMartingale {M : ι → Ω → F} (hM : IsLocalMartingale M 𝓕 P)
    (hM_ad : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsSigmaMartingale M 𝓕 P :=
  ⟨hM.isSemimartingale hM_ad hM_cadlag, fun _ _ ↦ 1, fun _ _ ↦ one_pos,
    (hM.isSemimartingale hM_ad hM_cadlag).isSemimartIntegrable_of_bddAbove
      (isStronglyPredictable_const 𝓕 1) fun _ _ ↦ ⟨1, by rintro _ ⟨s, _, rfl⟩; simp⟩,
    hM.isLocalMartingale_semimartIntegral hM_ad hM_cadlag (isStronglyPredictable_const 𝓕 1)
      (C := 1) fun _ _ ↦ by simp⟩

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

/-- **The integral against a local martingale is a σ-martingale**: for a local martingale `M` with
values in a Hilbert space and a predictable process `V ∈ L(M)`, `∫ B(V, dM)` is a σ-martingale.
For `H = (1 + ‖V‖)⁻¹ > 0`, `∫ H d(∫ B(V, dM)) = ∫ B(H V, dM)` is a local martingale, since
`‖H V‖ ≤ 1`. -/
theorem IsLocalMartingale.isSigmaMartingale_semimartIntegral {M : ι → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {V : ι → Ω → E} (hV : IsSemimartIntegrable B V M 𝓕 P) :
    IsSigmaMartingale (V ●[B; 𝓕, P] M) 𝓕 P := by
  have hMs : IsSemimartingale M 𝓕 P := hM.isSemimartingale hM_ad hM_cadlag
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := M) (𝓕 := 𝓕) (P := P)
  set H : ι → Ω → ℝ := fun t ω ↦ (1 + ‖V t ω‖)⁻¹ with hH_def
  have hH_pos (t : ι) (ω : Ω) : 0 < H t ω := inv_pos.2 (by positivity)
  have hg : Continuous fun x : E ↦ (1 + ‖x‖)⁻¹ :=
    (continuous_const.add continuous_norm).inv₀ fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖).ne'
  have hH : IsStronglyPredictable 𝓕 H := hg.comp_stronglyMeasurable hV.isStronglyPredictable
  have hH_le (t : ι) (ω : Ω) : |H t ω| ≤ 1 := by
    rw [abs_of_pos (hH_pos t ω)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hHV_le (t : ι) (ω : Ω) : ‖H t ω • V t ω‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hH_pos t ω), hH_def,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have hH_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖H s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hH_le s ω)⟩
  -- `∫ H d(∫ B(V, dM)) = ∫ B(H V, dM)`
  obtain ⟨-, h_assoc⟩ := hV.smul_left hMs hH hH_le
  have hHV := hM.isLocalMartingale_semimartIntegral (B := B) hM_ad hM_cadlag
    (K := fun t ω ↦ H t ω • V t ω) (hH.smul hV.isStronglyPredictable) hHV_le
  refine ⟨hJ, H, hH_pos, hJ.isSemimartIntegrable_of_bddAbove hH hH_bdd, ?_⟩
  refine hHV.congr isSemimartingale_semimartIntegral.stronglyAdapted
    isSemimartingale_semimartIntegral.isCadlag ?_
  filter_upwards [h_assoc, hJ.semimartIntegral_eq_stochIntegral_of_bddAbove
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hH hH_bdd] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- **A σ-martingale is determined by its increments**: a semimartingale `Y` with the increments
`Y - Y_⊥` of a σ-martingale `X`, up to indistinguishability, is a σ-martingale. -/
lemma IsSigmaMartingale.congr {X Y : ι → Ω → F} (hX : IsSigmaMartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) (h : ∀ᵐ ω ∂P, ∀ t, Y t ω - Y ⊥ ω = X t ω - X ⊥ ω) :
    IsSigmaMartingale Y 𝓕 P := by
  obtain ⟨hXs, H, hH_pos, hH, hM⟩ := hX
  obtain ⟨hH', h_eq⟩ := hH.congr_right hXs hY h
  refine ⟨hY, H, hH_pos, hH', hM.congr isSemimartingale_semimartIntegral.stronglyAdapted
    isSemimartingale_semimartIntegral.isCadlag ?_⟩
  filter_upwards [h_eq] with ω hω t using (hω t).symm

/-- **The integral against a σ-martingale is a σ-martingale**: for a σ-martingale `X` and a
predictable real process `V ∈ L(X)`, `∫ V dX` is a σ-martingale. For `H > 0` with `M = ∫ H dX` a
local martingale, `∫ V dX = ∫ (V / H) dM` by associativity, and `V / H ∈ L(M)`. -/
theorem IsSigmaMartingale.isSigmaMartingale_semimartIntegral {X : ι → Ω → F}
    (hX : IsSigmaMartingale X 𝓕 P) {V : ι → Ω → ℝ}
    (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P) :
    IsSigmaMartingale (V ●[𝓕, P] X) 𝓕 P := by
  obtain ⟨hXs, H, hH_pos, hH, hM⟩ := hX
  have hMs := isSemimartingale_semimartIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) (V := H)
    (X := X) (𝓕 := 𝓕) (P := P)
  -- `K = V / H` and `K H = V`
  set K : ι → Ω → ℝ := fun t ω ↦ (H t ω)⁻¹ * V t ω with hK_def
  have hK : IsStronglyPredictable 𝓕 K :=
    hH.isStronglyPredictable.measurable.inv.stronglyMeasurable.mul hV.isStronglyPredictable
  have hKH : (fun t ω ↦ K t ω • H t ω) = V := by
    ext t ω
    rw [hK_def, smul_eq_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ (hH_pos t ω).ne', one_mul]
  have hKH_int : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ K t ω • H t ω) X 𝓕 P := hKH ▸ hV
  obtain ⟨hK_int, h_assoc⟩ := hH.isSemimartIntegrable_semimartIntegral hXs hK hKH_int
  rw [hKH] at h_assoc
  refine (hM.isSigmaMartingale_semimartIntegral hMs.stronglyAdapted hMs.isCadlag hK_int).congr
    isSemimartingale_semimartIntegral ?_
  filter_upwards [h_assoc] with ω hω t
  rw [semimartIntegral_bot, semimartIntegral_bot, Pi.zero_apply, hω t]

/-- **σ-martingales are the integrals against local martingales** (Émery): `X` is a σ-martingale
if and only if it is a semimartingale with `X - X_⊥ = ∫ V dM` for a local martingale `M` and a
predictable real process `V ∈ L(M)`. For a σ-martingale, `M = ∫ H dX` and `V = H⁻¹`. -/
theorem isSigmaMartingale_iff_exists_isLocalMartingale {X : ι → Ω → F} :
    IsSigmaMartingale X 𝓕 P ↔ IsSemimartingale X 𝓕 P ∧
      ∃ (M : ι → Ω → F) (V : ι → Ω → ℝ), IsLocalMartingale M 𝓕 P ∧ StronglyAdapted 𝓕 M ∧
        (∀ ω, IsCadlag (M · ω)) ∧ IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V M 𝓕 P ∧
        ∀ᵐ ω ∂P, ∀ t, X t ω - X ⊥ ω = (V ●[𝓕, P] M) t ω := by
  refine ⟨fun hX ↦ ?_, fun ⟨hX, M, V, hM, hM_ad, hM_cadlag, hV, h⟩ ↦ ?_⟩
  · obtain ⟨hXs, H, hH_pos, hH, hM⟩ := hX
    have hMs := isSemimartingale_semimartIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) (V := H)
      (X := X) (𝓕 := 𝓕) (P := P)
    -- `V = H⁻¹` and `V H = 1`
    set V : ι → Ω → ℝ := fun t ω ↦ (H t ω)⁻¹ with hV_def
    have hV : IsStronglyPredictable 𝓕 V :=
      hH.isStronglyPredictable.measurable.inv.stronglyMeasurable
    have hVH : (fun t ω ↦ V t ω • H t ω) = fun _ _ ↦ (1 : ℝ) := by
      ext t ω
      rw [hV_def, smul_eq_mul, inv_mul_cancel₀ (hH_pos t ω).ne']
    have h_one_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖(fun _ _ ↦ (1 : ℝ)) s ω‖) '' Iic t) :=
      ⟨1, by rintro _ ⟨s, _, rfl⟩; simp⟩
    have h_one := hXs.isSemimartIntegrable_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (isStronglyPredictable_const 𝓕 1) h_one_bdd
    have hVH_int : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ)
        (fun t ω ↦ V t ω • H t ω) X 𝓕 P := hVH ▸ h_one
    obtain ⟨hV_int, h_assoc⟩ := hH.isSemimartIntegrable_semimartIntegral hXs hV hVH_int
    rw [hVH] at h_assoc
    refine ⟨hXs, _, V, hM, hMs.stronglyAdapted, hMs.isCadlag, hV_int, ?_⟩
    filter_upwards [h_assoc, hXs.semimartIntegral_eq_stochIntegral_of_bddAbove
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (isStronglyPredictable_const 𝓕 1) h_one_bdd,
      hXs.ae_stochIntegral_lsmul_one] with ω h₁ h₂ h₃ t
    rw [h₁ t, h₂ t, h₃ t]
  · refine (hM.isSigmaMartingale_semimartIntegral hM_ad hM_cadlag hV).congr hX ?_
    filter_upwards [h] with ω hω t
    rw [hω t, semimartIntegral_bot, Pi.zero_apply, sub_zero]

end SigmaMartingale

end ProbabilityTheory
