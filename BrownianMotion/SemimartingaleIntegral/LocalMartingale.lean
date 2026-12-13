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

The integral of a bounded predictable real process `K` against a local martingale `M` with values
in a Hilbert space is a local martingale. For a predictable real process `V ∈ L(M)`, the integral
`∫ V dM` need not be a local martingale, but it is a σ-martingale: for the predictable process
`H = (1 + |V|)⁻¹ > 0`, `∫ H d(∫ V dM) = ∫ H V dM` is a local martingale.

## Main definitions

* `ProbabilityTheory.IsSigmaMartingale X 𝓕 P`: `X` is a semimartingale and `∫ H dX` is a local
  martingale for some predictable real process `H > 0` in `L(X)`.

## Main statements

* `ProbabilityTheory.HasLocallyIntegrableVariation.isLocalMartingale_stieltjesIntegralProcess`: the
  Stieltjes integral of a bounded predictable real process against a local martingale with
  locally integrable variation is a local martingale.
* `ProbabilityTheory.IsLocalMartingale.isLocalMartingale_semimartIntegral`: the integral of a
  bounded predictable real process against a local martingale is a local martingale.
* `ProbabilityTheory.IsLocalMartingale.isSigmaMartingale_semimartIntegral`: the integral of a
  predictable real process `V ∈ L(M)` against a local martingale `M` is a σ-martingale.

## Implementation notes

A local martingale is `M = N + A` with `N` locally square integrable and `A` a local martingale
with finite variation and locally integrable variation (He-Wang-Yan 7.17). The integral against `N`
is locally square integrable. For `A` with integrable variation, `E[∫_{(⊥, t]} H dA]` is the same
expectation for the compensator of `A`, which vanishes, for every bounded predictable `H`
(`HasIntegrableVariation.integral_stieltjesIntegral_compensator`); with `H = 1_{(s, t] × G} K`,
`G ∈ 𝓕 s`, this is the martingale property of `∫ K dA`. In a Hilbert space, the expectations are
tested against the continuous linear forms `φ`, and `φ (∫ K dA) = ∫ K d(φ ∘ A)`.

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
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

/-! ### Integrals against local martingales with finite variation -/

section FiniteVariation

/-- For a local martingale `A` with integrable variation and values in a Hilbert space and a
predictable real `H` with `|H| ≤ 1`, `E[∫_{(⊥, t]} H dA] = 0`.

For a real `A`, it is the same expectation for the compensator of `A`, which vanishes
(`HasIntegrableVariation.integral_stieltjesIntegral_compensator`). In general, a continuous linear
form `φ` maps it to `E[∫_{(⊥, t]} H d(φ ∘ A)] = 0`. -/
lemma HasIntegrableVariation.integral_stieltjesIntegral_eq_zero {A : ι → Ω → F}
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hA_mart : IsLocalMartingale A 𝓕 P) {H : ι → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H)
    (hH_le : ∀ t ω, |H t ω| ≤ 1) (t : ι) :
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω) (A · ω) t ∂P = 0 := by
  have hA_fv := hA_iv.hasFiniteVariation
  have hAs : IsSemimartingale A 𝓕 P := hA_fv.isSemimartingale hA
  have hH_norm (t : ι) (ω : Ω) : ‖H t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hH_le t ω)
  have hH_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖H s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hH_norm s ω⟩
  have hH_path (ω : Ω) : StronglyMeasurable (H · ω) :=
    (hH.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hX_ad := stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hA hA_fv hH
    (stieltjesIntegrable_of_norm_le_one hH_path hH_norm)
  have hX_iv := hA_iv.hasIntegrableVariation_stieltjesIntegralProcess
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hH_path hH_norm
  have hX_int : Integrable (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω)
      (A · ω) t) P := hX_iv.integrable_of_bot_eq_zero hX_ad stieltjesIntegralProcess_bot t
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

omit [Approximable 𝓕 P] [InnerProductSpace ℝ F] in
/-- **The integral of a bounded predictable process against a process with integrable variation
whose integrals have zero expectation is a martingale**: let `A` be an adapted process with
integrable variation such that `E[∫_{(⊥, t]} H dA] = 0` for every bounded predictable real `H`.
For a predictable real process `K` with `|K| ≤ 1`, `∫ K dA` is a martingale. -/
lemma HasIntegrableVariation.martingale_stieltjesIntegralProcess_of_integral_eq_zero
    [NormedSpace ℝ F] {A : ι → Ω → F} (hA_iv : HasIntegrableVariation A P)
    (hA : StronglyAdapted 𝓕 A)
    (h_zero : ∀ H : ι → Ω → ℝ, IsStronglyPredictable 𝓕 H → (∀ t ω, |H t ω| ≤ 1) → ∀ t,
      ∫ ω, stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω) (A · ω) t ∂P = 0)
    {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K) (hK_le : ∀ t ω, |K t ω| ≤ 1) :
    Martingale (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K A) 𝓕 P := by
  classical
  have hA_fv := hA_iv.hasFiniteVariation
  have hK_norm (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  have hKA : StieltjesIntegrable K A :=
    hK.isStronglyProgressive.stieltjesIntegrable hA_fv fun ω t ↦ ⟨1, fun s _ ↦ hK_norm s ω⟩
  set X := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K A with hX_def
  have hK_path (ω : Ω) : StronglyMeasurable (K · ω) :=
    (hK.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hX_ad : StronglyAdapted 𝓕 X :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA hA_fv hK hKA
  have hX_iv : HasIntegrableVariation X P :=
    hA_iv.hasIntegrableVariation_stieltjesIntegralProcess hK_path hK_norm
  have hX_int := hX_iv.integrable_of_bot_eq_zero hX_ad stieltjesIntegralProcess_bot
  refine ⟨hX_ad, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hX_int t)
    (fun G _ _ ↦ (hX_int s).integrableOn) (fun G hG _ ↦ ?_) (hX_ad s).aestronglyMeasurable).symm
  -- the integrand `H = 1_{(s, t] × G} K`
  set H : ι → Ω → ℝ := fun u ω ↦ (Ioc s t ×ˢ G).indicator (fun p ↦ K p.1 p.2) (u, ω) with hH_def
  have hH : IsStronglyPredictable 𝓕 H :=
    hK.indicator (measurableSet_predictable_Ioc_prod s t hG)
  have hH_le (u : ι) (ω : Ω) : |H u ω| ≤ 1 := by
    simp only [hH_def, Set.indicator_apply]
    split_ifs
    · exact hK_le u ω
    · simp
  have h_path (ω : Ω) : stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (H · ω) (A · ω) t
      = G.indicator (fun ω ↦ X t ω - X s ω) ω := by
    by_cases hω : ω ∈ G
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
  have hG' : MeasurableSet G := 𝓕.le s _ hG
  have h := h_zero H hH hH_le t
  simp_rw [h_path] at h
  rw [integral_indicator hG', integral_sub (hX_int t).integrableOn (hX_int s).integrableOn,
    sub_eq_zero] at h
  exact h.symm

/-- **The integral of a bounded predictable process against a local martingale with integrable
variation is a martingale**, for values in a Hilbert space. -/
theorem HasIntegrableVariation.martingale_stieltjesIntegralProcess {A : ι → Ω → F}
    (hA_iv : HasIntegrableVariation A P) (hA : StronglyAdapted 𝓕 A)
    (hA_mart : IsLocalMartingale A 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hK_le : ∀ t ω, |K t ω| ≤ 1) :
    Martingale (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K A) 𝓕 P :=
  hA_iv.martingale_stieltjesIntegralProcess_of_integral_eq_zero hA
    (fun _ hH hH_le t ↦ hA_iv.integral_stieltjesIntegral_eq_zero hA hA_mart hH hH_le t) hK hK_le

/-- **The integral of a bounded predictable process against a local martingale with finite
variation is a local martingale**: for a local martingale `A` with finite variation and locally
integrable variation, with values in a Hilbert space, and a predictable real process `K` with
`|K| ≤ 1`, `∫ K dA` is a local martingale. -/
theorem HasLocallyIntegrableVariation.isLocalMartingale_stieltjesIntegralProcess {A : ι → Ω → F}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hA_mart : IsLocalMartingale A 𝓕 P) {K : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) (hK_le : ∀ t ω, |K t ω| ≤ 1) :
    IsLocalMartingale (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K A) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hA_int
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h ⊢
  rw [stopIndicator_stieltjesIntegralProcess hA_fv]
  have hτn := hτ.isStoppingTime n
  have hAn : StronglyAdapted 𝓕 (stopIndicator (τ n) A) :=
    stronglyAdapted_stopIndicator hA hA_fv.isRightContinuous hτn
  have hK_norm (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  exact ⟨HasIntegrableVariation.martingale_stieltjesIntegralProcess (h n) hAn
    (hA_mart.stopIndicator hτn) hK hK_le,
    isCadlag_stieltjesIntegralProcess (h n).1 (hK.isStronglyProgressive.stieltjesIntegrable (h n).1
      fun ω t ↦ ⟨1, fun s _ ↦ hK_norm s ω⟩)⟩

end FiniteVariation

/-! ### Integrals against local martingales -/

section LocalMartingale

/-- **The integral of a bounded predictable process against a local martingale is a local
martingale**, up to indistinguishability: for a local martingale `M` with values in a Hilbert space
and a predictable real process `K` with `|K| ≤ 1`, `∫ K dM` is indistinguishable from a local
martingale.

`M = N + A` with `N` locally square integrable and `A` a local martingale with locally integrable
variation (`IsLocalMartingale.exists_isLocallySquareIntegrable_add`): `∫ K dN` is locally square
integrable and `∫ K dA` is a local martingale
(`HasLocallyIntegrableVariation.isLocalMartingale_stieltjesIntegralProcess`). -/
theorem IsLocalMartingale.exists_isLocalMartingale_stochIntegral {M : ι → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hK_le : ∀ t ω, |K t ω| ≤ 1) :
    ∃ Y : ι → Ω → F, IsLocalMartingale Y 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K M 𝓕 P t ω := by
  have hK_norm (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_norm s ω⟩
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, -, hA_mart, hA_ad, hA_fv, hA_int, -, hMNA⟩ :=
    hM.exists_isLocallySquareIntegrable_add hM_ad hM_cadlag one_pos
  -- the integral against `N`
  obtain ⟨Y, hY, -, -, -, hY_eq⟩ := hN.exists_isLocallySquareIntegrable_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hN_ad hN_cadlag hK hK_norm
  have hY_mart : IsLocalMartingale Y 𝓕 P := hY.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  -- the integral against `A`
  have hS_mart := hA_int.isLocalMartingale_stieltjesIntegralProcess hA_ad hA_fv hA_mart hK hK_le
  have hS_eq := hA_fv.stochIntegral_ae_eq_stieltjesIntegralProcess
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (P := P) hA_ad hK
    (IsControlIntegrable.of_bddAbove (A := variationProcess A ⊥) hK hK_bdd).lintegral_ne_top
  -- additivity in the integrator
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  have h_add := hNs.stochIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (hA_fv.isSemimartingale hA_ad) hK hK_bdd
  refine ⟨Y + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K A, hY_mart.add hS_mart, ?_⟩
  rw [hMNA]
  filter_upwards [hY_eq, hS_eq, h_add] with ω h₁ h₂ h₃ t
  simp only [Pi.add_apply]
  rw [h₁ t, ← h₂ t, h₃ t]

/-- **The integral of a bounded predictable process against a local martingale is a local
martingale**: for a local martingale `M` with values in a Hilbert space and a bounded predictable
real process `K`, `∫ K dM` is a local martingale. -/
theorem IsLocalMartingale.isLocalMartingale_semimartIntegral {M : ι → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K) {C : ℝ}
    (hK_le : ∀ t ω, |K t ω| ≤ C) :
    IsLocalMartingale (K ●[𝓕, P] M) 𝓕 P := by
  have hMs : IsSemimartingale M 𝓕 P := hM.isSemimartingale hM_ad hM_cadlag
  have hJ := isSemimartingale_semimartIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) (V := K)
    (X := M) (𝓕 := 𝓕) (P := P)
  -- `K = c K'` with `|K'| ≤ 1`
  set c : ℝ := max C 1 with hc_def
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K' : ι → Ω → ℝ := fun t ω ↦ c⁻¹ * K t ω with hK'_def
  have hK' : IsStronglyPredictable 𝓕 K' := hK.const_mul c⁻¹
  have hK'_le (t : ι) (ω : Ω) : |K' t ω| ≤ 1 := by
    rw [hK'_def, abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
    exact (hK_le t ω).trans (le_max_left _ _)
  have hcK' : c • K' = K := by
    ext t ω
    simp [hK'_def, ← mul_assoc, mul_inv_cancel₀ hc.ne']
  obtain ⟨Y, hY, hY_eq⟩ := hM.exists_isLocalMartingale_stochIntegral hM_ad hM_cadlag hK' hK'_le
  have h_smul := hMs.stochIntegral_smul (B := ContinuousLinearMap.lsmul ℝ ℝ) hK'
    (fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK'_le s ω)⟩) c
  rw [hcK'] at h_smul
  refine (hY.const_smul c).congr hJ.stronglyAdapted hJ.isCadlag ?_
  filter_upwards [hY_eq, h_smul, hMs.semimartIntegral_eq_stochIntegral_of_bddAbove
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hK fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸
      (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩] with ω h₁ h₂ h₃ t
  rw [Pi.smul_apply, Pi.smul_apply, h₁ t, h₃ t, h₂ t]

end LocalMartingale

/-! ### σ-martingales -/

section SigmaMartingale

/-- A process `X` is a **σ-martingale** if it is a semimartingale and `∫ H dX` is a local
martingale for some predictable real process `H > 0` in `L(X)`. -/
def IsSigmaMartingale (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  IsSemimartingale X 𝓕 P ∧ ∃ H : ι → Ω → ℝ, (∀ t ω, 0 < H t ω) ∧
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P ∧
    IsLocalMartingale (H ●[𝓕, P] X) 𝓕 P

omit [IsFiniteMeasure P] [CompleteSpace F] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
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

/-- **The integral against a local martingale is a σ-martingale**: for a local martingale `M` with
values in a Hilbert space and a predictable real process `V ∈ L(M)`, `∫ V dM` is a σ-martingale.
For `H = (1 + |V|)⁻¹ > 0`, `∫ H d(∫ V dM) = ∫ H V dM` is a local martingale, since `|H V| ≤ 1`. -/
theorem IsLocalMartingale.isSigmaMartingale_semimartIntegral {M : ι → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {V : ι → Ω → ℝ}
    (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V M 𝓕 P) :
    IsSigmaMartingale (V ●[𝓕, P] M) 𝓕 P := by
  have hMs : IsSemimartingale M 𝓕 P := hM.isSemimartingale hM_ad hM_cadlag
  have hJ := isSemimartingale_semimartIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) (V := V)
    (X := M) (𝓕 := 𝓕) (P := P)
  set H : ι → Ω → ℝ := fun t ω ↦ (1 + |V t ω|)⁻¹ with hH_def
  have hH_pos (t : ι) (ω : Ω) : 0 < H t ω := inv_pos.2 (by positivity)
  have hg : Continuous fun x : ℝ ↦ (1 + |x|)⁻¹ :=
    (continuous_const.add continuous_abs).inv₀ fun x ↦ (by positivity : (0 : ℝ) < 1 + |x|).ne'
  have hH : IsStronglyPredictable 𝓕 H := hg.comp_stronglyMeasurable hV.isStronglyPredictable
  have hH_le (t : ι) (ω : Ω) : |H t ω| ≤ 1 := by
    rw [abs_of_pos (hH_pos t ω)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hHV_le (t : ι) (ω : Ω) : |H t ω * V t ω| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hH_pos t ω), hH_def, inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have hH_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖H s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hH_le s ω)⟩
  -- `∫ H d(∫ V dM) = ∫ H V dM`
  obtain ⟨-, h_assoc⟩ := hV.smul_left hMs hH hH_le
  have hHV := hM.isLocalMartingale_semimartIntegral hM_ad hM_cadlag (K := fun t ω ↦ H t ω • V t ω)
    (hH.smul hV.isStronglyPredictable) hHV_le
  refine ⟨hJ, H, hH_pos, hJ.isSemimartIntegrable_of_bddAbove hH hH_bdd, ?_⟩
  refine hHV.congr isSemimartingale_semimartIntegral.stronglyAdapted
    isSemimartingale_semimartIntegral.isCadlag ?_
  filter_upwards [h_assoc, hJ.semimartIntegral_eq_stochIntegral_of_bddAbove
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hH hH_bdd] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

end SigmaMartingale

end ProbabilityTheory
