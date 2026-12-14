/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.SemimartingaleIntegral.Emery
public import BrownianMotion.SquareIntegrable.KunitaWatanabe

/-! # Properties of the decomposition integral

This file proves the properties of the integral `V ●ᵈ[B; 𝓕, P] X`
(`ProbabilityTheory.decompositionIntegral`) of a process `V` integrable for a decomposition of a
semimartingale `X` (`ProbabilityTheory.IsDecompositionIntegrable`), with values in Hilbert spaces,
which are used to build the stochastic integral `semimartIntegral`
(`SemimartingaleIntegral/Integral.lean`) and its API. The decomposition integral is a construction
step: it agrees with `semimartIntegral`
(`IsSemimartingale.isSemimartIntegrable_of_isDecompositionIntegrable`), whose API contains its other
properties. The proofs go through a decomposition `X = X_⊥ + N + A` as in the definition: the
integral is the sum of the integral with respect to a control process of the locally
square-integrable martingale `N` and of the pathwise Stieltjes integral against `A`.

## Main statements

* `ProbabilityTheory.HasFiniteVariation.decompositionIntegral_ae_eq_stieltjesIntegralProcess`:
  against a process of finite variation, the integral is the pathwise Stieltjes integral.
* `ProbabilityTheory.IsLocallySquareIntegrable.decompositionIntegral_ae_eq_stochIntegral`: against a
  locally square-integrable martingale, the integral is the integral with respect to its control
  process.
* `ProbabilityTheory.IsSemimartingale.ae_decompositionIntegral_add_right`: linearity in the
  integrator.
* `ProbabilityTheory.IsSemimartingale.exists_isControlProcess_isDecompositionIntegrable`: the class
  of integrands contains the processes integrable with respect to some control process of `X`.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {B : E →L[ℝ] F →L[ℝ] G} {X N A : ι → Ω → F} {V : ι → Ω → E}

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

omit [NormedSpace ℝ E] in
/-- Every process satisfies the integrability condition of `IsDecompositionIntegrable` against the
zero martingale. -/
private lemma ae_lintegral_zero_ne_top (V : ι → Ω → E) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation (0 : ι → Ω → F) P 𝓕 · ω)) ≠ ∞ := by
  filter_upwards [ae_predQuadVariation_zero (E := F) (P := P) (𝓕 := 𝓕)] with ω hω t
  have h_zero : (predQuadVariation (0 : ι → Ω → F) P 𝓕 · ω) = fun _ ↦ 0 := funext hω
  simp [h_zero]

/-! ### Integrators of finite variation and martingales -/

section Basic

omit [NormedSpace ℝ E] in
/-- **Integrability against a process of finite variation**: for an adapted process `A` with finite
variation, a predictable process `V` integrable against `dA` along every path is integrable for a
decomposition of `A`. -/
theorem HasFiniteVariation.isDecompositionIntegrable (hA_ad : StronglyAdapted 𝓕 A)
    (hA : HasFiniteVariation A) (hV : IsStronglyPredictable 𝓕 V) (hVA : StieltjesIntegrable V A) :
    IsDecompositionIntegrable V A 𝓕 P := by
  refine ⟨0, fun t ω ↦ A t ω + -A ⊥ ω,
    isLocallySquareIntegrable_const_of_stronglyMeasurable (f := 0) stronglyMeasurable_zero,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ IsCadlag.const,
    hA_ad.add fun t ↦ (hA_ad.stronglyMeasurable_le bot_le).neg,
    hA.add (hasFiniteVariation_const_fun _), ae_of_all _ fun ω t ↦ by simp, hV,
    ae_lintegral_zero_ne_top V, (stieltjesIntegrable_add_const_iff hA _).2 hVA⟩

/-- **The integral against a process of finite variation is the Stieltjes integral**: for an
adapted process `A` with finite variation and a predictable process `V` integrable against `dA`
along every path, `∫ B (V, dA)` is the pathwise Stieltjes integral, up to indistinguishability. -/
theorem HasFiniteVariation.decompositionIntegral_ae_eq_stieltjesIntegralProcess
    (hA_ad : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A) (hV : IsStronglyPredictable 𝓕 V)
    (hVA : StieltjesIntegrable V A) :
    ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] A) t ω = stieltjesIntegralProcess B V A t ω := by
  have hAs : IsSemimartingale A 𝓕 P := hA.isSemimartingale hA_ad
  filter_upwards [hAs.decompositionIntegral_indistinguishable (B := B) (N := 0)
    (A := fun t ω ↦ A t ω + -A ⊥ ω)
    (isLocallySquareIntegrable_const_of_stronglyMeasurable (f := 0) stronglyMeasurable_zero)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ IsCadlag.const)
    (hA_ad.add fun t ↦ (hA_ad.stronglyMeasurable_le bot_le).neg)
    (hA.add (hasFiniteVariation_const_fun _)) (ae_of_all _ fun ω t ↦ by simp) hV
    (ae_lintegral_zero_ne_top V)
    ((stieltjesIntegrable_add_const_iff hA _).2 hVA)]
    with ω hω t
  rw [hω t, show (0 : ι → Ω → F) = fun _ ↦ 0 from rfl, stochIntegral_const_right,
    stieltjesIntegralProcess_add_const hA, Pi.zero_apply, Pi.zero_apply, zero_add]

omit [NormedSpace ℝ E] in
/-- **Integrability against a locally square-integrable martingale**: for an adapted locally
square-integrable martingale `M` with càdlàg paths, a predictable process `V` with almost surely
`∫ ‖V‖² d⟨M⟩ < ∞` on every interval `(⊥, t]` is integrable for a decomposition of `M`. -/
theorem IsLocallySquareIntegrable.isDecompositionIntegrable {M : ι → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) ≠ ∞) :
    IsDecompositionIntegrable V M 𝓕 P :=
  ⟨M, fun _ ω ↦ -M ⊥ ω, hM, hM_ad, hM_cadlag,
    fun t ↦ (hM_ad.stronglyMeasurable_le bot_le).neg, hasFiniteVariation_const_fun _,
    ae_of_all _ fun ω t ↦ by beta_reduce; abel, hV, hVM, stieltjesIntegrable_const _⟩

/-- **The integral against a locally square-integrable martingale** `M` is the integral with
respect to its control process, up to indistinguishability. -/
theorem IsLocallySquareIntegrable.decompositionIntegral_ae_eq_stochIntegral {M : ι → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] M) t ω = stochIntegral B V M 𝓕 P t ω := by
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hM_ad
      hM_cadlag
  filter_upwards [hMs.decompositionIntegral_indistinguishable (B := B) hM hM_ad hM_cadlag
    (fun t ↦ (hM_ad.stronglyMeasurable_le bot_le).neg) (hasFiniteVariation_const_fun _)
    (ae_of_all _ fun ω t ↦ by rw [Pi.neg_apply]; abel) hV hVM (stieltjesIntegrable_const _)]
    with ω hω t
  rw [hω t, stieltjesIntegralProcess_apply]
  simp

end Basic

/-! ### Linearity in the integrator -/

section AddRight

variable {X₁ X₂ : ι → Ω → F}

omit [NormedSpace ℝ E] in
/-- The integrability condition of `IsDecompositionIntegrable` against `N₁` and against `N₂` implies
the one against `N₁ + N₂`, since `2 ⟨N₁⟩ + 2 ⟨N₂⟩ - ⟨N₁ + N₂⟩ = ⟨N₁ - N₂⟩` is nondecreasing. -/
lemma IsLocallySquareIntegrable.ae_lintegral_add_ne_top {N₁ N₂ : ι → Ω → F}
    (hN₁ : IsLocallySquareIntegrable N₁ 𝓕 P) (hN₁_cadlag : ∀ ω, IsCadlag (N₁ · ω))
    (hN₂ : IsLocallySquareIntegrable N₂ 𝓕 P) (hN₂_cadlag : ∀ ω, IsCadlag (N₂ · ω))
    (hV : IsStronglyPredictable 𝓕 V)
    (hVN₁ : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N₁ P 𝓕 · ω)) ≠ ∞)
    (hVN₂ : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N₂ P 𝓕 · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation (N₁ + N₂) P 𝓕 · ω)) ≠ ∞ := by
  refine ae_lintegral_predQuadVariation_ne_top_of_add_jumpSqSumReal ?_
  replace hVN₁ := hN₁.ae_lintegral_predQuadVariation_add_jumpSqSumReal_ne_top hN₁_cadlag hV hVN₁
  replace hVN₂ := hN₂.ae_lintegral_predQuadVariation_add_jumpSqSumReal_ne_top hN₂_cadlag hV hVN₂
  have h_one {M : ι → Ω → F} (t : ι) (ω : Ω) :
      stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun _ _ ↦ ‖(1 : ℝ)‖ ^ 2)
        (predQuadVariation M P 𝓕) t ω = predQuadVariation M P 𝓕 t ω := by
    have h := stieltjesIntegral_const (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
      (f := (predQuadVariation M P 𝓕 · ω)) (t := t)
      ((monotone_predQuadVariation ω).monotoneOn univ).locallyBoundedVariationOn
      (isCadlag_predQuadVariation ω).isRightContinuous (‖(1 : ℝ)‖ ^ 2)
    rw [stieltjesIntegralProcess_apply]
    exact h.trans (by simp)
  have h_comp : ∀ᵐ ω ∂P, Monotone (fun t ↦ 2 *
      (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun _ _ ↦ ‖(1 : ℝ)‖ ^ 2) (predQuadVariation N₁ P 𝓕) t ω
      + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun _ _ ↦ ‖(1 : ℝ)‖ ^ 2) (predQuadVariation N₂ P 𝓕) t ω)
      - predQuadVariation (N₁ + N₂) P 𝓕 t ω) := by
    filter_upwards [predQuadVariation_add_smul hN₁ hN₂ hN₁_cadlag hN₂_cadlag (-1)] with ω hω
    have h_eq : (fun t ↦ 2 *
        (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun _ _ ↦ ‖(1 : ℝ)‖ ^ 2) (predQuadVariation N₁ P 𝓕) t ω
        + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun _ _ ↦ ‖(1 : ℝ)‖ ^ 2) (predQuadVariation N₂ P 𝓕) t ω)
        - predQuadVariation (N₁ + N₂) P 𝓕 t ω)
        = (predQuadVariation (N₁ + (-1 : ℝ) • N₂) P 𝓕 · ω) := by
      ext t
      have hc : predQuadCovariation N₁ N₂ P 𝓕 t ω = (predQuadVariation (N₁ + N₂) P 𝓕 t ω
          - predQuadVariation N₁ P 𝓕 t ω - predQuadVariation N₂ P 𝓕 t ω) / 2 := rfl
      rw [h_one, h_one, hω t, hc]
      ring
    rw [h_eq]
    exact monotone_predQuadVariation ω
  refine ae_lintegral_ne_top_of_monotone_sub_predQuadVariation (hN₁.add hN₂) hN₁ hN₂
    (g := fun _ _ ↦ 1) (h := fun _ _ ↦ 1) stronglyMeasurable_const stronglyMeasurable_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) zero_le_two h_comp
    (ae_of_all _ fun ω s ↦ ?_) hV (V₁ := V) (V₂ := V) (fun s ω ↦ ?_) (fun s ω ↦ ?_)
    (fun s ω a b ↦ ?_) hVN₁ hVN₂
  · rw [one_smul, one_smul]
    change Δ ((N₁ · ω) + (N₂ · ω)) s = _
    exact jump_add ((hN₁_cadlag ω).tendsto_nhdsLT s) ((hN₂_cadlag ω).tendsto_nhdsLT s)
  · simpa using le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  · simpa using le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  · rw [one_smul, one_smul]
    calc ‖V s ω‖ₑ ^ 2 * ‖a + b‖ₑ ^ 2 ≤ ‖V s ω‖ₑ ^ 2 * (2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2) := by
          gcongr
          exact eNorm_add_sq_le a b
      _ = 2 * (‖V s ω‖ₑ ^ 2 * ‖a‖ₑ ^ 2) + 2 * (‖V s ω‖ₑ ^ 2 * ‖b‖ₑ ^ 2) := by ring
      _ ≤ 4 * (‖V s ω‖ₑ ^ 2 * ‖a‖ₑ ^ 2) + 4 * (‖V s ω‖ₑ ^ 2 * ‖b‖ₑ ^ 2) := by
          gcongr <;> norm_num

/-- **Linearity in the integrator**: a process `V` integrable with respect to `X₁` and to `X₂` is
integrable with respect to `X₁ + X₂`, and `∫ B (V, d(X₁ + X₂)) = ∫ B (V, dX₁) + ∫ B (V, dX₂)`, up
to indistinguishability. -/
theorem IsSemimartingale.ae_decompositionIntegral_add_right (hX₁ : IsSemimartingale X₁ 𝓕 P)
    (hX₂ : IsSemimartingale X₂ 𝓕 P) (hV₁ : IsDecompositionIntegrable V X₁ 𝓕 P)
    (hV₂ : IsDecompositionIntegrable V X₂ 𝓕 P) :
    IsDecompositionIntegrable V (X₁ + X₂) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] (X₁ + X₂)) t ω
        = (V ●ᵈ[B; 𝓕, P] X₁) t ω + (V ●ᵈ[B; 𝓕, P] X₂) t ω := by
  obtain ⟨N₁, A₁, hN₁, hN₁_ad, hN₁_cadlag, hA₁_ad, hA₁, hXNA₁, hV_pred, hVN₁, hVA₁⟩ := hV₁
  obtain ⟨N₂, A₂, hN₂, hN₂_ad, hN₂_cadlag, hA₂_ad, hA₂, hXNA₂, -, hVN₂, hVA₂⟩ := hV₂
  have hN_cadlag (ω : Ω) : IsCadlag ((N₁ + N₂) · ω) := (hN₁_cadlag ω).add (hN₂_cadlag ω)
  have hXNA : ∀ᵐ ω ∂P, ∀ t, (X₁ + X₂) t ω = (X₁ + X₂) ⊥ ω + (N₁ + N₂) t ω + (A₁ + A₂) t ω := by
    filter_upwards [hXNA₁, hXNA₂] with ω h₁ h₂ t
    simp only [Pi.add_apply]
    rw [h₁ t, h₂ t]
    abel
  have hVN := hN₁.ae_lintegral_add_ne_top hN₁_cadlag hN₂ hN₂_cadlag hV_pred hVN₁ hVN₂
  have hVA : StieltjesIntegrable V (A₁ + A₂) := fun ω t ↦ by
    change (stieltjesMeasureIic ((A₁ · ω) + (A₂ · ω)) t).Integrable _
    rw [stieltjesMeasureIic_add (hA₁.locallyBoundedVariationOn ω) (hA₁.isRightContinuous ω)
      (hA₂.locallyBoundedVariationOn ω) (hA₂.isRightContinuous ω)]
    exact (hVA₁ ω t).add_vectorMeasure (hVA₂ ω t)
  refine ⟨⟨N₁ + N₂, A₁ + A₂, hN₁.add hN₂, hN₁_ad.add hN₂_ad, hN_cadlag, hA₁_ad.add hA₂_ad,
    hA₁.add hA₂, hXNA, hV_pred, hVN, hVA⟩, ?_⟩
  obtain ⟨C₁, hC₁, hVC₁⟩ := hN₁.isStochIntegrable_of_ae (B := B) hN₁_ad hN₁_cadlag hV_pred hVN₁
  obtain ⟨C₂, hC₂, hVC₂⟩ := hN₂.isStochIntegrable_of_ae (B := B) hN₂_ad hN₂_cadlag hV_pred hVN₂
  filter_upwards [(hX₁.add hX₂).decompositionIntegral_indistinguishable (B := B) (hN₁.add hN₂)
      (hN₁_ad.add hN₂_ad) hN_cadlag (hA₁_ad.add hA₂_ad) (hA₁.add hA₂) hXNA hV_pred hVN hVA,
    hX₁.decompositionIntegral_indistinguishable (B := B) hN₁ hN₁_ad hN₁_cadlag hA₁_ad hA₁ hXNA₁
      hV_pred hVN₁ hVA₁,
    hX₂.decompositionIntegral_indistinguishable (B := B) hN₂ hN₂_ad hN₂_cadlag hA₂_ad hA₂ hXNA₂
      hV_pred hVN₂ hVA₂,
    (ProbabilityTheory.stochIntegral_add_right (fun ω ↦ (hN₁_cadlag ω).isRightContinuous)
      (fun t ↦ (hN₁_ad t).mono (𝓕.le t)) (fun ω ↦ (hN₂_cadlag ω).isRightContinuous)
      (fun t ↦ (hN₂_ad t).mono (𝓕.le t)) hC₁ hC₂ hVC₁ hVC₂).2] with ω h h₁ h₂ h_add t
  rw [h t, h₁ t, h₂ t, h_add t, stieltjesIntegralProcess_add_right hA₁ hA₂ hVA₁ hVA₂,
    Pi.add_apply, Pi.add_apply]
  abel

omit [NormedSpace ℝ E] in
/-- **Adding a process constant in time to the integrator** does not change the class of
integrands. -/
theorem IsDecompositionIntegrable.add_const (hV : IsDecompositionIntegrable V X 𝓕 P) (c : Ω → F) :
    IsDecompositionIntegrable V (X + fun _ ↦ c) 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  refine ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA.mono fun ω hω t ↦ ?_, hV_pred, hVN, hVA⟩
  simp only [Pi.add_apply]
  rw [hω t]
  abel

end AddRight

/-! ### Control processes -/

section ControlProcess

/-- **The class `L(X)` contains the processes integrable with respect to a control process**: a
semimartingale `X` has a control process `C` such that every process integrable with respect to `C`
is integrable for a decomposition of `X`. For a decomposition `X = X_⊥ + N + A` and any control
process `C₀` of `X`, `C = C₀ + ⟨N⟩ + |A|` works. -/
theorem IsSemimartingale.exists_isControlProcess_isDecompositionIntegrable
    (hX : IsSemimartingale X 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C : ι → Ω → ℝ, IsControlProcess B X C 𝓕 P ∧
      ∀ W : ι → Ω → E, IsControlIntegrable 𝓕 C W → IsDecompositionIntegrable W X 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA⟩ := hX.exists_decomposition
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  -- the control process `C + D`, with `D = ⟨N⟩ + |A|`
  set Q : ι → Ω → ℝ := predQuadVariation N P 𝓕
  set D : ι → Ω → ℝ := fun t ω ↦ Q t ω + variationProcess A ⊥ t ω
  have hQ_mono (ω : Ω) : Monotone (Q · ω) := monotone_predQuadVariation ω
  have hQ_rc (ω : Ω) : IsRightContinuous (Q · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have hV_mono (ω : Ω) := hA.monotone_variationProcess ω
  have hV_rc (ω : Ω) := hA.hasFiniteVariation_variationProcess.isRightContinuous ω
  have hD_mono (ω : Ω) : Monotone (D · ω) := (hQ_mono ω).add (hV_mono ω)
  have hD_rc (ω : Ω) : IsRightContinuous (D · ω) := (hQ_rc ω).add (hV_rc ω)
  refine ⟨C + D, hC.add_right
    (fun t ↦ (adapted_predQuadVariation N P 𝓕 t).add
      ((hA.stronglyAdapted_variationProcess hA_ad) t).measurable)
    (fun t ω ↦ add_nonneg (predQuadVariation_nonneg t ω)
      (variationProcess_nonneg _ bot_le _)) hD_mono hD_rc, fun W hW ↦ ?_⟩
  -- the Stieltjes measure of `C + D` dominates those of `⟨N⟩` and `|A|`
  have h_meas (ω : Ω) : stieltjesMeasureOfMono ((C + D) · ω) = stieltjesMeasureOfMono (C · ω)
      + (stieltjesMeasureOfMono (Q · ω) + stieltjesMeasureOfMono (variationProcess A ⊥ · ω)) := by
    rw [show ((C + D) · ω) = fun x ↦ C x ω + D x ω from rfl,
      stieltjesMeasureOfMono_add (hC.monotone ω) (hC.isRightContinuous ω) (hD_mono ω) (hD_rc ω),
      show (D · ω) = fun x ↦ Q x ω + variationProcess A ⊥ x ω from rfl,
      stieltjesMeasureOfMono_add (hQ_mono ω) (hQ_rc ω) (hV_mono ω) (hV_rc ω)]
  have hW_le (ω : Ω) (t : ι) {μ : Measure ι} (hμ : μ ≤ stieltjesMeasureOfMono ((C + D) · ω)) :
      ∫⁻ s in Ioc ⊥ t, ‖W s ω‖ₑ ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (hW.lintegral_ne_top ω t)
      (lintegral_mono' (Measure.restrict_mono subset_rfl hμ) le_rfl)
  refine ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hW.isStronglyPredictable,
    ae_of_all _ fun ω t ↦ hW_le ω t ?_, fun ω t ↦ hA.integrable_stieltjesMeasureIic ω t
      ((hW.isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable
        measurable_prodMk_right) (hW_le ω t ?_)⟩
  · rw [h_meas]
    exact Measure.le_add_left (Measure.le_add_right le_rfl)
  · rw [h_meas]
    exact Measure.le_add_left (Measure.le_add_left le_rfl)

end ControlProcess

end ProbabilityTheory
