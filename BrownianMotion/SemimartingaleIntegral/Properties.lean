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

This file proves the main properties of the integral `V ●ᵈ[B; 𝓕, P] X`
(`ProbabilityTheory.decompositionIntegral`) of a process `V` integrable for a decomposition of a
semimartingale `X` (`ProbabilityTheory.IsDecompositionIntegrable`), with values in Hilbert spaces.
Together with `SemimartingaleIntegral/MaximalClass.lean` (linearity in the integrand, jumps, the
integral is a semimartingale) and `SemimartingaleIntegral/Memin.lean` (maximality of the class of
integrands for real processes), they make up its API, which is used to build the stochastic integral
`semimartIntegral` (`SemimartingaleIntegral/Integral.lean`). Most proofs go through a decomposition
`X = X_⊥ + N + A` as in the definition: the integral is the sum of the integral with respect to a
control process of the locally square-integrable martingale `N` and of the pathwise Stieltjes
integral against `A`.

## Main statements

* `ProbabilityTheory.IsSemimartingale.ae_isCadlag_decompositionIntegral`: the integral has càdlàg
  paths.
* `ProbabilityTheory.IsSemimartingale.decompositionIntegral_simpleProcess`: the integral extends the
  elementary integral.
* `ProbabilityTheory.HasFiniteVariation.decompositionIntegral_ae_eq_stieltjesIntegralProcess`:
  against a process of finite variation, the integral is the pathwise Stieltjes integral.
* `ProbabilityTheory.IsLocallySquareIntegrable.decompositionIntegral_ae_eq_stochIntegral`: against a
  locally square-integrable martingale, the integral is the integral with respect to its control
  process.
* `ProbabilityTheory.IsSemimartingale.ae_stoppedProcess_decompositionIntegral`: stopping the
  integrand, `(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX)`.
* `ProbabilityTheory.IsSemimartingale.ae_decompositionIntegral_stoppedProcess`,
  `ProbabilityTheory.IsSemimartingale.ae_decompositionIntegral_stopIndicator`: stopping the
  integrator, `∫ B (V, dX^τ) = (∫ B (V, dX))^τ`.
* `ProbabilityTheory.IsSemimartingale.ae_decompositionIntegral_add_right`: linearity in the
  integrator.
* `ProbabilityTheory.IsSemimartingale.tendstoUcp_decompositionIntegral`: the dominated convergence
  theorem, in ucp.
* `ProbabilityTheory.IsDecompositionIntegrable.of_norm_le`: the class of integrands is solid.
* `ProbabilityTheory.IsSemimartingale.isElementaryIntegralExtension_decompositionIntegral`,
  `ProbabilityTheory.IsElementaryIntegralExtension.ae_eq_decompositionIntegral`: the integral is an
  extension of the elementary integral to `L(X)`, linear and satisfying the dominated convergence
  theorem, and it is the only one.
* `ProbabilityTheory.IsSemimartingale.exists_isControlProcess_isDecompositionIntegrable`: `L(X)`
  contains the processes integrable with respect to some control process of `X`.
* `ProbabilityTheory.IsSemimartingale.ae_decompositionIntegral_decompositionIntegral`:
  associativity, `∫ B₁ (W, d(∫ B (V, dX))) = ∫ B₄ (B₃ (W, V), dX)`.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

/-! ### Auxiliary lemmas -/

section Auxiliary

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedAddCommGroup F]

/-- The Stieltjes measure of a path of `1_{τ > ⊥} f^τ` is at most that of the path of `f`, for a
nondecreasing right-continuous path. -/
lemma stieltjesMeasureOfMono_stopIndicator_le {f : ι → Ω → ℝ} {ω : Ω} (hf : Monotone (f · ω))
    (hf_rc : IsRightContinuous (f · ω)) (τ : Ω → WithTop ι) :
    stieltjesMeasureOfMono (stopIndicator τ f · ω) ≤ stieltjesMeasureOfMono (f · ω) := by
  rcases stopIndicator_path_cases τ f ω with h | h | ⟨a, h⟩
  · rw [h, show (0 : ι → ℝ) = fun _ ↦ 0 from rfl, stieltjesMeasureOfMono_const]
    exact Measure.zero_le _
  · rw [h]
  · rw [h, stieltjesMeasureOfMono_comp_min hf hf_rc a]
    exact Measure.restrict_le_self

omit [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] in
/-- Where the sums of the squared jumps of `X` are finite, the real sums of the squared jumps of
`1_{τ > ⊥} X^τ` are those of `X`, stopped. -/
lemma jumpSqSumReal_stopIndicator (X : ι → Ω → F) (τ : Ω → WithTop ι) {ω : Ω}
    (h : ∀ s, jumpSqSum X s ω ≠ ∞) (t : ι) :
    jumpSqSumReal (stopIndicator τ X) t ω = stopIndicator τ (jumpSqSumReal X) t ω := by
  have h' (s : ι) : jumpSqSum (stopIndicator τ X) s ω ≠ ∞ := by
    rw [jumpSqSum_stopIndicator, stopIndicator_apply]
    split_ifs
    exacts [h _, ENNReal.zero_ne_top]
  rw [jumpSqSumReal_of_ne_top h', jumpSqSum_stopIndicator, stopIndicator_apply,
    stopIndicator_apply]
  split_ifs
  · rw [jumpSqSumReal_of_ne_top h]
  · rfl

end Auxiliary

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {B : E →L[ℝ] F →L[ℝ] G} {X N A : ι → Ω → F} {V : ι → Ω → E}

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

omit [NormedSpace ℝ E] in
/-- Every process satisfies the integrability condition of `IsDecompositionIntegrable` against the
zero martingale. -/
private lemma ae_lintegral_zero_ne_top (V : ι → Ω → E) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation (0 : ι → Ω → F) P 𝓕 s ω + jumpSqSumReal (0 : ι → Ω → F) s ω))
        ≠ ∞ := by
  filter_upwards [ae_predQuadVariation_zero (E := F) (P := P) (𝓕 := 𝓕)] with ω hω t
  have h_zero : (fun s ↦ predQuadVariation (0 : ι → Ω → F) P 𝓕 s ω
      + jumpSqSumReal (0 : ι → Ω → F) s ω) = fun _ ↦ 0 := by
    ext s
    rw [hω s, show (0 : ι → Ω → F) = fun _ ↦ 0 from rfl, jumpSqSumReal_const, add_zero]
  simp [h_zero]

/-! ### First properties -/

section Basic

/-- **The integral has càdlàg paths**: almost surely, the paths of `∫ B (V, dX)` are càdlàg. -/
theorem IsSemimartingale.ae_isCadlag_decompositionIntegral (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag ((V ●ᵈ[B; 𝓕, P] X) · ω) := by
  by_cases hV : IsDecompositionIntegrable V X 𝓕 P
  · obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_decompositionIntegral (B := B) hV
    filter_upwards [hY_eq] with ω hω
    rw [show ((V ●ᵈ[B; 𝓕, P] X) · ω) = (Y · ω) from funext fun t ↦ (hω t).symm]
    exact hY.isCadlag ω
  · refine ae_of_all _ fun ω ↦ ?_
    simp only [decompositionIntegral, hV, ↓reduceDIte, Pi.zero_apply]
    exact IsCadlag.const

/-- **The integral extends the elementary integral**: for a simple process `V`,
`∫ B (V, dX) = V ●[B] X`, up to indistinguishability. -/
theorem IsSemimartingale.decompositionIntegral_simpleProcess (hX : IsSemimartingale X 𝓕 P)
    (V : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, (⇑V ●ᵈ[B; 𝓕, P] X) t ω = (V ●[B] X) t ω := by
  obtain ⟨C, hC⟩ := V.coe_bounded
  filter_upwards [hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B)
      V.isStronglyPredictable fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hC s ω⟩,
    hX.stochIntegral_simpleProcess (B := B) V] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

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
`∫ ‖V‖² d(⟨M⟩ + Σ ‖ΔM‖²) < ∞` on every interval `(⊥, t]` is integrable for a decomposition of
`M`. -/
theorem IsLocallySquareIntegrable.isDecompositionIntegrable {M : ι → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) ≠ ∞) :
    IsDecompositionIntegrable V M 𝓕 P :=
  ⟨M, fun _ ω ↦ -M ⊥ ω, hM, hM_ad, hM_cadlag,
    fun t ↦ (hM_ad.stronglyMeasurable_le bot_le).neg, hasFiniteVariation_const_fun _,
    ae_of_all _ fun ω t ↦ by beta_reduce; abel, hV, hVM, stieltjesIntegrable_const _⟩

/-- **The integral against a locally square-integrable martingale** `M` is the integral with
respect to its control process, up to indistinguishability. -/
theorem IsLocallySquareIntegrable.decompositionIntegral_ae_eq_stochIntegral {M : ι → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) ≠ ∞) :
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

/-! ### Stopping -/

section Stopping

variable {τ : Ω → WithTop ι}

omit [NormedSpace ℝ E] in
/-- Stopping `N` preserves the integrability condition of `IsDecompositionIntegrable`: if
`∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` on every interval `(⊥, t]`, the same holds for `1_{τ > ⊥} N^τ`. -/
lemma IsLocallySquareIntegrable.ae_lintegral_stopIndicator_ne_top
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hτ : IsStoppingTime 𝓕 τ)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation (stopIndicator τ N) P 𝓕 s ω
        + jumpSqSumReal (stopIndicator τ N) s ω)) ≠ ∞ := by
  filter_upwards [hVN, predQuadVariation_stopIndicator hN hN_cadlag hτ, hN.ae_jumpSqSum_ne_top]
    with ω hω hQ hJ t
  set f : ι → Ω → ℝ := fun s ω ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω
  have h_eq : (fun s ↦ predQuadVariation (stopIndicator τ N) P 𝓕 s ω
      + jumpSqSumReal (stopIndicator τ N) s ω) = (stopIndicator τ f · ω) := by
    ext s
    rw [hQ s, jumpSqSumReal_stopIndicator N τ hJ s, stopIndicator_apply, stopIndicator_apply,
      stopIndicator_apply]
    split_ifs <;> simp [f]
  rw [h_eq]
  refine ne_top_of_le_ne_top (hω t) (lintegral_mono' (Measure.restrict_mono subset_rfl
    (stieltjesMeasureOfMono_stopIndicator_le ?_ ?_ τ)) le_rfl)
  · exact (monotone_predQuadVariation ω).add (monotone_jumpSqSumReal ω)
  · exact (isCadlag_predQuadVariation ω).isRightContinuous.add (isRightContinuous_jumpSqSumReal ω)

/-- **Stopping the integrand**: for `V` integrable with respect to `X` and a stopping time `τ`,
`1_{[[⊥, τ]]} V` is integrable with respect to `X` and
`(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX)`, up to indistinguishability. -/
theorem IsSemimartingale.ae_stoppedProcess_decompositionIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsDecompositionIntegrable V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsDecompositionIntegrable (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (V ●ᵈ[B; 𝓕, P] X) τ t ω
        = ((fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) ●ᵈ[B; 𝓕, P] X) t ω := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  set U : ι → Ω → E := fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0 with hU_def
  have hU_le (t : ι) (ω : Ω) : ‖U t ω‖ ≤ ‖V t ω‖ := by
    simp only [hU_def]
    split_ifs <;> simp
  have hU_pred : IsStronglyPredictable 𝓕 U := hV_pred.ite_le hτ
  have hUN := ae_lintegral_ne_top_of_norm_le hVN hU_le
  have hUA : StieltjesIntegrable U A :=
    hVA.of_norm_le hA hU_pred.isStronglyProgressive 1 (by simpa using hU_le)
  refine ⟨⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hU_pred, hUN, hUA⟩, ?_⟩
  obtain ⟨C, hC, hVC⟩ := hN.isStochIntegrable_of_ae (B := B) hN_ad hN_cadlag hV_pred hVN
  filter_upwards [hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA
      hXNA
      hV_pred hVN hVA,
    hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA hU_pred hUN
        hUA,
    ProbabilityTheory.ae_stoppedProcess_stochIntegral hN_cadlag (fun t ↦ (hN_ad t).mono (𝓕.le t))
      hC hVC hτ] with ω h₁ h₂ h₃ t
  rw [h₂ t, ← h₃ t, stieltjesIntegralProcess_indicator_le hA τ,
    stoppedProcess_eq_stopIndicator_add (V ●ᵈ[B; 𝓕, P] X) τ,
    stoppedProcess_eq_stopIndicator_add (stochIntegral B V N 𝓕 P) τ]
  simp only [Pi.add_apply, decompositionIntegral_bot, stochIntegral_bot, Set.indicator_zero',
    Pi.zero_apply, add_zero, stopIndicator_apply]
  split_ifs
  · rw [h₁]
  · simp

/-- **Stopping the integrator**: for `V` integrable with respect to `X` and a stopping time `τ`,
`V` is integrable with respect to `1_{τ > ⊥} X^τ` and
`∫ B (V, d(1_{τ > ⊥} X^τ)) = 1_{τ > ⊥} (∫ B (V, dX))^τ`, up to indistinguishability. -/
theorem IsSemimartingale.ae_decompositionIntegral_stopIndicator (hX : IsSemimartingale X 𝓕 P)
    (hV : IsDecompositionIntegrable V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsDecompositionIntegrable V (MeasureTheory.stopIndicator τ X) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] MeasureTheory.stopIndicator τ X) t ω
        = MeasureTheory.stopIndicator τ (V ●ᵈ[B; 𝓕, P] X) t ω := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  have hN' : IsLocallySquareIntegrable (MeasureTheory.stopIndicator τ N) 𝓕 P :=
    isStable_isSquareIntegrable.locally N hN τ hτ
  have hN'_ad : StronglyAdapted 𝓕 (MeasureTheory.stopIndicator τ N) :=
    stronglyAdapted_stopIndicator hN_ad (fun ω ↦ (hN_cadlag ω).isRightContinuous) hτ
  have hN'_cadlag := isCadlag_stopIndicator hN_cadlag hτ
  have hA'_ad : StronglyAdapted 𝓕 (MeasureTheory.stopIndicator τ A) :=
    stronglyAdapted_stopIndicator hA_ad hA.isRightContinuous hτ
  have hA' : HasFiniteVariation (MeasureTheory.stopIndicator τ A) := by
    have h := isStable_hasFiniteVariation (𝓕 := 𝓕) A hA τ hτ
    rwa [stoppedProcess_indicator_eq_stopIndicator] at h
  have hXNA' : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stopIndicator τ X t ω
      = MeasureTheory.stopIndicator τ X ⊥ ω + MeasureTheory.stopIndicator τ N t ω
        + MeasureTheory.stopIndicator τ A t ω := by
    filter_upwards [hXNA] with ω hω t
    simp only [stopIndicator_apply]
    split_ifs
    · rw [hω (min (t : WithTop ι) (τ ω)).untopA]
      simp only [WithTop.coe_bot, bot_le, min_eq_left]
      rw [← WithTop.coe_bot, WithTop.untopA_coe]
    · simp
  have hVN' := hN.ae_lintegral_stopIndicator_ne_top hN_cadlag hτ hVN
  have hVA' := hVA.stopIndicator τ
  refine ⟨⟨_, _, hN', hN'_ad, hN'_cadlag, hA'_ad, hA', hXNA', hV_pred, hVN', hVA'⟩, ?_⟩
  filter_upwards [(hX.stopIndicator hτ).decompositionIntegral_indistinguishable (B := B) hN' hN'_ad
      hN'_cadlag hA'_ad hA' hXNA' hV_pred hVN' hVA',
    hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA hV_pred hVN
      hVA,
    ProbabilityTheory.stochIntegral_stopIndicator (fun ω ↦ (hN_cadlag ω).isRightContinuous) hN_ad
      (hN.isStochIntegrable_of_ae (B := B) hN_ad hN_cadlag hV_pred hVN) hτ] with ω h₁ h₂ h₃ t
  rw [h₁ t, h₃ t, ← stopIndicator_stieltjesIntegralProcess hA τ]
  simp only [stopIndicator_apply]
  split_ifs
  · rw [h₂]
  · simp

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

/-- **Adding a process constant in time to the integrator** does not change the integral, up to
indistinguishability. -/
theorem IsSemimartingale.ae_decompositionIntegral_add_const (hX : IsSemimartingale X 𝓕 P)
    (hV : IsDecompositionIntegrable V X 𝓕 P) {c : Ω → F} (hc : StronglyMeasurable[𝓕 ⊥] c) :
    ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] (X + fun _ ↦ c)) t ω = (V ●ᵈ[B; 𝓕, P] X) t ω := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  have hXc : IsSemimartingale (X + fun _ ↦ c) 𝓕 P :=
    hX.add ((hasFiniteVariation_const_fun c).isSemimartingale fun t ↦ hc.mono (𝓕.mono bot_le))
  filter_upwards [hXc.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA
      (hXNA.mono fun ω hω t ↦ by simp only [Pi.add_apply]; rw [hω t]; abel) hV_pred hVN hVA,
    hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA hV_pred hVN
      hVA] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- **Stopping the integrator**: for `V` integrable with respect to `X` and a stopping time `τ`,
`V` is integrable with respect to `X^τ` and `∫ B (V, dX^τ) = (∫ B (V, dX))^τ`, up to
indistinguishability. -/
theorem IsSemimartingale.ae_decompositionIntegral_stoppedProcess (hX : IsSemimartingale X 𝓕 P)
    (hV : IsDecompositionIntegrable V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsDecompositionIntegrable V (MeasureTheory.stoppedProcess X τ) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] MeasureTheory.stoppedProcess X τ) t ω
        = MeasureTheory.stoppedProcess (V ●ᵈ[B; 𝓕, P] X) τ t ω := by
  obtain ⟨hV', h⟩ := hX.ae_decompositionIntegral_stopIndicator (B := B) hV hτ
  have hc : StronglyMeasurable[𝓕 ⊥] ({ω | τ ω ≤ ((⊥ : ι) : WithTop ι)}.indicator (X ⊥)) :=
    (hX.stronglyAdapted ⊥).indicator (hτ ⊥)
  rw [stoppedProcess_eq_stopIndicator_add X τ]
  refine ⟨hV'.add_const _, ?_⟩
  filter_upwards [(hX.stopIndicator hτ).ae_decompositionIntegral_add_const (B := B) hV' hc, h]
    with ω h₁ h₂ t
  rw [h₁ t, h₂ t, stoppedProcess_eq_stopIndicator_add (V ●ᵈ[B; 𝓕, P] X) τ]
  simp

end Stopping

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
    (hVN₁ : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N₁ P 𝓕 s ω + jumpSqSumReal N₁ s ω)) ≠ ∞)
    (hVN₂ : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N₂ P 𝓕 s ω + jumpSqSumReal N₂ s ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation (N₁ + N₂) P 𝓕 s ω + jumpSqSumReal (N₁ + N₂) s ω)) ≠ ∞ := by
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

end AddRight

/-! ### Dominated convergence -/

section Convergence

/-- **Dominated convergence theorem**: let `U` be integrable with respect to `X` and let `V' n` be
predictable processes with `‖V' n‖ ≤ ‖U‖`, converging pointwise to `V`. Then `V` and the `V' n` are
integrable with respect to `X`, and `∫ B (V' n, dX) → ∫ B (V, dX)` uniformly on compacts in
probability. -/
theorem IsSemimartingale.tendstoUcp_decompositionIntegral (hX : IsSemimartingale X 𝓕 P)
    {U : ι → Ω → E} (hU : IsDecompositionIntegrable U X 𝓕 P) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ ‖U t ω‖)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    IsDecompositionIntegrable V X 𝓕 P ∧ (∀ n, IsDecompositionIntegrable (V' n) X 𝓕 P) ∧
      TendstoUcp P (fun n ↦ V' n ●ᵈ[B; 𝓕, P] X) (V ●ᵈ[B; 𝓕, P] X) := by
  obtain ⟨hV, hV'_int, -⟩ :=
    hX.exists_subseq_tendstoUniformlyOn_decompositionIntegral (B := B) hU hV' h_le h_lim
  choose Y hY hY_eq using fun n ↦ hX.exists_isSemimartingale_decompositionIntegral (B := B) (hV'_int
      n)
  obtain ⟨Z, hZ, hZ_eq⟩ := hX.exists_isSemimartingale_decompositionIntegral (B := B) hV
  refine ⟨hV, hV'_int, ((((hX.tendstoEmery_decompositionIntegral hU hV' h_le h_lim hY hY_eq hZ
    hZ_eq).tendstoUcp hY hZ).congr hY_eq).congr_right hZ_eq)⟩

end Convergence

/-! ### Characterization of the integral -/

section Characterization

/-- **The integrals of indistinguishable processes are indistinguishable.** -/
theorem IsSemimartingale.ae_decompositionIntegral_congr (hX : IsSemimartingale X 𝓕 P)
    {V₁ V₂ : ι → Ω → E} (hV₁ : IsDecompositionIntegrable V₁ X 𝓕 P)
    (hV₂ : IsDecompositionIntegrable V₂ X 𝓕 P) (h_eq : ∀ᵐ ω ∂P, ∀ t, V₁ t ω = V₂ t ω) :
    ∀ᵐ ω ∂P, ∀ t, (V₁ ●ᵈ[B; 𝓕, P] X) t ω = (V₂ ●ᵈ[B; 𝓕, P] X) t ω := by
  have hV₁_pred := hV₁.isStronglyPredictable
  have hV₂_pred := hV₂.isStronglyPredictable
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, h⟩ :=
    hX.exists_decomposition_of_isDecompositionIntegrable hV₁ hV₂
  obtain ⟨h₁N, h₁A⟩ := h V₁ hV₁_pred fun t ω ↦ le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨h₂N, h₂A⟩ := h V₂ hV₂_pred fun t ω ↦ le_add_of_nonneg_left (norm_nonneg _)
  -- a control process of `N` for which `V₁` and `V₂` are integrable
  obtain ⟨S, hS_sub, -, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h₁N.and h₂N))
  have h_good (ω : Ω) (hω : ω ∉ S) := not_not.1 fun h ↦ hω (hS_sub h)
  have hext := isElementaryIntegralExtension_stochIntegral
    (fun ω ↦ (hN_cadlag ω).isRightContinuous) (fun t ↦ (hN_ad t).mono (𝓕.le t))
    (hN.isControlProcess_ite (B := B) hN_ad hN_cadlag hS0)
  filter_upwards [hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA
      hXNA
      hV₁_pred h₁N h₁A,
    hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA hV₂_pred
        h₂N
      h₂A,
    hext.congr (isControlIntegrable_ite hV₁_pred fun ω hω ↦ (h_good ω hω).1)
      (isControlIntegrable_ite hV₂_pred fun ω hω ↦ (h_good ω hω).2) h_eq, h_eq]
    with ω e₁ e₂ e₃ e₄ t
  rw [e₁ t, e₂ t, e₃ t, stieltjesIntegralProcess_apply, stieltjesIntegralProcess_apply,
    show (V₁ · ω) = (V₂ · ω) from funext e₄]

/-- **The integral is an extension of the elementary integral** on the class `L(X)` of the
processes integrable with respect to `X`: it agrees with the elementary integral on simple
processes, it is linear, it respects indistinguishability and it satisfies the dominated
convergence theorem. -/
theorem IsSemimartingale.isElementaryIntegralExtension_decompositionIntegral
    (hX : IsSemimartingale X 𝓕 P) :
    IsElementaryIntegralExtension B X 𝓕 P (fun V ↦ V ●ᵈ[B; 𝓕, P] X)
      {V | IsDecompositionIntegrable V X 𝓕 P} where
  mem_simple W := by
    obtain ⟨C, hC⟩ := W.coe_bounded
    exact hX.isDecompositionIntegrable_of_bddAbove W.isStronglyPredictable
      fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hC s ω⟩
  simple W := hX.decompositionIntegral_simpleProcess W
  add_mem h₁ h₂ := hX.isDecompositionIntegrable_add h₁ h₂
  add h₁ h₂ := hX.decompositionIntegral_add h₁ h₂
  smul_mem c h := IsDecompositionIntegrable.smul h c
  smul c h := hX.decompositionIntegral_smul h c
  congr h₁ h₂ h_eq := hX.ae_decompositionIntegral_congr h₁ h₂ h_eq
  mem_of_tendsto hV' hΦ h_le h_lim :=
    (hX.tendstoUcp_decompositionIntegral (B := B) hΦ (fun n ↦ (hV' n).isStronglyPredictable) h_le
      h_lim).1
  tendstoUcp hV' hΦ h_le h_lim :=
    (hX.tendstoUcp_decompositionIntegral hΦ (fun n ↦ (hV' n).isStronglyPredictable) h_le h_lim).2.2

/-- **The class `L(X)` contains the processes integrable with respect to a control process**: a
semimartingale `X` has a control process `C` such that every process integrable with respect to `C`
is integrable for a decomposition of `X`. For a decomposition `X = X_⊥ + N + A` and any control
process `C₀` of `X`, `C = C₀ + ⟨N⟩ + Σ ‖ΔN‖² + |A|` works. -/
theorem IsSemimartingale.exists_isControlProcess_isDecompositionIntegrable
    (hX : IsSemimartingale X 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C : ι → Ω → ℝ, IsControlProcess B X C 𝓕 P ∧
      ∀ W : ι → Ω → E, IsControlIntegrable 𝓕 C W → IsDecompositionIntegrable W X 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA⟩ := hX.exists_decomposition
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  -- the control process `C + D`, with `D = ⟨N⟩ + Σ ‖ΔN‖² + |A|`
  set Q : ι → Ω → ℝ := fun t ω ↦ predQuadVariation N P 𝓕 t ω + jumpSqSumReal N t ω
  set D : ι → Ω → ℝ := fun t ω ↦ Q t ω + variationProcess A ⊥ t ω
  have hQ_mono (ω : Ω) : Monotone (Q · ω) :=
    (monotone_predQuadVariation ω).add (monotone_jumpSqSumReal ω)
  have hQ_rc (ω : Ω) : IsRightContinuous (Q · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous.add (isRightContinuous_jumpSqSumReal ω)
  have hV_mono (ω : Ω) := hA.monotone_variationProcess ω
  have hV_rc (ω : Ω) := hA.hasFiniteVariation_variationProcess.isRightContinuous ω
  have hD_mono (ω : Ω) : Monotone (D · ω) := (hQ_mono ω).add (hV_mono ω)
  have hD_rc (ω : Ω) : IsRightContinuous (D · ω) := (hQ_rc ω).add (hV_rc ω)
  refine ⟨C + D, hC.add_right
    (fun t ↦ ((adapted_predQuadVariation N P 𝓕 t).add
      ((hN_ad.jumpSqSumReal hN_cadlag hN.ae_jumpSqSum_ne_top t).measurable)).add
      ((hA.stronglyAdapted_variationProcess hA_ad) t).measurable)
    (fun t ω ↦ add_nonneg (add_nonneg (predQuadVariation_nonneg t ω) (jumpSqSumReal_nonneg t ω))
      (variationProcess_nonneg _ bot_le _)) hD_mono hD_rc, fun W hW ↦ ?_⟩
  -- the Stieltjes measure of `C + D` dominates those of `⟨N⟩ + Σ ‖ΔN‖²` and `|A|`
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

/-- **Uniqueness of the integral**: an extension `I` of the elementary integral against `X`
(linear, respecting indistinguishability and satisfying the dominated convergence theorem) whose
domain contains the class `L(X)` agrees with the integral `∫ B (V, dX)` on `L(X)`, up to
indistinguishability.

For the control process `C` of `IsSemimartingale.exists_isControlProcess_isDecompositionIntegrable`,
`I` is the integral with respect to control processes on the processes integrable with respect to
`C` (`ProbabilityTheory.IsElementaryIntegralExtension.ae_eq_stochIntegral`). This applies to the
truncations `V 1_{‖V‖ ≤ n}`, and both integrals satisfy the dominated convergence theorem. -/
theorem IsElementaryIntegralExtension.ae_eq_decompositionIntegral (hX : IsSemimartingale X 𝓕 P)
    {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsDecompositionIntegrable V X 𝓕 P → V ∈ S) (hV : IsDecompositionIntegrable V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, I V t ω = (V ●ᵈ[B; 𝓕, P] X) t ω := by
  obtain ⟨C, hC, h_int⟩ := hX.exists_isControlProcess_isDecompositionIntegrable B
  obtain ⟨V', hV', -, hV'_le, hV'_bdd, hV'_lim⟩ :=
    hV.isStronglyPredictable.exists_seq_tendsto_norm_le
  have hV'_bdd' (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖V' n s ω‖) '' Iic t) :=
    ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hV'_bdd n s ω⟩
  have hV'C (n : ℕ) : IsControlIntegrable 𝓕 C (V' n) :=
    IsControlIntegrable.of_bddAbove (hV' n) (hV'_bdd' n)
  -- both integrals of the truncations are the integral with respect to control processes
  have h₁ := hI.tendstoUcp (fun n ↦ hS _ (h_int _ (hV'C n))) (hS V hV) hV'_le hV'_lim
  have h₂ := (hX.tendstoUcp_decompositionIntegral (B := B) hV hV' hV'_le hV'_lim).2.2
  refine h₁.ae_eq (h₂.congr fun n ↦ ?_)
  filter_upwards [hI.ae_eq_stochIntegral hX.isRightContinuous hX.stronglyMeasurable hC
      (fun W hW ↦ hS W (h_int W hW)) (hV'C n),
    hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B) (hV' n) (hV'_bdd' n)]
    with ω e₁ e₂ t
  rw [e₂ t, e₁ t]

end Characterization

/-! ### Associativity -/

section Associativity

omit [NormedSpace ℝ E] in
/-- A process dominated by `c ‖V‖` inherits the integrability of `‖V‖²` against
`d(⟨N⟩ + Σ ‖ΔN‖²)`. -/
lemma ae_lintegral_ne_top_of_norm_le_mul {E' : Type*} [NormedAddCommGroup E'] {U : ι → Ω → E'}
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞)
    (c : ℝ) (hUV : ∀ t ω, ‖U t ω‖ ≤ c * ‖V t ω‖) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖U s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ := by
  have hRN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖|c| * ‖V s ω‖‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ := by
    filter_upwards [hVN] with ω hω t
    simp_rw [eNorm_mul, eNorm_norm, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) (hω t)
  refine ae_lintegral_ne_top_of_norm_le hRN fun t ω ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact (hUV t ω).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))

omit [NormedSpace ℝ E] in
/-- **The class of integrands is solid**: a predictable process dominated by `c ‖V‖`, for `V`
integrable with respect to `X`, is integrable with respect to `X`. -/
theorem IsDecompositionIntegrable.of_norm_le (hV : IsDecompositionIntegrable V X 𝓕 P) {E' : Type*}
    [NormedAddCommGroup E'] {U : ι → Ω → E'} (hU : IsStronglyPredictable 𝓕 U) (c : ℝ)
    (hUV : ∀ t ω, ‖U t ω‖ ≤ c * ‖V t ω‖) :
    IsDecompositionIntegrable U X 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  exact ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hU,
    ae_lintegral_ne_top_of_norm_le_mul hVN c hUV, hVA.of_norm_le hA hU.isStronglyProgressive c hUV⟩

variable {E' I J : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup I] [InnerProductSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B₁ : E' →L[ℝ] G →L[ℝ] I} {B₃ : E' →L[ℝ] E →L[ℝ] J} {B₄ : J →L[ℝ] F →L[ℝ] I}

/-- **Associativity of the integral, for a bounded integrand**: let `V` be integrable with respect
to `X` and `Y` a semimartingale indistinguishable from `∫ B (V, dX)`. For a bounded predictable
process `W`, `∫ B₁ (W, dY) = ∫ B₄ (B₃ (W, V), dX)`, up to indistinguishability, where
`B₁ w (B v x) = B₄ (B₃ w v) x`.

Such a `W` is integrable with respect to `Y`
(`IsSemimartingale.isDecompositionIntegrable_of_bddAbove`) and `B₃ (W, V)` is integrable with
respect to `X` (`IsDecompositionIntegrable.of_norm_le`).

For a decomposition `X = X_⊥ + N + A` as in `IsDecompositionIntegrable`, `Y = Z + ∫ B (V, dA)` with
`Z` a locally square-integrable martingale indistinguishable from `∫ B (V, dN)`. The two parts are
the associativity of the integral with respect to control processes and of the Stieltjes integral.
-/
theorem IsSemimartingale.ae_decompositionIntegral_decompositionIntegral_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z)
    (hV : IsDecompositionIntegrable V X 𝓕 P) {Y : ι → Ω → G} (hY : IsSemimartingale Y 𝓕 P)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = (V ●ᵈ[B; 𝓕, P] X) t ω) {W : ι → Ω → E'}
    (hW : IsStronglyPredictable 𝓕 W) {M : ℝ} (hW_le : ∀ t ω, ‖W t ω‖ ≤ M) :
    ∀ᵐ ω ∂P, ∀ t, (W ●ᵈ[B₁; 𝓕, P] Y) t ω
      = ((fun t ω ↦ B₃ (W t ω) (V t ω)) ●ᵈ[B₄; 𝓕, P] X) t ω := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  have hW_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖W s ω‖) '' Iic t) :=
    ⟨M, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hW_le s ω⟩
  -- the martingale part `Z` and the finite variation part `S` of `Y`
  obtain ⟨Z, hZ, hZ_ad, hZ_cadlag, -, hZ_eq⟩ :=
    hN.exists_isLocallySquareIntegrable_stochIntegral_of_ae (B := B) hN_ad hN_cadlag hV_pred hVN
  have hS : HasFiniteVariation (stieltjesIntegralProcess B V A) :=
    hasFiniteVariation_stieltjesIntegralProcess hA hVA
  have hS_ad : StronglyAdapted 𝓕 (stieltjesIntegralProcess B V A) :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_ad hA hV_pred hVA
  have hYZS : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y ⊥ ω + Z t ω + stieltjesIntegralProcess B V A t ω := by
    filter_upwards [hY_eq, hZ_eq, hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad
      hN_cadlag hA_ad hA hXNA hV_pred hVN hVA] with ω h₁ h₂ h₃ t
    rw [h₁ t, h₁ ⊥, decompositionIntegral_bot, Pi.zero_apply, zero_add, h₃ t, h₂ t]
  -- `W` is integrable with respect to `Y`, for the decomposition `Y = Y_⊥ + Z + S`
  have hWZ : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖W s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation Z P 𝓕 s ω + jumpSqSumReal Z s ω)) ≠ ∞ :=
    ae_of_all _ fun ω t ↦ (IsControlIntegrable.of_bddAbove (A := fun t ω ↦
      predQuadVariation Z P 𝓕 t ω + jumpSqSumReal Z t ω) hW hW_bdd).lintegral_ne_top ω t
  have hWS : StieltjesIntegrable W (stieltjesIntegralProcess B V A) :=
    hW.isStronglyProgressive.stieltjesIntegrable hS fun ω t ↦ ⟨M, fun s _ ↦ hW_le s ω⟩
  -- `B₃ (W, V)` is integrable with respect to `X`, for the decomposition `X = X_⊥ + N + A`
  have hWV_pred : IsStronglyPredictable 𝓕 (fun t ω ↦ B₃ (W t ω) (V t ω)) :=
    B₃.continuous₂.comp_stronglyMeasurable (hW.prodMk hV_pred)
  have hWV_le (t : ι) (ω : Ω) : ‖B₃ (W t ω) (V t ω)‖ ≤ (‖B₃‖ * M) * ‖V t ω‖ :=
    (B₃.le_opNorm₂ _ _).trans (by
      rw [mul_assoc, mul_assoc]
      gcongr
      exact hW_le t ω)
  have hWVN := ae_lintegral_ne_top_of_norm_le_mul hVN _ hWV_le
  have hWVA := hVA.of_norm_le hA hWV_pred.isStronglyProgressive _ hWV_le
  -- a common control process of `N` for `B` and `B₄`
  obtain ⟨S₀, hS_sub, -, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hVN)
  have h_good (ω : Ω) (hω : ω ∉ S₀) := not_not.1 fun h ↦ hω (hS_sub h)
  have hC₁ := hN.isControlProcess_ite (B := B) hN_ad hN_cadlag hS0
  have hC₄ := hN.isControlProcess_ite (B := B₄) hN_ad hN_cadlag hS0
  have hVC₁ := isControlIntegrable_ite (B₀ := B) hV_pred h_good
  have hVC₄ := isControlIntegrable_ite (B₀ := B₄) hV_pred h_good
  have hC := hC₁.add_right hC₄.adapted hC₄.nonneg hC₄.monotone hC₄.isRightContinuous
  have hC' := hC₄.add_right hC₁.adapted hC₁.nonneg hC₁.monotone hC₁.isRightContinuous
  rw [add_comm] at hC'
  have hVC :=
    hVC₁.add_control hVC₄ hC₁.monotone hC₁.isRightContinuous hC₄.monotone hC₄.isRightContinuous
  have h_assoc := (ProbabilityTheory.ae_stochIntegral_stochIntegral
    (fun ω ↦ (hN_cadlag ω).isRightContinuous) (fun t ↦ (hN_ad t).mono (𝓕.le t)) hC hC' hB hVC
    (fun ω ↦ (hZ_cadlag ω).isRightContinuous) (fun t ↦ (hZ_ad t).mono (𝓕.le t)) hZ_eq
    (IsControlIntegrable.of_bddAbove hW hW_bdd)).2
  -- integrability of `‖W‖ ‖V‖` against `d|A|`, for the associativity of the Stieltjes integral
  have hWV_int (ω : Ω) (t : ι) : Integrable (fun x ↦ ‖W x ω‖ * ‖V x ω‖)
      (stieltjesMeasureIic (A · ω) t).variation :=
    ((show Integrable (V · ω) (stieltjesMeasureIic (A · ω) t).variation from
      hVA ω t).norm.const_mul M).mono'
      ((hW.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω t).norm.mul
        (hV_pred.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω t).norm)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hW_le x ω) (norm_nonneg _))
  filter_upwards [hY.decompositionIntegral_indistinguishable (B := B₁) hZ hZ_ad hZ_cadlag hS_ad hS
      hYZS hW hWZ hWS,
    hX.decompositionIntegral_indistinguishable (B := B₄) hN hN_ad hN_cadlag hA_ad hA hXNA hWV_pred
      hWVN hWVA, h_assoc] with ω h₁ h₂ h₃ t
  rw [h₁ t, h₂ t, h₃ t, stieltjesIntegralProcess_assoc hB hA hVA
    (fun ω t ↦ hW.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω t) hWV_int]

/-- **Associativity of the integral**: let `V` be integrable with respect to `X` and `Y` a
semimartingale indistinguishable from `∫ B (V, dX)`. For a process `W` integrable with respect to
`Y` such that `B₃ (W, V)` is integrable with respect to `X`,
`∫ B₁ (W, dY) = ∫ B₄ (B₃ (W, V), dX)`, up to indistinguishability, where
`B₁ w (B v x) = B₄ (B₃ w v) x`. Both sides are limits of the integrals of the truncations
`W 1_{‖W‖ ≤ n}`. -/
theorem IsSemimartingale.ae_decompositionIntegral_decompositionIntegral (hX : IsSemimartingale X 𝓕
    P)
    (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z) (hV : IsDecompositionIntegrable V X 𝓕 P)
    {Y : ι → Ω → G} (hY : IsSemimartingale Y 𝓕 P)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = (V ●ᵈ[B; 𝓕, P] X) t ω) {W : ι → Ω → E'}
    (hW : IsDecompositionIntegrable W Y 𝓕 P)
    (hWV : IsDecompositionIntegrable (fun t ω ↦ B₃ (W t ω) (V t ω)) X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, (W ●ᵈ[B₁; 𝓕, P] Y) t ω
      = ((fun t ω ↦ B₃ (W t ω) (V t ω)) ●ᵈ[B₄; 𝓕, P] X) t ω := by
  have hW_pred := hW.isStronglyPredictable
  have hV_pred := hV.isStronglyPredictable
  -- the truncations `W' n = W 1_{‖W‖ ≤ n}`
  obtain ⟨W', hW', hW'_eq, hW'_le, hW'_bdd, hW'_lim⟩ := hW_pred.exists_seq_tendsto_norm_le
  have hWV' (n : ℕ) : IsStronglyPredictable 𝓕 (fun t ω ↦ B₃ (W' n t ω) (V t ω)) :=
    B₃.continuous₂.comp_stronglyMeasurable ((hW' n).prodMk hV_pred)
  have hWV'_le (n : ℕ) (t : ι) (ω : Ω) : ‖B₃ (W' n t ω) (V t ω)‖ ≤ ‖B₃ (W t ω) (V t ω)‖ := by
    rcases hW'_eq n t ω with h | h <;> simp [h]
  have hWV'_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ B₃ (W' n t ω) (V t ω)) atTop
      (𝓝 (B₃ (W t ω) (V t ω))) :=
    (B₃.continuous₂.tendsto _).comp ((hW'_lim t ω).prodMk_nhds tendsto_const_nhds)
  -- both sides are the limits in ucp of the integrals of the truncations
  have h₁ := (hY.tendstoUcp_decompositionIntegral (B := B₁) hW hW' hW'_le hW'_lim).2.2
  have h₂ := (hX.tendstoUcp_decompositionIntegral (B := B₄) hWV hWV' hWV'_le hWV'_lim).2.2
  refine h₁.ae_eq (h₂.congr fun n ↦ ?_)
  filter_upwards [hX.ae_decompositionIntegral_decompositionIntegral_of_norm_le hB hV hY hY_eq (hW'
      n)
    (hW'_bdd n)] with ω h t
  exact (h t).symm

end Associativity

end ProbabilityTheory
