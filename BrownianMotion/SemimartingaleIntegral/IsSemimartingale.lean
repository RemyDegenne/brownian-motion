/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.SquareIntegrable

/-! # The stochastic integral against a semimartingale is a semimartingale

Let `X = X_⊥ + M + A` (up to indistinguishability), where `M` is an adapted locally
square-integrable martingale with càdlàg paths and values in a Hilbert space `F` and `A` is an
adapted process with finite variation, and let `B : E →L[ℝ] F →L[ℝ] G` with `G` a Hilbert space.
For a bounded predictable process `V`, the stochastic integral decomposes as
`∫ B (V, dX) = ∫ B (V, dM) + ∫ B (V, dA)`, where `∫ B (V, dM)` is a locally square-integrable
martingale (up to indistinguishability) and `∫ B (V, dA)` is the pathwise Stieltjes integral, an
adapted process with finite variation. In particular `∫ B (V, dX)` is a semimartingale, up to
indistinguishability (Métivier, 24.4 (1°) and (4°)).

## Main statements

* `ProbabilityTheory.ae_stochIntegral_eq_add_stieltjesIntegralProcess`:
  `∫ B (V, dX) = ∫ B (V, dM) + ∫ B (V, dA)`, the last integral being a Stieltjes integral.
* `ProbabilityTheory.exists_isSemimartingale_stochIntegral`: the stochastic integral of a bounded
  predictable process is indistinguishable from a semimartingale, whose decomposition has a locally
  square-integrable martingale part.

## Implementation notes

The integrand is assumed bounded. The extension to locally bounded predictable integrands, by
localization with the stopping of the integrand
(`ProbabilityTheory.ae_stoppedProcess_stochIntegral`), needs stopping times `τₙ` increasing to `⊤`
such that the processes `1_{[[⊥, τₙ]]} V` are bounded. For a predictable process whose paths are
only bounded on the intervals `Iic t`, the existence of such times relies on the predictable section
theorem, which is not used here.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 24.4.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {X M A : ι → Ω → F} {V : ι → Ω → E}

/-- **Decomposition of the stochastic integral** against `X = X_⊥ + M + A`: for a bounded
predictable process `V`, `∫ B (V, dX) = ∫ B (V, dM) + ∫ B (V, dA)` up to indistinguishability,
where the last integral is the pathwise Stieltjes integral. -/
theorem ae_stochIntegral_eq_add_stieltjesIntegralProcess (hX : StronglyAdapted 𝓕 X)
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hA_adapted : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) (hV : IsStronglyPredictable 𝓕 V)
    {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓕 P t ω
      = stochIntegral B V M 𝓕 P t ω + stieltjesIntegralProcess B V A t ω := by
  have hC_M := hM.isControlProcess_martingaleControl (B := B) hM_adapted hM_cadlag
  have hC_A := hA.isControlProcess_one_add hA_adapted B P
  have hM_rc (ω : Ω) : IsRightContinuous (M · ω) := (hM_cadlag ω).isRightContinuous
  have hM_meas (t : ι) : StronglyMeasurable (M t) := (hM_adapted t).mono (𝓕.le t)
  have hA_meas (t : ι) : StronglyMeasurable (A t) := (hA_adapted t).mono (𝓕.le t)
  obtain ⟨hV_MA, h_add⟩ := stochIntegral_add_right hM_rc hM_meas hA.isRightContinuous hA_meas
    hC_M hC_A (.of_bound hV h_le) (.of_bound hV h_le)
  have h_congr := stochIntegral_congr (X := M + A)
    (fun ω ↦ (hM_rc ω).add (hA.isRightContinuous ω))
    (fun t ↦ (hM_meas t).add (hA_meas t)) hX_rc (fun t ↦ (hX t).mono (𝓕.le t)) hV_MA
    (Y := X) (by
      filter_upwards [hXMA] with ω hω t
      have h_bot := hω ⊥
      rw [add_assoc] at h_bot
      have h0 : M ⊥ ω + A ⊥ ω = 0 := add_eq_left.1 h_bot.symm
      simp only [Pi.add_apply]
      rw [hω t, h0]
      abel)
  have h_FV := hA.stochIntegral_ae_eq_stieltjesIntegralProcess (B := B) (P := P) hA_adapted hV
    (IsControlIntegrable.of_bound (A := variationProcess A ⊥) hV h_le).lintegral_ne_top
  filter_upwards [h_congr, h_add, h_FV] with ω h1 h2 h3 t
  rw [h1 t, h2 t, h3 t]

/-- **The stochastic integral against a semimartingale is a semimartingale** (Métivier, 24.4 (1°)
and (4°)). Let `X = X_⊥ + M + A` up to indistinguishability, with `M` an adapted
locally square-integrable martingale with càdlàg paths and `A` an adapted process with finite
variation, and let `V` be a bounded predictable process. Then `∫ B (V, dX)` is indistinguishable
from a semimartingale `Y = N + ∫ B (V, dA)`, where `N` is a locally square-integrable martingale
indistinguishable from `∫ B (V, dM)` and `∫ B (V, dA)` is the pathwise Stieltjes integral. -/
theorem exists_isSemimartingale_stochIntegral (hX : StronglyAdapted 𝓕 X)
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hA_adapted : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) (hV : IsStronglyPredictable 𝓕 V)
    {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∃ Y N : ι → Ω → G, IsSemimartingale Y 𝓕 P ∧ IsLocallySquareIntegrable N 𝓕 P ∧
      (∀ t ω, Y t ω = N t ω + stieltjesIntegralProcess B V A t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, N t ω = stochIntegral B V M 𝓕 P t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨N, hN, hN_adapted, hN_cadlag, hN_bot, hN_eq⟩ :=
    hM.exists_isLocallySquareIntegrable_stochIntegral (B := B) hM_adapted hM_cadlag hV h_le
  have hVA : StieltjesIntegrable V A := hV.isStronglyProgressive.stieltjesIntegrable hA
    fun ω t ↦ ⟨C, fun s _ ↦ h_le s ω⟩
  set S := stieltjesIntegralProcess B V A
  have hS_adapted : StronglyAdapted 𝓕 S :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_adapted hA hV hVA
  refine ⟨fun t ω ↦ N t ω + S t ω, N, ?_, hN, fun t ω ↦ rfl, hN_eq, ?_⟩
  · refine IsSemimartingale.of_isLocallySquareIntegrable (hN_adapted.add hS_adapted)
      (fun ω ↦ (hN_cadlag ω).add (isCadlag_stieltjesIntegralProcess hA hVA ω)) hN hS_adapted
      (hasFiniteVariation_stieltjesIntegralProcess hA hVA) (ae_of_all _ fun ω t ↦ ?_)
    simp [S, hN_bot]
  · filter_upwards [hN_eq, ae_stochIntegral_eq_add_stieltjesIntegralProcess (B := B) hX hX_rc hM
      hM_adapted hM_cadlag hA_adapted hA hXMA hV h_le] with ω h1 h2 t
    rw [h1 t, h2 t]

end ProbabilityTheory

section Examples

/-! The stochastic integral against a semimartingale in Métivier's form, in discrete and continuous
time. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X M A : ℕ → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hA_adapted : StronglyAdapted 𝓕 A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + A t ω) {V : ℕ → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∃ Y N : ℕ → Ω → G, IsSemimartingale Y 𝓕 P ∧ IsLocallySquareIntegrable N 𝓕 P ∧
      (∀ t ω, Y t ω = N t ω + stieltjesIntegralProcess B V A t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, N t ω = stochIntegral B V M 𝓕 P t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V X 𝓕 P t ω :=
  exists_isSemimartingale_stochIntegral hX
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hM hM_adapted
    (fun _ ↦ continuous_of_discreteTopology.isCadlag) hA_adapted
    (hasFiniteVariation_of_locallyFiniteOrder A) hXMA hV h_le

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X M A : ℝ≥0 → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_adapted : StronglyAdapted 𝓕 A)
    (hA : HasFiniteVariation A) (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + A t ω)
    {V : ℝ≥0 → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓕 P t ω
      = stochIntegral B V M 𝓕 P t ω + stieltjesIntegralProcess B V A t ω :=
  ae_stochIntegral_eq_add_stieltjesIntegralProcess hX hX_rc hM hM_adapted hM_cadlag hA_adapted
    hA hXMA hV h_le

end Examples
