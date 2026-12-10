/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Associativity
public import BrownianMotion.Integral.Characterization
public import BrownianMotion.Integral.Stopping
public import BrownianMotion.MartingaleStructure.Decomposition
public import BrownianMotion.SemimartingaleIntegral.IsSemimartingale

/-! # The integral with respect to control processes against semimartingales

This file collects the main properties of the integral `stochIntegral B V X 𝓕 P` with respect to
control processes against a semimartingale `X` with values in a Hilbert space `F`, for a continuous
bilinear map `B : E →L[ℝ] F →L[ℝ] G` into a Hilbert space `G` (Métivier, §23-26). Every such
semimartingale has a decomposition `X = X_⊥ + N + A` whose local martingale part `N` is locally
square integrable (`ProbabilityTheory.IsSemimartingale.exists_isLocallySquareIntegrable`, a
consequence of the fundamental theorem of local martingales), which gives a control process of `X`.

The stochastic integral of the library is `ProbabilityTheory.semimartIntegral B V X 𝓕 P`
(notation `V ●[B; 𝓕, P] X`, `SemimartingaleIntegral/Integral.lean`), defined on the larger class
`L(X)` of the processes whose truncations have integrals converging in the Émery topology. It is
built from the integral for a decomposition `X = X_⊥ + N + A`
(`ProbabilityTheory.decompositionIntegral`, `SemimartingaleIntegral/MaximalClass.lean`), itself
built from `stochIntegral` and the pathwise Stieltjes integral. All agree on the locally bounded
predictable processes (`IsSemimartingale.semimartIntegral_eq_stochIntegral_of_bddAbove`).

## Main statements

* `ProbabilityTheory.IsSemimartingale.exists_isControlProcess`: `X` has a control process.
* `ProbabilityTheory.IsSemimartingale.isStochIntegrable_of_bddAbove`: every locally bounded
  predictable process is `X`-integrable.
* `ProbabilityTheory.IsSemimartingale.stochIntegral_simpleProcess`: the integral of a simple
  process is the elementary integral.
* `ProbabilityTheory.IsSemimartingale.stochIntegral_add`, `IsSemimartingale.stochIntegral_smul`,
  `IsSemimartingale.stochIntegral_add_right`: linearity in the integrand and in the integrator.
* `ProbabilityTheory.IsSemimartingale.tendstoUcp_stochIntegral`: dominated convergence theorem.
* `ProbabilityTheory.IsSemimartingale.ae_isCadlag_stochIntegral`,
  `IsSemimartingale.ae_jump_stochIntegral`: the integral has càdlàg paths and its jumps are
  `Δ (∫ B (V, dX))_t = B (V_t, Δ X_t)`.
* `ProbabilityTheory.IsSemimartingale.ae_stoppedProcess_stochIntegral`: stopping the integrand.
* `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_stoppedProcess`,
  `IsSemimartingale.stochIntegral_stopIndicator`: stopping the integrator.
* `ProbabilityTheory.IsSemimartingale.exists_isSemimartingale_stochIntegral`: the stochastic
  integral of a bounded predictable process is a semimartingale, up to indistinguishability.
* `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_stochIntegral`: associativity of the
  stochastic integral.
* `ProbabilityTheory.IsSemimartingale.exists_isElementaryIntegralExtension`,
  `IsSemimartingale.ae_eq_stochIntegral_of_isElementaryIntegralExtension`: the stochastic integral
  is the unique extension of the elementary integral which is linear and satisfies the dominated
  convergence theorem.

The agreement with the pathwise Stieltjes integral for processes with finite variation is
`ProbabilityTheory.HasFiniteVariation.stochIntegral_ae_eq_stieltjesIntegralProcess`, and the
agreement with the isometric integral against square-integrable martingales is
`ProbabilityTheory.IsSquareIntegrable.ae_stochIntegral_eq_stochasticIntegralL2`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §23-26.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

/-! ### Properties which hold for every `X`-integrable process -/

section General

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

namespace IsSemimartingale

/-- **The stochastic integral has càdlàg paths** (Métivier, 24.3): for an `X`-integrable process
`V`, the paths of `∫ B (V, dX)` are almost surely càdlàg. -/
theorem ae_isCadlag_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (stochIntegral B V X 𝓕 P · ω) :=
  ProbabilityTheory.ae_isCadlag_stochIntegral hX.isCadlag hX.stronglyMeasurable hV

/-- **Jumps of the stochastic integral** (Métivier, 24.3 (1°)): for an `X`-integrable process `V`,
almost surely, for all `t`, `Δ (∫ B (V, dX))_t = B (V_t, Δ X_t)`. -/
theorem ae_jump_stochIntegral (hX : IsSemimartingale X 𝓕 P) (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, Δ (stochIntegral B V X 𝓕 P · ω) t = B (V t ω) (Δ (X · ω) t) :=
  ProbabilityTheory.ae_jump_stochIntegral hX.isCadlag hX.stronglyMeasurable hV

/-- **Stopping the integrand** (Métivier, 24.3): for an `X`-integrable process `V` and a stopping
time `τ`, `(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX)`, up to indistinguishability. -/
theorem ae_stoppedProcess_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable B V X 𝓕 P) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (stochIntegral B V X 𝓕 P) τ t ω =
      stochIntegral B (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) X 𝓕 P t ω := by
  obtain ⟨A, hA, hV⟩ := hV
  exact ProbabilityTheory.ae_stoppedProcess_stochIntegral hX.isCadlag hX.stronglyMeasurable hA hV
    hτ

/-- **Stopping the integrator** (Métivier, 24.3): an `X`-integrable process `V` is
`X^τ`-integrable and `∫ B (V, dX^τ) = (∫ B (V, dX))^τ`, up to indistinguishability. -/
theorem ae_stochIntegral_stoppedProcess (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable B V X 𝓕 P) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    IsStochIntegrable B V (MeasureTheory.stoppedProcess X τ) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (MeasureTheory.stoppedProcess X τ) 𝓕 P t ω =
        MeasureTheory.stoppedProcess (stochIntegral B V X 𝓕 P) τ t ω :=
  ProbabilityTheory.ae_stochIntegral_stoppedProcess hX.isCadlag hX.stronglyAdapted hV hτ

/-- **Stopping the integrator**: for an `X`-integrable process `V` and a stopping time `σ`,
`∫ B (V, d(1_{σ > ⊥} X^σ)) = 1_{σ > ⊥} (∫ B (V, dX))^σ`, up to indistinguishability. -/
theorem stochIntegral_stopIndicator (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable B V X 𝓕 P) {σ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (MeasureTheory.stopIndicator σ X) 𝓕 P t ω
      = MeasureTheory.stopIndicator σ (stochIntegral B V X 𝓕 P) t ω :=
  ProbabilityTheory.stochIntegral_stopIndicator hX.isRightContinuous hX.stronglyAdapted hV hσ

/-- **Uniqueness of the stochastic integral**: an extension `I` of the elementary integral against
`X` (linear, respecting indistinguishability and satisfying the dominated convergence theorem)
whose domain contains the `X`-integrable processes agrees with the stochastic integral on these
processes, up to indistinguishability. -/
theorem ae_eq_stochIntegral_of_isElementaryIntegralExtension (hX : IsSemimartingale X 𝓕 P)
    {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsStochIntegrable B V X 𝓕 P → V ∈ S) (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, I V t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨A, hA, hVA⟩ := hV
  exact hI.ae_eq_stochIntegral hX.isRightContinuous hX.stronglyMeasurable hA
    (fun V' hV' ↦ hS V' ⟨A, hA, hV'⟩) hVA

end IsSemimartingale

end General

/-! ### Hilbert-valued semimartingales -/

section Hilbert

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X X₁ X₂ : ι → Ω → F} {V V₁ V₂ : ι → Ω → E}

namespace IsSemimartingale

omit [InnerProductSpace ℝ G] [CompleteSpace G] in
/-- **Métivier's decomposition of semimartingales**: a semimartingale `X` with values in a Hilbert
space is almost surely `X = X_⊥ + N + A`, with `N` an adapted locally square-integrable martingale
with càdlàg paths and `A` an adapted process with finite variation. -/
lemma exists_decomposition (hX : IsSemimartingale X 𝓕 P) :
    ∃ N A, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧ (∀ ω, IsCadlag (N · ω)) ∧
      StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω := by
  obtain ⟨N, A, hN, h⟩ := hX.exists_isLocallySquareIntegrable
  refine ⟨N, A, hN, h.stronglyAdapted_localMartingale hX.stronglyAdapted, fun ω ↦ ?_,
    h.stronglyAdapted, h.hasFiniteVariation, ae_of_all _ fun ω t ↦ h.eq_add t ω⟩
  rw [h.localMartingale_eq]
  exact ((hX.isCadlag ω).sub IsCadlag.const).sub (h.hasFiniteVariation.isCadlag ω)

/-- **Existence of control processes** (Métivier, 23.9 and 23.14): a semimartingale with values in a
Hilbert space has a control process. -/
theorem exists_isControlProcess (hX : IsSemimartingale X 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C : ι → Ω → ℝ, IsControlProcess B X C 𝓕 P := by
  obtain ⟨N, A, hN, hN_adapted, hN_cadlag, hA_adapted, hA, hXNA⟩ := hX.exists_decomposition
  exact ProbabilityTheory.exists_isControlProcess hN hN_adapted hN_cadlag hA_adapted hA hXNA

/-- **Locally bounded predictable processes are integrable**: every predictable process whose paths
are bounded on the intervals `Iic t` is `X`-integrable. -/
theorem isStochIntegrable_of_bddAbove (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    IsStochIntegrable B V X 𝓕 P := by
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  exact ProbabilityTheory.isStochIntegrable_of_bddAbove hC hV h_bdd

/-- **On a locally finite index, every predictable process is integrable**: on `ℕ`, for instance,
every predictable process is `X`-integrable for every adapted `X` (every adapted process is then a
semimartingale, `isSemimartingale_of_locallyFiniteOrder`), so the integral is defined on the
largest possible class of integrands and integrators. -/
theorem isStochIntegrable_of_locallyFiniteOrderBot [LocallyFiniteOrderBot ι]
    (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) :
    IsStochIntegrable B V X 𝓕 P :=
  hX.isStochIntegrable_of_bddAbove hV fun _ t ↦ ((Set.finite_Iic t).image _).bddAbove

/-- **The stochastic integral extends the elementary integral**: for a simple process `V`,
`∫ B (V, dX) = V ●[B] X`, up to indistinguishability. -/
theorem stochIntegral_simpleProcess (hX : IsSemimartingale X 𝓕 P)
    (V : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B ⇑V X 𝓕 P t ω = (V ●[B] X) t ω := by
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  exact ProbabilityTheory.stochIntegral_simpleProcess hX.isRightContinuous
    hX.stronglyMeasurable hC V

/-- **Additivity of the stochastic integral in the integrand**, for locally bounded predictable
processes. -/
theorem stochIntegral_add (hX : IsSemimartingale X 𝓕 P)
    (hV₁ : IsStronglyPredictable 𝓕 V₁) (h_bdd₁ : ∀ ω t, BddAbove ((fun s ↦ ‖V₁ s ω‖) '' Iic t))
    (hV₂ : IsStronglyPredictable 𝓕 V₂) (h_bdd₂ : ∀ ω t, BddAbove ((fun s ↦ ‖V₂ s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (V₁ + V₂) X 𝓕 P t ω =
      stochIntegral B V₁ X 𝓕 P t ω + stochIntegral B V₂ X 𝓕 P t ω := by
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  exact ProbabilityTheory.stochIntegral_add hX.isRightContinuous
    hX.stronglyMeasurable hC (.of_bddAbove hV₁ h_bdd₁)
    (.of_bddAbove hV₂ h_bdd₂)

/-- **Homogeneity of the stochastic integral in the integrand**, for a locally bounded predictable
process. -/
theorem stochIntegral_smul (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t))
    (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (c • V) X 𝓕 P t ω = c • stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  exact ProbabilityTheory.stochIntegral_smul hX.isRightContinuous
    hX.stronglyMeasurable hC (.of_bddAbove hV h_bdd) c

/-- **Additivity of the stochastic integral in the integrator**, for a locally bounded predictable
integrand. -/
theorem stochIntegral_add_right (hX₁ : IsSemimartingale X₁ 𝓕 P)
    (hX₂ : IsSemimartingale X₂ 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (X₁ + X₂) 𝓕 P t ω =
      stochIntegral B V X₁ 𝓕 P t ω + stochIntegral B V X₂ 𝓕 P t ω := by
  obtain ⟨C₁, hC₁⟩ := hX₁.exists_isControlProcess B
  obtain ⟨C₂, hC₂⟩ := hX₂.exists_isControlProcess B
  exact (ProbabilityTheory.stochIntegral_add_right hX₁.isRightContinuous
    hX₁.stronglyMeasurable hX₂.isRightContinuous hX₂.stronglyMeasurable hC₁ hC₂
    (.of_bddAbove hV h_bdd) (.of_bddAbove hV h_bdd)).2

/-- **Dominated convergence theorem** (Métivier, 24.2): if predictable processes `Vₙ` converge
pointwise to `V` and are dominated by a locally bounded predictable process, the stochastic
integrals `∫ B (Vₙ, dX)` converge to `∫ B (V, dX)` uniformly on compacts in probability. -/
theorem tendstoUcp_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    {V' : ℕ → ι → Ω → E} (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ι → Ω → ℝ}
    (hΦ : IsStronglyPredictable 𝓕 Φ) (hΦ_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖Φ s ω‖) '' Iic t))
    (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    TendstoUcp P (fun n ↦ stochIntegral B (V' n) X 𝓕 P) (stochIntegral B V X 𝓕 P) := by
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  exact ProbabilityTheory.tendstoUcp_stochIntegral hX.isRightContinuous
    hX.stronglyMeasurable hC hV' (.of_bddAbove hΦ hΦ_bdd) h_le h_lim

/-- **The stochastic integral against a semimartingale is a semimartingale** (Métivier, 24.4):
for a bounded predictable process `V`, `∫ B (V, dX)` is indistinguishable from a semimartingale
with values in `G`. -/
theorem exists_isSemimartingale_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∃ Y : ι → Ω → G, IsSemimartingale Y 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨N, A, hN, hN_adapted, hN_cadlag, hA_adapted, hA, hXNA⟩ := hX.exists_decomposition
  obtain ⟨Y, -, hY, -, -, -, hY_eq⟩ := ProbabilityTheory.exists_isSemimartingale_stochIntegral
    (B := B) hX.stronglyAdapted hX.isRightContinuous hN hN_adapted hN_cadlag hA_adapted hA hXNA
    hV h_le
  exact ⟨Y, hY, hY_eq⟩

/-- **The stochastic integral is an extension of the elementary integral** which is linear,
respects indistinguishability and satisfies the dominated convergence theorem, on the processes
integrable with respect to some control process `A` of `X`. -/
theorem exists_isElementaryIntegralExtension (hX : IsSemimartingale X 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ A, IsControlProcess B X A 𝓕 P ∧ IsElementaryIntegralExtension B X 𝓕 P
      (fun V ↦ stochIntegral B V X 𝓕 P) {V | IsControlIntegrable 𝓕 A V} := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  exact ⟨A, hA, isElementaryIntegralExtension_stochIntegral hX.isRightContinuous
    hX.stronglyMeasurable hA⟩

section Associativity

variable {E' I J : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup I] [InnerProductSpace ℝ I]
  [CompleteSpace I] [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B₁ : E' →L[ℝ] G →L[ℝ] I} {B₃ : E' →L[ℝ] E →L[ℝ] J}
  {B₄ : J →L[ℝ] F →L[ℝ] I}

/-- **Associativity of the stochastic integral** (Métivier, 24.4 (2°)): let `V` and `W` be locally
bounded predictable processes and `S` a process with right-continuous paths and strongly measurable
values, indistinguishable from `∫ B (V, dX)`. Then `∫ B₁ (W, dS) = ∫ B₄ (B₃ (W, V), dX)`, up to
indistinguishability, where `B₁ w (B v x) = B₄ (B₃ w v) x`. -/
theorem ae_stochIntegral_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z) (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) {S : ι → Ω → G}
    (hS_rc : ∀ ω, IsRightContinuous (S · ω)) (hS_meas : ∀ t, StronglyMeasurable (S t))
    (hS : ∀ᵐ ω ∂P, ∀ t, S t ω = stochIntegral B V X 𝓕 P t ω) {W : ι → Ω → E'}
    (hW : IsStronglyPredictable 𝓕 W) (hW_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖W s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B₁ W S 𝓕 P t ω =
      stochIntegral B₄ (fun s ω ↦ B₃ (W s ω) (V s ω)) X 𝓕 P t ω := by
  -- a common control process of `X` for `B` and for `B₄`
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  obtain ⟨A₄, hA₄⟩ := hX.exists_isControlProcess B₄
  have hA' : IsControlProcess B X (A + A₄) 𝓕 P :=
    hA.add_right hA₄.adapted hA₄.nonneg hA₄.monotone hA₄.isRightContinuous
  have hA₄' : IsControlProcess B₄ X (A + A₄) 𝓕 P := by
    rw [add_comm]
    exact hA₄.add_right hA.adapted hA.nonneg hA.monotone hA.isRightContinuous
  exact (ProbabilityTheory.ae_stochIntegral_stochIntegral hX.isRightContinuous
    hX.stronglyMeasurable hA' hA₄' hB (.of_bddAbove hV h_bdd) hS_rc hS_meas hS
    (.of_bddAbove hW hW_bdd)).2

end Associativity

end IsSemimartingale

end Hilbert

end ProbabilityTheory

section Examples

/-! The main results apply to discrete and continuous time, and to operator-valued integrands
`E = F →L[ℝ] G` with `B` the evaluation, for any Hilbert spaces `F` and `G` (the space
`F →L[ℝ] G` need not be separable). -/

open ProbabilityTheory
open scoped NNReal

variable {Ω F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → Ω → F →L[ℝ] G} (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Set.Iic t)) :
    IsStochIntegrable (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V X 𝓕 P :=
  hX.isStochIntegrable_of_bddAbove hV h_bdd

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V : ℝ≥0 → Ω → F →L[ℝ] G} (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Set.Iic t)) :
    IsStochIntegrable (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V X 𝓕 P :=
  hX.isStochIntegrable_of_bddAbove hV h_bdd

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → Ω → F →L[ℝ] G} (hV : IsStronglyPredictable 𝓕 V)
    {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∃ Y : ℕ → Ω → G, IsSemimartingale Y 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t,
      Y t ω = stochIntegral (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V X 𝓕 P t ω :=
  hX.exists_isSemimartingale_stochIntegral hV h_le

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V : ℝ≥0 → Ω → F →L[ℝ] G} (hV : IsStronglyPredictable 𝓕 V)
    {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∃ Y : ℝ≥0 → Ω → G, IsSemimartingale Y 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t,
      Y t ω = stochIntegral (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V X 𝓕 P t ω :=
  hX.exists_isSemimartingale_stochIntegral hV h_le

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V' : ℕ → ℝ≥0 → Ω → F →L[ℝ] G} {V : ℝ≥0 → Ω → F →L[ℝ] G}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ℝ≥0 → Ω → ℝ}
    (hΦ : IsStronglyPredictable 𝓕 Φ) (hΦ_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖Φ s ω‖) '' Set.Iic t))
    (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (nhds (V t ω))) :
    TendstoUcp P (fun n ↦ stochIntegral (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (V' n) X 𝓕 P)
      (stochIntegral (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V X 𝓕 P) :=
  hX.tendstoUcp_stochIntegral hV' hΦ hΦ_bdd h_le h_lim

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V : ℝ≥0 → Ω → F →L[ℝ] G} (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Set.Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, Function.jump (stochIntegral (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V X 𝓕 P
      · ω) t = V t ω (Function.jump (X · ω) t) :=
  hX.ae_jump_stochIntegral (hX.isStochIntegrable_of_bddAbove hV h_bdd)

/-- On `ℕ`, every predictable process is integrable against every adapted process. -/
example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : StronglyAdapted 𝓕 X) {V : ℕ → Ω → F →L[ℝ] G} (hV : IsStronglyPredictable 𝓕 V) :
    IsStochIntegrable (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V X 𝓕 P :=
  (isSemimartingale_of_locallyFiniteOrder hX).isStochIntegrable_of_locallyFiniteOrderBot hV

end Examples
