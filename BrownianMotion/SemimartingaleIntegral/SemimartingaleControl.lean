/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.ControlFiniteVariation
public import BrownianMotion.Semimartingale.Basic
public import BrownianMotion.SemimartingaleIntegral.MartingaleControl

/-! # Control processes of semimartingales

Let `X = X_⊥ + M + A` where `M` is a locally square-integrable martingale with values in a Hilbert
space `F` and `A` is an adapted process with finite variation (Métivier's form of a semimartingale),
and let `B : E →L[ℝ] F →L[ℝ] G` be a continuous bilinear map into a Hilbert space `G`. If `C_M` is
the control process of `M` of `IsLocallySquareIntegrable.isControlProcess` and `C_A = ‖B‖ (1 + |A|)`
the control process of `A` of `HasFiniteVariation.isControlProcess_one_add`, then `2 (C_M + C_A)`
is a control process for `X` (Métivier, 23.9 and 23.14). In particular, every locally bounded
predictable process is `X`-integrable.

## Main definitions

* `ProbabilityTheory.martingaleControl B M P 𝓕`: the control process
  `1 + 4 ‖B‖² (⟨M⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²)` of a locally square-integrable martingale.
* `ProbabilityTheory.semimartingaleControl B M A P 𝓕`: the control process `2 (C_M + C_A)` of
  `X = X_⊥ + M + A`.

## Main statements

* `ProbabilityTheory.IsControlProcess.congr`: a control process of `X` is a control process of
  every process `Y` such that `Y - Y_⊥` and `X - X_⊥` are indistinguishable.
* `ProbabilityTheory.stochIntegral_congr`: the stochastic integrals against such processes are
  indistinguishable.
* `ProbabilityTheory.isControlProcess_semimartingaleControl`: `semimartingaleControl B M A P 𝓕` is a
  control process for `X`.
* `ProbabilityTheory.isStochIntegrable_of_bddAbove_of_ae_eq_add`: every locally bounded predictable
  process is `X`-integrable.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.9 and 23.14.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section Congr

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] in
/-- The elementary integral depends only on the increments of the integrator: if `X - X_⊥` and
`Y - Y_⊥` agree on a path, so do the elementary integrals against `X` and `Y`. -/
lemma SimpleProcess.integral_apply_eq_of_sub_bot (W : SimpleProcess E 𝓕) {ω : Ω}
    (h : ∀ t, Y t ω - Y ⊥ ω = X t ω - X ⊥ ω) (t : ι) :
    (W ●[B] Y) t ω = (W ●[B] X) t ω := by
  simp_rw [SimpleProcess.integral_apply_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  have h₁ := h (min p.1 t)
  have h₂ := h (min p.2 t)
  rw [← sub_sub_sub_cancel_right (Y (min p.2 t) ω) (Y (min p.1 t) ω) (Y ⊥ ω), h₁, h₂,
    sub_sub_sub_cancel_right]

/-- A control process for `X` is a control process for every process `Y` such that `Y - Y_⊥` and
`X - X_⊥` are indistinguishable. -/
lemma IsControlProcess.congr (hA : IsControlProcess B X A 𝓕 P)
    (h : ∀ᵐ ω ∂P, ∀ t, Y t ω - Y ⊥ ω = X t ω - X ⊥ ω) :
    IsControlProcess B Y A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le W τ hτ := by
    refine le_of_eq_of_le (lintegral_congr_ae ?_) (hA.lintegral_iSup_le W hτ)
    filter_upwards [h] with ω hω
    simp_rw [W.integral_apply_eq_of_sub_bot hω]

/-- An approximating sequence for `V` with respect to a control process of `X` is an approximating
sequence with respect to the same control process of `Y`, if `Y - Y_⊥` and `X - X_⊥` are
indistinguishable. -/
lemma IsApproxSeq.congr {W : ℕ → SimpleProcess E 𝓕} (hW : IsApproxSeq B X A V W P)
    (h : ∀ᵐ ω ∂P, ∀ t, Y t ω - Y ⊥ ω = X t ω - X ⊥ ω) :
    IsApproxSeq B Y A V W P where
  toIsControlIntegrable := hW.toIsControlIntegrable
  isControlProcess := hW.isControlProcess.congr h
  exists_controlNormSq_le := hW.exists_controlNormSq_le

/-- If `X - X_⊥` and `Y - Y_⊥` are indistinguishable, then `V` is `Y`-integrable as soon as it is
`X`-integrable. -/
lemma IsStochIntegrable.congr (hV : IsStochIntegrable B V X 𝓕 P)
    (h : ∀ᵐ ω ∂P, ∀ t, Y t ω - Y ⊥ ω = X t ω - X ⊥ ω) :
    IsStochIntegrable B V Y 𝓕 P := by
  obtain ⟨A, hA, hV⟩ := hV
  exact ⟨A, hA.congr h, hV⟩

variable [CompleteSpace G]

/-- The stochastic integral depends only on the increments of the integrator: if `X - X_⊥` and
`Y - Y_⊥` are indistinguishable, so are the stochastic integrals against `X` and `Y`. -/
theorem stochIntegral_congr [IsFiniteMeasure P] (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hY_rc : ∀ ω, IsRightContinuous (Y · ω))
    (hY : ∀ t, StronglyMeasurable (Y t)) (hV : IsStochIntegrable B V X 𝓕 P)
    (h : ∀ᵐ ω ∂P, ∀ t, Y t ω - Y ⊥ ω = X t ω - X ⊥ ω) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V Y 𝓕 P t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨A, W, hW⟩ := hV.exists_isApproxSeq
  filter_upwards [hW.ae_tendsto_stochIntegral hX_rc hX,
    (hW.congr h).ae_tendsto_stochIntegral hY_rc hY, h] with ω hX_lim hY_lim hω t
  refine tendsto_nhds_unique (hY_lim t) ?_
  simp_rw [(W _).integral_apply_eq_of_sub_bot hω]
  exact hX_lim t

end Congr

section Semimartingale

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {X M A : ι → Ω → F} {V : ι → Ω → E}

variable (B) in
/-- The control process `1 + 4 ‖B‖² (⟨M⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²)` of a locally square-integrable
martingale `M` (see `IsLocallySquareIntegrable.isControlProcess`). -/
noncomputable def martingaleControl (M : ι → Ω → F) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ι mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] :
    ι → Ω → ℝ :=
  fun t ω ↦ 1 + 4 * ‖B‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω)

variable (B) in
/-- The control process `2 (C_M + ‖B‖ (1 + |A|))` of `X = X_⊥ + M + A`, where `C_M` is the control
process `martingaleControl B M P 𝓕` of the locally square-integrable martingale `M` and `|A|` is
the variation process of `A` (see `isControlProcess_semimartingaleControl`). -/
noncomputable def semimartingaleControl (M A : ι → Ω → F) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ι mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] :
    ι → Ω → ℝ :=
  fun t ω ↦ 2 * (martingaleControl B M P 𝓕 t ω + ‖B‖ * (1 + variationProcess A ⊥ t ω))

/-- `martingaleControl B M P 𝓕` is a control process for an adapted locally square-integrable
martingale `M` with càdlàg paths. -/
lemma IsLocallySquareIntegrable.isControlProcess_martingaleControl
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsControlProcess B M (martingaleControl B M P 𝓕) 𝓕 P :=
  hM.isControlProcess hM_adapted hM_cadlag B

/-- **Control process of a semimartingale** (Métivier, 23.9 and 23.14, with corrected constants).
Let `X = X_⊥ + M + A` up to indistinguishability, where `M` is an adapted locally square-integrable
martingale with càdlàg paths and values in a Hilbert space and `A` is an adapted process with finite
variation. Then `2 (C_M + ‖B‖ (1 + |A|))` is a control process for `X`, where `C_M` is the control
process of `M` of `IsLocallySquareIntegrable.isControlProcess`. -/
theorem isControlProcess_semimartingaleControl (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hA_adapted : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) :
    IsControlProcess B X (semimartingaleControl B M A P 𝓕) 𝓕 P := by
  have h := (hM.isControlProcess_martingaleControl (B := B) hM_adapted hM_cadlag).add
    (fun ω ↦ (hM_cadlag ω).isRightContinuous) (fun t ↦ (hM_adapted t).mono (𝓕.le t))
    (hA.isControlProcess_one_add hA_adapted B P)
  refine h.congr ?_
  filter_upwards [hXMA] with ω hω t
  have h_bot := hω ⊥
  rw [add_assoc] at h_bot
  have h0 : M ⊥ ω + A ⊥ ω = 0 := add_eq_left.1 h_bot.symm
  simp only [Pi.add_apply]
  rw [hω t, h0]
  abel

/-- Every adapted process `X = X_⊥ + M + A` (up to indistinguishability), with `M` an adapted
locally square-integrable martingale with càdlàg paths and `A` an adapted process with finite
variation, has a control process. -/
theorem exists_isControlProcess (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hA_adapted : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) :
    ∃ C : ι → Ω → ℝ, IsControlProcess B X C 𝓕 P :=
  ⟨_, isControlProcess_semimartingaleControl hM hM_adapted hM_cadlag hA_adapted hA hXMA⟩

/-- Every locally bounded predictable process is `X`-integrable, for `X = X_⊥ + M + A` (up to
indistinguishability) with `M` an adapted locally square-integrable martingale with càdlàg paths and
`A` an adapted process with finite variation. -/
theorem isStochIntegrable_of_bddAbove_of_ae_eq_add (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hA_adapted : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A t ω) (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    IsStochIntegrable B V X 𝓕 P :=
  isStochIntegrable_of_bddAbove
    (isControlProcess_semimartingaleControl hM hM_adapted hM_cadlag hA_adapted hA hXMA) hV h_bdd

end Semimartingale

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X M A : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hA_adapted : StronglyAdapted 𝓕 A) (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + A t ω) :
    IsControlProcess B X (semimartingaleControl B M A P 𝓕) 𝓕 P :=
  isControlProcess_semimartingaleControl hM hM_adapted
    (fun _ ↦ continuous_of_discreteTopology.isCadlag) hA_adapted
    (hasFiniteVariation_of_locallyFiniteOrder A) hXMA

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X M A : ℝ≥0 → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_adapted : StronglyAdapted 𝓕 A)
    (hA : HasFiniteVariation A) (hXMA : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + M t ω + A t ω)
    {V : ℝ≥0 → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Set.Iic t)) :
    IsStochIntegrable B V X 𝓕 P :=
  isStochIntegrable_of_bddAbove_of_ae_eq_add hM hM_adapted hM_cadlag hA_adapted hA hXMA hV h_bdd

end Examples
