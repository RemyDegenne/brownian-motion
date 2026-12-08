/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.DoobMeyerLocal

/-! # Uniqueness of the Doob-Meyer decomposition of local submartingales

We prove that the predictable part of the Doob-Meyer decomposition of a local submartingale is
unique up to indistinguishability: if `M + A = M' + A'` for two local martingales `M`, `M'` and
two predictable processes `A`, `A'` with monotone right-continuous paths and locally integrable
supremum, which are almost surely equal at `⊥`, then `A` and `A'` are indistinguishable, as well
as `M` and `M'`. This is a localization of `MeasureTheory.doob_meyer_unique`.

We also prove that local martingales and processes with locally integrable supremum are stable
under the algebraic operations.

## Main statements

* `ProbabilityTheory.Locally.map₂`: if `X` has a stable property `p` locally and `Y` has a stable
  property `q` locally, then `f (X, Y)` has locally any property implied by `p` and `q`.
* `ProbabilityTheory.IsLocalMartingale.add`, `IsLocalMartingale.sub`,
  `IsLocalMartingale.const_smul`: local martingales form a vector space.
* `ProbabilityTheory.HasLocallyIntegrableSup.add`, `HasLocallyIntegrableSup.sub`,
  `HasLocallyIntegrableSup.const_smul`: algebra of adapted right-continuous processes with locally
  integrable supremum.
* `ProbabilityTheory.indistinguishable_of_isLocalMartingale_sub`: if `A` and `B` are predictable
  processes with monotone right-continuous paths and locally integrable supremum, equal at `⊥`, and
  `A - B` is a local martingale, then `A` and `B` are indistinguishable.
* `ProbabilityTheory.doob_meyer_unique_of_isLocalMartingale`: uniqueness of the Doob-Meyer
  decomposition of a local submartingale.
* `ProbabilityTheory.IsLocalSubmartingale.predictablePart_eq_of_isLocalMartingale`: the predictable
  part `IsLocalSubmartingale.predictablePart` is the unique predictable compensator of a local
  submartingale.
* `ProbabilityTheory.indistinguishable_sub_of_isLocalMartingale`: uniqueness for differences of
  predictable increasing processes (predictable processes of finite variation).

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorem 5.48.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

section Stable

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-- If a stable property holds for `1_{σ > ⊥} X^σ`, then it holds for `1_{τ > ⊥} X^τ` for every
stopping time `τ ≤ σ`. -/
lemma IsStable.stopIndicator_of_le [Zero E] {p : (ι → Ω → E) → Prop} (hp : IsStable 𝓕 p)
    {X : ι → Ω → E} {σ τ : Ω → WithTop ι} (hX : p (stopIndicator σ X))
    (hτ : IsStoppingTime 𝓕 τ) (hτσ : τ ≤ σ) :
    p (stopIndicator τ X) := by
  rw [stopIndicator, ← stoppedProcess_indicator_stoppedProcess_indicator_of_le hτσ]
  exact hp _ hX τ hτ

variable [TopologicalSpace ι] [OrderTopology ι]

/-- If `X` satisfies a property `p` locally, then `g ∘ X` satisfies locally any property implied
by `p`, for a pointwise map `g` with `g 0 = 0`. -/
lemma Locally.map [Zero E] [Zero F] {p : (ι → Ω → E) → Prop} {r : (ι → Ω → F) → Prop}
    {X : ι → Ω → E} {g : E → F} (hg : g 0 = 0)
    (hpr : ∀ X : ι → Ω → E, p X → r (fun t ω ↦ g (X t ω))) (hX : Locally p 𝓕 X P) :
    Locally r 𝓕 (fun t ω ↦ g (X t ω)) P := by
  refine ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_comp hg]
  exact hpr _ (hX.stoppedProcess_localSeq n)

/-- If `X` satisfies a stable property `p` locally and `Y` satisfies a stable property `q`
locally, then `f (X, Y)` satisfies locally any property implied by `p` and `q`, for a pointwise
operation `f` with `f 0 0 = 0`. -/
lemma Locally.map₂ [Zero E] [Zero F] [Zero G] {p : (ι → Ω → E) → Prop}
    {q : (ι → Ω → F) → Prop} {r : (ι → Ω → G) → Prop} {X : ι → Ω → E} {Y : ι → Ω → F}
    {f : E → F → G} (hf : f 0 0 = 0) (hp : IsStable 𝓕 p) (hq : IsStable 𝓕 q)
    (hpqr : ∀ (X : ι → Ω → E) (Y : ι → Ω → F), p X → q Y → r (fun t ω ↦ f (X t ω) (Y t ω)))
    (hX : Locally p 𝓕 X P) (hY : Locally q 𝓕 Y P) :
    Locally r 𝓕 (fun t ω ↦ f (X t ω) (Y t ω)) P := by
  have hτ := hX.isLocalizingSequence_localSeq.min hY.isLocalizingSequence_localSeq
  refine ⟨_, hτ, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_comp₂ hf]
  exact hpqr _ _
    (hp.stopIndicator_of_le (hX.stoppedProcess_localSeq n) (hτ.isStoppingTime n)
      fun _ ↦ inf_le_left)
    (hq.stopIndicator_of_le (hY.stoppedProcess_localSeq n) (hτ.isStoppingTime n)
      fun _ ↦ inf_le_right)

end Stable

section LocalMartingale

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [Approximable 𝓕 P] {X Y : ι → Ω → E}

/-- The sum of two local martingales is a local martingale. -/
lemma IsLocalMartingale.add (hX : IsLocalMartingale X 𝓕 P) (hY : IsLocalMartingale Y 𝓕 P) :
    IsLocalMartingale (X + Y) 𝓕 P :=
  Locally.map₂ (f := (· + ·)) (add_zero 0) isStable_martingale isStable_martingale
    (fun _ _ hX hY ↦ ⟨hX.1.add hY.1, fun ω ↦ (hX.2 ω).add (hY.2 ω)⟩) hX hY

/-- The difference of two local martingales is a local martingale. -/
lemma IsLocalMartingale.sub (hX : IsLocalMartingale X 𝓕 P) (hY : IsLocalMartingale Y 𝓕 P) :
    IsLocalMartingale (X - Y) 𝓕 P :=
  Locally.map₂ (f := (· - ·)) (sub_zero 0) isStable_martingale isStable_martingale
    (fun _ _ hX hY ↦ ⟨hX.1.sub hY.1, fun ω ↦ (hX.2 ω).sub (hY.2 ω)⟩) hX hY

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [IsFiniteMeasure P]
  [Approximable 𝓕 P] in
/-- A scalar multiple of a local martingale is a local martingale. -/
lemma IsLocalMartingale.const_smul (hX : IsLocalMartingale X 𝓕 P) (c : ℝ) :
    IsLocalMartingale (c • X) 𝓕 P :=
  Locally.map (g := (c • ·)) (smul_zero c)
    (fun _ hX ↦ ⟨hX.1.smul c, fun ω ↦ (hX.2 ω).const_smul c⟩) hX

omit [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [IsFiniteMeasure P]
  [Approximable 𝓕 P] in
lemma IsLocalMartingale.neg (hX : IsLocalMartingale X 𝓕 P) :
    IsLocalMartingale (-X) 𝓕 P :=
  Locally.map (g := (- ·)) neg_zero
    (fun _ hX ↦ ⟨hX.1.neg, fun ω ↦ (hX.2 ω).neg⟩) hX

end LocalMartingale

section Uniqueness

variable {ι Ω E : Type*} [LinearOrder ι] [MeasurableSpace ι] [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A process with integrable supremum is integrable at each time, if it is almost everywhere
strongly measurable. -/
lemma HasIntegrableSup.integrable {X : ι → Ω → E} (hX : HasIntegrableSup X P)
    (hX_meas : ∀ t, AEStronglyMeasurable (X t) P) (t : ι) :
    Integrable (X t) P := by
  refine ⟨hX_meas t, (lintegral_mono fun ω ↦ ?_).trans_lt (hX.2 t).hasFiniteIntegral⟩
  rw [eNorm_eq_self]
  exact le_iSup₂ (f := fun s _ ↦ ‖X s ω‖ₑ) t le_rfl

end Uniqueness

section StronglyAdaptedRightContinuous

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [TopologicalSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E] [Zero E] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ}

/-- The class of adapted processes with right-continuous paths is stable. -/
lemma isStable_stronglyAdapted_rightContinuous :
    IsStable 𝓕 (fun Z : ι → Ω → E ↦ StronglyAdapted 𝓕 Z ∧ ∀ ω, IsRightContinuous (Z · ω)) :=
  fun Z hZ τ hτ ↦ ⟨hZ.1.stoppedProcess_indicator hZ.2 hτ, isStable_rightContinuous Z hZ.2 τ hτ⟩

end StronglyAdaptedRightContinuous

section LocallyIntegrableSup

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X Y : ι → Ω → E}

/-- The sum of two adapted processes with right-continuous paths and locally integrable supremum
has locally integrable supremum. -/
lemma HasLocallyIntegrableSup.add (hX : HasLocallyIntegrableSup X 𝓕 P)
    (hY : HasLocallyIntegrableSup Y 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) (hYa : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsRightContinuous (Y · ω)) :
    HasLocallyIntegrableSup (X + Y) 𝓕 P := by
  have h_stable := (isStable_stronglyAdapted_rightContinuous (E := E) (𝓕 := 𝓕)).and
    (isStable_hasIntegrableSup (P := P))
  exact Locally.map₂ (f := (· + ·)) (add_zero 0) h_stable h_stable
    (fun _ _ hX hY ↦ hX.2.add hY.2 (hX.1.1.add hY.1.1) fun ω ↦ (hX.1.2 ω).add (hY.1.2 ω))
    (locally_and_of_isStable isStable_stronglyAdapted_rightContinuous ⟨hXa, hXc⟩ hX)
    (locally_and_of_isStable isStable_stronglyAdapted_rightContinuous ⟨hYa, hYc⟩ hY)

/-- A scalar multiple of an adapted process with right-continuous paths and locally integrable
supremum has locally integrable supremum. -/
lemma HasLocallyIntegrableSup.const_smul [NormedSpace ℝ E] (hX : HasLocallyIntegrableSup X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsRightContinuous (X · ω)) (c : ℝ) :
    HasLocallyIntegrableSup (c • X) 𝓕 P :=
  Locally.map (g := (c • ·)) (smul_zero c)
    (fun _ hX ↦ hX.2.const_smul c (hX.1.1.smul c) fun ω ↦ (hX.1.2 ω).const_smul c)
    (locally_and_of_isStable isStable_stronglyAdapted_rightContinuous ⟨hXa, hXc⟩ hX)

/-- The difference of two adapted processes with right-continuous paths and locally integrable
supremum has locally integrable supremum. -/
lemma HasLocallyIntegrableSup.sub [NormedSpace ℝ E] (hX : HasLocallyIntegrableSup X 𝓕 P)
    (hY : HasLocallyIntegrableSup Y 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) (hYa : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsRightContinuous (Y · ω)) :
    HasLocallyIntegrableSup (X - Y) 𝓕 P := by
  have h := hX.add (hY.const_smul hYa hYc (-1)) hXa hXc (hYa.smul (-1))
    fun ω ↦ (hYc ω).const_smul (-1)
  simpa [sub_eq_add_neg] using h

end LocallyIntegrableSup

section LocalUniqueness

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [Approximable 𝓕 P] {A B : ι → Ω → ℝ}

/-- If `A` and `B` are predictable processes with monotone right-continuous paths and locally
integrable supremum, almost surely equal at `⊥`, and such that `A - B` is a local martingale, then
`A` and `B` are indistinguishable. -/
theorem indistinguishable_of_isLocalMartingale_sub
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hB : IsStronglyPredictable 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_int : HasLocallyIntegrableSup B 𝓕 P)
    (h_bot : A ⊥ =ᵐ[P] B ⊥) (hAB : IsLocalMartingale (A - B) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω := by
  -- a common localizing sequence for `A - B`, `A` and `B`
  have hτ := (Locally.isLocalizingSequence_localSeq hAB).min
    (hA_int.isLocalizingSequence_localSeq.min hB_int.isLocalizingSequence_localSeq)
  set τ := Locally.localSeq hAB ⊓ (hA_int.localSeq ⊓ hB_int.localSeq) with hτ_def
  refine indistinguishable_of_stopIndicator hτ.tendsto_top fun n ↦ ?_
  have hτn : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
  have h_int {C : ι → Ω → ℝ} (hC : IsStronglyPredictable 𝓕 C)
      (hC_int : HasIntegrableSup (stopIndicator (τ n) C) P) (t : ι) :
      Integrable (stopIndicator (τ n) C t) P :=
    hC_int.integrable (fun t ↦ ((isStable_isStronglyPredictable C hC (τ n) hτn).stronglyAdapted
      t).mono (𝓕.le t) |>.aestronglyMeasurable) t
  refine indistinguishable_of_martingale_sub (isStable_isStronglyPredictable A hA _ hτn)
    (isStable_rightContinuous A hA_rc _ hτn) (fun ω ↦ (hA_mono ω).stoppedProcess_indicator _ _)
    (h_int hA (isStable_hasIntegrableSup.stopIndicator_of_le
      (hA_int.stoppedProcess_localSeq n) hτn fun _ ↦ inf_le_right.trans inf_le_left))
    (isStable_isStronglyPredictable B hB _ hτn)
    (isStable_rightContinuous B hB_rc _ hτn) (fun ω ↦ (hB_mono ω).stoppedProcess_indicator _ _)
    (h_int hB (isStable_hasIntegrableSup.stopIndicator_of_le
      (hB_int.stoppedProcess_localSeq n) hτn fun _ ↦ inf_le_right.trans inf_le_right)) ?_ ?_
  · rw [stopIndicator_bot, stopIndicator_bot]
    filter_upwards [h_bot] with ω hω
    simp only [Set.indicator_apply, hω]
  · rw [← stopIndicator_sub]
    exact (isStable_martingale.stopIndicator_of_le (Locally.stoppedProcess_localSeq hAB n) hτn
      fun _ ↦ inf_le_left).1

/-- **Uniqueness of the Doob-Meyer decomposition of a local submartingale.** If `M + A = M' + A'`
for two local martingales `M`, `M'` and two predictable processes `A`, `A'` with monotone
right-continuous paths and locally integrable supremum, which are almost surely equal at `⊥`, then
`A` and `A'` are indistinguishable, as well as `M` and `M'`. -/
theorem doob_meyer_unique_of_isLocalMartingale {M M' A A' : ι → Ω → ℝ} (h : M + A = M' + A')
    (hM : IsLocalMartingale M 𝓕 P) (hM' : IsLocalMartingale M' 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hA' : IsStronglyPredictable 𝓕 A') (hA'_rc : ∀ ω, IsRightContinuous (A' · ω))
    (hA'_mono : ∀ ω, Monotone (A' · ω)) (hA'_int : HasLocallyIntegrableSup A' 𝓕 P)
    (h_bot : A ⊥ =ᵐ[P] A' ⊥) :
    (∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω) ∧ (∀ᵐ ω ∂P, ∀ t, M t ω = M' t ω) := by
  have h_sub : A - A' = M' - M := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm]
    exact h
  have hA_eq : ∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω :=
    indistinguishable_of_isLocalMartingale_sub hA hA_rc hA_mono hA_int hA' hA'_rc hA'_mono hA'_int
      h_bot (h_sub ▸ hM'.sub hM)
  refine ⟨hA_eq, ?_⟩
  filter_upwards [hA_eq] with ω hω t
  have h_apply : M t ω + A t ω = M' t ω + A' t ω := congr_fun (congr_fun h t) ω
  rw [hω t] at h_apply
  exact add_right_cancel h_apply

/-- The predictable part of the Doob-Meyer decomposition of a local submartingale `X` is its unique
compensator: if `X - A` is a local martingale for a predictable process `A` with monotone
right-continuous paths and locally integrable supremum, almost surely equal to `0` at `⊥`, then `A`
is indistinguishable from `IsLocalSubmartingale.predictablePart X`. -/
theorem IsLocalSubmartingale.predictablePart_eq_of_isLocalMartingale
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X A : ι → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hXA : IsLocalMartingale (X - A) 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hA_bot : A ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, hX.predictablePart X hX_cadlag t ω = A t ω := by
  refine (doob_meyer_unique_of_isLocalMartingale ?_ (hX.isLocalMartingale_martingalePart hX_cadlag)
    hXA (hX.isStronglyPredictable_predictablePart hX_cadlag)
    (fun ω ↦ (hX.cadlag_predictablePart hX_cadlag ω).isRightContinuous)
    (hX.monotone_predictablePart hX_cadlag) (hX.hasLocallyIntegrableSup_predictablePart hX_cadlag)
    hA hA_rc hA_mono hA_int ?_).1
  · rw [← hX.martingalePart_add_predictablePart hX_cadlag, sub_add_cancel]
  · rw [hX.predictablePart_bot hX_cadlag]
    exact hA_bot.symm

end LocalUniqueness

section FiniteVariation

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]

/-- Let `A₁ - A₂` and `B₁ - B₂` be differences of predictable processes with monotone
right-continuous paths and locally integrable supremum, almost surely equal at `⊥`. If
`(A₁ - A₂) - (B₁ - B₂)` is a local martingale, then `A₁ - A₂` and `B₁ - B₂` are
indistinguishable. -/
theorem indistinguishable_sub_of_isLocalMartingale {A₁ A₂ B₁ B₂ : ι → Ω → ℝ}
    (hA₁ : IsStronglyPredictable 𝓕 A₁) (hA₁_rc : ∀ ω, IsRightContinuous (A₁ · ω))
    (hA₁_mono : ∀ ω, Monotone (A₁ · ω)) (hA₁_int : HasLocallyIntegrableSup A₁ 𝓕 P)
    (hA₂ : IsStronglyPredictable 𝓕 A₂) (hA₂_rc : ∀ ω, IsRightContinuous (A₂ · ω))
    (hA₂_mono : ∀ ω, Monotone (A₂ · ω)) (hA₂_int : HasLocallyIntegrableSup A₂ 𝓕 P)
    (hB₁ : IsStronglyPredictable 𝓕 B₁) (hB₁_rc : ∀ ω, IsRightContinuous (B₁ · ω))
    (hB₁_mono : ∀ ω, Monotone (B₁ · ω)) (hB₁_int : HasLocallyIntegrableSup B₁ 𝓕 P)
    (hB₂ : IsStronglyPredictable 𝓕 B₂) (hB₂_rc : ∀ ω, IsRightContinuous (B₂ · ω))
    (hB₂_mono : ∀ ω, Monotone (B₂ · ω)) (hB₂_int : HasLocallyIntegrableSup B₂ 𝓕 P)
    (h_bot : A₁ ⊥ - A₂ ⊥ =ᵐ[P] B₁ ⊥ - B₂ ⊥) (h : IsLocalMartingale ((A₁ - A₂) - (B₁ - B₂)) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A₁ t ω - A₂ t ω = B₁ t ω - B₂ t ω := by
  have h_eq : (A₁ + B₂) - (B₁ + A₂) = (A₁ - A₂) - (B₁ - B₂) := by abel
  have h' := indistinguishable_of_isLocalMartingale_sub (A := A₁ + B₂) (B := B₁ + A₂)
    (hA₁.add hB₂) (fun ω ↦ (hA₁_rc ω).add (hB₂_rc ω)) (fun ω ↦ (hA₁_mono ω).add (hB₂_mono ω))
    (hA₁_int.add hB₂_int hA₁.stronglyAdapted hA₁_rc hB₂.stronglyAdapted hB₂_rc)
    (hB₁.add hA₂) (fun ω ↦ (hB₁_rc ω).add (hA₂_rc ω)) (fun ω ↦ (hB₁_mono ω).add (hA₂_mono ω))
    (hB₁_int.add hA₂_int hB₁.stronglyAdapted hB₁_rc hA₂.stronglyAdapted hA₂_rc) ?_ (h_eq ▸ h)
  · filter_upwards [h'] with ω hω t
    have := hω t
    simp only [Pi.add_apply] at this
    linarith
  · filter_upwards [h_bot] with ω hω
    simp only [Pi.add_apply, Pi.sub_apply] at hω ⊢
    linarith

end FiniteVariation

section Examples

/-! The uniqueness of the Doob-Meyer decomposition applies to discrete and continuous time. -/

open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} {A B : ℕ → Ω → ℝ}
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hB : IsStronglyPredictable 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_int : HasLocallyIntegrableSup B 𝓕 P)
    (h_bot : A ⊥ =ᵐ[P] B ⊥) (hAB : IsLocalMartingale (A - B) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω :=
  indistinguishable_of_isLocalMartingale_sub hA hA_rc hA_mono hA_int hB hB_rc hB_mono hB_int
    h_bot hAB

example {𝓕 : Filtration ℝ≥0 mΩ} {A B : ℝ≥0 → Ω → ℝ}
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hB : IsStronglyPredictable 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_int : HasLocallyIntegrableSup B 𝓕 P)
    (h_bot : A ⊥ =ᵐ[P] B ⊥) (hAB : IsLocalMartingale (A - B) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω :=
  indistinguishable_of_isLocalMartingale_sub hA hA_rc hA_mono hA_int hB hB_rc hB_mono hB_int
    h_bot hAB

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X A : ℕ → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hXA : IsLocalMartingale (X - A) 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_int : HasLocallyIntegrableSup A 𝓕 P) (hA_bot : A ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, hX.predictablePart X hX_cadlag t ω = A t ω :=
  hX.predictablePart_eq_of_isLocalMartingale hX_cadlag hXA hA hA_rc hA_mono hA_int hA_bot

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X A : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hXA : IsLocalMartingale (X - A) 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_int : HasLocallyIntegrableSup A 𝓕 P) (hA_bot : A ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, hX.predictablePart X hX_cadlag t ω = A t ω :=
  hX.predictablePart_eq_of_isLocalMartingale hX_cadlag hXA hA hA_rc hA_mono hA_int hA_bot

end Examples

end ProbabilityTheory
