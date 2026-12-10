/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SquareIntegrable.DoobMeyerLocalUnique
public import BrownianMotion.StochasticIntegral.SquareIntegrable

/-! # Quadratic variation of locally square-integrable martingales

The predictable quadratic variation `⟨X⟩` of a locally square-integrable process `X` with càdlàg
paths is the predictable part of the Doob-Meyer decomposition of the local submartingale `‖X‖²`:
it is the unique predictable process `A` with monotone right-continuous paths and locally
integrable supremum, starting at `0`, such that `‖X‖² - A` is a local martingale.

## Main definitions

* `ProbabilityTheory.predQuadVariation X P 𝓕` (notation `⟨X; P, 𝓕⟩ₘ`): the predictable quadratic
  variation of `X`.
* `ProbabilityTheory.predQuadCovariation X Y P 𝓕` (notation `⟨X, Y; P, 𝓕⟩ₘ`): the predictable
  quadratic covariation of `X` and `Y`, defined by polarization.

## Main statements

* `ProbabilityTheory.isLocalMartingale_sq_norm_sub_predQuadVariation`: `‖X‖² - ⟨X⟩` is a local
  martingale.
* `ProbabilityTheory.predQuadVariation_eq_of_isLocalMartingale`: `⟨X⟩` is the unique compensator of
  `‖X‖²`.
* `ProbabilityTheory.predQuadVariation_stopIndicator`: `⟨X⟩` commutes with stopping.
* `ProbabilityTheory.predQuadVariation_const_smul`: `⟨c • X⟩ = c ^ 2 ⟨X⟩`.
* `ProbabilityTheory.predQuadCovariation_self`: `⟨X, X⟩ = ⟨X⟩`.

See `BrownianMotion.SquareIntegrable.QuadVariationHilbert` for the properties of `⟨X⟩` for
square-integrable martingales and of `⟨X, Y⟩` for processes with values in a Hilbert space.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {X Y : ι → Ω → E}

section LocallySquareIntegrable

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [MeasurableSpace ι] [BorelSpace ι]

/-- The sum of two locally square-integrable processes is locally square-integrable. -/
lemma IsLocallySquareIntegrable.add (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) :
    IsLocallySquareIntegrable (X + Y) 𝓕 P :=
  Locally.map₂ (f := (· + ·)) (add_zero 0) isStable_isSquareIntegrable isStable_isSquareIntegrable
    (fun _ _ hX hY ↦ hX.add hY) hX hY

/-- The difference of two locally square-integrable processes is locally square-integrable. -/
lemma IsLocallySquareIntegrable.sub (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) :
    IsLocallySquareIntegrable (X - Y) 𝓕 P :=
  Locally.map₂ (f := (· - ·)) (sub_zero 0) isStable_isSquareIntegrable isStable_isSquareIntegrable
    (fun _ _ hX hY ↦ hX.sub hY) hX hY

omit [IsFiniteMeasure P] [Approximable 𝓕 P] [PolishSpace ι] in
lemma IsLocallySquareIntegrable.const_smul (hX : IsLocallySquareIntegrable X 𝓕 P) (c : ℝ) :
    IsLocallySquareIntegrable (c • X) 𝓕 P :=
  Locally.map (g := (c • ·)) (smul_zero c) (fun _ hX ↦ hX.smul c) hX

omit [IsFiniteMeasure P] [Approximable 𝓕 P] [PolishSpace ι] in
lemma IsLocallySquareIntegrable.neg (hX : IsLocallySquareIntegrable X 𝓕 P) :
    IsLocallySquareIntegrable (-X) 𝓕 P :=
  Locally.map (g := (- ·)) neg_zero (fun _ hX ↦ hX.neg) hX

end LocallySquareIntegrable

open Classical in
/-- The predictable quadratic variation of a locally square-integrable martingale,
defined as the predictable part of the Doob-Meyer decomposition of its squared norm. -/
noncomputable
def predQuadVariation (X : ι → Ω → E) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ι mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] :
    ι → Ω → ℝ :=
  if hX : IsLocallySquareIntegrable X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω) then
    hX.1.isLocalSubmartingale_sq_norm.predictablePart (fun t ω ↦ ‖X t ω‖ ^ 2)
      (fun ω ↦ (hX.2 ω).norm_sq)
  else fun _ _ ↦ 0

@[inherit_doc predQuadVariation]
scoped notation "⟨" X "; " P ", " 𝓕 "⟩ₘ" => predQuadVariation X P 𝓕

@[simp]
lemma predQuadVariation_of_not_isLocallySquareIntegrable (hX : ¬IsLocallySquareIntegrable X 𝓕 P) :
    ⟨X; P, 𝓕⟩ₘ = fun _ _ ↦ 0 := by
  unfold predQuadVariation
  simp [hX]

@[simp]
lemma predQuadVariation_of_not_cadlag (hX_cadlag : ¬∀ ω, IsCadlag (X · ω)) :
    ⟨X; P, 𝓕⟩ₘ = fun _ _ ↦ 0 := by
  unfold predQuadVariation
  simp [hX_cadlag]

lemma isStronglyPredictable_predQuadVariation : IsStronglyPredictable 𝓕 ⟨X; P, 𝓕⟩ₘ := by
  by_cases hX : IsLocallySquareIntegrable X 𝓕 P
  swap
  · rw [predQuadVariation_of_not_isLocallySquareIntegrable hX]
    exact isStronglyPredictable_const 𝓕 _
  by_cases hX_cadlag : ∀ ω, IsCadlag (X · ω)
  swap
  · rw [predQuadVariation_of_not_cadlag hX_cadlag]
    exact isStronglyPredictable_const 𝓕 _
  unfold predQuadVariation
  rw [dite_eq_left ⟨hX, hX_cadlag⟩]
  exact hX.isLocalSubmartingale_sq_norm.isStronglyPredictable_predictablePart
    (fun ω ↦ (hX_cadlag ω).norm_sq)

lemma isCadlag_predQuadVariation (ω : Ω) : IsCadlag (⟨X; P, 𝓕⟩ₘ · ω) := by
  by_cases hX : IsLocallySquareIntegrable X 𝓕 P
  swap; · simp [hX]
  by_cases hX_cadlag : ∀ ω, IsCadlag (X · ω)
  swap; · simp [hX_cadlag]
  unfold predQuadVariation
  rw [dite_eq_left ⟨hX, hX_cadlag⟩]
  exact hX.isLocalSubmartingale_sq_norm.cadlag_predictablePart (fun ω ↦ (hX_cadlag ω).norm_sq) ω

lemma hasLocallyIntegrableSup_predQuadVariation :
    HasLocallyIntegrableSup ⟨X; P, 𝓕⟩ₘ 𝓕 P := by
  by_cases hX : IsLocallySquareIntegrable X 𝓕 P
  swap
  · rw [predQuadVariation_of_not_isLocallySquareIntegrable hX]
    exact hasLocallyIntegrableSup_const 0 𝓕
  by_cases hX_cadlag : ∀ ω, IsCadlag (X · ω)
  swap
  · rw [predQuadVariation_of_not_cadlag hX_cadlag]
    exact hasLocallyIntegrableSup_const 0 𝓕
  unfold predQuadVariation
  rw [dite_eq_left ⟨hX, hX_cadlag⟩]
  exact hX.isLocalSubmartingale_sq_norm.hasLocallyIntegrableSup_predictablePart
    (fun ω ↦ (hX_cadlag ω).norm_sq)

lemma monotone_predQuadVariation (ω : Ω) : Monotone (⟨X; P, 𝓕⟩ₘ · ω) := by
  by_cases hX : IsLocallySquareIntegrable X 𝓕 P
  swap; · rw [predQuadVariation_of_not_isLocallySquareIntegrable hX]; exact monotone_const
  by_cases hX_cadlag : ∀ ω, IsCadlag (X · ω)
  swap; · rw [predQuadVariation_of_not_cadlag hX_cadlag]; exact monotone_const
  unfold predQuadVariation
  rw [dite_eq_left ⟨hX, hX_cadlag⟩]
  exact hX.isLocalSubmartingale_sq_norm.monotone_predictablePart (fun ω ↦ (hX_cadlag ω).norm_sq) ω

/-- The predictable quadratic variation of a locally square-integrable process with càdlàg paths is
the predictable part of the Doob-Meyer decomposition of its squared norm. -/
lemma predQuadVariation_eq_predictablePart (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ⟨X; P, 𝓕⟩ₘ = hX.isLocalSubmartingale_sq_norm.predictablePart (fun t ω ↦ ‖X t ω‖ ^ 2)
      (fun ω ↦ (hX_cadlag ω).norm_sq) := by
  unfold predQuadVariation
  rw [dite_eq_left ⟨hX, hX_cadlag⟩]

/-- The predictable quadratic variation vanishes at `⊥`. -/
@[simp]
lemma predQuadVariation_bot : ⟨X; P, 𝓕⟩ₘ ⊥ = 0 := by
  by_cases hX : IsLocallySquareIntegrable X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)
  · rw [predQuadVariation_eq_predictablePart hX.1 hX.2]
    exact IsLocalSubmartingale.predictablePart_bot _ _
  · unfold predQuadVariation
    rw [dite_eq_right hX]
    rfl

lemma predQuadVariation_bot_apply (ω : Ω) : ⟨X; P, 𝓕⟩ₘ ⊥ ω = 0 := by simp

lemma predQuadVariation_nonneg (t : ι) (ω : Ω) : 0 ≤ ⟨X; P, 𝓕⟩ₘ t ω := by
  simpa using monotone_predQuadVariation (X := X) (P := P) (𝓕 := 𝓕) ω (bot_le (a := t))

/-- For a locally square-integrable process `X` with càdlàg paths, `‖X‖² - ⟨X⟩` is a local
martingale. -/
lemma isLocalMartingale_sq_norm_sub_predQuadVariation (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale (fun t ω ↦ ‖X t ω‖ ^ 2 - ⟨X; P, 𝓕⟩ₘ t ω) 𝓕 P := by
  have h := hX.isLocalSubmartingale_sq_norm.martingalePart_add_predictablePart
    (fun ω ↦ (hX_cadlag ω).norm_sq)
  rw [predQuadVariation_eq_predictablePart hX hX_cadlag]
  convert hX.isLocalSubmartingale_sq_norm.isLocalMartingale_martingalePart
    (fun ω ↦ (hX_cadlag ω).norm_sq) using 1
  ext t ω
  rw [sub_eq_iff_eq_add]
  exact congr_fun (congr_fun h t) ω

/-- **Characterization of the predictable quadratic variation.** Let `X` be a locally
square-integrable process with càdlàg paths. If `A` is a predictable process with monotone
right-continuous paths and locally integrable supremum, almost surely equal to `0` at `⊥`, such
that `‖X‖² - A` is a local martingale, then `A` and `⟨X⟩` are indistinguishable. -/
theorem predQuadVariation_eq_of_isLocalMartingale (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) {A : ι → Ω → ℝ}
    (hXA : IsLocalMartingale (fun t ω ↦ ‖X t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hA_bot : A ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X; P, 𝓕⟩ₘ t ω = A t ω := by
  rw [predQuadVariation_eq_predictablePart hX hX_cadlag]
  exact hX.isLocalSubmartingale_sq_norm.predictablePart_eq_of_isLocalMartingale _ hXA hA hA_rc
    hA_mono hA_int hA_bot

/-- The predictable quadratic variation commutes with stopping: for a stopping time `τ`,
`⟨1_{τ > ⊥} X^τ⟩` and `1_{τ > ⊥} ⟨X⟩^τ` are indistinguishable. -/
theorem predQuadVariation_stopIndicator (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨stopIndicator τ X; P, 𝓕⟩ₘ t ω = stopIndicator τ ⟨X; P, 𝓕⟩ₘ t ω := by
  refine predQuadVariation_eq_of_isLocalMartingale (isStable_isSquareIntegrable.locally X hX τ hτ)
    (isCadlag_stopIndicator hX_cadlag hτ) ?_
    (isStable_isStronglyPredictable ⟨X; P, 𝓕⟩ₘ isStronglyPredictable_predQuadVariation τ hτ)
    (isStable_rightContinuous ⟨X; P, 𝓕⟩ₘ
      (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous) τ hτ)
    (fun ω ↦ (monotone_predQuadVariation ω).stoppedProcess_indicator _ _)
    (isStable_hasLocallyIntegrableSup ⟨X; P, 𝓕⟩ₘ hasLocallyIntegrableSup_predQuadVariation τ hτ)
    (ae_of_all _ fun ω ↦ ?_)
  · have h := isStable_martingale.locally _
      (isLocalMartingale_sq_norm_sub_predQuadVariation hX hX_cadlag) τ hτ
    rw [stoppedProcess_indicator_eq_stopIndicator,
      stopIndicator_comp₂ (f := fun (x : E) (a : ℝ) ↦ ‖x‖ ^ 2 - a) (by simp)] at h
    exact h
  · simp [stopIndicator_bot_apply]

/-- The predictable quadratic variation is quadratic: `⟨c • X⟩` and `c ^ 2 • ⟨X⟩` are
indistinguishable. -/
theorem predQuadVariation_const_smul (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨c • X; P, 𝓕⟩ₘ t ω = c ^ 2 * ⟨X; P, 𝓕⟩ₘ t ω := by
  have hA_rc (ω : Ω) : IsRightContinuous (⟨X; P, 𝓕⟩ₘ · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have h := predQuadVariation_eq_of_isLocalMartingale (A := c ^ 2 • ⟨X; P, 𝓕⟩ₘ) (hX.const_smul c)
    (fun ω ↦ (hX_cadlag ω).const_smul c) ?_
    (isStronglyPredictable_predQuadVariation.const_smul (c ^ 2))
    (fun ω ↦ (hA_rc ω).const_smul (c ^ 2))
    (fun ω s t hst ↦ smul_le_smul_of_nonneg_left (monotone_predQuadVariation ω hst) (sq_nonneg c))
    (hasLocallyIntegrableSup_predQuadVariation.const_smul
      isStronglyPredictable_predQuadVariation.stronglyAdapted hA_rc _)
    (ae_of_all _ fun ω ↦ by simp)
  · simpa using h
  · convert (isLocalMartingale_sq_norm_sub_predQuadVariation hX hX_cadlag).const_smul (c ^ 2)
      using 1
    ext t ω
    simp [norm_smul, mul_pow, mul_sub]

/-- Predictable quadratic covariation of two processes. -/
noncomputable
def predQuadCovariation (X Y : ι → Ω → E) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ι mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] :
    ι → Ω → ℝ :=
  (⟨X + Y; P, 𝓕⟩ₘ - ⟨X; P, 𝓕⟩ₘ - ⟨Y; P, 𝓕⟩ₘ) / 2

@[inherit_doc predQuadCovariation]
scoped notation "⟨" X ", " Y "; " P ", " 𝓕 "⟩ₘ" => predQuadCovariation X Y P 𝓕

lemma isStronglyPredictable_predQuadCovariation : IsStronglyPredictable 𝓕 ⟨X, Y; P, 𝓕⟩ₘ := by
  unfold predQuadCovariation
  simp_rw [div_eq_inv_mul]
  refine IsStronglyPredictable.const_smul (2⁻¹ : ℝ) ?_
  refine IsStronglyPredictable.sub ?_ isStronglyPredictable_predQuadVariation
  exact isStronglyPredictable_predQuadVariation.sub isStronglyPredictable_predQuadVariation

lemma isCadlag_predQuadCovariation (ω : Ω) : IsCadlag (⟨X, Y; P, 𝓕⟩ₘ · ω) := by
  unfold predQuadCovariation
  simp_rw [div_eq_inv_mul]
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.ofNat_apply, Pi.sub_apply]
  refine IsCadlag.fun_mul IsCadlag.const ?_
  refine IsCadlag.sub ?_ (isCadlag_predQuadVariation ω)
  exact (isCadlag_predQuadVariation ω).sub (isCadlag_predQuadVariation ω)

/-- The predictable quadratic covariation is symmetric. -/
lemma predQuadCovariation_comm (X Y : ι → Ω → E) : ⟨X, Y; P, 𝓕⟩ₘ = ⟨Y, X; P, 𝓕⟩ₘ := by
  simp only [predQuadCovariation, add_comm X Y, sub_sub, add_comm ⟨X; P, 𝓕⟩ₘ]

@[simp]
lemma predQuadCovariation_bot : ⟨X, Y; P, 𝓕⟩ₘ ⊥ = 0 := by
  ext ω
  simp [predQuadCovariation]

/-- The predictable quadratic covariation of a process with itself is its predictable quadratic
variation, up to indistinguishability. -/
lemma predQuadCovariation_self (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X, X; P, 𝓕⟩ₘ t ω = ⟨X; P, 𝓕⟩ₘ t ω := by
  filter_upwards [predQuadVariation_const_smul hX hX_cadlag 2] with ω hω t
  simp only [predQuadCovariation, Pi.div_apply, Pi.sub_apply, ← two_smul ℝ X, hω t,
    Pi.ofNat_apply]
  ring

lemma hasLocallyIntegrableSup_predQuadCovariation :
    HasLocallyIntegrableSup ⟨X, Y; P, 𝓕⟩ₘ 𝓕 P := by
  have hA (Z : ι → Ω → E) : StronglyAdapted 𝓕 ⟨Z; P, 𝓕⟩ₘ :=
    isStronglyPredictable_predQuadVariation.stronglyAdapted
  have hAc (Z : ι → Ω → E) (ω : Ω) : IsCadlag (⟨Z; P, 𝓕⟩ₘ · ω) := isCadlag_predQuadVariation ω
  have h_eq : ⟨X, Y; P, 𝓕⟩ₘ
      = (2⁻¹ : ℝ) • (⟨X + Y; P, 𝓕⟩ₘ - ⟨X; P, 𝓕⟩ₘ - ⟨Y; P, 𝓕⟩ₘ) := by
    ext t ω
    simp [predQuadCovariation, div_eq_inv_mul]
  have h_sub : HasLocallyIntegrableSup (⟨X + Y; P, 𝓕⟩ₘ - ⟨X; P, 𝓕⟩ₘ) 𝓕 P :=
    hasLocallyIntegrableSup_predQuadVariation.sub hasLocallyIntegrableSup_predQuadVariation
      (hA _) (fun ω ↦ (hAc _ ω).isRightContinuous) (hA _) (fun ω ↦ (hAc _ ω).isRightContinuous)
  rw [h_eq]
  refine HasLocallyIntegrableSup.const_smul ?_ (((hA _).sub (hA _)).sub (hA _))
    (fun ω ↦ (((hAc _ ω).sub (hAc _ ω)).sub (hAc _ ω)).isRightContinuous) _
  exact h_sub.sub hasLocallyIntegrableSup_predQuadVariation ((hA _).sub (hA _))
    (fun ω ↦ ((hAc _ ω).sub (hAc _ ω)).isRightContinuous) (hA _)
    (fun ω ↦ (hAc _ ω).isRightContinuous)

section ContinuousLinearMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [Approximable 𝓕 P] in
/-- The image of a locally square-integrable process by a continuous linear map is locally
square-integrable. -/
lemma IsLocallySquareIntegrable.continuousLinearMap_comp (hX : IsLocallySquareIntegrable X 𝓕 P)
    (L : E →L[ℝ] E') :
    IsLocallySquareIntegrable (fun t ω ↦ L (X t ω)) 𝓕 P :=
  Locally.map (g := L) (map_zero L) (fun _ hY ↦ hY.continuousLinearMap_comp L) hX

/-- The predictable quadratic variation is invariant under composition with a linear isometry. -/
theorem predQuadVariation_linearIsometry_comp (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (L : E →ₗᵢ[ℝ] E') :
    ∀ᵐ ω ∂P, ∀ t, predQuadVariation (fun t ω ↦ L (X t ω)) P 𝓕 t ω
      = predQuadVariation X P 𝓕 t ω := by
  refine predQuadVariation_eq_of_isLocalMartingale
    (hX.continuousLinearMap_comp L.toContinuousLinearMap)
    (fun ω ↦ (hX_cadlag ω).continuous_comp L.continuous) ?_
    isStronglyPredictable_predQuadVariation
    (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous) monotone_predQuadVariation
    hasLocallyIntegrableSup_predQuadVariation (ae_of_all _ fun ω ↦ by simp)
  convert isLocalMartingale_sq_norm_sub_predQuadVariation hX hX_cadlag using 3 with t ω
  simp

end ContinuousLinearMap

end ProbabilityTheory
