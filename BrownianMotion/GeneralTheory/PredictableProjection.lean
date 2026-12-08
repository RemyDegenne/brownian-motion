/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.GeneralTheory.MartingalePredictable
public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModificationBanach

/-!
# The predictable projection

A predictable process `Y` is a **predictable projection** of a process `X` if for every predictable
time `τ`, `Y_τ 1_{τ < ∞}` is a version of the conditional expectation of `X_τ 1_{τ < ∞}` given the
σ-algebra `𝓕_{τ-}` of the strict past of `τ`. By the predictable section theorem, the predictable
projection is unique up to indistinguishability.

We prove that every bounded measurable real process has a predictable projection, for a filtration
satisfying the usual conditions (Métivier, Theorem 14.2). The proof is a monotone class argument:
the class of measurable sets `B ⊆ ι × Ω` whose indicator has a predictable projection contains the
rectangles `[a, b] × F`, whose indicator has the predictable projection `1_{[a, b]} M₋`, where `M₋`
is the left-limit process of the càdlàg version `M` of the martingale `t ↦ E[1_F | 𝓕 t]`.

## Main definitions

* `MeasureTheory.IsPredictableProjection 𝓕 P X Y`: `Y` is a predictable projection of `X`.

## Main statements

* `MeasureTheory.isPredictableProjection_iff_integral_eq`: characterization by the expectations
  `E[Y_τ 1_{τ < ∞}] = E[X_τ 1_{τ < ∞}]` at predictable times `τ`.
* `MeasureTheory.IsPredictableProjection.indistinguishable`: uniqueness of the predictable
  projection up to indistinguishability.
* `MeasureTheory.exists_isPredictableProjection`: existence of the predictable projection of a
  bounded measurable real process.
* `MeasureTheory.IsPredictableProjection.mul_left`: for a bounded predictable process `Z`,
  `ᵖ(Z X) = Z ᵖX`.
* `MeasureTheory.IsPredictableProjection.ae_le`: the predictable projection is monotone, up to
  evanescence.
* `MeasureTheory.isPredictableProjection_limUnder_of_monotone`: monotone limits of predictable
  projections.
* `MeasureTheory.Martingale.isPredictableProjection_indicator_Iic`: the predictable projection of a
  càdlàg martingale on `[⊥, t]` is its left-limit process.

## Implementation notes

The defining property uses the conditional expectation given `𝓕_{τ-}` at every predictable time
`τ`, rather than the expectations `E[X_τ 1_{τ < ∞}] = E[Y_τ 1_{τ < ∞}]` used by Métivier. The two
are equivalent for processes whose values at predictable times are integrable, since the
restriction of a predictable time to a set of `𝓕_{τ-}` is predictable, and the conditional form
makes linearity, monotonicity and the pull-out property direct consequences of the properties of
the conditional expectation. The definition makes sense for processes with values in a Banach
space; the existence is proved for bounded real processes.

## References

* [M. Métivier, *Semimartingales: a course on stochastic processes*][metivier1982], 14.2
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic
  calculus*][he2019semimartingale], Theorem 5.2
-/

@[expose] public section

open Filter Set Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

section Definition

variable [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A process `Y` is a **predictable projection** of a process `X`, for the filtration `𝓕` and the
measure `P`, if `Y` is predictable and for every predictable time `τ`, `Y_τ 1_{τ < ∞}` is a version
of the conditional expectation of `X_τ 1_{τ < ∞}` given the σ-algebra `𝓕_{τ-}`. -/
structure IsPredictableProjection (𝓕 : Filtration ι mΩ) (P : Measure Ω) (X Y : ι → Ω → E) :
    Prop where
  isStronglyPredictable : IsStronglyPredictable 𝓕 Y
  indicator_stoppedValue_ae_eq : ∀ τ, IsPredictableTime 𝓕 τ →
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ)
      =ᵐ[P] P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) | leftMeasurableSpace 𝓕 τ]

end Definition

section Basic

variable [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {X X' Y Y' : ι → Ω → E}

/-- The predictable projection is additive. -/
lemma IsPredictableProjection.add [CompleteSpace E] (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P) :
    IsPredictableProjection 𝓕 P (X + X') (Y + Y') := by
  refine ⟨StronglyMeasurable.add hY.isStronglyPredictable hY'.isStronglyPredictable,
    fun τ hτ ↦ ?_⟩
  have h_eq (Z Z' : ι → Ω → E) : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (Z + Z') τ)
      = {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ)
        + {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z' τ) := by
    rw [← indicator_add']
    rfl
  rw [h_eq, h_eq]
  exact ((hY.indicator_stoppedValue_ae_eq τ hτ).add (hY'.indicator_stoppedValue_ae_eq τ hτ)).trans
    (condExp_add (hX τ hτ) (hX' τ hτ) _).symm

/-- The predictable projection commutes with the multiplication by a constant. -/
lemma IsPredictableProjection.const_smul [CompleteSpace E] (hY : IsPredictableProjection 𝓕 P X Y)
    (c : ℝ) :
    IsPredictableProjection 𝓕 P (c • X) (c • Y) := by
  refine ⟨hY.isStronglyPredictable.const_smul c, fun τ hτ ↦ ?_⟩
  have h_eq (Z : ι → Ω → E) : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (c • Z) τ)
      = c • {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) := by
    ext ω
    by_cases h : τ ω = ⊤ <;> simp [h, stoppedValue]
  rw [h_eq, h_eq]
  exact ((hY.indicator_stoppedValue_ae_eq τ hτ).const_smul c).trans (condExp_smul c _ _).symm

/-- The predictable projection commutes with negation. -/
lemma IsPredictableProjection.neg [CompleteSpace E] (hY : IsPredictableProjection 𝓕 P X Y) :
    IsPredictableProjection 𝓕 P (-X) (-Y) := by
  simpa using hY.const_smul (-1)

/-- The predictable projection commutes with subtraction. -/
lemma IsPredictableProjection.sub [CompleteSpace E] (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P) :
    IsPredictableProjection 𝓕 P (X - X') (Y - Y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine hY.add hY'.neg hX fun τ hτ ↦ ?_
  have : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (-X') τ)
      = -{ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ) := by
    rw [← indicator_neg']
    rfl
  rw [this]
  exact (hX' τ hτ).neg

/-- A predictable projection of `X` is a predictable projection of any process indistinguishable
from `X`. -/
lemma IsPredictableProjection.congr_left [CompleteSpace E] (hY : IsPredictableProjection 𝓕 P X Y)
    (hXX' : X ≡ᵐ[P] X') :
    IsPredictableProjection 𝓕 P X' Y := by
  refine ⟨hY.isStronglyPredictable, fun τ hτ ↦ (hY.indicator_stoppedValue_ae_eq τ hτ).trans
    (condExp_congr_ae ?_)⟩
  filter_upwards [hXX'] with ω hω
  simp [indicator_apply, stoppedValue, hω]

/-- A predictable process indistinguishable from a predictable projection of `X` is a predictable
projection of `X`. -/
lemma IsPredictableProjection.congr_right (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsStronglyPredictable 𝓕 Y') (hYY' : Y ≡ᵐ[P] Y') :
    IsPredictableProjection 𝓕 P X Y' := by
  refine ⟨hY', fun τ hτ ↦ EventuallyEq.trans ?_ (hY.indicator_stoppedValue_ae_eq τ hτ)⟩
  filter_upwards [hYY'] with ω hω
  simp [indicator_apply, stoppedValue, hω]

end Basic

section Topology

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X Y Y' : ι → Ω → E}

omit [NormedSpace ℝ E] in
/-- The value at a measurable random time `τ` of a bounded measurable process, on `{τ < ∞}`, is
integrable. -/
lemma integrable_indicator_stoppedValue_of_bdd [MeasurableSpace ι] [BorelSpace ι]
    (hX : StronglyMeasurable (uncurry X)) {C : ℝ} (hC : ∀ t ω, ‖X t ω‖ ≤ C)
    {τ : Ω → WithTop ι} (hτ : Measurable τ) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P := by
  have h_meas : StronglyMeasurable (stoppedValue X τ) :=
    hX.comp_measurable (hτ.untopA.prodMk measurable_id)
  refine Integrable.of_bound
    (h_meas.indicator (hτ (measurableSet_singleton ⊤).compl)).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ ?_)
  by_cases h : τ ω = ⊤
  · simpa [h] using (norm_nonneg _).trans (hC ⊥ ω)
  · simpa [h, stoppedValue] using hC _ ω

/-- A predictable process is its own predictable projection, as soon as its values at predictable
times are integrable. -/
lemma IsStronglyPredictable.isPredictableProjection (hX : IsStronglyPredictable 𝓕 X)
    (hX_int : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsPredictableProjection 𝓕 P X X :=
  ⟨hX, fun τ hτ ↦ (condExp_of_stronglyMeasurable
    hτ.isStoppingTime.leftMeasurableSpace_le_ambient
    hX.stronglyMeasurable_indicator_stoppedValue_left (hX_int τ hτ)).symm.eventuallyEq⟩

/-- `0` is the predictable projection of `0`. -/
lemma isPredictableProjection_zero : IsPredictableProjection 𝓕 P (0 : ι → Ω → E) 0 :=
  IsStronglyPredictable.isPredictableProjection stronglyMeasurable_const
    fun _ _ ↦ by
      convert integrable_zero Ω E P
      ext ω
      simp [stoppedValue, indicator_apply]

/-- **Characterization of the predictable projection by expectations** (the definition of
Métivier, 14.2): if the values of `X` and `Y` at predictable times are integrable, then `Y` is a
predictable projection of `X` iff `Y` is predictable and `E[Y_τ 1_{τ < ∞}] = E[X_τ 1_{τ < ∞}]` for
every predictable time `τ`. -/
theorem isPredictableProjection_iff_integral_eq [CompleteSpace E]
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hY : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ)) P) :
    IsPredictableProjection 𝓕 P X Y ↔ IsStronglyPredictable 𝓕 Y ∧ ∀ τ, IsPredictableTime 𝓕 τ →
      ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ) ω ∂P
        = ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) ω ∂P := by
  classical
  refine ⟨fun h ↦ ⟨h.isStronglyPredictable, fun τ hτ ↦ ?_⟩, fun ⟨hY_pred, h⟩ ↦
    ⟨hY_pred, fun τ hτ ↦ ?_⟩⟩
  · rw [integral_congr_ae (h.indicator_stoppedValue_ae_eq τ hτ),
      integral_condExp hτ.isStoppingTime.leftMeasurableSpace_le_ambient]
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hX τ hτ)
    (fun A _ _ ↦ (hY τ hτ).integrableOn) (fun A hA _ ↦ ?_)
    hY_pred.stronglyMeasurable_indicator_stoppedValue_left.aestronglyMeasurable
  have h_eq := h _ (hτ.piecewise_top hA)
  rwa [indicator_stoppedValue_piecewise_top, indicator_stoppedValue_piecewise_top,
    integral_indicator (hm _ hA), integral_indicator (hm _ hA)] at h_eq

omit [SecondCountableTopology ι] in
/-- **Uniqueness of the predictable projection**: two predictable projections of the same process
are indistinguishable. -/
theorem IsPredictableProjection.indistinguishable [MeasurableSpace ι] [BorelSpace ι]
    [PolishSpace ι] (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' := by
  refine hY.isStronglyPredictable.indistinguishable_of_stoppedValue hY'.isStronglyPredictable
    fun τ hτ ↦ ?_
  filter_upwards [(hY.indicator_stoppedValue_ae_eq τ hτ).trans
    (hY'.indicator_stoppedValue_ae_eq τ hτ).symm] with ω hω h_top
  simpa [indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from h_top)] using hω

end Topology

/-! ### Properties of real predictable projections -/

section Real

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {X X' Y Y' Z : ι → Ω → ℝ}

/-- **Pull-out property of the predictable projection**: for a bounded predictable process `Z`,
`Z ᵖX` is a predictable projection of `Z X`. -/
theorem IsPredictableProjection.mul_left [SecondCountableTopology ι]
    (hY : IsPredictableProjection 𝓕 P X Y) (hZ : IsStronglyPredictable 𝓕 Z) {C : ℝ}
    (hZ_bdd : ∀ t ω, |Z t ω| ≤ C)
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsPredictableProjection 𝓕 P (Z * X) (Z * Y) := by
  refine ⟨StronglyMeasurable.mul hZ hY.isStronglyPredictable, fun τ hτ ↦ ?_⟩
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  have hZτ : StronglyMeasurable[leftMeasurableSpace 𝓕 τ]
      ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ)) :=
    hZ.stronglyMeasurable_indicator_stoppedValue_left
  have h_eq (W : ι → Ω → ℝ) : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (Z * W) τ)
      = {ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ)
        * {ω | τ ω ≠ ⊤}.indicator (stoppedValue W τ) := by
    ext ω
    by_cases h : τ ω = ⊤ <;> simp [h, stoppedValue]
  have h_bdd : ∀ᵐ ω ∂P, ‖{ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ) ω‖ ≤ C := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases h : τ ω = ⊤
    · simpa [h] using (abs_nonneg _).trans (hZ_bdd ⊥ ω)
    · simpa [h, stoppedValue] using hZ_bdd _ ω
  have h_int := (hX τ hτ).bdd_mul (hZτ.mono hm).aestronglyMeasurable h_bdd
  rw [h_eq, h_eq]
  exact ((ae_eq_refl _).mul (hY.indicator_stoppedValue_ae_eq τ hτ)).trans
    (condExp_mul_of_stronglyMeasurable_left hZτ h_int (hX τ hτ)).symm

variable [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]

/-- **Monotonicity of the predictable projection**: if `X ≤ X'`, then `ᵖX ≤ ᵖX'` up to
evanescence. -/
theorem IsPredictableProjection.ae_le (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P)
    (hXX' : ∀ t ω, X t ω ≤ X' t ω) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ Y' t ω := by
  have hA : MeasurableSet[𝓕.predictable] {p : ι × Ω | Y' p.1 p.2 < Y p.1 p.2} :=
    measurableSet_lt hY'.isStronglyPredictable.measurable hY.isStronglyPredictable.measurable
  have h_null := measure_snd_image_eq_zero_of_isPredictableTime (P := P) hA fun τ hτ ↦ ?_
  · rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h_null
    simp only [not_forall, not_le, mem_ofPred_eq] at hω
    obtain ⟨t, ht⟩ := hω
    exact ⟨(t, ω), ht, rfl⟩
  -- at a predictable time, `Y ≤ Y'` almost surely
  have h_le : {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ)
      ≤ᵐ[P] {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y' τ) := by
    refine (hY.indicator_stoppedValue_ae_eq τ hτ).trans_le ((condExp_mono (hX τ hτ) (hX' τ hτ)
      (ae_of_all _ fun ω ↦ ?_)).trans_eq (hY'.indicator_stoppedValue_ae_eq τ hτ).symm)
    by_cases h : τ ω = ⊤ <;> simp [h, stoppedValue, hXX']
  rw [snd_image_stochGraph_inter]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h_le)
  obtain ⟨t, ht, hlt⟩ := hω
  have h_top : ω ∈ {ω | τ ω ≠ ⊤} := by simp [ht]
  simp only [mem_ofPred_eq, not_le, indicator_of_mem h_top, stoppedValue, ht]
  simpa using hlt

/-- **Monotone limits of predictable projections.** Let `X n` be a nondecreasing sequence of
uniformly bounded measurable processes converging pointwise to `Xl`, and let `Y n` be predictable
projections of `X n`. Then the pointwise limit of the `Y n` (where it exists) is a predictable
projection of `Xl`. -/
theorem isPredictableProjection_limUnder_of_monotone {X : ℕ → ι → Ω → ℝ} {Xl : ι → Ω → ℝ}
    {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsPredictableProjection 𝓕 P (X n) (Y n))
    (hX_meas : ∀ n, StronglyMeasurable (uncurry (X n))) {C : ℝ}
    (hX_bdd : ∀ n t ω, |X n t ω| ≤ C) (hX_mono : ∀ t ω, Monotone (X · t ω))
    (hX_lim : ∀ t ω, Tendsto (X · t ω) atTop (𝓝 (Xl t ω))) :
    IsPredictableProjection 𝓕 P Xl (fun t ω ↦ limUnder atTop (Y · t ω)) := by
  have hYl : IsStronglyPredictable 𝓕 (fun t ω ↦ limUnder atTop (Y · t ω)) :=
    @StronglyMeasurable.limUnder ℕ (ι × Ω) ℝ 𝓕.predictable _ _ atTop _ (fun n ↦ uncurry (Y n)) _ _
      fun n ↦ (hY n).isStronglyPredictable
  refine ⟨hYl, fun τ hτ ↦ ?_⟩
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  have hτ_meas : Measurable τ := hτ.isStoppingTime.measurable'
  let f : ℕ → Ω → ℝ := fun n ↦ {ω | τ ω ≠ ⊤}.indicator (stoppedValue (X n) τ)
  let g : ℕ → Ω → ℝ := fun n ↦ {ω | τ ω ≠ ⊤}.indicator (stoppedValue (Y n) τ)
  have hXl_meas : StronglyMeasurable (uncurry Xl) :=
    stronglyMeasurable_of_tendsto atTop hX_meas (tendsto_pi_nhds.2 fun p ↦ hX_lim p.1 p.2)
  have hXl_bdd t ω : |Xl t ω| ≤ C :=
    le_of_tendsto (hX_lim t ω).abs (Eventually.of_forall fun n ↦ hX_bdd n t ω)
  have hf_int n : Integrable (f n) P :=
    integrable_indicator_stoppedValue_of_bdd (hX_meas n) (fun t ω ↦ hX_bdd n t ω) hτ_meas
  have hfl_int : Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Xl τ)) P :=
    integrable_indicator_stoppedValue_of_bdd hXl_meas hXl_bdd hτ_meas
  -- almost surely, the `g n` are the conditional expectations of the `f n`, which are monotone and
  -- bounded
  have h_ae : ∀ᵐ ω ∂P, (∀ n, g n ω = P[f n | leftMeasurableSpace 𝓕 τ] ω) ∧
      (∀ n, P[f n | leftMeasurableSpace 𝓕 τ] ω ≤ P[f (n + 1) | leftMeasurableSpace 𝓕 τ] ω)
      ∧ ∀ n, |P[f n | leftMeasurableSpace 𝓕 τ] ω| ≤ C := by
    refine (ae_all_iff.2 fun n ↦ (hY n).indicator_stoppedValue_ae_eq τ hτ).and
      ((ae_all_iff.2 fun n ↦ condExp_mono (hf_int n) (hf_int (n + 1))
        (ae_of_all _ fun ω ↦ ?_)).and (ae_all_iff.2 fun n ↦ ?_))
    · by_cases h : τ ω = ⊤
      · simp [f, h]
      · simpa [f, h, stoppedValue] using hX_mono _ ω n.le_succ
    · refine (ae_bdd_norm_condExp_of_ae_bdd_norm (m := leftMeasurableSpace 𝓕 τ) (f := f n)
        (ae_of_all _ fun ω ↦ ?_)).mono fun ω h ↦ by simpa [Real.norm_eq_abs] using h
      by_cases h : τ ω = ⊤
      · simpa [f, h] using (abs_nonneg _).trans (hX_bdd n ⊥ ω)
      · simpa [f, h, stoppedValue] using hX_bdd n _ ω
  have h_bound n : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ C := by
    filter_upwards [h_ae] with ω ⟨h1, _, h3⟩
    rw [h1]
    exact h3 n
  -- hence the `g n` converge almost surely to the value of the limit process
  have h_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n ω) atTop
      (𝓝 ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun t ω ↦ limUnder atTop (Y · t ω)) τ) ω)) := by
    filter_upwards [h_ae] with ω ⟨h1, h2, h3⟩
    have h_mono : Monotone (fun n ↦ g n ω) :=
      monotone_nat_of_le_succ fun n ↦ by rw [h1, h1]; exact h2 n
    have h_bdd : BddAbove (range fun n ↦ g n ω) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨n, rfl⟩
      change g n ω ≤ C
      rw [h1]
      exact (le_abs_self _).trans (h3 n)
    have h_conv := tendsto_atTop_ciSup h_mono h_bdd
    by_cases h_top : τ ω = ⊤
    · simp [g, h_top]
    · have hmem : ω ∈ {ω | τ ω ≠ ⊤} := h_top
      simp only [g, indicator_of_mem hmem, stoppedValue] at h_conv ⊢
      rwa [h_conv.limUnder_eq]
  have hgl_meas := hYl.stronglyMeasurable_indicator_stoppedValue_left (τ := τ)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfl_int (fun A _ _ ↦ ?_) (fun A hA _ ↦ ?_)
    hgl_meas.aestronglyMeasurable
  · refine Integrable.integrableOn
      (Integrable.of_bound (hgl_meas.mono hm).aestronglyMeasurable C ?_)
    filter_upwards [h_tendsto, ae_all_iff.2 h_bound] with ω hω h_le
    exact le_of_tendsto hω.norm (Eventually.of_forall h_le)
  -- the set integrals pass to the limit by dominated convergence
  have h1 : Tendsto (fun n ↦ ∫ ω in A, g n ω ∂P) atTop
      (𝓝 (∫ ω in A, {ω | τ ω ≠ ⊤}.indicator
        (stoppedValue (fun t ω ↦ limUnder atTop (Y · t ω)) τ) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ ((hY n).isStronglyPredictable.stronglyMeasurable_indicator_stoppedValue_left.mono
        hm).aestronglyMeasurable.restrict) (integrable_const C)
      (fun n ↦ ae_restrict_of_ae (h_bound n)) (ae_restrict_of_ae h_tendsto)
  have h2 : Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop
      (𝓝 (∫ ω in A, {ω | τ ω ≠ ⊤}.indicator (stoppedValue Xl τ) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hf_int n).aestronglyMeasurable.restrict) (integrable_const C)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · by_cases h : τ ω = ⊤
      · simpa [f, h] using (abs_nonneg _).trans (hX_bdd n ⊥ ω)
      · simpa [f, h, stoppedValue] using hX_bdd n _ ω
    · by_cases h : τ ω = ⊤
      · simp [f, h]
      · simpa [f, h, stoppedValue] using hX_lim _ ω
  have h3 n : ∫ ω in A, g n ω ∂P = ∫ ω in A, f n ω ∂P := by
    rw [setIntegral_congr_ae (hm _ hA) (((hY n).indicator_stoppedValue_ae_eq τ hτ).mono
      fun ω h _ ↦ h), setIntegral_condExp hm (hf_int n) hA]
  exact tendsto_nhds_unique (h1.congr h3) h2

end Real

/-! ### Existence of the predictable projection -/

section Existence

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]

/-- The predictable projection of the indicator of `[a, b] × F` is `1_{[a, b]} M₋`, where `M₋` is
the left-limit process of the càdlàg version `M` of the martingale `t ↦ E[1_F | 𝓕 t]`. -/
lemma isPredictableProjection_indicator_Icc_prod (a b : ι) {F : Set Ω} (hF : MeasurableSet F) :
    IsPredictableProjection 𝓕 P (fun t ω ↦ (Icc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) (t, ω))
      (fun t ω ↦ (Icc a b).indicator (fun t ↦ leftLimProcess
        (cadlagModif fun t ↦ P[F.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]) t ω) t) := by
  classical
  set N := cadlagModif fun t ↦ P[F.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]
  have hN : Martingale N 𝓕 P := (martingale_condExp _ 𝓕 P).martingale_cadlagModif
  have hN_cadlag ω : IsCadlag (N · ω) := isCadlag_cadlagModif ω
  have hN_b : N b =ᵐ[P] P[F.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 b] :=
    (martingale_condExp _ 𝓕 P).cadlagModif_ae_eq b
  have hNl := hN.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hN_cadlag
  -- the projection is predictable
  have h_Icc : MeasurableSet[𝓕.predictable] (Icc a b ×ˢ (univ : Set Ω)) := by
    convert (IsPredictableTime.const 𝓕 (a : WithTop ι)).diff
      (measurableSet_predictable_stochIoo_top (isStoppingTime_const 𝓕 b)) using 1
    ext ⟨t, ω⟩
    simp [stochIco, stochIoo]
  refine ⟨?_, fun τ hτ ↦ ?_⟩
  · have h_eq : uncurry (fun t ω ↦ (Icc a b).indicator (fun t ↦ leftLimProcess N t ω) t)
        = (Icc a b ×ˢ univ).indicator (uncurry (leftLimProcess N)) := by
      ext ⟨t, ω⟩
      by_cases ht : t ∈ Icc a b <;> simp [ht]
    unfold IsStronglyPredictable
    rw [h_eq]
    exact hNl.indicator h_Icc
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  -- the event `{a ≤ τ ≤ b}`
  set G := {ω | (a : WithTop ι) ≤ τ ω ∧ τ ω ≤ b}
  have hG : MeasurableSet[leftMeasurableSpace 𝓕 τ] G :=
    measurable_leftMeasurableSpace 𝓕 τ measurableSet_Icc
  have hG_top {ω} (hω : ω ∈ G) : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hω.2
  have hG_mem {ω} (h : τ ω ≠ ⊤) : (τ ω).untopA ∈ Icc a b ↔ ω ∈ G := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
    simp [G, ← hs]
  have hY_eq : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun t ω ↦ (Icc a b).indicator
      (fun t ↦ leftLimProcess N t ω) t) τ) = G.indicator (stoppedValue (leftLimProcess N) τ) := by
    ext ω
    by_cases h : τ ω = ⊤
    · have : ω ∉ G := fun hω ↦ hG_top hω h
      simp [h, this]
    · by_cases hωG : ω ∈ G
      · simp [h, hωG, stoppedValue, (hG_mem h).2 hωG]
      · simp [h, hωG, stoppedValue, mt (hG_mem h).1 hωG]
  have hX_eq : {ω | τ ω ≠ ⊤}.indicator (stoppedValue
      (fun t ω ↦ (Icc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) (t, ω)) τ)
      = G.indicator (F.indicator fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : τ ω = ⊤
    · have : ω ∉ G := fun hω ↦ hG_top hω h
      simp [h, this]
    · by_cases hωG : ω ∈ G
      · by_cases hωF : ω ∈ F <;> simp [h, hωG, hωF, stoppedValue, (hG_mem h).2 hωG]
      · simp [h, hωG, stoppedValue, mt (hG_mem h).1 hωG]
  -- the restriction of `τ` to a set `A ∩ G` is a predictable time bounded by `b`
  have h_restrict {A : Set Ω} (hA : MeasurableSet[leftMeasurableSpace 𝓕 τ] A) :
      IsPredictableTime 𝓕 ((A ∩ G).piecewise τ fun _ ↦ ⊤) ∧
        ∀ ω, (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤ → (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≤ b := by
    refine ⟨hτ.piecewise_top (hA.inter hG), fun ω h ↦ ?_⟩
    by_cases hω : ω ∈ A ∩ G
    · simp only [piecewise_eq_of_mem _ _ _ hω]
      exact hω.2.2
    · simp [hω] at h
  have h_int {A : Set Ω} (hA : MeasurableSet[leftMeasurableSpace 𝓕 τ] A) :
      Integrable ((A ∩ G).indicator (stoppedValue (leftLimProcess N) τ)) P ∧
        ∫ ω, (A ∩ G).indicator (stoppedValue (leftLimProcess N) τ) ω ∂P
          = ∫ ω, (A ∩ G).indicator (N b) ω ∂P := by
    have h := hN.integrable_and_integral_indicator_stoppedValue_leftLimProcess hN_cadlag
      (h_restrict hA).1 (h_restrict hA).2
    have h_eq1 : {ω | (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator
        (stoppedValue (leftLimProcess N) ((A ∩ G).piecewise τ fun _ ↦ ⊤))
        = (A ∩ G).indicator (stoppedValue (leftLimProcess N) τ) := by
      rw [indicator_stoppedValue_piecewise_top]
      ext ω
      by_cases hω : ω ∈ A ∩ G
      · simp [hω, hG_top hω.2]
      · simp [hω]
    have h_eq2 : {ω | (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator (N b)
        = (A ∩ G).indicator (N b) := by
      rw [indicator_piecewise_top_ne_top]
      ext ω
      by_cases hω : ω ∈ A ∩ G
      · simp [hω, hG_top hω.2]
      · simp [hω]
    rwa [h_eq1, h_eq2] at h
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ?_ (fun A _ _ ↦ ?_) (fun A hA _ ↦ ?_) ?_
  · rw [hX_eq]
    exact ((integrable_const (1 : ℝ)).indicator hF).indicator (hm _ hG)
  · rw [hY_eq, ← univ_inter G]
    exact (h_int MeasurableSet.univ).1.integrableOn
  · -- the set `A ∩ G` belongs to `𝓕 b`
    have hAG : MeasurableSet[𝓕 b] (A ∩ G) := by
      by_cases hab : a ≤ b
      · have hA' := hτ.isStoppingTime.leftMeasurableSpace_le _ hA
        have h1 : MeasurableSet[𝓕 b] (A ∩ {ω | τ ω ≤ b}) :=
          ((hτ.isStoppingTime.measurableSet A).1 hA').2 b
        have h2 : MeasurableSet[𝓕 b] {ω | τ ω < a} :=
          𝓕.mono hab _ (hτ.isStoppingTime.measurableSet_lt a)
        convert h1.diff h2 using 1
        ext ω
        simp only [G, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, not_lt]
        tauto
      · convert MeasurableSet.empty
        ext ω
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun _ h ↦ hab (WithTop.coe_le_coe.1 (h.1.trans h.2))
    rw [hY_eq, hX_eq, setIntegral_indicator (hm _ hG), setIntegral_indicator (hm _ hG),
      ← integral_indicator (hm _ (hA.inter hG)), (h_int hA).2,
      integral_indicator (hm _ (hA.inter hG)), setIntegral_congr_ae (hm _ (hA.inter hG))
        (hN_b.mono fun ω h _ ↦ h),
      setIntegral_condExp (𝓕.le b) ((integrable_const (1 : ℝ)).indicator hF) hAG]
  · have h_eq : G.indicator (stoppedValue (leftLimProcess N) τ)
        = G.indicator ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess N) τ)) := by
      ext ω
      by_cases h : ω ∈ G <;> simp [h, hG_top]
    rw [hY_eq, h_eq]
    exact ((hNl.stronglyMeasurable_indicator_stoppedValue_left (τ := τ)).indicator
      hG).aestronglyMeasurable

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P] [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [Approximable 𝓕 P] in
/-- A countable second-countable linear order with a bottom element has a cofinal sequence. -/
lemma exists_seq_forall_exists_le [SecondCountableTopology ι] :
    ∃ c : ℕ → ι, ∀ v, ∃ n, v ≤ c n := by
  obtain ⟨u, hu⟩ := MeasureTheory.exists_announces (⊤ : WithTop ι)
  refine ⟨fun n ↦ (u n).untopA, fun v ↦ ?_⟩
  obtain ⟨n, hn⟩ := (announces_iff.1 hu).2.2.2 v (WithTop.coe_lt_top v)
  refine ⟨n, ?_⟩
  change v ≤ (u n).untopA
  rw [← WithTop.coe_le_coe, WithTop.untopA_eq_untop (hu.lt bot_lt_top n).ne, WithTop.coe_untop]
  exact hn

omit [PolishSpace ι] [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  [Approximable 𝓕 P] in
/-- The product σ-algebra of `ι × Ω` is generated by the rectangles `[a, b] × F`. -/
lemma prod_eq_generateFrom_Icc_prod [SecondCountableTopology ι] :
    (Prod.instMeasurableSpace : MeasurableSpace (ι × Ω)) = MeasurableSpace.generateFrom
      (image2 (· ×ˢ ·) {S : Set ι | ∃ l u, l ≤ u ∧ Icc l u = S} {F : Set Ω | MeasurableSet F}) := by
  have hC : IsCountablySpanning {S : Set ι | ∃ l u, l ≤ u ∧ Icc l u = S} := by
    obtain ⟨c, hc⟩ := exists_seq_forall_exists_le (ι := ι)
    refine ⟨fun n ↦ Icc ⊥ (c n), fun n ↦ ⟨⊥, c n, bot_le, rfl⟩, ?_⟩
    ext v
    simp only [mem_iUnion, mem_Icc, bot_le, true_and, mem_univ, iff_true]
    exact hc v
  convert generateFrom_prod_eq hC isCountablySpanning_measurableSet using 2
  · exact (BorelSpace.measurable_eq).trans (borel_eq_generateFrom_Icc ι)
  · exact MeasurableSpace.generateFrom_measurableSet.symm

/-- The indicator of a measurable set of `ι × Ω` has a predictable projection. -/
theorem exists_isPredictableProjection_indicator {B : Set (ι × Ω)} (hB : MeasurableSet B) :
    ∃ Y, IsPredictableProjection 𝓕 P (fun t ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) Y := by
  have h_bdd (B : Set (ι × Ω)) (t : ι) (ω : Ω) :
      ‖B.indicator (fun _ ↦ (1 : ℝ)) (t, ω)‖ ≤ 1 := by
    by_cases h : (t, ω) ∈ B <;> simp [h]
  have h_int {B : Set (ι × Ω)} (hB : MeasurableSet B) (τ : Ω → WithTop ι)
      (hτ : IsPredictableTime 𝓕 τ) :
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue
        (fun t ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) τ)) P :=
    integrable_indicator_stoppedValue_of_bdd
      (X := fun t ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (t, ω))
      (stronglyMeasurable_const.indicator hB) (h_bdd B) hτ.isStoppingTime.measurable'
  refine MeasurableSpace.induction_on_inter (C := fun B _ ↦ ∃ Y, IsPredictableProjection 𝓕 P
    (fun t ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) Y) prod_eq_generateFrom_Icc_prod
    ((isPiSystem_Icc id id).prod MeasurableSpace.isPiSystem_measurableSet) ?_ ?_ ?_ ?_ B hB
  · refine ⟨0, ?_⟩
    convert (isPredictableProjection_zero : IsPredictableProjection 𝓕 P (0 : ι → Ω → ℝ) 0)
      using 1
    ext
    simp
  · rintro _ ⟨S, ⟨l, u, -, rfl⟩, F, hF, rfl⟩
    exact ⟨_, isPredictableProjection_indicator_Icc_prod l u hF⟩
  · rintro t htm ⟨Y, hY⟩
    have h1 : IsPredictableProjection 𝓕 P (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 1) := by
      refine IsStronglyPredictable.isPredictableProjection stronglyMeasurable_const
        fun τ hτ ↦ ?_
      simpa using h_int MeasurableSet.univ τ hτ
    refine ⟨(fun _ _ ↦ (1 : ℝ)) - Y, ?_⟩
    convert h1.sub hY (fun τ hτ ↦ by simpa using h_int MeasurableSet.univ τ hτ)
      (h_int htm) using 1
    ext s ω
    by_cases h : (s, ω) ∈ t <;> simp [h]
  · intro f hdisj hfm hf
    choose Y hY using hf
    have hU_meas N : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      .biUnion (to_countable _) fun i _ ↦ hfm i
    -- finite unions
    have h_fin N : ∃ Y, IsPredictableProjection 𝓕 P
        (fun t ω ↦ (⋃ i ∈ Finset.range N, f i).indicator (fun _ ↦ (1 : ℝ)) (t, ω)) Y := by
      induction N with
      | zero =>
        refine ⟨0, ?_⟩
        convert (isPredictableProjection_zero : IsPredictableProjection 𝓕 P (0 : ι → Ω → ℝ) 0)
          using 1
        ext
        simp
      | succ N ih =>
        obtain ⟨Z, hZ⟩ := ih
        have h_disj : Disjoint (f N) (⋃ i ∈ Finset.range N, f i) := by
          refine disjoint_iUnion₂_right.2 fun i hi ↦ hdisj ?_
          simp only [Finset.mem_range] at hi
          omega
        refine ⟨Y N + Z, ?_⟩
        convert (hY N).add hZ (h_int (hfm N)) (h_int (hU_meas N)) using 1
        ext t ω
        rw [Finset.range_add_one, Finset.set_biUnion_insert, indicator_union_of_disjoint h_disj]
        rfl
    choose Z hZ using h_fin
    refine ⟨_, isPredictableProjection_limUnder_of_monotone hZ
      (fun N ↦ stronglyMeasurable_const.indicator (hU_meas N)) (C := 1)
      (fun N t ω ↦ by simpa using h_bdd _ t ω) (fun t ω N M hNM ↦ ?_) (fun t ω ↦ ?_)⟩
    · refine indicator_le_indicator_of_subset ?_ (fun _ ↦ zero_le_one) _
      exact biUnion_subset_biUnion_left fun i hi ↦ by
        simp only [Finset.coe_range, mem_Iio] at hi ⊢
        omega
    · by_cases h : (t, ω) ∈ ⋃ i, f i
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop j] with N hN
        have : (t, ω) ∈ ⋃ i ∈ Finset.range N, f i :=
          mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hN)) hj
        rw [indicator_of_mem h, indicator_of_mem this]
      · refine tendsto_const_nhds.congr fun N ↦ ?_
        have : (t, ω) ∉ ⋃ i ∈ Finset.range N, f i := fun h' ↦ h (by
          obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h'
          exact mem_iUnion.2 ⟨i, hi⟩)
        rw [indicator_of_notMem h, indicator_of_notMem this]

/-- A bounded measurable process with values in `[0, ∞]` has a predictable projection. -/
theorem exists_isPredictableProjection_toReal {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ p, f p ≤ C) :
    ∃ Y, IsPredictableProjection 𝓕 P (fun t ω ↦ (f (t, ω)).toReal) Y := by
  -- integrability of the values at predictable times
  have h_int {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ p, f p ≤ C)
      (τ : Ω → WithTop ι) (hτ : IsPredictableTime 𝓕 τ) :
      Integrable ({ω | τ ω ≠ ⊤}.indicator
        (stoppedValue (fun t ω ↦ (f (t, ω)).toReal) τ)) P := by
    refine integrable_indicator_stoppedValue_of_bdd (X := fun t ω ↦ (f (t, ω)).toReal)
      hf.ennreal_toReal.stronglyMeasurable (C := C) (fun t ω ↦ ?_) hτ.isStoppingTime.measurable'
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_coe_of_le_coe (hC _)
  refine Measurable.ennreal_induction (motive := fun f ↦ ∀ C : ℝ≥0, (∀ p, f p ≤ C) →
    ∃ Y, IsPredictableProjection 𝓕 P (fun t ω ↦ (f (t, ω)).toReal) Y) ?_ ?_ ?_ hf C hC
  · intro c s hs C _
    obtain ⟨Y, hY⟩ := exists_isPredictableProjection_indicator (𝓕 := 𝓕) (P := P) hs
    refine ⟨c.toReal • Y, ?_⟩
    convert hY.const_smul c.toReal using 1
    ext t ω
    by_cases h : (t, ω) ∈ s <;> simp [h]
  · intro f g _ hf hg ihf ihg C hC
    have hfC p : f p ≤ C := (self_le_add_right (f p) (g p)).trans (hC p)
    have hgC p : g p ≤ C := (self_le_add_left (g p) (f p)).trans (hC p)
    obtain ⟨Y, hY⟩ := ihf C hfC
    obtain ⟨Y', hY'⟩ := ihg C hgC
    refine ⟨Y + Y', ?_⟩
    convert hY.add hY' (h_int hf hfC) (h_int hg hgC) using 1
    ext t ω
    exact ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.coe_ne_top (hfC _))
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hgC _))
  · intro f hf h_mono ih C hC
    have hfC n p : f n p ≤ C := (le_iSup (fun n ↦ f n p) n).trans (hC p)
    choose Y hY using fun n ↦ ih n C (hfC n)
    refine ⟨_, isPredictableProjection_limUnder_of_monotone hY
      (fun n ↦ (hf n).ennreal_toReal.stronglyMeasurable) (C := C) (fun n t ω ↦ ?_)
      (fun t ω n m hnm ↦ ?_) (fun t ω ↦ ?_)⟩
    · rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_coe_of_le_coe (hfC n _)
    · exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (hfC m _))
        (h_mono hnm _)
    · refine (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC _))).comp ?_
      exact tendsto_atTop_iSup fun n m hnm ↦ h_mono hnm _

/-- **Existence of the predictable projection** (Métivier, Theorem 14.2). For a filtration
satisfying the usual conditions, every bounded measurable real process has a predictable
projection, which is unique up to indistinguishability
(`IsPredictableProjection.indistinguishable`). -/
theorem exists_isPredictableProjection {X : ι → Ω → ℝ} (hX : StronglyMeasurable (uncurry X))
    {C : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ C) :
    ∃ Y, IsPredictableProjection 𝓕 P X Y := by
  have h_meas (X : ι → Ω → ℝ) (hX : StronglyMeasurable (uncurry X)) :
      Measurable fun p : ι × Ω ↦ ENNReal.ofReal (X p.1 p.2) :=
    hX.measurable.ennreal_ofReal
  have h_le (X : ι → Ω → ℝ) (hX_bdd : ∀ t ω, |X t ω| ≤ C) (p : ι × Ω) :
      ENNReal.ofReal (X p.1 p.2) ≤ C.toNNReal :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hX_bdd p.1 p.2))
  obtain ⟨Y₁, hY₁⟩ := exists_isPredictableProjection_toReal (𝓕 := 𝓕) (P := P) (h_meas X hX)
    (h_le X hX_bdd)
  obtain ⟨Y₂, hY₂⟩ := exists_isPredictableProjection_toReal (𝓕 := 𝓕) (P := P)
    (h_meas (-X) hX.neg) (h_le (-X) fun t ω ↦ by simpa using hX_bdd t ω)
  have h_int (X : ι → Ω → ℝ) (hX : StronglyMeasurable (uncurry X))
      (hX_bdd : ∀ t ω, |X t ω| ≤ C) (τ : Ω → WithTop ι) (hτ : IsPredictableTime 𝓕 τ) :
      Integrable ({ω | τ ω ≠ ⊤}.indicator
        (stoppedValue (fun t ω ↦ (ENNReal.ofReal (X t ω)).toReal) τ)) P := by
    refine integrable_indicator_stoppedValue_of_bdd
      (X := fun t ω ↦ (ENNReal.ofReal (X t ω)).toReal)
      (h_meas X hX).ennreal_toReal.stronglyMeasurable
      (C := C) (fun t ω ↦ ?_) hτ.isStoppingTime.measurable'
    rw [ENNReal.toReal_ofReal', Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hX_bdd t ω)) ((abs_nonneg _).trans (hX_bdd t ω))
  refine ⟨Y₁ - Y₂, ?_⟩
  convert hY₁.sub hY₂ (h_int X hX hX_bdd) (h_int (-X) hX.neg fun t ω ↦ by simpa using hX_bdd t ω)
    using 1
  ext t ω
  simp only [ENNReal.toReal_ofReal', Pi.sub_apply, Pi.neg_apply]
  exact (max_zero_sub_max_neg_zero_eq_self _).symm

end Existence

/-! ### The predictable projection of a martingale -/

section Martingale

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {M : ι → Ω → E}

/-- **The predictable projection of a martingale is its left-limit process** (Métivier, 14.5).
For a càdlàg martingale `M` and a time `t`, the left-limit process `M₋` of `M`, restricted to
`[⊥, t]`, is a predictable projection of the restriction of `M` to `[⊥, t]`. If `ι` has a largest
element, taking `t` equal to it gives `ᵖM = M₋`. -/
theorem Martingale.isPredictableProjection_indicator_Iic (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (t : ι) :
    IsPredictableProjection 𝓕 P (fun s ω ↦ (Iic t).indicator (M · ω) s)
      (fun s ω ↦ (Iic t).indicator (leftLimProcess M · ω) s) := by
  classical
  have hMl := hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hM_cadlag
  have h_Iic : MeasurableSet[𝓕.predictable] (Iic t ×ˢ (univ : Set Ω)) := by
    convert (measurableSet_predictable_stochIoo_top (isStoppingTime_const 𝓕 t)).compl using 1
    ext ⟨s, ω⟩
    simp [stochIoo]
  refine ⟨?_, fun τ hτ ↦ ?_⟩
  · have h_eq : uncurry (fun s ω ↦ (Iic t).indicator (leftLimProcess M · ω) s)
        = (Iic t ×ˢ univ).indicator (uncurry (leftLimProcess M)) := by
      ext ⟨s, ω⟩
      by_cases hs : s ∈ Iic t <;> simp [hs]
    unfold IsStronglyPredictable
    rw [h_eq]
    exact hMl.indicator h_Iic
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  -- the event `{τ ≤ t}`
  set G := {ω | τ ω ≤ t}
  have hG : MeasurableSet[leftMeasurableSpace 𝓕 τ] G :=
    measurable_leftMeasurableSpace 𝓕 τ measurableSet_Iic
  have hG_top {ω} (hω : ω ∈ G) : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hω
  have hG_mem {ω} (h : τ ω ≠ ⊤) : (τ ω).untopA ∈ Iic t ↔ ω ∈ G := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
    simp [G, ← hs]
  have h_eq (X : ι → Ω → E) : {ω | τ ω ≠ ⊤}.indicator
      (stoppedValue (fun s ω ↦ (Iic t).indicator (X · ω) s) τ)
      = G.indicator (stoppedValue X τ) := by
    ext ω
    by_cases h : τ ω = ⊤
    · have : ω ∉ G := fun hω ↦ hG_top hω h
      simp [h, this]
    · by_cases hωG : ω ∈ G
      · simp [h, hωG, stoppedValue, (hG_mem h).2 hωG]
      · simp [h, hωG, stoppedValue, mt (hG_mem h).1 hωG]
  -- the restriction of `τ` to `A ∩ G` is a predictable time bounded by `t`
  have h_restrict {A : Set Ω} (hA : MeasurableSet[leftMeasurableSpace 𝓕 τ] A) :
      IsPredictableTime 𝓕 ((A ∩ G).piecewise τ fun _ ↦ ⊤) ∧
        ∀ ω, (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤ → (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≤ t := by
    refine ⟨hτ.piecewise_top (hA.inter hG), fun ω h ↦ ?_⟩
    by_cases hω : ω ∈ A ∩ G
    · simp only [piecewise_eq_of_mem _ _ _ hω]
      exact hω.2
    · simp [hω] at h
  have h_piece {A : Set Ω} (X : ι → Ω → E) :
      {ω | (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator
        (stoppedValue X ((A ∩ G).piecewise τ fun _ ↦ ⊤))
        = (A ∩ G).indicator (stoppedValue X τ) := by
    rw [indicator_stoppedValue_piecewise_top]
    ext ω
    by_cases hω : ω ∈ A ∩ G
    · simp [hω, hG_top hω.2]
    · simp [hω]
  have h_piece' {A : Set Ω} (f : Ω → E) :
      {ω | (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator f = (A ∩ G).indicator f := by
    rw [indicator_piecewise_top_ne_top]
    ext ω
    by_cases hω : ω ∈ A ∩ G
    · simp [hω, hG_top hω.2]
    · simp [hω]
  -- integrals over a set `A` of `𝓕_{τ-}`
  have h_left {A : Set Ω} (hA : MeasurableSet[leftMeasurableSpace 𝓕 τ] A) :
      Integrable ((A ∩ G).indicator (stoppedValue (leftLimProcess M) τ)) P ∧
        ∫ ω, (A ∩ G).indicator (stoppedValue (leftLimProcess M) τ) ω ∂P
          = ∫ ω, (A ∩ G).indicator (M t) ω ∂P := by
    have h := hM.integrable_and_integral_indicator_stoppedValue_leftLimProcess hM_cadlag
      (h_restrict hA).1 (h_restrict hA).2
    rwa [h_piece, h_piece'] at h
  have h_val {A : Set Ω} (hA : MeasurableSet[leftMeasurableSpace 𝓕 τ] A) :
      Integrable ((A ∩ G).indicator (stoppedValue M τ)) P ∧
        ∫ ω, (A ∩ G).indicator (stoppedValue M τ) ω ∂P = ∫ ω, (A ∩ G).indicator (M t) ω ∂P := by
    have hτ' := (h_restrict hA).1.isStoppingTime
    have h := hM.setIntegral_indicator_stoppedValue_eq hM_cadlag hτ' (h_restrict hA).2
      MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, h_piece, h_piece'] at h
    exact h
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ?_ (fun A _ _ ↦ ?_) (fun A hA _ ↦ ?_) ?_
  · rw [h_eq, ← univ_inter G]
    exact (h_val MeasurableSet.univ).1
  · rw [h_eq, ← univ_inter G]
    exact (h_left MeasurableSet.univ).1.integrableOn
  · rw [h_eq, h_eq, setIntegral_indicator (hm _ hG), setIntegral_indicator (hm _ hG),
      ← integral_indicator (hm _ (hA.inter hG)), ← integral_indicator (hm _ (hA.inter hG)),
      (h_left hA).2, (h_val hA).2]
  · have h_eq' : G.indicator (stoppedValue (leftLimProcess M) τ)
        = G.indicator ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)) := by
      ext ω
      by_cases h : ω ∈ G <;> simp [h, hG_top]
    rw [h_eq, h_eq']
    exact ((hMl.stronglyMeasurable_indicator_stoppedValue_left (τ := τ)).indicator
      hG).aestronglyMeasurable

end Martingale

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

variable {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ℕ → Ω → ℝ}
    (hX : StronglyMeasurable (uncurry X)) {C : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ C) :
    ∃ Y, IsPredictableProjection 𝓕 P X Y :=
  exists_isPredictableProjection hX hX_bdd

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyMeasurable (uncurry X)) {C : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ C) :
    ∃ Y, IsPredictableProjection 𝓕 P X Y :=
  exists_isPredictableProjection hX hX_bdd

example {𝓕 : Filtration ℕ mΩ} {X Y Y' : ℕ → Ω → ℝ} (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' :=
  hY.indistinguishable hY'

example {𝓕 : Filtration ℝ≥0 mΩ} {X Y Y' : ℝ≥0 → Ω → ℝ} (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' :=
  hY.indistinguishable hY'

example [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ℕ mΩ}
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → E} (hM : Martingale M 𝓕 P) (t : ℕ) :
    IsPredictableProjection 𝓕 P (fun s ω ↦ (Iic t).indicator (M · ω) s)
      (fun s ω ↦ (Iic t).indicator (leftLimProcess M · ω) s) :=
  hM.isPredictableProjection_indicator_Iic (fun _ ↦ continuous_of_discreteTopology.isCadlag) t

example [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → E} (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (t : ℝ≥0) :
    IsPredictableProjection 𝓕 P (fun s ω ↦ (Iic t).indicator (M · ω) s)
      (fun s ω ↦ (Iic t).indicator (leftLimProcess M · ω) s) :=
  hM.isPredictableProjection_indicator_Iic hM_cadlag t

end Examples

end MeasureTheory
