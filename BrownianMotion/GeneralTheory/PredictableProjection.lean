/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.GeneralTheory.Projection
public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModificationBanach

/-!
# The predictable projection

A predictable process `Y` is a **predictable projection** of a process `X` if for every predictable
time `τ`, `Y_τ 1_{τ < ∞}` is a version of the conditional expectation of `X_τ 1_{τ < ∞}` given the
σ-algebra `𝓕_{τ-}` of the strict past of `τ`. By the predictable section theorem, the predictable
projection is unique up to indistinguishability.

This is the projection `MeasureTheory.IsProjection` for the projection setting
`MeasureTheory.ProjectionSetting.predictable 𝓕` of the predictable times, the predictable σ-algebra
and the σ-algebras `𝓕_{τ-}`, which is admissible
(`MeasureTheory.ProjectionSetting.isAdmissible_predictable`). The properties of the predictable
projection are specializations of the properties of `IsProjection` proved in
`BrownianMotion.GeneralTheory.Projection`. Since `IsPredictableProjection` is an abbreviation, the
lemmas which hold for every projection setting apply to it directly: `IsProjection.add`,
`IsProjection.const_smul`, `IsProjection.neg`, `IsProjection.sub`, `IsProjection.congr_left`,
`IsProjection.congr_right` and `isProjection_zero`.

We prove that every bounded measurable real process has a predictable projection, for a filtration
satisfying the usual conditions (Métivier, Theorem 14.2), with the monotone class argument of
`MeasureTheory.ProjectionSetting.IsAdmissible.exists_isProjection`: the indicator of a rectangle
`[a, b] × F` has the predictable projection `1_{[a, b]} M₋`, where `M₋` is the left-limit process
of the càdlàg version `M` of the martingale `t ↦ E[1_F | 𝓕 t]`.

## Main definitions

* `MeasureTheory.ProjectionSetting.predictable 𝓕`: the projection setting of the predictable times,
  the predictable σ-algebra and the σ-algebras `𝓕_{τ-}`.
* `MeasureTheory.IsPredictableProjection 𝓕 P X Y`: `Y` is a predictable projection of `X`.

## Main statements

* `MeasureTheory.ProjectionSetting.isAdmissible_predictable`: the projection setting of the
  predictable times is admissible.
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

/-- The projection setting of the predictable projection: the predictable times, the predictable
σ-algebra and the σ-algebras `𝓕_{τ-}` of the strict past of the predictable times. -/
abbrev ProjectionSetting.predictable (𝓕 : Filtration ι mΩ) : ProjectionSetting ι Ω where
  times := {τ | IsPredictableTime 𝓕 τ}
  measurableSpace := 𝓕.predictable
  past τ _ := leftMeasurableSpace 𝓕 τ

/-- A process `Y` is a **predictable projection** of a process `X`, for the filtration `𝓕` and the
measure `P`, if `Y` is predictable and for every predictable time `τ`, `Y_τ 1_{τ < ∞}` is a version
of the conditional expectation of `X_τ 1_{τ < ∞}` given the σ-algebra `𝓕_{τ-}`. This is the
projection `IsProjection` for the projection setting `ProjectionSetting.predictable 𝓕`. -/
abbrev IsPredictableProjection (𝓕 : Filtration ι mΩ) (P : Measure Ω) (X Y : ι → Ω → E) : Prop :=
  IsProjection (ProjectionSetting.predictable 𝓕) P X Y

/-- A predictable projection is predictable. -/
lemma IsPredictableProjection.isStronglyPredictable {𝓕 : Filtration ι mΩ} {P : Measure Ω}
    {X Y : ι → Ω → E} (hY : IsPredictableProjection 𝓕 P X Y) :
    IsStronglyPredictable 𝓕 Y :=
  hY.stronglyMeasurable

end Definition

section Admissible

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- The projection setting of the predictable times, the predictable σ-algebra and the
σ-algebras `𝓕_{τ-}` is admissible. -/
lemma ProjectionSetting.isAdmissible_predictable (𝓕 : Filtration ι mΩ) :
    (ProjectionSetting.predictable 𝓕).IsAdmissible where
  isSectionClass := isSectionClass_isPredictableTime 𝓕
  le_generateFrom := (generateFrom_stochIco_eq_predictable 𝓕).ge
  past_le _ hτ :=
    IsStoppingTime.leftMeasurableSpace_le_ambient (IsPredictableTime.isStoppingTime hτ)
  measurableSet_snd_stochGraph_inter _ _ _ hB :=
    measurableSet_leftMeasurableSpace_snd_stochGraph_inter hB
  piecewise_top_mem _ hτ _ hA := by
    classical
    exact IsPredictableTime.piecewise_top hτ hA

variable {𝓕 : Filtration ι mΩ} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pull-out property of the predictable projection**: for a bounded predictable process `Z`,
`Z ᵖX` is a predictable projection of `Z X`. -/
theorem IsPredictableProjection.mul_left {X Y Z : ι → Ω → ℝ}
    (hY : IsPredictableProjection 𝓕 P X Y) (hZ : IsStronglyPredictable 𝓕 Z) {C : ℝ}
    (hZ_bdd : ∀ t ω, |Z t ω| ≤ C)
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsPredictableProjection 𝓕 P (Z * X) (Z * Y) :=
  IsProjection.mul_left (ProjectionSetting.isAdmissible_predictable 𝓕) hY hZ hZ_bdd hX

variable [IsFiniteMeasure P] {X Y Y' : ι → Ω → E}

/-- A predictable process is its own predictable projection, as soon as its values at predictable
times are integrable. -/
lemma IsStronglyPredictable.isPredictableProjection (hX : IsStronglyPredictable 𝓕 X)
    (hX_int : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsPredictableProjection 𝓕 P X X :=
  (ProjectionSetting.isAdmissible_predictable 𝓕).isProjection_self hX hX_int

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
        = ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) ω ∂P :=
  (ProjectionSetting.isAdmissible_predictable 𝓕).isProjection_iff_integral_eq hX hY

omit [SecondCountableTopology ι] in
/-- **Uniqueness of the predictable projection**: two predictable projections of the same process
are indistinguishable. -/
theorem IsPredictableProjection.indistinguishable [MeasurableSpace ι] [BorelSpace ι]
    [PolishSpace ι] (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' :=
  IsProjection.indistinguishable (ProjectionSetting.isAdmissible_predictable 𝓕) hY hY'

omit [SecondCountableTopology ι] in
/-- **Monotonicity of the predictable projection**: if `X ≤ X'`, then `ᵖX ≤ ᵖX'` up to
evanescence. -/
theorem IsPredictableProjection.ae_le [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
    {X X' Y Y' : ι → Ω → ℝ} (hY : IsPredictableProjection 𝓕 P X Y)
    (hY' : IsPredictableProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P)
    (hXX' : ∀ t ω, X t ω ≤ X' t ω) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ Y' t ω :=
  IsProjection.ae_le (ProjectionSetting.isAdmissible_predictable 𝓕) hY hY' hX hX' hXX'

end Admissible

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
  refine ⟨?_, fun τ (hτ : IsPredictableTime 𝓕 τ) ↦ ?_⟩
  · have h_eq : uncurry (fun t ω ↦ (Icc a b).indicator (fun t ↦ leftLimProcess N t ω) t)
        = (Icc a b ×ˢ univ).indicator (uncurry (leftLimProcess N)) := by
      ext ⟨t, ω⟩
      by_cases ht : t ∈ Icc a b <;> simp [ht]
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

/-- **Existence of the predictable projection** (Métivier, Theorem 14.2). For a filtration
satisfying the usual conditions, every bounded measurable real process has a predictable
projection, which is unique up to indistinguishability
(`IsPredictableProjection.indistinguishable`). -/
theorem exists_isPredictableProjection {X : ι → Ω → ℝ} (hX : StronglyMeasurable (uncurry X))
    {C : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ C) :
    ∃ Y, IsPredictableProjection 𝓕 P X Y :=
  (ProjectionSetting.isAdmissible_predictable 𝓕).exists_isProjection
    (fun a b _ hF ↦ ⟨_, isPredictableProjection_indicator_Icc_prod a b hF⟩) hX hX_bdd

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
  refine ⟨?_, fun τ (hτ : IsPredictableTime 𝓕 τ) ↦ ?_⟩
  · have h_eq : uncurry (fun s ω ↦ (Iic t).indicator (leftLimProcess M · ω) s)
        = (Iic t ×ˢ univ).indicator (uncurry (leftLimProcess M)) := by
      ext ⟨s, ω⟩
      by_cases hs : s ∈ Iic t <;> simp [hs]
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

example (𝓕 : Filtration ℕ mΩ) : (ProjectionSetting.predictable 𝓕).IsAdmissible :=
  ProjectionSetting.isAdmissible_predictable 𝓕

example (𝓕 : Filtration ℝ≥0 mΩ) : (ProjectionSetting.predictable 𝓕).IsAdmissible :=
  ProjectionSetting.isAdmissible_predictable 𝓕

variable {P : Measure Ω} [IsFiniteMeasure P]

/- The lemmas on `IsProjection` which hold for every projection setting apply to
`IsPredictableProjection` through dot notation. -/
example {𝓕 : Filtration ℝ≥0 mΩ} {X X' Y Y' : ℝ≥0 → Ω → ℝ}
    (hY : IsPredictableProjection 𝓕 P X Y) (hY' : IsPredictableProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsPredictableTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P) :
    IsPredictableProjection 𝓕 P (X - X') (Y - Y') :=
  hY.sub hY' hX hX'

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
