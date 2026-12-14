/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.GeneralTheory.OptionalCadlag
public import BrownianMotion.GeneralTheory.Projection
public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModificationBanach

/-!
# The optional projection

An optional process `Y` is an **optional projection** of a process `X` if for every stopping time
`τ`, `Y_τ 1_{τ < ∞}` is a version of the conditional expectation of `X_τ 1_{τ < ∞}` given `𝓕_τ`.
By the optional section theorem, the optional projection is unique up to indistinguishability.

This is the projection `MeasureTheory.IsProjection` for the projection setting
`MeasureTheory.ProjectionSetting.optional 𝓕` of the stopping times, the optional σ-algebra and the
σ-algebras `𝓕_τ`, which is admissible (`MeasureTheory.ProjectionSetting.isAdmissible_optional`).
The properties of the optional projection are specializations of the properties of `IsProjection`
proved in `BrownianMotion.GeneralTheory.Projection`. Since `IsOptionalProjection` is an
abbreviation, the lemmas which hold for every projection setting apply to it directly:
`IsProjection.add`, `IsProjection.const_smul`, `IsProjection.neg`, `IsProjection.sub`,
`IsProjection.congr_left`, `IsProjection.congr_right` and `isProjection_zero`.

We prove that every bounded measurable real process has an optional projection, for a filtration
satisfying the usual conditions, with the monotone class argument of
`MeasureTheory.ProjectionSetting.IsAdmissible.exists_isProjection`: the indicator of a rectangle
`[a, b] × F` has the optional projection `1_{[a, b]} M`, where `M` is the càdlàg version of the
martingale `t ↦ E[1_F | 𝓕 t]`, which is optional since it is càdlàg and adapted.

## Main definitions

* `MeasureTheory.ProjectionSetting.optional 𝓕`: the projection setting of the stopping times, the
  optional σ-algebra and the σ-algebras `𝓕_τ`.
* `MeasureTheory.IsOptionalProjection 𝓕 P X Y`: `Y` is an optional projection of `X`.

## Main statements

* `MeasureTheory.ProjectionSetting.isAdmissible_optional`: the projection setting of the stopping
  times is admissible.
* `MeasureTheory.isOptionalProjection_iff_integral_eq`: characterization by the expectations
  `E[Y_τ 1_{τ < ∞}] = E[X_τ 1_{τ < ∞}]` at stopping times `τ`.
* `MeasureTheory.IsOptionalProjection.indistinguishable`: uniqueness of the optional projection up
  to indistinguishability.
* `MeasureTheory.exists_isOptionalProjection`: existence of the optional projection of a bounded
  measurable real process.
* `MeasureTheory.IsOptionalProjection.mul_left`: for a bounded optional process `Z`,
  `ᵒ(Z X) = Z ᵒX`.
* `MeasureTheory.IsOptionalProjection.ae_le`: the optional projection is monotone, up to
  evanescence.

## References

* [M. Métivier, *Semimartingales: a course on stochastic processes*][metivier1982], 14.4
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic
  calculus*][he2019semimartingale], Theorem 5.1
-/

@[expose] public section

open Filter Set Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

section Definition

variable [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projection setting of the optional projection: the stopping times, the optional σ-algebra
and the σ-algebras `𝓕_τ` of the past of the stopping times. -/
abbrev ProjectionSetting.optional (𝓕 : Filtration ι mΩ) : ProjectionSetting ι Ω where
  times := {τ | IsStoppingTime 𝓕 τ}
  measurableSpace := 𝓕.optional
  past _ hτ := IsStoppingTime.measurableSpace hτ

/-- A process `Y` is an **optional projection** of a process `X`, for the filtration `𝓕` and the
measure `P`, if `Y` is optional and for every stopping time `τ`, `Y_τ 1_{τ < ∞}` is a version
of the conditional expectation of `X_τ 1_{τ < ∞}` given the σ-algebra `𝓕_τ`. This is the
projection `IsProjection` for the projection setting `ProjectionSetting.optional 𝓕`. -/
abbrev IsOptionalProjection (𝓕 : Filtration ι mΩ) (P : Measure Ω) (X Y : ι → Ω → E) : Prop :=
  IsProjection (ProjectionSetting.optional 𝓕) P X Y

/-- An optional projection is optional. -/
lemma IsOptionalProjection.isStronglyOptional {𝓕 : Filtration ι mΩ} {P : Measure Ω}
    {X Y : ι → Ω → E} (hY : IsOptionalProjection 𝓕 P X Y) :
    IsStronglyOptional 𝓕 Y :=
  hY.stronglyMeasurable

end Definition

section Admissible

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- The projection setting of the stopping times, the optional σ-algebra and the σ-algebras `𝓕_τ`
is admissible. -/
lemma ProjectionSetting.isAdmissible_optional (𝓕 : Filtration ι mΩ) :
    (ProjectionSetting.optional 𝓕).IsAdmissible where
  isSectionClass := isSectionClass_isStoppingTime 𝓕
  le_generateFrom := (generateFrom_stochIco_eq_optional 𝓕).ge
  past_le _ hτ := IsStoppingTime.measurableSpace_le hτ
  measurableSet_snd_stochGraph_inter _ hτ _ hB :=
    IsStoppingTime.measurableSet_snd_stochGraph_inter hτ hB
  piecewise_top_mem _ hτ _ hA := by
    classical
    exact isStoppingTime_piecewise_top hτ hA

variable {𝓕 : Filtration ι mΩ} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pull-out property of the optional projection**: for a bounded optional process `Z`,
`Z ᵒX` is an optional projection of `Z X`. -/
theorem IsOptionalProjection.mul_left {X Y Z : ι → Ω → ℝ} (hY : IsOptionalProjection 𝓕 P X Y)
    (hZ : IsStronglyOptional 𝓕 Z) {C : ℝ} (hZ_bdd : ∀ t ω, |Z t ω| ≤ C)
    (hX : ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsOptionalProjection 𝓕 P (Z * X) (Z * Y) :=
  IsProjection.mul_left (ProjectionSetting.isAdmissible_optional 𝓕) hY hZ hZ_bdd hX

variable [IsFiniteMeasure P] {X Y Y' : ι → Ω → E}

/-- An optional process is its own optional projection, as soon as its values at stopping
times are integrable. -/
lemma IsStronglyOptional.isOptionalProjection (hX : IsStronglyOptional 𝓕 X)
    (hX_int : ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P) :
    IsOptionalProjection 𝓕 P X X :=
  (ProjectionSetting.isAdmissible_optional 𝓕).isProjection_self hX hX_int

/-- **Characterization of the optional projection by expectations**: if the values of `X` and
`Y` at stopping times are integrable, then `Y` is an optional projection of `X` iff `Y` is optional
and `E[Y_τ 1_{τ < ∞}] = E[X_τ 1_{τ < ∞}]` for every stopping time `τ`. -/
theorem isOptionalProjection_iff_integral_eq [CompleteSpace E]
    (hX : ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hY : ∀ τ, IsStoppingTime 𝓕 τ → Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ)) P) :
    IsOptionalProjection 𝓕 P X Y ↔ IsStronglyOptional 𝓕 Y ∧ ∀ τ, IsStoppingTime 𝓕 τ →
      ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue Y τ) ω ∂P
        = ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ) ω ∂P :=
  (ProjectionSetting.isAdmissible_optional 𝓕).isProjection_iff_integral_eq hX hY

omit [SecondCountableTopology ι] in
/-- **Uniqueness of the optional projection**: two optional projections of the same process
are indistinguishable. -/
theorem IsOptionalProjection.indistinguishable [MeasurableSpace ι] [BorelSpace ι]
    [PolishSpace ι] (hY : IsOptionalProjection 𝓕 P X Y)
    (hY' : IsOptionalProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' :=
  IsProjection.indistinguishable (ProjectionSetting.isAdmissible_optional 𝓕) hY hY'

omit [SecondCountableTopology ι] in
/-- **Monotonicity of the optional projection**: if `X ≤ X'`, then `ᵒX ≤ ᵒX'` up to
evanescence. -/
theorem IsOptionalProjection.ae_le [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
    {X X' Y Y' : ι → Ω → ℝ} (hY : IsOptionalProjection 𝓕 P X Y)
    (hY' : IsOptionalProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P)
    (hXX' : ∀ t ω, X t ω ≤ X' t ω) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ Y' t ω :=
  IsProjection.ae_le (ProjectionSetting.isAdmissible_optional 𝓕) hY hY' hX hX' hXX'

end Admissible

/-! ### Existence of the optional projection -/

section Existence

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]

/-- The optional projection of the indicator of `[a, b] × F` is `1_{[a, b]} M`, where `M` is the
càdlàg version of the martingale `t ↦ E[1_F | 𝓕 t]`. -/
lemma isOptionalProjection_indicator_Icc_prod (a b : ι) {F : Set Ω} (hF : MeasurableSet F) :
    IsOptionalProjection 𝓕 P (fun t ω ↦ (Icc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) (t, ω))
      (fun t ω ↦ (Icc a b).indicator
        (fun t ↦ cadlagModif (fun t ↦ P[F.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]) t ω) t) := by
  classical
  set N := cadlagModif fun t ↦ P[F.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]
  have hN : Martingale N 𝓕 P := (martingale_condExp _ 𝓕 P).martingale_cadlagModif
  have hN_cadlag ω : IsCadlag (N · ω) := isCadlag_cadlagModif ω
  have hN_b : N b =ᵐ[P] P[F.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 b] :=
    (martingale_condExp _ 𝓕 P).cadlagModif_ae_eq b
  have hN_opt : IsStronglyOptional 𝓕 N :=
    hN.stronglyAdapted.isStronglyOptional_of_isCadlag P hN_cadlag
  -- the projection is optional
  have h_Icc : MeasurableSet[𝓕.optional] (Icc a b ×ˢ (univ : Set Ω)) := by
    convert (measurableSet_optional_stochIco_top (isStoppingTime_const 𝓕 a)).diff
      (measurableSet_optional_stochIoo_top (isStoppingTime_const 𝓕 b)) using 1
    ext ⟨t, ω⟩
    simp [stochIco, stochIoo]
  refine ⟨?_, fun τ (hτ : IsStoppingTime 𝓕 τ) ↦ ?_⟩
  · have h_eq : uncurry (fun t ω ↦ (Icc a b).indicator (fun t ↦ N t ω) t)
        = (Icc a b ×ˢ univ).indicator (uncurry N) := by
      ext ⟨t, ω⟩
      by_cases ht : t ∈ Icc a b <;> simp [ht]
    rw [h_eq]
    exact hN_opt.indicator h_Icc
  have hm := hτ.measurableSpace_le
  -- the event `{a ≤ τ ≤ b}`
  set G := {ω | (a : WithTop ι) ≤ τ ω ∧ τ ω ≤ b}
  have hG : MeasurableSet[hτ.measurableSpace] G := hτ.measurable measurableSet_Icc
  have hG_top {ω} (hω : ω ∈ G) : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hω.2
  have hG_mem {ω} (h : τ ω ≠ ⊤) : (τ ω).untopA ∈ Icc a b ↔ ω ∈ G := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
    simp [G, ← hs]
  have hY_eq : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun t ω ↦ (Icc a b).indicator
      (fun t ↦ N t ω) t) τ) = G.indicator (stoppedValue N τ) := by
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
  -- the value of `N` at `τ` on `A ∩ G`, for `A ∈ 𝓕_τ`
  have h_int {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
      Integrable ((A ∩ G).indicator (stoppedValue N τ)) P ∧
        ∫ ω, (A ∩ G).indicator (stoppedValue N τ) ω ∂P = ∫ ω, (A ∩ G).indicator (N b) ω ∂P := by
    have hτ' := isStoppingTime_piecewise_top hτ (hA.inter hG)
    have hτ'b : ∀ ω, (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤ →
        (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≤ b := by
      intro ω h
      by_cases hω : ω ∈ A ∩ G
      · simp only [piecewise_eq_of_mem _ _ _ hω]
        exact hω.2.2
      · simp [hω] at h
    have h := hN.setIntegral_indicator_stoppedValue_eq hN_cadlag hτ' hτ'b MeasurableSet.univ
    have h_eq1 : {ω | (A ∩ G).piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator
        (stoppedValue N ((A ∩ G).piecewise τ fun _ ↦ ⊤))
        = (A ∩ G).indicator (stoppedValue N τ) := by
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
    rwa [setIntegral_univ, setIntegral_univ, h_eq1, h_eq2] at h
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ?_ (fun A _ _ ↦ ?_) (fun A hA _ ↦ ?_) ?_
  · rw [hX_eq]
    exact ((integrable_const (1 : ℝ)).indicator hF).indicator (hm _ hG)
  · rw [hY_eq, ← univ_inter G]
    exact (h_int MeasurableSet.univ).1.integrableOn
  · -- the set `A ∩ G` belongs to `𝓕 b`
    have hAG : MeasurableSet[𝓕 b] (A ∩ G) := by
      by_cases hab : a ≤ b
      · have h1 : MeasurableSet[𝓕 b] (A ∩ {ω | τ ω ≤ b}) := ((hτ.measurableSet A).1 hA).2 b
        have h2 : MeasurableSet[𝓕 b] {ω | τ ω < a} := 𝓕.mono hab _ (hτ.measurableSet_lt a)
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
  · have h_eq : G.indicator (stoppedValue N τ)
        = G.indicator ({ω | τ ω ≠ ⊤}.indicator (stoppedValue N τ)) := by
      ext ω
      by_cases h : ω ∈ G <;> simp [h, hG_top]
    rw [hY_eq, h_eq]
    exact ((hN_opt.stronglyMeasurable_indicator_stoppedValue hτ).indicator
      hG).aestronglyMeasurable

/-- **Existence of the optional projection** (Métivier, 14.4). For a filtration
satisfying the usual conditions, every bounded measurable real process has an optional
projection, which is unique up to indistinguishability
(`IsOptionalProjection.indistinguishable`). -/
theorem exists_isOptionalProjection {X : ι → Ω → ℝ} (hX : StronglyMeasurable (uncurry X))
    {C : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ C) :
    ∃ Y, IsOptionalProjection 𝓕 P X Y :=
  (ProjectionSetting.isAdmissible_optional 𝓕).exists_isProjection
    (fun a b _ hF ↦ ⟨_, isOptionalProjection_indicator_Icc_prod a b hF⟩) hX hX_bdd

end Existence

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

example (𝓕 : Filtration ℕ mΩ) : (ProjectionSetting.optional 𝓕).IsAdmissible :=
  ProjectionSetting.isAdmissible_optional 𝓕

example (𝓕 : Filtration ℝ≥0 mΩ) : (ProjectionSetting.optional 𝓕).IsAdmissible :=
  ProjectionSetting.isAdmissible_optional 𝓕

variable {P : Measure Ω} [IsFiniteMeasure P]

/- The lemmas on `IsProjection` which hold for every projection setting apply to
`IsOptionalProjection` through dot notation. -/
example {𝓕 : Filtration ℝ≥0 mΩ} {X X' Y Y' : ℝ≥0 → Ω → ℝ}
    (hY : IsOptionalProjection 𝓕 P X Y) (hY' : IsOptionalProjection 𝓕 P X' Y')
    (hX : ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) P)
    (hX' : ∀ τ, IsStoppingTime 𝓕 τ →
      Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X' τ)) P) :
    IsOptionalProjection 𝓕 P (X - X') (Y - Y') :=
  hY.sub hY' hX hX'

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ℕ → Ω → ℝ}
    (hX : StronglyMeasurable (uncurry X)) {C : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ C) :
    ∃ Y, IsOptionalProjection 𝓕 P X Y :=
  exists_isOptionalProjection hX hX_bdd

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyMeasurable (uncurry X)) {C : ℝ} (hX_bdd : ∀ t ω, |X t ω| ≤ C) :
    ∃ Y, IsOptionalProjection 𝓕 P X Y :=
  exists_isOptionalProjection hX hX_bdd

example {𝓕 : Filtration ℕ mΩ} {X Y Y' : ℕ → Ω → ℝ} (hY : IsOptionalProjection 𝓕 P X Y)
    (hY' : IsOptionalProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' :=
  hY.indistinguishable hY'

example {𝓕 : Filtration ℝ≥0 mΩ} {X Y Y' : ℝ≥0 → Ω → ℝ} (hY : IsOptionalProjection 𝓕 P X Y)
    (hY' : IsOptionalProjection 𝓕 P X Y') :
    Y ≡ᵐ[P] Y' :=
  hY.indistinguishable hY'

end Examples

end MeasureTheory
