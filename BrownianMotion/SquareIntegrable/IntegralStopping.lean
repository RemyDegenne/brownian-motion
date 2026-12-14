/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Doleans
public import BrownianMotion.SquareIntegrable.IsometricIntegral
public import BrownianMotion.SquareIntegrable.Stopping

/-! # Stopping the stochastic integral against a square-integrable martingale

Let `M` be a square-integrable martingale and `τ` a stopping time. The predictable quadratic
variation of the stopped martingale `M^τ` is `⟨M⟩^τ`, hence the Doléans measure of `⟨M^τ⟩` is the
restriction of the Doléans measure of `⟨M⟩` to `{(t, ω) | t ≤ τ ω}`. As a consequence, the space
`L2M E M P 𝓕` maps continuously to `L2M E M^τ P 𝓕`. We prove that for `V ∈ L2M E M P 𝓕`, the
stopped stochastic integral `(V ● M)^τ` is the stochastic integral `V ● M^τ` of `V` against the
stopped martingale.

The martingales `M - M^τ` and `M^τ` are orthogonal, hence `⟨M - M^τ⟩ = ⟨M⟩ - ⟨M⟩^τ` and the Doléans
measure of `⟨M - M^τ⟩` is the restriction of the Doléans measure of `⟨M⟩` to `{(t, ω) | τ ω < t}`.
We deduce that `(V ● M)^τ` is also the stochastic integral `(1_{t ≤ τ} V) ● M` of `V` restricted
to the stochastic interval `{(t, ω) | t ≤ τ ω}`.

## Main definitions

* `MeasureTheory.Lp.ofMeasureLE h`: for measures `ν ≤ μ`, the continuous linear map
  `Lp E p μ → Lp E p ν`.
* `MeasureTheory.Lp.indicatorCLM hs`: multiplication by the indicator of a measurable set, as a
  continuous linear map on `Lp E p μ`.
* `ProbabilityTheory.SquareIntegrable.stop hτ`: stopping at `τ`, as a continuous linear map of norm
  at most `1` on the space of square-integrable martingales.
* `ProbabilityTheory.L2M.stop hM hτ`: the continuous linear map `L2M E M P 𝓕 → L2M E M^τ P 𝓕`.

## Main statements

* `ProbabilityTheory.predQuadVariationMeasure_stoppedProcess`: the Doléans measure of `⟨M^τ⟩` is
  the restriction of the Doléans measure of `⟨M⟩` to `{(t, ω) | t ≤ τ ω}`.
  `ProbabilityTheory.IsLocallySquareIntegrable.predQuadVariationMeasure_stopIndicator` is the
  same statement for `1_{τ > ⊥} M^τ` and a locally square-integrable martingale `M`.
* `ProbabilityTheory.stochasticIntegralL2_stop`: `(V ● M)^τ = V ● M^τ` in the space of
  square-integrable martingales.
* `ProbabilityTheory.IsSquareIntegrable.martingale_inner_sub_stoppedProcess`: `⟪M - M^τ, M^τ⟫` is a
  martingale.
* `ProbabilityTheory.predQuadVariation_sub_stoppedProcess`: `⟨M - M^τ⟩ = ⟨M⟩ - ⟨M⟩^τ`, up to
  indistinguishability, and `ProbabilityTheory.predQuadVariationMeasure_sub_stoppedProcess`: the
  Doléans measure of `⟨M - M^τ⟩` is the restriction of that of `⟨M⟩` to `{(t, ω) | τ ω < t}`.
* `ProbabilityTheory.norm_stochasticIntegralL2_sub_stop_le`: the norm of `V ● M - (V ● M)^τ` is at
  most `‖B‖` times the `L²` norm of `V` on `{(t, ω) | τ ω < t}`.
* `ProbabilityTheory.stochasticIntegralL2_indicatorCLM`: `(V ● M)^τ = (1_{t ≤ τ} V) ● M` in the
  space of square-integrable martingales.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §20.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §2.
-/

@[expose] public section

open MeasureTheory Filter Function
open scoped ENNReal RealInnerProductSpace

section Lp

namespace MeasureTheory.Lp

variable {α E : Type*} {m : MeasurableSpace α} {μ ν : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

-- TODO: move to `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`
/-- For measures `ν ≤ μ`, the linear map `Lp E p μ → Lp E p ν` which sends the class of a function
for `μ` to its class for `ν`. -/
noncomputable def ofMeasureLEₗ (h : ν ≤ μ) : Lp E p μ →ₗ[ℝ] Lp E p ν where
  toFun f := ((Lp.memLp f).mono_measure h).toLp f
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_mono h (Lp.coeFn_add f g))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_mono h (Lp.coeFn_smul c f))

-- TODO: move to `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`
/-- For measures `ν ≤ μ`, the continuous linear map `Lp E p μ → Lp E p ν` which sends the class of
a function for `μ` to its class for `ν`. -/
noncomputable def ofMeasureLE (h : ν ≤ μ) : Lp E p μ →L[ℝ] Lp E p ν :=
  (ofMeasureLEₗ h).mkContinuous 1 fun f ↦ by
    change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ h)

lemma coeFn_ofMeasureLE (h : ν ≤ μ) (f : Lp E p μ) : ofMeasureLE h f =ᵐ[ν] f := by
  change ⇑(((Lp.memLp f).mono_measure h).toLp f) =ᵐ[ν] f
  exact MemLp.coeFn_toLp _

lemma ofMeasureLE_toLp (h : ν ≤ μ) {f : α → E} (hf : MemLp f p μ) :
    ofMeasureLE h (hf.toLp f) = (hf.mono_measure h).toLp f :=
  MemLp.toLp_congr ((Lp.memLp _).mono_measure h) _ (ae_mono h hf.coeFn_toLp)

-- TODO: move to `Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean`
/-- Multiplication by the indicator of a measurable set `s`, as a linear map on `Lp E p μ`. -/
noncomputable def indicatorₗ {s : Set α} (hs : MeasurableSet s) : Lp E p μ →ₗ[ℝ] Lp E p μ where
  toFun f := ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with x hx
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, hx, Pi.add_apply]
    · simp [Set.indicator_of_notMem hxs]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, hx, Pi.smul_apply]
    · simp [Set.indicator_of_notMem hxs]

-- TODO: move to `Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean`
/-- Multiplication by the indicator of a measurable set `s`, as a continuous linear map of norm at
most `1` on `Lp E p μ`. -/
noncomputable def indicatorCLM {s : Set α} (hs : MeasurableSet s) : Lp E p μ →L[ℝ] Lp E p μ :=
  (indicatorₗ hs).mkContinuous 1 fun f ↦ by
    change ‖((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le _ hs.nullMeasurableSet)

lemma coeFn_indicatorCLM {s : Set α} (hs : MeasurableSet s) (f : Lp E p μ) :
    indicatorCLM hs f =ᵐ[μ] s.indicator f := by
  change ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f) =ᵐ[μ] s.indicator f
  exact MemLp.coeFn_toLp _

end MeasureTheory.Lp

end Lp

section CondExp

namespace MeasureTheory

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

-- TODO: move to `BrownianMotion/Auxiliary/MeasureTheory.lean`
/-- For `f` and `Y` in `L²` with `Y` measurable with respect to a sub-σ-algebra `m`,
`E[⟪f - E[f | m], Y⟫] = 0`. -/
lemma integral_inner_sub_condExp_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f Y : Ω → F}
    (hf : MemLp f 2 P) (hY : MemLp Y 2 P) (hYm : AEStronglyMeasurable[m] Y P) :
    ∫ ω, ⟪f ω - P[f|m] ω, Y ω⟫ ∂P = 0 := by
  have hc : MemLp (P[f|m]) 2 P := hf.condExp (by norm_num)
  simp_rw [inner_sub_left]
  rw [integral_sub (hf.integrable_inner hY) (hc.integrable_inner hY), sub_eq_zero,
    ← integral_condExp hm]
  exact integral_congr_ae (condExp_inner_of_aestronglyMeasurable_right hYm
    (hf.integrable_inner hY) (hf.integrable (by norm_num)))

end MeasureTheory

end CondExp

namespace ProbabilityTheory

section Doleans

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

-- TODO: move to `BrownianMotion/StochasticIntegral/DoleansMeasureOfMono.lean`
/-- The Doléans measures of two indistinguishable increasing processes are equal. -/
lemma doleansMeasureOfMono_congr (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hB : Adapted 𝓕 B)
    (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))
    (hAB : ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω) :
    doleansMeasureOfMono P A = doleansMeasureOfMono P B := by
  unfold doleansMeasureOfMono
  congr 1
  refine Measure.compProd_congr ?_
  filter_upwards [hAB] with ω hω
  rw [StieltjesFunction.kernelOfRightContAdaptedMono_apply hA hA_rc hA_mono,
    StieltjesFunction.kernelOfRightContAdaptedMono_apply hB hB_rc hB_mono]
  congr 1
  ext t
  simp [hω t]


section SubStopped

open Set StieltjesFunction

variable {τ : Ω → WithTop ι}

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- If `X` has monotone paths, then so does `X - X^τ`. -/
lemma monotone_sub_stoppedProcess {X : ι → Ω → ℝ} (hX : ∀ ω, Monotone (X · ω)) (ω : Ω) :
    Monotone ((X - stoppedProcess X τ) · ω) := by
  intro s t hst
  simp only [Pi.sub_apply, stoppedProcess]
  induction h : τ ω with
  | top => simp
  | coe c =>
    simp only [← WithTop.coe_min, WithTop.untopA_coe]
    rcases le_total t c with htc | hct
    · rw [min_eq_left htc, min_eq_left (hst.trans htc)]
      simp
    rcases le_total s c with hsc | hcs
    · rw [min_eq_right hct, min_eq_left hsc, sub_self]
      exact sub_nonneg.2 (hX ω hct)
    · rw [min_eq_right hct, min_eq_right hcs]
      linarith [hX ω hst]

variable (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA' : Adapted 𝓕 (A - stoppedProcess A τ))
  (hA'_rc : ∀ ω, IsRightContinuous ((A - stoppedProcess A τ) · ω))
  (hA'_mono : ∀ ω, Monotone ((A - stoppedProcess A τ) · ω))

include hA_rc hA_mono hA'_rc hA'_mono in
/-- The Stieltjes measure of a path of `A - A^τ` is the restriction of the Stieltjes measure of the
path of `A` to `{t | τ ω < t}`. -/
lemma stieltjesMeasureOfMono_sub_stoppedProcess (ω : Ω) :
    stieltjesMeasureOfMono ((A - stoppedProcess A τ) · ω)
      = (stieltjesMeasureOfMono (A · ω)).restrict {t | τ ω < t} := by
  rw [← measure_rightContMono hA'_rc hA'_mono, ← measure_rightContMono hA_rc hA_mono]
  symm
  refine eq_measure_of_measure_Ioc _ (fun a b hab ↦ ?_) ?_
  · rw [Measure.restrict_apply measurableSet_Ioc, rightContMono_apply, rightContMono_apply]
    simp only [Pi.sub_apply, stoppedProcess]
    induction h : τ ω with
    | top =>
      have : Ioc a b ∩ {t : ι | (⊤ : WithTop ι) < t} = ∅ := by ext; simp
      rw [this, measure_empty]
      simp
    | coe c =>
      simp only [← WithTop.coe_min, WithTop.untopA_coe, WithTop.coe_lt_coe]
      have h_set : Ioc a b ∩ {t | c < t} = Ioc (max a c) b := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, max_lt_iff]
        tauto
      rw [h_set]
      rcases le_total b c with hbc | hcb
      · rw [Ioc_eq_empty (not_lt.2 (hbc.trans (le_max_right _ _))), measure_empty,
          min_eq_left hbc, min_eq_left (hab.le.trans hbc)]
        simp
      rw [measure_Ioc, rightContMono_apply, rightContMono_apply, min_eq_right hcb]
      congr 1
      rcases le_total a c with hac | hca
      · rw [max_eq_right hac, min_eq_left hac]
        ring
      · rw [max_eq_left hca, min_eq_right hca]
        ring
  · rw [Measure.restrict_apply measurableSet_botSet]
    exact measure_mono_null inter_subset_left (measure_botSet _)

variable [SFinite P]

include hA hA_rc hA_mono hA' hA'_rc hA'_mono in
/-- The Doléans measure of `A - A^τ` is the restriction of the Doléans measure of `A` to
`{(t, ω) | τ ω < t}`. -/
lemma doleansMeasureOfMono_sub_stoppedProcess (hτ : Measurable τ) :
    doleansMeasureOfMono P (A - stoppedProcess A τ)
      = (doleansMeasureOfMono P A).restrict {p : ι × Ω | τ p.2 < (p.1 : WithTop ι)} := by
  have hR : MeasurableSet {p : ι × Ω | τ p.2 < (p.1 : WithTop ι)} :=
    measurableSet_lt (hτ.comp measurable_snd) (WithTop.measurable_coe.comp measurable_fst)
  ext T hT
  rw [Measure.restrict_apply hT, doleansMeasureOfMono_apply hA' hA'_rc hA'_mono hT,
    doleansMeasureOfMono_apply hA hA_rc hA_mono (hT.inter hR)]
  refine lintegral_congr fun ω ↦ ?_
  rw [stieltjesMeasureOfMono_sub_stoppedProcess hA_rc hA_mono hA'_rc hA'_mono,
    Measure.restrict_apply (measurable_prodMk_right hT)]
  rfl

end SubStopped

end Doleans

section StopSquareIntegrable

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [Approximable 𝓕 P] {τ : Ω → WithTop ι}

/-- A stopped square-integrable martingale has a smaller `L²` norm at each time. -/
lemma IsSquareIntegrable.eLpNorm_stoppedProcess_le {X : ι → Ω → G}
    (hX : IsSquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) (t : ι) :
    eLpNorm (stoppedProcess X τ t) 2 P ≤ eLpNorm (X t) 2 P := by
  have hσ : IsStoppingTime 𝓕 (fun ω ↦ min (t : WithTop ι) (τ ω)) :=
    (isStoppingTime_const 𝓕 t).min hτ
  calc eLpNorm (stoppedProcess X τ t) 2 P
    _ = eLpNorm (P[X t | hσ.measurableSpace]) 2 P := by
      rw [stoppedProcess_eq_stoppedValue]
      exact eLpNorm_congr_ae (hX.martingale.stoppedValue_ae_eq_condExp_of_le_const'
        hX.isRightContinuous hσ fun ω ↦ min_le_left _ _)
    _ ≤ eLpNorm (X t) 2 P := eLpNorm_condExp_le_eLpNorm _ (by simp)

open Set in
/-- For a square-integrable martingale `M` and a stopping time `τ`, the martingales `M - M^τ` and
`M^τ` are orthogonal: `⟪M - M^τ, M^τ⟫` is a martingale. -/
lemma IsSquareIntegrable.martingale_inner_sub_stoppedProcess {M : ι → Ω → G}
    (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (fun t ω ↦ ⟪M t ω - stoppedProcess M τ t ω, stoppedProcess M τ t ω⟫) 𝓕 P := by
  set Mτ := stoppedProcess M τ with hMτ_def
  have hMτ : IsSquareIntegrable Mτ 𝓕 P := hM.stoppedProcess hτ
  set Z : ι → Ω → ℝ := fun t ω ↦ ⟪M t ω - Mτ t ω, Mτ t ω⟫ with hZ_def
  have hZ_adapted : StronglyAdapted 𝓕 Z := fun t ↦
    ((hM.martingale.stronglyAdapted t).sub (hMτ.martingale.stronglyAdapted t)).inner
      (hMτ.martingale.stronglyAdapted t)
  have hZ_int (t : ι) : Integrable (Z t) P :=
    ((hM.memLp_two t).sub (hMτ.memLp_two t)).integrable_inner (hMτ.memLp_two t)
  refine ⟨hZ_adapted, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hZ_int t)
    (fun A _ _ ↦ (hZ_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hZ_adapted s).aestronglyMeasurable).symm
  -- the stopping time `σ = s ⊔ (t ⊓ τ)`, between `s` and `t`
  set σ : Ω → WithTop ι := fun ω ↦ max (s : WithTop ι) (min (t : WithTop ι) (τ ω)) with hσ_def
  have hσ : IsStoppingTime 𝓕 σ := (isStoppingTime_const 𝓕 s).max ((isStoppingTime_const 𝓕 t).min hτ)
  have hσ_le (ω : Ω) : σ ω ≤ t :=
    max_le (WithTop.coe_le_coe.2 hst) (min_le_left _ _)
  have hsσ : (isStoppingTime_const 𝓕 s).measurableSpace ≤ hσ.measurableSpace :=
    IsStoppingTime.measurableSpace_mono _ hσ fun ω ↦ le_max_left _ _
  rw [IsStoppingTime.measurableSpace_const] at hsσ
  set A₁ := A ∩ {ω | τ ω ≤ s} with hA₁_def
  set A₂ := A ∩ {ω | s < τ ω} with hA₂_def
  have hA₁ : MeasurableSet[𝓕 s] A₁ := hA.inter (hτ.measurableSet_le s)
  have hA₂ : MeasurableSet[𝓕 s] A₂ := by
    refine hA.inter ?_
    have : {ω | (s : WithTop ι) < τ ω} = {ω | τ ω ≤ s}ᶜ := by ext; simp
    rw [this]
    exact (hτ.measurableSet_le s).compl
  set C := P[M t|hσ.measurableSpace] with hC_def
  have hC : C =ᵐ[P] stoppedValue M σ :=
    (hM.martingale.stoppedValue_ae_eq_condExp_of_le_const' hM.isRightContinuous hσ hσ_le).symm
  set Y₁ := A₁.indicator (Mτ s) with hY₁_def
  set Y₂ := A₂.indicator C with hY₂_def
  -- pointwise decomposition of `1_A (Z t - Z s)`
  have h_point (ω : Ω) : A.indicator (fun ω ↦ Z t ω - Z s ω) ω
      = ⟪M t ω - M s ω, Y₁ ω⟫
        + ⟪M t ω - stoppedValue M σ ω, A₂.indicator (stoppedValue M σ) ω⟫ := by
    by_cases hωA : ω ∈ A
    swap
    · have h1 : ω ∉ A₁ := fun h ↦ hωA h.1
      have h2 : ω ∉ A₂ := fun h ↦ hωA h.1
      simp [hωA, hY₁_def, h1, h2]
    rcases le_or_gt (τ ω) s with hτs | hτs
    · have h1 : ω ∈ A₁ := ⟨hωA, hτs⟩
      have h2 : ω ∉ A₂ := fun h ↦ (not_lt.2 hτs) h.2
      have hMt : Mτ t ω = Mτ s ω := by
        simp only [hMτ_def, stoppedProcess, min_eq_right hτs,
          min_eq_right (hτs.trans (WithTop.coe_le_coe.2 hst))]
      simp only [indicator_of_mem hωA, hY₁_def, indicator_of_mem h1, indicator_of_notMem h2,
        inner_zero_right, add_zero, hZ_def, hMt, ← inner_sub_left]
      congr 1
      abel
    · have h1 : ω ∉ A₁ := fun h ↦ (not_le.2 hτs) h.2
      have h2 : ω ∈ A₂ := ⟨hωA, hτs⟩
      have hMs : Mτ s ω = M s ω := by
        simp [hMτ_def, stoppedProcess, min_eq_left hτs.le]
      have hσω : stoppedValue M σ ω = Mτ t ω := by
        simp only [stoppedValue, hσ_def, hMτ_def, stoppedProcess,
          max_eq_right (le_min (WithTop.coe_le_coe.2 hst) hτs.le)]
      simp only [indicator_of_mem hωA, hY₁_def, indicator_of_notMem h1, indicator_of_mem h2,
        inner_zero_right, zero_add, hZ_def, hMs, hσω, sub_self, inner_zero_left, sub_zero]
  have hY₁ : MemLp Y₁ 2 P := (hMτ.memLp_two s).indicator (𝓕.le s _ hA₁).nullMeasurableSet
  have hY₂ : MemLp Y₂ 2 P :=
    ((hM.memLp_two t).condExp (by norm_num)).indicator (𝓕.le s _ hA₂).nullMeasurableSet
  have h_int₁ : ∫ ω, ⟪M t ω - M s ω, Y₁ ω⟫ ∂P = 0 := by
    rw [← integral_inner_sub_condExp_eq_zero (𝓕.le s) (hM.memLp_two t) hY₁
      ((hMτ.martingale.stronglyAdapted s).indicator hA₁).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hM.martingale.condExp_ae_eq hst] with ω hω
    rw [hω]
  have h_int₂ : ∫ ω, ⟪M t ω - stoppedValue M σ ω, A₂.indicator (stoppedValue M σ) ω⟫ ∂P = 0 := by
    rw [← integral_inner_sub_condExp_eq_zero hσ.measurableSpace_le (hM.memLp_two t) hY₂
      (stronglyMeasurable_condExp.indicator (hsσ _ hA₂)).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hC] with ω hω
    rw [hY₂_def, ← hC_def, hω]
    by_cases h : ω ∈ A₂ <;> simp [h, hω]
  have h_sum : ∫ ω in A, (Z t ω - Z s ω) ∂P = 0 := by
    rw [← integral_indicator (𝓕.le s _ hA)]
    simp_rw [h_point]
    rw [integral_add, h_int₁, h_int₂, add_zero]
    · exact ((hM.memLp_two t).sub (hM.memLp_two s)).integrable_inner hY₁
    · have hSV : MemLp (stoppedValue M σ) 2 P :=
        ((hM.memLp_two t).condExp (by norm_num)).ae_eq hC
      exact ((hM.memLp_two t).sub hSV).integrable_inner
        (hSV.indicator (𝓕.le s _ hA₂).nullMeasurableSet)
  rw [integral_sub (hZ_int t).integrableOn (hZ_int s).integrableOn, sub_eq_zero] at h_sum
  exact h_sum.symm

namespace SquareIntegrable

/-- Stopping at a stopping time `τ`, as a linear map on the space of square-integrable
martingales. -/
noncomputable def stopₗ (hτ : IsStoppingTime 𝓕 τ) :
    SquareIntegrable G P 𝓕 →ₗ[ℝ] SquareIntegrable G P 𝓕 where
  toFun X := mk (stoppedProcess X τ)
    (X.isSquareIntegrable_coe.stoppedProcess hτ).isAESquareIntegrable
  map_add' X Y := by
    ext
    refine (mk_indist _).trans ((stoppedProcess_congr (coe_add X Y)).trans ?_)
    refine Indistinguishable.trans ?_ (coe_add _ _).symm
    refine Indistinguishable.trans ?_ ((mk_indist _).add (mk_indist _)).symm
    exact ae_of_all _ fun ω t ↦ by simp [stoppedProcess]
  map_smul' c X := by
    rw [RingHom.id_apply]
    ext
    refine (mk_indist _).trans ((stoppedProcess_congr (coe_smul X c)).trans ?_)
    refine Indistinguishable.trans ?_ (coe_smul _ c).symm
    refine Indistinguishable.trans ?_ (mk_indist _).const_smul.symm
    exact ae_of_all _ fun ω t ↦ by simp [stoppedProcess]

lemma stopₗ_apply (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable G P 𝓕) :
    stopₗ hτ X = mk (stoppedProcess X τ)
      (X.isSquareIntegrable_coe.stoppedProcess hτ).isAESquareIntegrable := rfl

omit [OrderTopology ι] [PolishSpace ι] [Approximable 𝓕 P] in
lemma eq_mk_coe (X : SquareIntegrable G P 𝓕) : X = mk X X.isAESquareIntegrable_coe := by
  ext
  exact (mk_indist _).symm

omit [Approximable 𝓕 P] in
/-- The extended norm of a square-integrable martingale `X` is `sup_t ‖X_t‖_{L²}`. -/
lemma enorm_eq_iSup (X : SquareIntegrable G P 𝓕) : ‖X‖ₑ = ⨆ t, eLpNorm (X t) 2 P := by
  conv_lhs => rw [eq_mk_coe X]
  exact enorm_mk X.isSquareIntegrable_coe

/-- Stopping at a stopping time `τ`, as a continuous linear map of norm at most `1` on the space
of square-integrable martingales. -/
noncomputable def stop (hτ : IsStoppingTime 𝓕 τ) :
    SquareIntegrable G P 𝓕 →L[ℝ] SquareIntegrable G P 𝓕 :=
  (stopₗ hτ).mkContinuous 1 fun X ↦ by
    rw [one_mul, ← toReal_eNorm (stopₗ hτ X), ← toReal_eNorm X]
    refine ENNReal.toReal_mono eNorm_ne_top ?_
    rw [stopₗ_apply, enorm_mk (X.isSquareIntegrable_coe.stoppedProcess hτ), enorm_eq_iSup X]
    exact iSup_mono fun t ↦ X.isSquareIntegrable_coe.eLpNorm_stoppedProcess_le hτ t

lemma stop_apply (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable G P 𝓕) :
    stop hτ X = mk (stoppedProcess X τ)
      (X.isSquareIntegrable_coe.stoppedProcess hτ).isAESquareIntegrable := rfl

/-- The stopped square-integrable martingale is indistinguishable from the stopped process. -/
lemma coe_stop (hτ : IsStoppingTime 𝓕 τ) (X : SquareIntegrable G P 𝓕) :
    ↑(stop hτ X) ≡ᵐ[P] stoppedProcess X τ := by
  rw [stop_apply]
  exact mk_indist _

lemma stop_mk (hτ : IsStoppingTime 𝓕 τ) {X : ι → Ω → G} (hX : IsSquareIntegrable X 𝓕 P) :
    stop hτ (mk X hX.isAESquareIntegrable)
      = mk (stoppedProcess X τ) (hX.stoppedProcess hτ).isAESquareIntegrable := by
  rw [stop_apply, mk_eq_mk]
  exact stoppedProcess_congr (mk_indist _)

end SquareIntegrable

end StopSquareIntegrable

section PredQuadVariation

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {M : ι → Ω → F} {τ : Ω → WithTop ι}

/-- The stopped predictable quadratic variation is `1_{τ > ⊥} ⟨M⟩^τ`, since `⟨M⟩ ⊥ = 0`. -/
lemma stoppedProcess_predQuadVariation (M : ι → Ω → F) (τ : Ω → WithTop ι) :
    stoppedProcess ⟨M; P, 𝓕⟩ₘ τ = stopIndicator τ ⟨M; P, 𝓕⟩ₘ := by
  rw [stoppedProcess_eq_stopIndicator_add, predQuadVariation_bot]
  ext t ω
  simp

/-- The Doléans measure of the predictable quadratic variation of a stopped square-integrable
martingale `M^τ` is the restriction of the Doléans measure of `⟨M⟩` to `{(t, ω) | t ≤ τ ω}`. -/
theorem predQuadVariationMeasure_stoppedProcess (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    predQuadVariationMeasure (stoppedProcess M τ) P 𝓕
      = (predQuadVariationMeasure M P 𝓕).restrict {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} := by
  have h_ind := predQuadVariation_stoppedProcess hM.isLocallySquareIntegrable hM.cadlag
    hM.martingale.stronglyAdapted hτ
  have h_stop := stoppedProcess_predQuadVariation (P := P) (𝓕 := 𝓕) M τ
  have hA := isStronglyPredictable_predQuadVariation (X := M) (P := P) (𝓕 := 𝓕)
  have hA' : StronglyAdapted 𝓕 (stopIndicator τ ⟨M; P, 𝓕⟩ₘ) :=
    stronglyAdapted_stopIndicator hA.stronglyAdapted
      (isRightContinuous_predQuadVariation M P 𝓕) hτ
  have hA'_rc (ω : Ω) : IsRightContinuous (stopIndicator τ ⟨M; P, 𝓕⟩ₘ · ω) :=
    isStable_rightContinuous _ (isRightContinuous_predQuadVariation M P 𝓕) τ hτ ω
  have hA'_mono (ω : Ω) : Monotone (stopIndicator τ ⟨M; P, 𝓕⟩ₘ · ω) :=
    (monotone_predQuadVariation ω).stoppedProcess_indicator _ _
  rw [predQuadVariationMeasure, predQuadVariationMeasure,
    ← doleansMeasureOfMono_stopIndicator (adapted_predQuadVariation M P 𝓕)
      (isRightContinuous_predQuadVariation M P 𝓕) monotone_predQuadVariation hA'.adapted hA'_rc
      hA'_mono hτ.measurable']
  refine doleansMeasureOfMono_congr (adapted_predQuadVariation _ P 𝓕)
    (isRightContinuous_predQuadVariation _ P 𝓕) monotone_predQuadVariation hA'.adapted hA'_rc
    hA'_mono ?_
  rw [← h_stop]
  exact h_ind

/-- The Doléans measure of the predictable quadratic variation of a stopped locally
square-integrable martingale `1_{τ > ⊥} M^τ` is the restriction of the Doléans measure of `⟨M⟩`
to `{(t, ω) | t ≤ τ ω}`. -/
theorem IsLocallySquareIntegrable.predQuadVariationMeasure_stopIndicator
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hτ : IsStoppingTime 𝓕 τ) :
    predQuadVariationMeasure (stopIndicator τ M) P 𝓕
      = (predQuadVariationMeasure M P 𝓕).restrict {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} := by
  have hA := isStronglyPredictable_predQuadVariation (X := M) (P := P) (𝓕 := 𝓕)
  have hA' : StronglyAdapted 𝓕 (stopIndicator τ (predQuadVariation M P 𝓕)) :=
    stronglyAdapted_stopIndicator hA.stronglyAdapted
      (isRightContinuous_predQuadVariation M P 𝓕) hτ
  have hA'_rc (ω : Ω) : IsRightContinuous (stopIndicator τ (predQuadVariation M P 𝓕) · ω) :=
    isStable_rightContinuous _ (isRightContinuous_predQuadVariation M P 𝓕) τ hτ ω
  have hA'_mono (ω : Ω) : Monotone (stopIndicator τ (predQuadVariation M P 𝓕) · ω) :=
    (monotone_predQuadVariation ω).stoppedProcess_indicator _ _
  rw [predQuadVariationMeasure, predQuadVariationMeasure,
    ← doleansMeasureOfMono_stopIndicator (adapted_predQuadVariation M P 𝓕)
      (isRightContinuous_predQuadVariation M P 𝓕) monotone_predQuadVariation hA'.adapted hA'_rc
      hA'_mono hτ.measurable']
  exact doleansMeasureOfMono_congr (adapted_predQuadVariation _ P 𝓕)
    (isRightContinuous_predQuadVariation _ P 𝓕) monotone_predQuadVariation hA'.adapted hA'_rc
    hA'_mono (predQuadVariation_stopIndicator hM hM_cadlag hτ)

/-- The trimmed Doléans measure of `⟨M^τ⟩` is at most the trimmed Doléans measure of `⟨M⟩`. -/
lemma trim_predQuadVariationMeasure_stoppedProcess_le (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    (predQuadVariationMeasure (stoppedProcess M τ) P 𝓕).trim 𝓕.predictable_le_prod
      ≤ (predQuadVariationMeasure M P 𝓕).trim 𝓕.predictable_le_prod := by
  rw [predQuadVariationMeasure_stoppedProcess hM hτ,
    ← restrict_trim _ _ hτ.measurableSet_predictable_setOf_le]
  exact Measure.restrict_le_self

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] in
/-- For a stopping time `τ`, the set `{(t, ω) | τ ω < t}` is predictable. -/
lemma measurableSet_predictable_stoppingTime_lt (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ι × Ω | τ p.2 < (p.1 : WithTop ι)} := by
  have : {p : ι × Ω | τ p.2 < (p.1 : WithTop ι)} = {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2}ᶜ := by
    ext
    simp
  rw [this]
  exact hτ.measurableSet_predictable_setOf_le.compl

/-- The trimmed restriction of the Doléans measure of `⟨M⟩` to `{(t, ω) | τ ω < t}` is at most the
trimmed Doléans measure of `⟨M⟩`. -/
lemma trim_restrict_predQuadVariationMeasure_le (hτ : IsStoppingTime 𝓕 τ) :
    ((predQuadVariationMeasure M P 𝓕).restrict
        {p : ι × Ω | τ p.2 < (p.1 : WithTop ι)}).trim 𝓕.predictable_le_prod
      ≤ (predQuadVariationMeasure M P 𝓕).trim 𝓕.predictable_le_prod := by
  rw [← restrict_trim _ _ (measurableSet_predictable_stoppingTime_lt hτ)]
  exact Measure.restrict_le_self

variable (E) in
/-- The continuous linear map `L2M E M P 𝓕 → L2M E M^τ P 𝓕`: a predictable process which is
square integrable with respect to the Doléans measure of `⟨M⟩` is square integrable with respect
to the Doléans measure of `⟨M^τ⟩ = ⟨M⟩^τ`. -/
noncomputable def L2M.stop [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hM : IsSquareIntegrable M 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    L2M E M P 𝓕 →L[ℝ] L2M E (stoppedProcess M τ) P 𝓕 :=
  Lp.ofMeasureLE (trim_predQuadVariationMeasure_stoppedProcess_le hM hτ)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `L2M.stop` sends the class of a simple process to its class. -/
lemma L2M.stop_toL2Predictable (hM : IsSquareIntegrable M 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    [IsFiniteMeasure (predQuadVariationMeasure M P 𝓕)]
    [IsFiniteMeasure (predQuadVariationMeasure (stoppedProcess M τ) P 𝓕)]
    (V : SimpleProcess E 𝓕) :
    L2M.stop E hM hτ (SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕) V)
      = SimpleProcess.toL2Predictable E 𝓕
          (predQuadVariationMeasure (stoppedProcess M τ) P 𝓕) V := by
  simp only [L2M.stop, SimpleProcess.toL2Predictable, LinearMap.coe_mk, AddHom.coe_mk,
    IsStronglyPredictable.toL2Predictable, Lp.ofMeasureLE_toLp]

end PredQuadVariation

section SubStoppedHilbert

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {M : ι → Ω → F} {τ : Ω → WithTop ι}

/-- The predictable quadratic variation of `M - M^τ` is `⟨M⟩ - ⟨M⟩^τ`, up to
indistinguishability. -/
theorem predQuadVariation_sub_stoppedProcess (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M - stoppedProcess M τ; P, 𝓕⟩ₘ t ω
      = ⟨M; P, 𝓕⟩ₘ t ω - stoppedProcess ⟨M; P, 𝓕⟩ₘ τ t ω := by
  have hMτ : IsSquareIntegrable (stoppedProcess M τ) 𝓕 P := hM.stoppedProcess hτ
  have hA_pred : IsStronglyPredictable 𝓕 (stoppedProcess ⟨M; P, 𝓕⟩ₘ τ) := by
    rw [stoppedProcess_predQuadVariation]
    exact isStable_isStronglyPredictable _ isStronglyPredictable_predQuadVariation τ hτ
  have hA_cadlag (ω : Ω) : IsCadlag (stoppedProcess ⟨M; P, 𝓕⟩ₘ τ · ω) := by
    rw [stoppedProcess_predQuadVariation]
    exact isCadlag_stopIndicator (fun ω ↦ isCadlag_predQuadVariation ω) hτ ω
  have hA_int : HasLocallyIntegrableSup (stoppedProcess ⟨M; P, 𝓕⟩ₘ τ) 𝓕 P := by
    rw [stoppedProcess_predQuadVariation]
    exact isStable_hasLocallyIntegrableSup _ hasLocallyIntegrableSup_predQuadVariation τ hτ
  -- the local martingale property
  set W : ι → Ω → ℝ := fun t ω ↦ ‖M t ω‖ ^ 2 - ⟨M; P, 𝓕⟩ₘ t ω with hW_def
  have hW : Martingale W 𝓕 P := hM.martingale_sq_norm_sub_predQuadVariation
  have hW_cadlag (ω : Ω) : IsCadlag (W · ω) :=
    (hM.cadlag ω).norm_sq.sub (isCadlag_predQuadVariation ω)
  have hWτ : Martingale (stoppedProcess W τ) 𝓕 P :=
    hW.stoppedProcess (fun ω ↦ (hW_cadlag ω).isRightContinuous) hτ
  have hWτ_cadlag (ω : Ω) : IsCadlag (stoppedProcess W τ · ω) :=
    (hMτ.cadlag ω).norm_sq.sub (hA_cadlag ω)
  have hZ := hM.martingale_inner_sub_stoppedProcess hτ
  have hZ_cadlag (ω : Ω) : IsCadlag
      (fun t ↦ ⟪M t ω - stoppedProcess M τ t ω, stoppedProcess M τ t ω⟫) :=
    ((hM.cadlag ω).sub (hMτ.cadlag ω)).continuous_comp₂ (hMτ.cadlag ω) continuous_inner
  have h_mart := ((Martingale.IsLocalMartingale hW hW_cadlag).sub
    (Martingale.IsLocalMartingale hWτ hWτ_cadlag)).sub
    ((Martingale.IsLocalMartingale hZ hZ_cadlag).const_smul 2)
  refine predQuadVariation_eq_of_isLocalMartingale (hM.sub hMτ).isLocallySquareIntegrable
    (fun ω ↦ (hM.cadlag ω).sub (hMτ.cadlag ω)) ?_
    (isStronglyPredictable_predQuadVariation.sub hA_pred)
    (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous.sub (hA_cadlag ω).isRightContinuous)
    (monotone_sub_stoppedProcess fun ω ↦ monotone_predQuadVariation ω)
    (hasLocallyIntegrableSup_predQuadVariation.sub hA_int
      isStronglyPredictable_predQuadVariation.stronglyAdapted
      (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous) hA_pred.stronglyAdapted
      fun ω ↦ (hA_cadlag ω).isRightContinuous)
    (ae_of_all _ fun ω ↦ by simp [stoppedProcess_predQuadVariation, stopIndicator_bot_apply])
  convert h_mart using 1
  ext t ω
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hW_def, stoppedProcess]
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

/-- The Doléans measure of the predictable quadratic variation of `M - M^τ` is the restriction of
the Doléans measure of `⟨M⟩` to `{(t, ω) | τ ω < t}`. -/
theorem predQuadVariationMeasure_sub_stoppedProcess (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    predQuadVariationMeasure (M - stoppedProcess M τ) P 𝓕
      = (predQuadVariationMeasure M P 𝓕).restrict {p : ι × Ω | τ p.2 < (p.1 : WithTop ι)} := by
  have hA_pred : IsStronglyPredictable 𝓕 (stoppedProcess ⟨M; P, 𝓕⟩ₘ τ) := by
    rw [stoppedProcess_predQuadVariation]
    exact isStable_isStronglyPredictable _ isStronglyPredictable_predQuadVariation τ hτ
  have hA_cadlag (ω : Ω) : IsCadlag (stoppedProcess ⟨M; P, 𝓕⟩ₘ τ · ω) := by
    rw [stoppedProcess_predQuadVariation]
    exact isCadlag_stopIndicator (fun ω ↦ isCadlag_predQuadVariation ω) hτ ω
  have hA' : Adapted 𝓕 (⟨M; P, 𝓕⟩ₘ - stoppedProcess ⟨M; P, 𝓕⟩ₘ τ) :=
    (isStronglyPredictable_predQuadVariation.sub hA_pred).stronglyAdapted.adapted
  have hA'_rc (ω : Ω) :
      IsRightContinuous ((⟨M; P, 𝓕⟩ₘ - stoppedProcess ⟨M; P, 𝓕⟩ₘ τ) · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous.sub (hA_cadlag ω).isRightContinuous
  rw [predQuadVariationMeasure, predQuadVariationMeasure,
    ← doleansMeasureOfMono_sub_stoppedProcess (adapted_predQuadVariation M P 𝓕)
      (isRightContinuous_predQuadVariation M P 𝓕) monotone_predQuadVariation hA' hA'_rc
      (monotone_sub_stoppedProcess fun ω ↦ monotone_predQuadVariation ω) hτ.measurable']
  exact doleansMeasureOfMono_congr (adapted_predQuadVariation _ P 𝓕)
    (isRightContinuous_predQuadVariation _ P 𝓕) monotone_predQuadVariation hA' hA'_rc
    (monotone_sub_stoppedProcess fun ω ↦ monotone_predQuadVariation ω)
    (predQuadVariation_sub_stoppedProcess hM hτ)

end SubStoppedHilbert

section Integral

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F} {τ : Ω → WithTop ι}

open scoped SimpleProcess

/-- **Stopping the stochastic integral**: for a square-integrable martingale `M`, a stopping time
`τ` and `V ∈ L2M E M P 𝓕`, the stopped stochastic integral `(V ● M)^τ` is the stochastic integral
of `V` against the stopped martingale `M^τ`. -/
theorem stochasticIntegralL2_stop (hM : IsSquareIntegrable M 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    (V : L2M E M P 𝓕) :
    SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V)
      = stochasticIntegralL2 B (hM.stoppedProcess hτ) (L2M.stop E hM hτ V) := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  have := (hM.stoppedProcess hτ).isFiniteMeasure_predQuadVariationMeasure
  refine (SimpleProcess.denseRange_toL2Predictable (E := E) (𝓕 := 𝓕)
    (ν := predQuadVariationMeasure M P 𝓕)).induction_on V
    (isClosed_eq (SquareIntegrable.stop hτ ∘L stochasticIntegralL2 B hM).continuous
      (stochasticIntegralL2 B (hM.stoppedProcess hτ) ∘L L2M.stop E hM hτ).continuous)
    fun W ↦ ?_
  rw [L2M.stop_toL2Predictable, stochasticIntegralL2_toL2Predictable,
    stochasticIntegralL2_toL2Predictable, SimpleProcess.integralL2ₗ_apply,
    SimpleProcess.integralL2ₗ_apply, SquareIntegrable.stop_mk hτ (W.isSquareIntegrable_integral hM),
    SquareIntegrable.mk_eq_mk, SimpleProcess.stoppedProcess_integral]

/-- **Stopping the stochastic integral**: for a square-integrable martingale `M`, a stopping time
`τ` and `V ∈ L2M E M P 𝓕`, the stopped stochastic integral `(V ● M)^τ` is indistinguishable from
the stochastic integral of `V` against the stopped martingale `M^τ`. -/
theorem stoppedProcess_stochasticIntegralL2 (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (V : L2M E M P 𝓕) :
    stoppedProcess (stochasticIntegralL2 B hM V) τ
      ≡ᵐ[P] stochasticIntegralL2 B (hM.stoppedProcess hτ) (L2M.stop E hM hτ V) := by
  rw [← stochasticIntegralL2_stop]
  exact (SquareIntegrable.coe_stop hτ _).symm

/-- The part of the stochastic integral `V ● M` after a stopping time `τ`,
`V ● M - (V ● M)^τ`, has norm at most `‖B‖` times the norm of `V` in `L²` of the restriction of
the Doléans measure of `⟨M⟩` to `{(t, ω) | τ ω < t}`. -/
theorem norm_stochasticIntegralL2_sub_stop_le (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (V : L2M E M P 𝓕) :
    ‖stochasticIntegralL2 B hM V - SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V)‖
      ≤ ‖B‖ * ‖Lp.ofMeasureLE (trim_restrict_predQuadVariationMeasure_le (M := M) hτ) V‖ := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  have hN : IsSquareIntegrable (M - stoppedProcess M τ) 𝓕 P := hM.sub (hM.stoppedProcess hτ)
  have := hN.isFiniteMeasure_predQuadVariationMeasure
  have hc₁ : Continuous fun V : L2M E M P 𝓕 ↦
      ‖stochasticIntegralL2 B hM V - SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V)‖ :=
    (stochasticIntegralL2 B hM
      - SquareIntegrable.stop hτ ∘L stochasticIntegralL2 B hM).continuous.norm
  have hc₂ : Continuous fun V : L2M E M P 𝓕 ↦
      ‖B‖ * ‖Lp.ofMeasureLE (trim_restrict_predQuadVariationMeasure_le (M := M) hτ) V‖ :=
    continuous_const.mul ((Lp.ofMeasureLE (E := E) (p := 2)
      (trim_restrict_predQuadVariationMeasure_le (M := M) hτ)).continuous.norm)
  refine (SimpleProcess.denseRange_toL2Predictable (E := E) (𝓕 := 𝓕)
    (ν := predQuadVariationMeasure M P 𝓕)).induction_on V (isClosed_le hc₁ hc₂) fun W ↦ ?_
  have h_eq : stochasticIntegralL2 B hM (SimpleProcess.toL2Predictable E 𝓕
        (predQuadVariationMeasure M P 𝓕) W)
      - SquareIntegrable.stop hτ (stochasticIntegralL2 B hM (SimpleProcess.toL2Predictable E 𝓕
        (predQuadVariationMeasure M P 𝓕) W))
      = SimpleProcess.integralL2ₗ B hN W := by
    rw [stochasticIntegralL2_toL2Predictable, SimpleProcess.integralL2ₗ_apply,
      SquareIntegrable.stop_mk hτ (W.isSquareIntegrable_integral hM),
      ← SquareIntegrable.mk_sub, SimpleProcess.integralL2ₗ_apply, SquareIntegrable.mk_eq_mk,
      SimpleProcess.stoppedProcess_integral, ← SimpleProcess.integral_sub_right]
  rw [h_eq]
  refine (SimpleProcess.norm_integralL2ₗ_le hN W).trans_eq ?_
  congr 1
  rw [SimpleProcess.toL2Predictable, LinearMap.coe_mk, AddHom.coe_mk,
    IsStronglyPredictable.norm_toL2Predictable, SimpleProcess.toL2Predictable, LinearMap.coe_mk,
    AddHom.coe_mk, IsStronglyPredictable.toL2Predictable, Lp.ofMeasureLE_toLp, Lp.norm_toLp,
    eLpNorm_trim 𝓕.predictable_le_prod W.isStronglyPredictable,
    predQuadVariationMeasure_sub_stoppedProcess hM hτ]

/-- **Stopping the stochastic integral**: for a square-integrable martingale `M`, a stopping time
`τ` and `V ∈ L2M E M P 𝓕`, the stopped stochastic integral `(V ● M)^τ` is the stochastic integral
`(1_{t ≤ τ} V) ● M` of `V` restricted to the stochastic interval `{(t, ω) | t ≤ τ ω}`. -/
theorem stochasticIntegralL2_indicatorCLM (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (V : L2M E M P 𝓕) :
    SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V)
      = stochasticIntegralL2 B hM
          (Lp.indicatorCLM hτ.measurableSet_predictable_setOf_le V) := by
  set R := {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} with hR_def
  have hR := hτ.measurableSet_predictable_setOf_le
  set μT := (predQuadVariationMeasure M P 𝓕).trim 𝓕.predictable_le_prod with hμT
  set V₁ := Lp.indicatorCLM hR V with hV₁_def
  have hV₁ : V₁ =ᵐ[μT] R.indicator V := Lp.coeFn_indicatorCLM hR V
  -- the part of `V` after `τ` does not contribute to the stopped integral
  have h₂ : L2M.stop E hM hτ (V - V₁) = 0 := by
    have h_le := trim_predQuadVariationMeasure_stoppedProcess_le hM hτ
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have h_mem : ∀ᵐ p ∂((predQuadVariationMeasure (stoppedProcess M τ) P 𝓕).trim
        𝓕.predictable_le_prod), p ∈ R := by
      rw [predQuadVariationMeasure_stoppedProcess hM hτ, ← restrict_trim _ _ hR]
      exact ae_restrict_mem hR
    filter_upwards [Lp.coeFn_ofMeasureLE h_le (V - V₁), ae_mono h_le (Lp.coeFn_sub V V₁),
      ae_mono h_le hV₁, h_mem] with p h₁ h₂ h₃ h₄
    rw [L2M.stop, h₁, h₂, Pi.sub_apply, h₃, Set.indicator_of_mem h₄, sub_self, Pi.zero_apply]
  -- the integral of the part of `V` before `τ` is stopped at `τ`
  have h₁ : SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V₁)
      = stochasticIntegralL2 B hM V₁ := by
    have h := norm_stochasticIntegralL2_sub_stop_le (B := B) hM hτ V₁
    have h_le := trim_restrict_predQuadVariationMeasure_le (M := M) (P := P) hτ
    have h_zero : Lp.ofMeasureLE h_le V₁ = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      have h_mem : ∀ᵐ p ∂(((predQuadVariationMeasure M P 𝓕).restrict
          {p : ι × Ω | τ p.2 < (p.1 : WithTop ι)}).trim 𝓕.predictable_le_prod), p ∉ R := by
        rw [← restrict_trim _ _ (measurableSet_predictable_stoppingTime_lt hτ)]
        filter_upwards [ae_restrict_mem (measurableSet_predictable_stoppingTime_lt hτ)] with p hp
        exact not_le.2 hp
      filter_upwards [Lp.coeFn_ofMeasureLE h_le V₁, ae_mono h_le hV₁, h_mem] with p h₁ h₂ h₃
      rw [h₁, h₂, Set.indicator_of_notMem h₃, Pi.zero_apply]
    rw [h_zero, norm_zero, mul_zero] at h
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
  calc SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V)
      = SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V₁)
        + SquareIntegrable.stop hτ (stochasticIntegralL2 B hM (V - V₁)) := by
        rw [← map_add, ← map_add, add_sub_cancel]
    _ = stochasticIntegralL2 B hM V₁ := by
        rw [h₁, stochasticIntegralL2_stop, h₂, map_zero, add_zero]

/-- **Stopping the stochastic integral**: for a square-integrable martingale `M`, a stopping time
`τ` and `V ∈ L2M E M P 𝓕`, the stopped stochastic integral `(V ● M)^τ` is indistinguishable from
the stochastic integral `(1_{t ≤ τ} V) ● M`. -/
theorem stoppedProcess_stochasticIntegralL2_eq_indicatorCLM (hM : IsSquareIntegrable M 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (V : L2M E M P 𝓕) :
    stoppedProcess (stochasticIntegralL2 B hM V) τ
      ≡ᵐ[P] stochasticIntegralL2 B hM
        (Lp.indicatorCLM hτ.measurableSet_predictable_setOf_le V) := by
  rw [← stochasticIntegralL2_indicatorCLM]
  exact (SquareIntegrable.coe_stop hτ _).symm

end Integral

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ)
    (V : L2M E M P 𝓕) :
    stoppedProcess (stochasticIntegralL2 B hM V) τ
      ≡ᵐ[P] stochasticIntegralL2 B (hM.stoppedProcess hτ) (L2M.stop E hM hτ V) :=
  stoppedProcess_stochasticIntegralL2 hM hτ V

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (V : L2M E M P 𝓕) :
    stoppedProcess (stochasticIntegralL2 B hM V) τ
      ≡ᵐ[P] stochasticIntegralL2 B (hM.stoppedProcess hτ) (L2M.stop E hM hτ V) :=
  stoppedProcess_stochasticIntegralL2 hM hτ V

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ)
    (V : L2M E M P 𝓕) :
    SquareIntegrable.stop hτ (stochasticIntegralL2 B hM V)
      = stochasticIntegralL2 B hM
          (Lp.indicatorCLM hτ.measurableSet_predictable_setOf_le V) :=
  stochasticIntegralL2_indicatorCLM hM hτ V

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (V : L2M E M P 𝓕) :
    stoppedProcess (stochasticIntegralL2 B hM V) τ
      ≡ᵐ[P] stochasticIntegralL2 B hM
        (Lp.indicatorCLM hτ.measurableSet_predictable_setOf_le V) :=
  stoppedProcess_stochasticIntegralL2_eq_indicatorCLM hM hτ V

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M - stoppedProcess M τ; P, 𝓕⟩ₘ t ω
      = ⟨M; P, 𝓕⟩ₘ t ω - stoppedProcess ⟨M; P, 𝓕⟩ₘ τ t ω :=
  predQuadVariation_sub_stoppedProcess hM hτ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨M - stoppedProcess M τ; P, 𝓕⟩ₘ t ω
      = ⟨M; P, 𝓕⟩ₘ t ω - stoppedProcess ⟨M; P, 𝓕⟩ₘ τ t ω :=
  predQuadVariation_sub_stoppedProcess hM hτ

end Examples
