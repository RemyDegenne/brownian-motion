/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.LevyUpward
public import BrownianMotion.GeneralTheory.Foretellable
public import BrownianMotion.GeneralTheory.JumpTimes
public import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# Martingales at predictable times

Let `M` be a càdlàg martingale with values in a Banach space, for a filtration satisfying the usual
conditions, and let `τ` be a predictable time bounded by `t` on `{τ < ∞}`. The left limit `M_{τ-}`
of `M` at `τ` (with the order convention of `Function.jump`) is a version of `E[M_t | 𝓕_{τ-}]` on
`{τ < ∞}`. In other words, a martingale does not jump in conditional mean at predictable times:
`E[ΔM_τ | 𝓕_{τ-}] = 0` on `{τ < ∞}`.

As a consequence, a càdlàg martingale which is predictable has no jumps (up to evanescence). On
`ℕ`, where every path is càdlàg and `ΔM_n = M_n - M_{n-1}`, a predictable martingale is constant.

## Main statements

* `MeasureTheory.Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp`: for a predictable
  time `τ ≤ t`, `M_{τ-} 1_{τ < ∞} = E[M_t 1_{τ < ∞} | 𝓕_{τ-}]` almost surely.
* `MeasureTheory.Martingale.condExp_indicator_stoppedValue_jump`: for a predictable time `τ ≤ t`,
  `E[ΔM_τ 1_{τ < ∞} | 𝓕_{τ-}] = 0` almost surely.
* `MeasureTheory.Martingale.ae_forall_jump_eq_zero`: a predictable càdlàg martingale has almost
  surely no jumps.
* `MeasureTheory.Martingale.ae_forall_eq_of_isStronglyPredictable_nat`: a predictable martingale
  indexed by `ℕ` is almost surely constant.

## Implementation notes

We use an announcing sequence `σ n` of `τ` (`IsPredictableTime.exists_isAnnouncingSequence`), the
optional sampling theorem at the bounded stopping times `min (σ n) t`, Lévy's upward theorem for the
filtration `𝓕_{min (σ n) t}` and the convergence of `M_{σ n}` to `M_{τ-}` along the paths.

The optional sampling theorem is available for indices satisfying `Approximable`, which holds for
every second-countable index with a least element, for example `ℕ` and `ℝ≥0`.

## References

* [M. Métivier, *Semimartingales: a course on stochastic processes*][metivier1982], 13.6 and 13.7
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open Filter Set Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- The value of a process at the restriction of `τ` to `A` (equal to `τ` on `A` and to `⊤`
elsewhere), on the event where it is finite, is the value at `τ` restricted to `A`. -/
lemma indicator_stoppedValue_piecewise_top [Nonempty ι] [Zero E] {τ : Ω → WithTop ι} {A : Set Ω}
    [DecidablePred (· ∈ A)] (X : ι → Ω → E) :
    {ω | A.piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator (stoppedValue X (A.piecewise τ fun _ ↦ ⊤))
      = A.indicator ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) := by
  classical
  ext ω
  by_cases hω : ω ∈ A <;> simp [indicator_apply, hω, stoppedValue]

/-- The indicator of the event where the restriction of `τ` to `A` is finite is the indicator of the
event where `τ` is finite, restricted to `A`. -/
lemma indicator_piecewise_top_ne_top [Zero E] {τ : Ω → WithTop ι} {A : Set Ω}
    [DecidablePred (· ∈ A)] (f : Ω → E) :
    {ω | A.piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤}.indicator f
      = A.indicator ({ω | τ ω ≠ ⊤}.indicator f) := by
  classical
  ext ω
  by_cases hω : ω ∈ A <;> simp [indicator_apply, hω]

/-- The jump of `M` at `τ` is the difference of the value of `M` at `τ` and of the left limit at
`τ`. -/
lemma indicator_stoppedValue_jump_eq_sub [ConditionallyCompleteLinearOrderBot ι]
    [NormedAddCommGroup E] (M : ι → Ω → E) (τ : Ω → WithTop ι) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun s ω ↦ Δ (M · ω) s) τ)
      = {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ)
        - {ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ) := by
  rw [← indicator_sub']
  congr 1
  ext ω
  simp [stoppedValue, leftLimProcess_apply]

section Martingale

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [Approximable 𝓕 P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {M : ι → Ω → E}
  {τ : Ω → WithTop ι} {t : ι}

/-- Auxiliary statement for `Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp`: the
left limit of `M` at a predictable time `τ ≤ t`, on `{τ < ∞}`, is integrable and has the same
integral as `M_t` on `{τ < ∞}`. -/
lemma Martingale.integrable_and_integral_indicator_stoppedValue_leftLimProcess
    (hM : Martingale M 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ)
    (hτt : ∀ ω, τ ω ≠ ⊤ → τ ω ≤ t) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)) P ∧
      ∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ) ω ∂P
        = ∫ ω, {ω | τ ω ≠ ⊤}.indicator (M t) ω ∂P := by
  obtain ⟨σ, hσ⟩ := hτ.exists_isAnnouncingSequence P
  -- the announcing sequence, truncated at `t`
  let ρ : ℕ → Ω → WithTop ι := fun n ω ↦ min (σ n ω) t
  have hρ n : IsStoppingTime 𝓕 (ρ n) := (hσ.isStoppingTime n).min_const t
  have hρ_mono {n m : ℕ} (hnm : n ≤ m) : ρ n ≤ ρ m :=
    fun ω ↦ min_le_min ((hσ.announces ω).monotone hnm) le_rfl
  let 𝒢 : Filtration ℕ mΩ := ⟨fun n ↦ (hρ n).measurableSpace,
    fun _ _ hnm ↦ (hρ _).measurableSpace_mono (hρ _) (hρ_mono hnm),
    fun n ↦ (hρ n).measurableSpace_le⟩
  -- the event `{τ < ∞}` is measurable with respect to `⨆ n, 𝒢 n`
  have hA : MeasurableSet[⨆ n, 𝒢 n] {ω | τ ω ≠ ⊤} := by
    have h_eq : {ω | τ ω ≠ ⊤} = {ω | τ ω ≤ (⊥ : ι)} ∪ ⋂ n, {ω | ρ n ω < t} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, mem_iInter, ρ, min_lt_iff, lt_irrefl, or_false]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_cases h_bot : τ ω ≤ (⊥ : ι)
        · exact .inl h_bot
        · exact .inr fun n ↦ (hσ.announces ω).lt_of_lt
            ((lt_of_not_ge h_bot).trans_le (hτt ω h)) (hτt ω h) n
      · rcases h with h | h
        · exact ne_top_of_le_ne_top WithTop.coe_ne_top h
        · intro h_top
          obtain ⟨n, hn⟩ :=
            (announces_iff.1 (hσ.announces ω)).2.2.2 t (h_top ▸ WithTop.coe_lt_top t)
          exact (not_lt.2 hn) (h n)
    rw [h_eq]
    refine MeasurableSet.union ?_ (.iInter fun n ↦ le_iSup (fun n ↦ 𝒢 n) n _
      ((hρ n).measurableSet_lt' t))
    have h_bot := hτ.isStoppingTime.measurableSet_le ⊥
    exact le_iSup (fun n ↦ 𝒢 n) 0 _ ⟨le_iSup (fun i ↦ 𝓕 i) ⊥ _ h_bot,
      fun i ↦ (𝓕.mono bot_le _ h_bot).inter (hρ 0 i)⟩
  have hA_meas : MeasurableSet {ω | τ ω ≠ ⊤} := iSup_le 𝒢.le _ hA
  -- optional sampling at the truncated times
  have h_os n : stoppedValue M (ρ n) =ᵐ[P] P[M t | 𝒢 n] :=
    hM.stoppedValue_ae_eq_condExp_of_le_const' (fun ω ↦ (hM_cadlag ω).isRightContinuous) (hρ n)
      fun ω ↦ min_le_right _ _
  -- pathwise convergence on `{τ < ∞}` to the left limit at `τ`
  have h_path ω : Tendsto (fun n ↦ {ω | τ ω ≠ ⊤}.indicator (stoppedValue M (ρ n)) ω) atTop
      (𝓝 ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ) ω)) := by
    by_cases hω : τ ω = ⊤
    · simp [hω]
    have hω' : ω ∈ {ω | τ ω ≠ ⊤} := hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hω
    have hρσ n : ρ n ω = σ n ω := min_eq_left (((hσ.announces ω).le n).trans (hτt ω hω))
    have h_ann : Announces (σ · ω) (s : WithTop ι) := hs ▸ hσ.announces ω
    simp only [indicator_of_mem hω', stoppedValue, hρσ, ← hs, leftLimProcess_apply]
    simpa using h_ann.tendsto_sub_jump ((hM_cadlag ω).tendsto_nhdsLT s)
  -- Lévy's upward theorem: the limit is `E[M_t | ⨆ n, 𝒢 n]` on `{τ < ∞}`
  have h_measure₁ : TendstoInMeasure P (fun n ↦ {ω | τ ω ≠ ⊤}.indicator (stoppedValue M (ρ n)))
      atTop ({ω | τ ω ≠ ⊤}.indicator (P[M t | ⨆ n, 𝒢 n])) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_condExp' 𝒢 (M t) (μ := P)) (fun _ ↦ zero_le) fun n ↦ ?_
    calc eLpNorm ({ω | τ ω ≠ ⊤}.indicator (stoppedValue M (ρ n))
          - {ω | τ ω ≠ ⊤}.indicator (P[M t | ⨆ n, 𝒢 n])) 1 P
        = eLpNorm ({ω | τ ω ≠ ⊤}.indicator (stoppedValue M (ρ n) - P[M t | ⨆ n, 𝒢 n])) 1 P := by
          rw [indicator_sub']
      _ ≤ eLpNorm (stoppedValue M (ρ n) - P[M t | ⨆ n, 𝒢 n]) 1 P :=
          eLpNorm_indicator_le _ hA_meas.nullMeasurableSet
      _ = eLpNorm (P[M t | 𝒢 n] - P[M t | ⨆ n, 𝒢 n]) 1 P :=
          eLpNorm_congr_ae ((h_os n).sub (ae_eq_refl _))
  have h_measure₂ : TendstoInMeasure P (fun n ↦ {ω | τ ω ≠ ⊤}.indicator (stoppedValue M (ρ n)))
      atTop ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (integrable_condExp.aestronglyMeasurable.congr
      (h_os n).symm).indicator hA_meas) (ae_of_all _ h_path)
  have h_eq : {ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)
      =ᵐ[P] P[{ω | τ ω ≠ ⊤}.indicator (M t) | ⨆ n, 𝒢 n] :=
    (tendstoInMeasure_ae_unique h_measure₂ h_measure₁).trans
      (condExp_indicator (hM.integrable t) hA).symm
  refine ⟨integrable_condExp.congr h_eq.symm, ?_⟩
  rw [integral_congr_ae h_eq, integral_condExp (iSup_le 𝒢.le)]

/-- **Left limit of a martingale at a predictable time** (Métivier, Theorem 13.6). For a càdlàg
martingale `M` and a predictable time `τ` with `τ ≤ t` on `{τ < ∞}`, the left limit of `M` at `τ` is
a version of `E[M_t | 𝓕_{τ-}]` on `{τ < ∞}`. -/
theorem Martingale.indicator_stoppedValue_leftLimProcess_ae_eq_condExp (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ)
    (hτt : ∀ ω, τ ω ≠ ⊤ → τ ω ≤ t) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)
      =ᵐ[P] P[{ω | τ ω ≠ ⊤}.indicator (M t) | leftMeasurableSpace 𝓕 τ] := by
  classical
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  have h_meas : StronglyMeasurable[leftMeasurableSpace 𝓕 τ]
      ({ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)) :=
    (hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
      hM_cadlag).stronglyMeasurable_indicator_stoppedValue_left
  refine ae_eq_condExp_of_forall_setIntegral_eq hm ((hM.integrable t).indicator
    (hτ.isStoppingTime.measurable' (measurableSet_singleton ⊤).compl)) (fun A _ _ ↦ ?_)
    (fun A hA _ ↦ ?_) h_meas.aestronglyMeasurable
  · exact (hM.integrable_and_integral_indicator_stoppedValue_leftLimProcess hM_cadlag hτ
      hτt).1.integrableOn
  · have hτAt : ∀ ω, A.piecewise τ (fun _ ↦ ⊤) ω ≠ ⊤ → A.piecewise τ (fun _ ↦ ⊤) ω ≤ t := by
      intro ω h
      by_cases hω : ω ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hω] at h ⊢
        exact hτt ω h
      · simp [hω] at h
    have h := (hM.integrable_and_integral_indicator_stoppedValue_leftLimProcess hM_cadlag
      (hτ.piecewise_top hA) hτAt).2
    rwa [indicator_stoppedValue_piecewise_top, indicator_piecewise_top_ne_top,
      integral_indicator (hm _ hA), integral_indicator (hm _ hA)] at h

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- The value of a martingale at a stopping time `τ ≤ t`, on `{τ < ∞}`, is integrable and has the
same integral as `M_t` on every set of `𝓕_τ`. -/
lemma Martingale.setIntegral_indicator_stoppedValue_eq (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hτ : IsStoppingTime 𝓕 τ)
    (hτt : ∀ ω, τ ω ≠ ⊤ → τ ω ≤ t) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ)) P ∧
      ∫ ω in A, {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ) ω ∂P
        = ∫ ω in A, {ω | τ ω ≠ ⊤}.indicator (M t) ω ∂P := by
  have hρ := hτ.min_const t
  have h_os : stoppedValue M (fun ω ↦ min (τ ω) t) =ᵐ[P] P[M t | hρ.measurableSpace] :=
    hM.stoppedValue_ae_eq_condExp_of_le_const' (fun ω ↦ (hM_cadlag ω).isRightContinuous) hρ
      fun ω ↦ min_le_right _ _
  have h_top : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} := by
    simpa [lt_top_iff_ne_top] using hτ.measurableSet_lt_top
  -- on `{τ < ∞}`, the value at `τ` is the value at `min τ t`
  have h_eq : {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ)
      = {ω | τ ω ≠ ⊤}.indicator (stoppedValue M fun ω ↦ min (τ ω) t) := by
    ext ω
    by_cases hω : τ ω = ⊤
    · simp [hω]
    · simp [hω, stoppedValue, min_eq_left (hτt ω hω)]
  have h_set : {ω | τ ω ≠ ⊤} = {ω | τ ω ≤ t} := by
    ext ω
    exact ⟨hτt ω, fun h ↦ ne_top_of_le_ne_top WithTop.coe_ne_top h⟩
  have hB : MeasurableSet[hρ.measurableSpace] (A ∩ {ω | τ ω ≠ ⊤}) := by
    rw [h_set]
    exact hτ.measurableSet_inter_le (isStoppingTime_const 𝓕 t) A hA
  have hB' := hρ.measurableSpace_le _ hB
  have hA_top := hτ.measurableSpace_le _ h_top
  refine ⟨h_eq ▸ (integrable_condExp.congr h_os.symm).indicator hA_top, ?_⟩
  rw [h_eq, setIntegral_indicator hA_top, setIntegral_indicator hA_top,
    setIntegral_congr_ae hB' (h_os.mono fun ω hω _ ↦ hω),
    setIntegral_condExp hρ.measurableSpace_le (hM.integrable t) hB]

/-- **A martingale does not jump in conditional mean at predictable times.** For a càdlàg martingale
`M` and a predictable time `τ` with `τ ≤ t` on `{τ < ∞}`, `E[ΔM_τ 1_{τ < ∞} | 𝓕_{τ-}] = 0`. -/
theorem Martingale.condExp_indicator_stoppedValue_jump (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hτ : IsPredictableTime 𝓕 τ)
    (hτt : ∀ ω, τ ω ≠ ⊤ → τ ω ≤ t) :
    P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun s ω ↦ Δ (M · ω) s) τ) | leftMeasurableSpace 𝓕 τ]
      =ᵐ[P] 0 := by
  have hm := hτ.isStoppingTime.leftMeasurableSpace_le_ambient
  set m := leftMeasurableSpace 𝓕 τ
  have h_jump := indicator_stoppedValue_jump_eq_sub M τ
  have h_left := hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp hM_cadlag hτ hτt
  have h_aux := hM.integrable_and_integral_indicator_stoppedValue_leftLimProcess hM_cadlag hτ hτt
  have h_int := (hM.setIntegral_indicator_stoppedValue_eq hM_cadlag hτ.isStoppingTime hτt
    (MeasurableSet.univ)).1
  -- the conditional expectation of the value at `τ` is the one of `M_t`
  have h_val : P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ) | m]
      =ᵐ[P] P[{ω | τ ω ≠ ⊤}.indicator (M t) | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm ((hM.integrable t).indicator
      (hτ.isStoppingTime.measurable' (measurableSet_singleton ⊤).compl))
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp hm h_int hA]
    exact (hM.setIntegral_indicator_stoppedValue_eq hM_cadlag hτ.isStoppingTime hτt
      (hτ.isStoppingTime.leftMeasurableSpace_le _ hA)).2
  rw [h_jump]
  refine (condExp_sub h_int h_aux.1 m).trans ?_
  have h_self : P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ) | m]
      = {ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ) :=
    condExp_of_stronglyMeasurable hm
      (hM.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
        hM_cadlag).stronglyMeasurable_indicator_stoppedValue_left h_aux.1
  filter_upwards [h_val, h_left] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, h1, h_self, h2]
  exact sub_self _

/-- **A predictable càdlàg martingale has no jumps** (Métivier, Corollary 13.7): almost surely, the
paths of a predictable càdlàg martingale have no jumps. -/
theorem Martingale.ae_forall_jump_eq_zero (hM : Martingale M 𝓕 P)
    (hM_pred : IsStronglyPredictable 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, ∀ s, Δ (M · ω) s = 0 := by
  classical
  obtain ⟨T, hT, -, hT_eq⟩ := exists_isPredictableTime_jumpSet_eq P hM_pred hM_cadlag
  obtain ⟨c, hc⟩ := MeasureTheory.exists_announces (⊤ : WithTop ι)
  have h_jump_pred := hM_pred.isStronglyPredictable_jump fun ω ↦ (hM_cadlag ω).tendsto_nhdsLT
  -- each `T n` is almost surely infinite
  have h_top n : ∀ᵐ ω ∂P, T n ω = ⊤ := by
    have h_k k : ∀ᵐ ω ∂P, ¬ T n ω ≤ c k := by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hc.lt bot_lt_top k).ne
      -- the restriction of `T n` to `{T n ≤ t}`
      set A := {ω | T n ω ≤ t}
      have hA : MeasurableSet[leftMeasurableSpace 𝓕 (T n)] A :=
        measurable_leftMeasurableSpace 𝓕 (T n) measurableSet_Iic
      set τ := A.piecewise (T n) fun _ ↦ ⊤
      have hτ : IsPredictableTime 𝓕 τ := (hT n).piecewise_top hA
      have hτt ω (h : τ ω ≠ ⊤) : τ ω ≤ t := by
        by_cases hω : ω ∈ A
        · simp only [τ, piecewise_eq_of_mem _ _ _ hω]
          exact hω
        · simp [τ, hω] at h
      -- the jump at `τ` is `𝓕_{τ-}`-measurable with zero conditional expectation
      set g := {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun s ω ↦ Δ (M · ω) s) τ)
      have hg_meas : StronglyMeasurable[leftMeasurableSpace 𝓕 τ] g :=
        h_jump_pred.stronglyMeasurable_indicator_stoppedValue_left
      have hg_int : Integrable g P := by
        rw [show g = _ from indicator_stoppedValue_jump_eq_sub M τ]
        exact (hM.setIntegral_indicator_stoppedValue_eq hM_cadlag hτ.isStoppingTime hτt
          MeasurableSet.univ).1.sub
          (hM.integrable_and_integral_indicator_stoppedValue_leftLimProcess hM_cadlag hτ hτt).1
      have hg_zero : g =ᵐ[P] 0 := by
        rw [← condExp_of_stronglyMeasurable hτ.isStoppingTime.leftMeasurableSpace_le_ambient
          hg_meas hg_int]
        exact hM.condExp_indicator_stoppedValue_jump hM_cadlag hτ hτt
      filter_upwards [hg_zero] with ω hω h_le
      -- on `{T n ≤ c k}`, the jump at `T n` is nonzero
      have hωA : ω ∈ A := by simpa [A, ← ht] using h_le
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ht ▸ WithTop.coe_ne_top)
        h_le)
      have h_mem : (s, ω) ∈ {p : ι × Ω | Δ (M · p.2) p.1 ≠ 0} :=
        hT_eq ▸ mem_iUnion.2 ⟨n, (hs : (s : WithTop ι) = T n ω)⟩
      have hτω : τ ω = s := by simp [τ, hωA, hs]
      have : g ω = Δ (M · ω) s := by
        simp [g, hτω, stoppedValue]
      exact h_mem (this ▸ hω)
    filter_upwards [ae_all_iff.2 h_k] with ω hω
    by_contra h_ne
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h_ne
    obtain ⟨k, hk⟩ := (announces_iff.1 hc).2.2.2 s (WithTop.coe_lt_top s)
    exact hω k (hs ▸ hk)
  filter_upwards [ae_all_iff.2 h_top] with ω hω s
  by_contra h_ne
  have h_mem : (s, ω) ∈ ⋃ n, stochGraph (T n) := hT_eq ▸ h_ne
  obtain ⟨n, hn⟩ := mem_iUnion.1 h_mem
  exact WithTop.coe_ne_top ((hn : (s : WithTop ι) = T n ω).trans (hω n))

end Martingale

section Nat

variable {𝓕 : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : ℕ → Ω → E}

/-- A predictable martingale indexed by `ℕ` is almost surely constant. -/
theorem Martingale.ae_forall_eq_of_isStronglyPredictable_nat (hM : Martingale M 𝓕 P)
    (hM_pred : IsStronglyPredictable 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ n, M n ω = M 0 ω := by
  filter_upwards [hM.ae_forall_jump_eq_zero hM_pred fun _ ↦
    continuous_of_discreteTopology.isCadlag] with ω hω n
  induction n with
  | zero => rfl
  | succ n ih =>
    have := hω (n + 1)
    rw [jump_nat, Nat.add_sub_cancel, sub_eq_zero] at this
    rw [this, ih]

end Nat

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

open scoped NNReal

variable {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → E}
    (hM : Martingale M 𝓕 P) {τ : Ω → WithTop ℕ} (hτ : IsPredictableTime 𝓕 τ) {t : ℕ}
    (hτt : ∀ ω, τ ω ≠ ⊤ → τ ω ≤ t) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)
      =ᵐ[P] P[{ω | τ ω ≠ ⊤}.indicator (M t) | leftMeasurableSpace 𝓕 τ] :=
  hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp
    (fun _ ↦ continuous_of_discreteTopology.isCadlag) hτ hτt

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → E}
    (hM : Martingale M 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsPredictableTime 𝓕 τ) {t : ℝ≥0} (hτt : ∀ ω, τ ω ≠ ⊤ → τ ω ≤ t) :
    {ω | τ ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess M) τ)
      =ᵐ[P] P[{ω | τ ω ≠ ⊤}.indicator (M t) | leftMeasurableSpace 𝓕 τ] :=
  hM.indicator_stoppedValue_leftLimProcess_ae_eq_condExp hM_cadlag hτ hτt

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → E}
    (hM : Martingale M 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsPredictableTime 𝓕 τ) {t : ℝ≥0} (hτt : ∀ ω, τ ω ≠ ⊤ → τ ω ≤ t) :
    P[{ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun s ω ↦ Δ (M · ω) s) τ) | leftMeasurableSpace 𝓕 τ]
      =ᵐ[P] 0 :=
  hM.condExp_indicator_stoppedValue_jump hM_cadlag hτ hτt

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → E}
    (hM : Martingale M 𝓕 P) (hM_pred : IsStronglyPredictable 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ n, M n ω = M 0 ω :=
  hM.ae_forall_eq_of_isStronglyPredictable_nat hM_pred

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → E}
    (hM : Martingale M 𝓕 P) (hM_pred : IsStronglyPredictable 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    ∀ᵐ ω ∂P, ∀ s, Δ (M · ω) s = 0 :=
  hM.ae_forall_jump_eq_zero hM_pred hM_cadlag

end Examples

end MeasureTheory
