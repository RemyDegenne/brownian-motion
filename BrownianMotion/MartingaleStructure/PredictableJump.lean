/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.GeneralTheory.MartingalePredictable
public import BrownianMotion.GeneralTheory.OptionalCadlag
public import BrownianMotion.MartingaleStructure.Orthogonality

/-! # Martingales with a single jump at a predictable time

For a random time `S` and a random variable `ξ`, `singleJump S ξ` is the process `ξ 1_{[[S, ∞[[}`,
equal to `0` strictly before `S` and to `ξ` from `S` on. If `S` is a predictable time, `ξ` is
`𝓕_S`-measurable and square-integrable, and `E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`, then `singleJump S ξ` is
a square-integrable martingale. This applies to the jump `ΔM_S` of a square-integrable martingale
`M` at a predictable time `S`: a martingale does not jump in conditional mean at predictable times.

For a square-integrable martingale `L` and such a single-jump martingale `V = ξ 1_{[[S, ∞[[}`, the
inner product of `L` and `V` in the Hilbert space of square-integrable martingales is
`E⟪ΔL_S, ξ⟫` (on `{S < ∞}`). In particular, `L` and `V` are strongly orthogonal if `L` does not jump
at `S`.

The predictable quadratic variation jumps at a predictable time `S` by
`Δ⟨M⟩_S = E[‖ΔM_S‖² | 𝓕_{S-}]`. Consequently, if `M` does not jump at predictable times, then
`⟨M⟩` has no jumps.

## Main definitions

* `ProbabilityTheory.singleJump S ξ`: the process `ξ 1_{[[S, ∞[[}`.
* `ProbabilityTheory.jumpAt X τ`: the jump `ΔX_τ 1_{τ < ∞}` of `X` at the random time `τ`.

## Main statements

* `ProbabilityTheory.isSquareIntegrable_singleJump`: `ξ 1_{[[S, ∞[[}` is a square-integrable
  martingale.
* `MeasureTheory.Martingale.condExp_jumpAt_eq_zero`: a martingale with integrable supremum does not
  jump in conditional mean at predictable times (without boundedness assumption on the predictable
  time).
* `ProbabilityTheory.IsSquareIntegrable.integral_inner_limitProcess_singleJump`:
  `E⟪L_∞, V_∞⟫ = E⟪ΔL_S, ξ⟫` for `V = ξ 1_{[[S, ∞[[}`.
* `ProbabilityTheory.IsSquareIntegrable.isStronglyOrthogonal_singleJump`: `L` and `V` are strongly
  orthogonal if `L` does not jump at `S`.
* `ProbabilityTheory.IsSquareIntegrable.setIntegral_jumpAt_predQuadVariation`:
  `Δ⟨M⟩_S = E[‖ΔM_S‖² | 𝓕_{S-}]` at a predictable time `S`.
* `ProbabilityTheory.IsSquareIntegrable.ae_jump_predQuadVariation_eq_zero`: `⟨M⟩` has no jumps if
  `M` does not jump at predictable times.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 13.6, 16.2 and 19.3-19.5.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §3.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ### Jumps of uniform limits -/

section JumpBounds

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] [TopologicalSpace T] [OrderTopology T]
  [NormedAddCommGroup E] {f : T → E} {t : T}

end JumpBounds

/-! ### The process `ξ 1_{[[S, ∞[[}` -/

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] {S : Ω → WithTop ι} {ξ : Ω → E} {t : ι} {ω : Ω}

/-- The process `ξ 1_{[[S, ∞[[}`, equal to `0` strictly before the random time `S` and to `ξ` from
`S` on. -/
noncomputable def singleJump (S : Ω → WithTop ι) (ξ : Ω → E) : ι → Ω → E :=
  fun t ↦ {ω | S ω ≤ t}.indicator ξ

lemma singleJump_apply (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) (ω : Ω) :
    singleJump S ξ t ω = if S ω ≤ t then ξ ω else 0 := by
  simp [singleJump, indicator_apply]

lemma singleJump_of_le (h : S ω ≤ t) : singleJump S ξ t ω = ξ ω := by
  simp [singleJump_apply, h]

lemma singleJump_of_lt (h : t < S ω) : singleJump S ξ t ω = 0 := by
  simp [singleJump_apply, not_le.2 h]

lemma singleJump_of_eq_top (h : S ω = ⊤) : singleJump S ξ t ω = 0 :=
  singleJump_of_lt (h ▸ WithTop.coe_lt_top t)

lemma norm_singleJump_le (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) (ω : Ω) :
    ‖singleJump S ξ t ω‖ ≤ ‖ξ ω‖ := by
  rw [singleJump_apply]
  split_ifs <;> simp

lemma singleJump_add (S : Ω → WithTop ι) (ξ ξ' : Ω → E) :
    singleJump S (ξ + ξ') = singleJump S ξ + singleJump S ξ' := by
  ext t ω
  simp only [singleJump_apply, Pi.add_apply]
  split_ifs <;> simp

lemma singleJump_sub (S : Ω → WithTop ι) (ξ ξ' : Ω → E) :
    singleJump S (ξ - ξ') = singleJump S ξ - singleJump S ξ' := by
  ext t ω
  simp only [singleJump_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- The jump `ΔX_τ 1_{τ < ∞}` of a process `X` at a random time `τ`, with the convention that it is
`0` on `{τ = ∞}`. The jumps are taken with the order convention of `Function.jump`. -/
noncomputable def jumpAt (X : ι → Ω → E) (τ : Ω → WithTop ι) : Ω → E :=
  {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun t ω ↦ Δ (X · ω) t) τ)

lemma jumpAt_def (X : ι → Ω → E) (τ : Ω → WithTop ι) :
    jumpAt X τ = {ω | τ ω ≠ ⊤}.indicator (stoppedValue (fun t ω ↦ Δ (X · ω) t) τ) := rfl

@[simp]
lemma jumpAt_of_eq_top {X : ι → Ω → E} {τ : Ω → WithTop ι} (h : τ ω = ⊤) : jumpAt X τ ω = 0 := by
  simp [jumpAt, h]

lemma jumpAt_of_eq_coe {X : ι → Ω → E} {τ : Ω → WithTop ι} (h : τ ω = t) :
    jumpAt X τ ω = Δ (X · ω) t := by
  simp [jumpAt, h, stoppedValue]

variable [TopologicalSpace ι] [OrderTopology ι]

/-- The left limit of the path of `ξ 1_{[[S, ∞[[}` at `t` is `ξ` if `S < t` and `0` otherwise. -/
lemma tendsto_singleJump_nhdsLT (S : Ω → WithTop ι) (ξ : Ω → E) (t : ι) (ω : Ω) :
    Tendsto (singleJump S ξ · ω) (𝓝[<] t) (𝓝 (if S ω < t then ξ ω else 0)) := by
  split_ifs with h
  · cases hS : S ω with
    | top => simp [hS] at h
    | coe s =>
      rw [hS, WithTop.coe_lt_coe] at h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h] with r hr
      exact (singleJump_of_le (hS ▸ WithTop.coe_le_coe.2 hr.1.le)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (singleJump_of_lt ((WithTop.coe_lt_coe.2 hr).trans_le (not_lt.1 h))).symm

/-- The paths of `ξ 1_{[[S, ∞[[}` are càdlàg. -/
lemma isCadlag_singleJump (S : Ω → WithTop ι) (ξ : Ω → E) (ω : Ω) :
    IsCadlag (singleJump S ξ · ω) where
  isRightContinuous t := by
    by_cases h : S ω ≤ t
    · refine continuousWithinAt_const.congr (fun r hr ↦ ?_) (singleJump_of_le h)
      exact singleJump_of_le (h.trans (WithTop.coe_le_coe.2 (le_of_lt hr)))
    · rw [not_le] at h
      refine (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq ?_
        (singleJump_of_lt h)
      cases hS : S ω with
      | top => exact Eventually.of_forall fun r ↦ singleJump_of_eq_top hS
      | coe s =>
        rw [hS, WithTop.coe_lt_coe] at h
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with r hr
        exact singleJump_of_lt (hS ▸ WithTop.coe_lt_coe.2 hr)
  tendsto_nhdsLT t := ⟨_, tendsto_singleJump_nhdsLT S ξ t ω⟩

/-- The jump of `ξ 1_{[[S, ∞[[}` at `t ≠ ⊥` is `ξ` if `S = t` and `0` otherwise. -/
lemma jump_singleJump (S : Ω → WithTop ι) (ξ : Ω → E) {t : ι} (ht : t ≠ ⊥) (ω : Ω) :
    Δ (singleJump S ξ · ω) t = if S ω = t then ξ ω else 0 := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs]
    by_cases h : S ω = t
    · rw [singleJump_of_le h.le, singleJump_of_lt (h ▸ WithTop.coe_lt_coe.2 hs.lt)]
      simp [h]
    · simp only [h, ite_false]
      by_cases hle : S ω ≤ s
      · rw [singleJump_of_le (hle.trans (WithTop.coe_le_coe.2 hs.le)), singleJump_of_le hle,
          sub_self]
      · rw [not_le] at hle
        have hlt : (t : WithTop ι) < S ω := by
          cases hS : S ω with
          | top => exact WithTop.coe_lt_top t
          | coe u =>
            rw [hS, WithTop.coe_lt_coe] at hle
            rw [hS] at h
            rw [WithTop.coe_lt_coe]
            refine lt_of_le_of_ne ?_ fun h' ↦ h (by rw [h'])
            exact not_lt.1 fun hut ↦ hs.2 hle hut
        rw [singleJump_of_lt hlt, singleJump_of_lt hle, sub_self]
  push Not at h_cov
  have hne : (𝓝[<] t).NeBot := by
    rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
    · exact absurd hb.eq_bot ht
    · exact hne
  rw [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto (tendsto_singleJump_nhdsLT S ξ t ω)]
  by_cases h : S ω = t
  · simp [h, singleJump_of_le h.le]
  · by_cases hlt : S ω < t
    · simp [h, hlt, singleJump_of_le hlt.le]
    · have : (t : WithTop ι) < S ω := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h)
      simp [h, hlt, singleJump_of_lt this]

section Martingale

variable [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {P : Measure Ω}

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
-- TODO: move to `Mathlib/Probability/Process/Stopping.lean`
/-- For a stopping time `S` and an `𝓕_S`-measurable `ξ`, `1_{S ≤ t} ξ` is `𝓕_t`-measurable. -/
lemma _root_.MeasureTheory.IsStoppingTime.stronglyMeasurable_indicator_le (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ) (t : ι) :
    StronglyMeasurable[𝓕 t] ({ω | S ω ≤ t}.indicator ξ) := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun U hU ↦ ?_, ?_⟩
  · have hA : MeasurableSet[hS.measurableSpace] (ξ ⁻¹' U) := hξ.measurable hU
    rw [indicator_preimage]
    refine (((hS.measurableSet _).1 hA).2 t).union ?_
    by_cases h0 : (0 : E) ∈ U
    · have : (0 : Ω → E) ⁻¹' U = univ := eq_univ_of_forall fun _ ↦ h0
      rw [this, ← compl_eq_univ_sdiff]
      exact (hS.measurableSet_le t).compl
    · have : (0 : Ω → E) ⁻¹' U = ∅ := eq_empty_of_forall_notMem fun _ ↦ h0
      rw [this, empty_sdiff]
      exact @MeasurableSet.empty _ (𝓕 t)
  · refine ((hξ.isSeparable_range).union (finite_singleton (0 : E)).isSeparable).mono ?_
    rintro - ⟨ω, rfl⟩
    by_cases hω : S ω ≤ t
    · exact .inl ⟨ω, by simp [hω]⟩
    · exact .inr (by simp [hω])

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- For a stopping time `S` and an `𝓕_S`-measurable `ξ`, the process `ξ 1_{[[S, ∞[[}` is
adapted. -/
lemma stronglyAdapted_singleJump (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ) :
    StronglyAdapted 𝓕 (singleJump S ξ) :=
  fun t ↦ hS.stronglyMeasurable_indicator_le hξ t

variable [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]

/-- **A single jump at a stopping time with zero conditional mean is a martingale.** For a
stopping time `S` and an integrable `𝓕_S`-measurable `ξ` with `E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`, the
process `ξ 1_{[[S, ∞[[}` is a martingale. -/
theorem martingale_singleJump (hS : IsStoppingTime 𝓕 S)
    (hξ_meas : StronglyMeasurable[hS.measurableSpace] ξ) (hξ_int : Integrable ξ P)
    (hξ : ∀ B, MeasurableSet[leftMeasurableSpace 𝓕 S] B →
      ∫ ω in B, {ω | S ω ≠ ⊤}.indicator ξ ω ∂P = 0) :
    Martingale (singleJump S ξ) 𝓕 P := by
  have hS_meas : Measurable S := hS.measurable'
  have h_int (u : ι) : Integrable (singleJump S ξ u) P :=
    hξ_int.indicator (hS_meas measurableSet_Iic)
  refine ⟨stronglyAdapted_singleJump hS hξ_meas, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (h_int t)
    (fun A _ _ ↦ (h_int s).integrableOn) (fun A hA _ ↦ ?_)
    (stronglyAdapted_singleJump hS hξ_meas s).aestronglyMeasurable).symm
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  set B' := {ω | (s : WithTop ι) < S ω ∧ S ω ≤ t} with hB'_def
  have hB' : MeasurableSet B' :=
    (hS_meas measurableSet_Ioi).inter (hS_meas measurableSet_Iic)
  have h_eq : singleJump S ξ t = singleJump S ξ s + B'.indicator ξ := by
    ext ω
    simp only [singleJump_apply, Pi.add_apply, indicator_apply, hB'_def, mem_ofPred_eq]
    by_cases h1 : S ω ≤ s
    · simp [h1, h1.trans (WithTop.coe_le_coe.2 hst), not_lt.2 h1]
    · by_cases h2 : S ω ≤ t
      · simp [h1, h2, lt_of_not_ge h1]
      · simp [h1, h2]
  have hB : MeasurableSet[leftMeasurableSpace 𝓕 S] (A ∩ B') := by
    have : A ∩ B' = (A ∩ {ω | (s : WithTop ι) < S ω}) ∩ {ω | S ω ≤ t} := by
      ext ω
      simp [hB'_def, and_assoc]
    rw [this]
    exact (measurableSet_leftMeasurableSpace_inter_lt_const hA).inter
      (measurable_leftMeasurableSpace 𝓕 S measurableSet_Iic)
  have h0 : ∫ ω in A, B'.indicator ξ ω ∂P = 0 := by
    rw [setIntegral_indicator hB', ← hξ _ hB]
    refine setIntegral_congr_fun (hA'.inter hB') fun ω hω ↦ ?_
    have : S ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hω.2.2
    simp [this]
  rw [h_eq]
  simp only [Pi.add_apply]
  rw [integral_add (h_int s).integrableOn (hξ_int.indicator hB').integrableOn, h0, add_zero]

omit [CompleteSpace E] [SecondCountableTopology ι] [IsFiniteMeasure P] [NormedSpace ℝ E]
  [TopologicalSpace ι] [OrderTopology ι] in
/-- The process `ξ 1_{[[S, ∞[[}` converges to `ξ 1_{S < ∞}` along the paths. -/
lemma tendsto_singleJump_atTop (S : Ω → WithTop ι) (ξ : Ω → E) (ω : Ω) :
    Tendsto (singleJump S ξ · ω) atTop (𝓝 ({ω | S ω ≠ ⊤}.indicator ξ ω)) := by
  cases hS : S ω with
  | top => simp [singleJump_of_eq_top hS, hS]
  | coe s =>
    have : S ω ≠ ⊤ := hS ▸ WithTop.coe_ne_top
    simp only [indicator_of_mem (show ω ∈ {ω | S ω ≠ ⊤} from this)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (singleJump_of_le (hS ▸ WithTop.coe_le_coe.2 ht)).symm

/-- **A single jump at a stopping time with zero conditional mean is a square-integrable
martingale** (Métivier, 16.2). For a stopping time `S` and a square-integrable `𝓕_S`-measurable `ξ`
with `E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`, the process `ξ 1_{[[S, ∞[[}` is a square-integrable
martingale. -/
theorem isSquareIntegrable_singleJump (hS : IsStoppingTime 𝓕 S)
    (hξ_meas : StronglyMeasurable[hS.measurableSpace] ξ) (hξ_int : MemLp ξ 2 P)
    (hξ : ∀ B, MeasurableSet[leftMeasurableSpace 𝓕 S] B →
      ∫ ω in B, {ω | S ω ≠ ⊤}.indicator ξ ω ∂P = 0) :
    IsSquareIntegrable (singleJump S ξ) 𝓕 P where
  martingale := martingale_singleJump hS hξ_meas (hξ_int.integrable one_le_two) hξ
  cadlag := isCadlag_singleJump S ξ
  bounded := (iSup_le fun t ↦ eLpNorm_mono
    ((stronglyAdapted_singleJump hS hξ_meas t).mono (𝓕.le t)).aestronglyMeasurable
    fun ω ↦ norm_singleJump_le S ξ t ω).trans_lt hξ_int.eLpNorm_lt_top

end Martingale

end ProbabilityTheory

/-! ### Martingales do not jump in conditional mean at predictable times -/

namespace MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} [NormedAddCommGroup E] {M : ι → Ω → E}
  {S : Ω → WithTop ι}

-- TODO: move to `BrownianMotion/GeneralTheory/OptionalCadlag.lean`
/-- The jump process of a càdlàg adapted process is optional, for a filtration satisfying the
usual conditions. -/
lemma StronglyAdapted.isStronglyOptional_jump (P : Measure Ω) [SFinite P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hM : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsStronglyOptional 𝓕 (fun t ω ↦ Δ (M · ω) t) := by
  have h := (hM.isStronglyOptional_of_isCadlag P hM_cadlag).sub
    (hM.isStronglyPredictable_leftLimProcess_of_isCadlag hM_cadlag).isStronglyOptional
  have h_eq : uncurry (fun t ω ↦ Δ (M · ω) t) = uncurry M - uncurry (leftLimProcess M) := by
    ext ⟨t, ω⟩
    simp [leftLimProcess_apply]
  rw [IsStronglyOptional, h_eq]
  exact h

/-- The jump of a càdlàg adapted process at a stopping time `S`, on `{S < ∞}`, is
`𝓕_S`-measurable. -/
lemma StronglyAdapted.stronglyMeasurable_jumpAt (P : Measure Ω) [SFinite P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hM : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hS : IsStoppingTime 𝓕 S) :
    StronglyMeasurable[hS.measurableSpace]
      (jumpAt M S) :=
  (hM.isStronglyOptional_jump P hM_cadlag).stronglyMeasurable_indicator_stoppedValue hS

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- The jump of a càdlàg path at a random time is bounded by twice the supremum of the norm of the
path. -/
lemma enorm_jumpAt_le (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (S : Ω → WithTop ι) (ω : Ω) :
    ‖jumpAt M S ω‖ₑ ≤ 2 * ⨆ t, ‖M t ω‖ₑ := by
  by_cases hω : S ω = ⊤
  · simp [hω]
  · rw [jumpAt_def, indicator_of_mem (show ω ∈ {ω | S ω ≠ ⊤} from hω)]
    exact (eNorm_jump_le ((hM_cadlag ω).tendsto_nhdsLT _)).trans
      (mul_le_mul_right (iSup₂_le fun s _ ↦ le_iSup (fun s ↦ ‖M s ω‖ₑ) s) 2)

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] [NormedSpace ℝ E]
  [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The jump of a càdlàg adapted process with integrable supremum at a stopping time is
integrable. -/
lemma StronglyAdapted.integrable_jumpAt (hM : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_sup : ∫⁻ ω, ⨆ t, ‖M t ω‖ₑ ∂P < ∞)
    (hS : IsStoppingTime 𝓕 S) :
    Integrable (jumpAt M S) P := by
  refine ⟨((hM.stronglyMeasurable_jumpAt P hM_cadlag hS).mono
    hS.measurableSpace_le).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun ω ↦ enorm_jumpAt_le hM_cadlag S ω).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  exact ENNReal.mul_lt_top (by simp) hM_sup

variable [Approximable 𝓕 P]

/-- **A martingale does not jump in mean at predictable times.** For a càdlàg martingale `M` with
integrable supremum and a predictable time `S`, `E[1_B ΔM_S 1_{S < ∞}] = 0` for every
`B ∈ 𝓕_{S-}`. Unlike `Martingale.condExp_indicator_stoppedValue_jump`, the predictable time need
not be bounded. -/
theorem Martingale.setIntegral_jumpAt_eq_zero (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_sup : ∫⁻ ω, ⨆ t, ‖M t ω‖ₑ ∂P < ∞)
    (hS : IsPredictableTime 𝓕 S) {B : Set Ω} (hB : MeasurableSet[leftMeasurableSpace 𝓕 S] B) :
    ∫ ω in B, jumpAt M S ω ∂P = 0 := by
  classical
  set f := jumpAt M S with hf_def
  have hf_int : Integrable f P :=
    hM.stronglyAdapted.integrable_jumpAt hM_cadlag hM_sup hS.isStoppingTime
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  have hB' : MeasurableSet B := hm _ hB
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hA (k : ℕ) : MeasurableSet[leftMeasurableSpace 𝓕 S] {ω | S ω ≤ u k} :=
    measurable_leftMeasurableSpace 𝓕 S measurableSet_Iic
  have h_k (k : ℕ) : ∫ ω in B, {ω | S ω ≤ u k}.indicator f ω ∂P = 0 := by
    set Sk := {ω | S ω ≤ u k}.piecewise S fun _ ↦ ⊤ with hSk_def
    have hSk : IsPredictableTime 𝓕 Sk := hS.piecewise_top (hA k)
    have hSk_le (ω : Ω) (h : Sk ω ≠ ⊤) : Sk ω ≤ u k := by
      by_cases hω : S ω ≤ u k
      · simp [hSk_def, hω]
      · simp [hSk_def, hω] at h
    have h_cond := hM.condExp_indicator_stoppedValue_jump hM_cadlag hSk hSk_le
    rw [hSk_def, indicator_stoppedValue_piecewise_top] at h_cond
    have hBk : MeasurableSet[leftMeasurableSpace 𝓕 Sk] (B ∩ {ω | S ω ≤ u k}) := by
      have h := measurableSet_leftMeasurableSpace_snd_stochGraph_inter (τ := Sk)
        (hS.measurableSet_predictable_stochIco_inter hB)
      convert h using 1
      rw [snd_image_stochGraph_inter]
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_stochIco, mem_prod, mem_univ, true_and]
      by_cases hω : S ω ≤ u k
      · have hSk_eq : Sk ω = S ω := by simp [hSk_def, hω]
        rw [hSk_eq]
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
        constructor
        · rintro ⟨hB, -⟩
          exact ⟨t, ht.symm, ⟨ht ▸ le_rfl, WithTop.coe_lt_top t⟩, hB⟩
        · rintro ⟨_, _, _, hB⟩
          exact ⟨hB, hω⟩
      · have hSk_eq : Sk ω = ⊤ := by simp [hSk_def, hω]
        simp [hSk_eq, hω]
    have hAk : MeasurableSet {ω | S ω ≤ u k} := hm _ (hA k)
    have h1 : ∫ ω in B, {ω | S ω ≤ u k}.indicator f ω ∂P
        = ∫ ω in B ∩ {ω | S ω ≤ u k}, {ω | S ω ≤ u k}.indicator f ω ∂P := by
      rw [setIntegral_indicator hAk, setIntegral_indicator hAk, inter_assoc, inter_self]
    rw [h1, ← setIntegral_condExp hSk.isStoppingTime.leftMeasurableSpace_le_ambient
      (hf_int.indicator hAk) hBk]
    refine (setIntegral_congr_ae (g := fun _ ↦ (0 : E)) (hB'.inter hAk) ?_).trans (by simp)
    filter_upwards [h_cond] with ω hω _
    simpa [hf_def, jumpAt_def] using hω
  have h_lim : Tendsto (fun k ↦ ∫ ω in B, {ω | S ω ≤ u k}.indicator f ω ∂P) atTop
      (𝓝 (∫ ω in B, f ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
      (fun k ↦ (hf_int.indicator (hm _ (hA k))).aestronglyMeasurable.restrict)
      hf_int.norm.restrict (fun k ↦ ae_of_all _ fun ω ↦ norm_indicator_le_norm_self _ _)
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : S ω = ⊤
    · have : f ω = 0 := by simp [hf_def, hω]
      simp [indicator_apply, this]
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually_ge_atTop s] with k hk
      rw [indicator_of_mem]
      simpa [← hs] using hk
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (h_k k).symm) h_lim |>.symm

/-- **A martingale does not jump in conditional mean at predictable times.** For a càdlàg
martingale `M` with integrable supremum and a predictable time `S`,
`E[ΔM_S 1_{S < ∞} | 𝓕_{S-}] = 0`. Unlike `Martingale.condExp_indicator_stoppedValue_jump`, the
predictable time need not be bounded. -/
theorem Martingale.condExp_jumpAt_eq_zero (hM : Martingale M 𝓕 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_sup : ∫⁻ ω, ⨆ t, ‖M t ω‖ₑ ∂P < ∞)
    (hS : IsPredictableTime 𝓕 S) :
    P[jumpAt M S | leftMeasurableSpace 𝓕 S]
      =ᵐ[P] 0 :=
  (ae_eq_condExp_of_forall_setIntegral_eq hS.isStoppingTime.leftMeasurableSpace_le_ambient
    (hM.stronglyAdapted.integrable_jumpAt hM_cadlag hM_sup hS.isStoppingTime)
    (fun _ _ _ ↦ integrableOn_zero) (fun _ hB _ ↦ by
      rw [hM.setIntegral_jumpAt_eq_zero hM_cadlag hM_sup hS hB]
      simp) aestronglyMeasurable_zero).symm

end MeasureTheory

/-! ### Single jumps and square-integrable martingales -/

namespace ProbabilityTheory

section Jump

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E] {X : ι → Ω → E}

-- TODO: move to `BrownianMotion/StochasticIntegral/ContinuousSquareIntegrable.lean`
/-- The jump of a stopped process at `t` is the jump of the process if `t ≤ τ`, and `0`
otherwise. -/
lemma jump_stoppedProcess (X : ι → Ω → E) (τ : Ω → WithTop ι) (ω : Ω) (t : ι) :
    Δ (stoppedProcess X τ · ω) t = if (t : WithTop ι) ≤ τ ω then Δ (X · ω) t else 0 := by
  cases hτ : τ ω with
  | top =>
    rw [show (stoppedProcess X τ · ω) = (X · ω) from funext fun s ↦ by simp [stoppedProcess, hτ]]
    simp
  | coe a =>
    rw [show (stoppedProcess X τ · ω) = fun s ↦ X (min a s) ω from funext fun s ↦ by
        simp only [stoppedProcess, hτ, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe,
          min_comm],
      jump_comp_min (f := fun s ↦ X s ω) a]
    simp only [WithTop.coe_le_coe]

end Jump

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} {L : ι → Ω → F} {S : Ω → WithTop ι} {ξ : Ω → F}

namespace IsSquareIntegrable

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The supremum of the norm of a square-integrable martingale has finite integral. -/
lemma lintegral_iSup_lt_top (hL : IsSquareIntegrable L 𝓕 P) :
    ∫⁻ ω, ⨆ t, ‖L t ω‖ₑ ∂P < ∞ := by
  have h2 := hL.lintegral_iSup_sq_lt_top
  calc ∫⁻ ω, ⨆ t, ‖L t ω‖ₑ ∂P ≤ ∫⁻ ω, (1 + (⨆ t, ‖L t ω‖ₑ) ^ (2 : ℝ)) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.rpow_two]
        rcases le_total (⨆ t, ‖L t ω‖ₑ) 1 with h | h
        · exact h.trans le_self_add
        · exact (le_mul_of_one_le_right' h).trans (by rw [← sq]; exact le_add_self)
    _ = P univ + ∫⁻ ω, (⨆ t, ‖L t ω‖ₑ) ^ (2 : ℝ) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨measure_lt_top P univ, h2⟩

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- A random variable whose norm is bounded by a constant times the supremum of the norm of a
square-integrable martingale is square-integrable. -/
lemma memLp_two_of_enorm_le (hL : IsSquareIntegrable L 𝓕 P) {G : Type*} [NormedAddCommGroup G]
    {g : Ω → G} (hg : AEStronglyMeasurable g P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ ω, ‖g ω‖ₑ ≤ C * ⨆ t, ‖L t ω‖ₑ) :
    MemLp g 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hg]
  refine ⟨hg.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ ω, ‖‖g ω‖ ^ 2‖ₑ ∂P ≤ ∫⁻ ω, C ^ 2 * (⨆ t, ‖L t ω‖ₑ) ^ (2 : ℝ) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [eNorm_pow, eNorm_norm, ENNReal.rpow_two, ← mul_pow]
        exact pow_le_pow_left' (h ω) 2
    _ = C ^ 2 * ∫⁻ ω, (⨆ t, ‖L t ω‖ₑ) ^ (2 : ℝ) ∂P := lintegral_const_mul' _ _ (by simp [hC])
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hC.lt_top) hL.lintegral_iSup_sq_lt_top

end IsSquareIntegrable

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

/-- For a square-integrable martingale `M` and a predictable time `S`, the jump `ΔM_S 1_{S < ∞}`
has zero mean on every set of `𝓕_{S-}`. -/
lemma IsSquareIntegrable.setIntegral_jumpAt_eq_zero
    (hL : IsSquareIntegrable L 𝓕 P) (hS : IsPredictableTime 𝓕 S) {B : Set Ω}
    (hB : MeasurableSet[leftMeasurableSpace 𝓕 S] B) :
    ∫ ω in B, jumpAt L S ω ∂P = 0 :=
  hL.martingale.setIntegral_jumpAt_eq_zero hL.cadlag
    hL.lintegral_iSup_lt_top hS hB

omit [Approximable 𝓕 P] in
/-- The jump `ΔM_S 1_{S < ∞}` of a square-integrable martingale at a stopping time is
square-integrable. -/
lemma IsSquareIntegrable.memLp_jumpAt (hL : IsSquareIntegrable L 𝓕 P)
    (hS : IsStoppingTime 𝓕 S) :
    MemLp (jumpAt L S) 2 P :=
  hL.memLp_two_of_enorm_le ((hL.martingale.stronglyAdapted.stronglyMeasurable_jumpAt
    P hL.cadlag hS).mono hS.measurableSpace_le).aestronglyMeasurable (by simp)
    (enorm_jumpAt_le hL.cadlag S)

omit [Approximable 𝓕 P] [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
/-- The left limit `M_{S-} 1_{S < ∞}` of a square-integrable martingale at a stopping time is
square-integrable. -/
lemma IsSquareIntegrable.memLp_indicator_stoppedValue_leftLimProcess
    (hL : IsSquareIntegrable L 𝓕 P) (hS : IsStoppingTime 𝓕 S) :
    MemLp ({ω | S ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess L) S)) 2 P := by
  have h_pred := hL.martingale.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
    hL.cadlag
  refine hL.memLp_two_of_enorm_le (C := 1) ((h_pred.stronglyMeasurable_indicator_stoppedValue_left
    (τ := S)).mono
    hS.leftMeasurableSpace_le_ambient).aestronglyMeasurable (by simp) fun ω ↦ ?_
  rw [one_mul]
  by_cases hω : S ω = ⊤
  · simp [hω]
  · rw [indicator_of_mem (show ω ∈ {ω | S ω ≠ ⊤} from hω)]
    exact enorm_sub_jump_le_iSup ((hL.cadlag ω).tendsto_nhdsLT _)

/-- **Inner product with a single jump** (He-Wang-Yan 6.21). Let `L` be a square-integrable
martingale, `S` a stopping time and `ξ` a square-integrable `𝓕_S`-measurable random variable with
`E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`. Then `E⟪L_∞, V_∞⟫ = E⟪ΔL_S 1_{S < ∞}, ξ⟫` for the
square-integrable martingale `V = ξ 1_{[[S, ∞[[}`. -/
theorem IsSquareIntegrable.integral_inner_limitProcess_singleJump (hL : IsSquareIntegrable L 𝓕 P)
    (hS : IsStoppingTime 𝓕 S) (hξ_meas : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ : MemLp ξ 2 P) (hξ_cond : ∀ B, MeasurableSet[leftMeasurableSpace 𝓕 S] B →
      ∫ ω in B, {ω | S ω ≠ ⊤}.indicator ξ ω ∂P = 0) :
    ∫ ω, ⟪𝓕.limitProcess L P ω, 𝓕.limitProcess (singleJump S ξ) P ω⟫ ∂P
      = ∫ ω, ⟪jumpAt L S ω, ξ ω⟫ ∂P := by
  set ξ' := {ω | S ω ≠ ⊤}.indicator ξ with hξ'_def
  have hS_top : MeasurableSet[hS.measurableSpace] {ω | S ω ≠ ⊤} := by
    simpa [lt_top_iff_ne_top] using hS.measurableSet_lt_top
  have hξ'_meas : StronglyMeasurable[hS.measurableSpace] ξ' := hξ_meas.indicator hS_top
  have hξ' : MemLp ξ' 2 P := hξ.indicator (hS.measurableSpace_le _ hS_top).nullMeasurableSet
  have hm := hS.leftMeasurableSpace_le_ambient
  have hV := isSquareIntegrable_singleJump hS hξ_meas hξ hξ_cond
  -- the terminal value of the single jump is `ξ 1_{S < ∞}`
  have h_lim : 𝓕.limitProcess (singleJump S ξ) P =ᵐ[P] ξ' := by
    filter_upwards [hV.ae_tendsto_limitProcess] with ω h
    exact tendsto_nhds_unique h (tendsto_singleJump_atTop S ξ ω)
  -- `E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`
  have h_cond : P[ξ' | leftMeasurableSpace 𝓕 S] =ᵐ[P] 0 :=
    (ae_eq_condExp_of_forall_setIntegral_eq hm (hξ'.integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_zero) (fun B hB _ ↦ by rw [hξ_cond B hB]; simp)
      aestronglyMeasurable_zero).symm
  -- conditioning on `𝓕_S`, `L_∞` can be replaced by `L_S`
  set J := jumpAt L S with hJ_def
  set G := {ω | S ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess L) S) with hG_def
  have hJ : MemLp J 2 P := hL.memLp_jumpAt hS
  have hG : MemLp G 2 P := hL.memLp_indicator_stoppedValue_leftLimProcess hS
  have h1 : ∫ ω, ⟪𝓕.limitProcess L P ω, 𝓕.limitProcess (singleJump S ξ) P ω⟫ ∂P
      = ∫ ω, ⟪G ω + J ω, ξ' ω⟫ ∂P := by
    rw [integral_congr_ae (g := fun ω ↦ ⟪𝓕.limitProcess L P ω, ξ' ω⟫)
      (by filter_upwards [h_lim] with ω hω; rw [hω]),
      ← integral_condExp hS.measurableSpace_le]
    refine integral_congr_ae ?_
    filter_upwards [condExp_inner_of_aestronglyMeasurable_right (m := hS.measurableSpace)
      hξ'_meas.aestronglyMeasurable (hL.memLp_limitProcess.integrable_inner hξ')
      (hL.memLp_limitProcess.integrable one_le_two), hL.condExp_limitProcess_ae_eq' hS]
      with ω h1 h2
    rw [h1, h2]
    by_cases hω : S ω = ⊤
    · simp [hξ'_def, hω]
    · have h_mem : ω ∈ {ω | S ω ≠ ⊤} := hω
      rw [Filtration.stoppedValue'_eq_stoppedValue hω, hG_def, hJ_def, jumpAt_def,
        indicator_of_mem h_mem, indicator_of_mem h_mem]
      simp [stoppedValue, leftLimProcess_apply]
  -- the left limit `L_{S-}` is `𝓕_{S-}`-measurable, hence orthogonal to `ξ`
  have hG_meas : StronglyMeasurable[leftMeasurableSpace 𝓕 S] G :=
    (hL.martingale.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
      hL.cadlag).stronglyMeasurable_indicator_stoppedValue_left
  have h2 : ∫ ω, ⟪G ω, ξ' ω⟫ ∂P = 0 := by
    rw [← integral_condExp hm]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [condExp_inner_of_aestronglyMeasurable_left (m := leftMeasurableSpace 𝓕 S)
      hG_meas.aestronglyMeasurable (hG.integrable_inner hξ') (hξ'.integrable one_le_two), h_cond]
      with ω h1 h2
    rw [h1, h2]
    simp
  have h3 : ∫ ω, ⟪J ω, ξ' ω⟫ ∂P = ∫ ω, ⟪J ω, ξ ω⟫ ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : S ω = ⊤
    · simp [hJ_def, hξ'_def, hω]
    · simp [hξ'_def, hω]
  rw [h1]
  simp_rw [inner_add_left]
  rw [integral_add (hG.integrable_inner hξ') (hJ.integrable_inner hξ'), h2, zero_add, h3]

/-- **A martingale is strongly orthogonal to the single jumps at the times where it does not jump**
(Métivier 17.5). Let `L` be a square-integrable martingale, `S` a stopping time and `ξ` a
square-integrable `𝓕_S`-measurable random variable with `E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`. If `L` does
not jump at `S`, then `L` and `ξ 1_{[[S, ∞[[}` are strongly orthogonal. -/
theorem IsSquareIntegrable.isStronglyOrthogonal_singleJump (hL : IsSquareIntegrable L 𝓕 P)
    (hS : IsStoppingTime 𝓕 S) (hξ_meas : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ : MemLp ξ 2 P) (hξ_cond : ∀ B, MeasurableSet[leftMeasurableSpace 𝓕 S] B →
      ∫ ω in B, {ω | S ω ≠ ⊤}.indicator ξ ω ∂P = 0)
    (hL_jump : jumpAt L S =ᵐ[P] 0) :
    IsStronglyOrthogonal L (singleJump S ξ) 𝓕 P := by
  have hV := isSquareIntegrable_singleJump hS hξ_meas hξ hξ_cond
  have h_zero (τ : Ω → WithTop ι) (hτ : IsStoppingTime 𝓕 τ) {n : ι} (hτn : ∀ ω, τ ω ≤ n) :
      ∫ ω, ⟪stoppedValue L τ ω, stoppedValue (singleJump S ξ) τ ω⟫ ∂P = 0 := by
    rw [← hL.integral_inner_stoppedValue_limitProcess hV hτ hτn]
    have h := (hL.stoppedProcess hτ).integral_inner_limitProcess_singleJump hS hξ_meas hξ hξ_cond
    rw [integral_congr_ae (g := fun ω ↦ ⟪stoppedValue L τ ω, 𝓕.limitProcess (singleJump S ξ) P ω⟫)
      (by
        filter_upwards [hL.limitProcess_stoppedProcess hτ] with ω hω
        rw [hω, Filtration.stoppedValue'_eq_stoppedValue
          (ne_top_of_le_ne_top WithTop.coe_ne_top (hτn ω))])] at h
    rw [h]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hL_jump] with ω hω
    by_cases hSω : S ω = ⊤
    · simp [hSω]
    · have h_mem : ω ∈ {ω | S ω ≠ ⊤} := hSω
      rw [jumpAt_def, indicator_of_mem h_mem] at hω ⊢
      simp only [stoppedValue, jump_stoppedProcess] at hω ⊢
      simp [hω]
  refine isStronglyOrthogonal_of_forall_integral_inner_stoppedValue hL hV
    fun τ hτ ⟨n, hτn⟩ ↦ ?_
  rw [h_zero τ hτ hτn]
  have := h_zero (fun _ ↦ ((⊥ : ι) : WithTop ι)) (isStoppingTime_const 𝓕 ⊥) (n := ⊥)
    fun _ ↦ le_rfl
  simpa only [stoppedValue, WithTop.untopA_coe] using this.symm

/-- For a square-integrable martingale `M` and a predictable time `S`, the single jump
`ΔM_S 1_{[[S, ∞[[}` is a square-integrable martingale. -/
lemma IsSquareIntegrable.isSquareIntegrable_singleJump_jumpAt (hL : IsSquareIntegrable L 𝓕 P)
    (hS : IsPredictableTime 𝓕 S) :
    IsSquareIntegrable
      (singleJump S (jumpAt L S)) 𝓕 P :=
  isSquareIntegrable_singleJump hS.isStoppingTime
    (hL.martingale.stronglyAdapted.stronglyMeasurable_jumpAt P hL.cadlag
      hS.isStoppingTime) (hL.memLp_jumpAt hS.isStoppingTime)
    fun B hB ↦ by
      rw [jumpAt_def, indicator_indicator, inter_self]
      exact hL.setIntegral_jumpAt_eq_zero hS hB

/-- If `G` is `m`-measurable and square-integrable and `J` is square-integrable with
`E[J | m] = 0`, then `E[1_B ⟪G, J⟫] = 0` for every `B ∈ m`. -/
lemma setIntegral_inner_eq_zero_of_condExp_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {G J : Ω → F} (hG_meas : StronglyMeasurable[m] G) (hG : MemLp G 2 P) (hJ : MemLp J 2 P)
    (hJ_cond : P[J | m] =ᵐ[P] 0) {B : Set Ω} (hB : MeasurableSet[m] B) :
    ∫ ω in B, ⟪G ω, J ω⟫ ∂P = 0 := by
  have hB' : MeasurableSet[mΩ] B := hm _ hB
  have hBG : MemLp (B.indicator G) 2 P := hG.indicator (hB'.nullMeasurableSet (μ := P))
  rw [← integral_indicator hB']
  have h_eq : B.indicator (fun ω ↦ ⟪G ω, J ω⟫) = fun ω ↦ ⟪B.indicator G ω, J ω⟫ := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [hω]
  rw [h_eq, ← integral_condExp hm]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [condExp_inner_of_aestronglyMeasurable_left (m := m)
    (hG_meas.indicator hB).aestronglyMeasurable (hBG.integrable_inner hJ)
    (hJ.integrable one_le_two), hJ_cond] with ω h1 h2
  rw [h1, h2]
  simp

/-- The supremum of `‖M‖² - ⟨M⟩` for a square-integrable martingale `M` has finite integral. -/
lemma IsSquareIntegrable.lintegral_iSup_sq_norm_sub_predQuadVariation_lt_top
    (hM : IsSquareIntegrable L 𝓕 P) :
    ∫⁻ ω, ⨆ t, ‖‖L t ω‖ ^ 2 - ⟨L; P, 𝓕⟩ₘ t ω‖ₑ ∂P < ∞ := by
  have h_sq : ∫⁻ ω, (⨆ t, ‖L t ω‖ₑ) ^ 2 ∂P < ∞ := by
    simpa only [ENNReal.rpow_two] using hM.lintegral_iSup_sq_lt_top
  have h_meas : AEMeasurable (fun ω ↦ (⨆ t, ‖L t ω‖ₑ) ^ 2) P :=
    ((measurable_iSup_enorm P hM.martingale.stronglyAdapted hM.isRightContinuous).pow_const
      2).aemeasurable
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_)
    ((lintegral_add_left' h_meas _).trans_lt
      (ENNReal.add_lt_top.2 ⟨h_sq, hM.lintegral_iSup_predQuadVariation_lt_top⟩))
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · rw [eNorm_pow, eNorm_norm]
    exact pow_le_pow_left' (le_iSup (fun t ↦ ‖L t ω‖ₑ) t) 2
  · rw [Real.eNorm_of_nonneg (predQuadVariation_nonneg t ω)]
    exact le_iSup (fun t ↦ ENNReal.ofReal (⟨L; P, 𝓕⟩ₘ t ω)) t

/-- **Jumps of the predictable quadratic variation at predictable times** (Métivier 15.7).
For a square-integrable martingale `M` and a predictable time `S`,
`E[Δ⟨M⟩_S 1_{S < ∞} | 𝓕_{S-}] = E[‖ΔM_S‖² 1_{S < ∞} | 𝓕_{S-}]`, in the form of set integrals over
the sets of `𝓕_{S-}`. Since `Δ⟨M⟩_S 1_{S < ∞}` is `𝓕_{S-}`-measurable, it is the conditional
expectation of `‖ΔM_S‖² 1_{S < ∞}` given `𝓕_{S-}`. -/
theorem IsSquareIntegrable.setIntegral_jumpAt_predQuadVariation (hM : IsSquareIntegrable L 𝓕 P)
    (hS : IsPredictableTime 𝓕 S) {B : Set Ω} (hB : MeasurableSet[leftMeasurableSpace 𝓕 S] B) :
    ∫ ω in B, jumpAt ⟨L; P, 𝓕⟩ₘ S ω ∂P
      = ∫ ω in B, ‖jumpAt L S ω‖ ^ 2 ∂P := by
  set X : ι → Ω → ℝ := fun t ω ↦ ‖L t ω‖ ^ 2 - ⟨L; P, 𝓕⟩ₘ t ω with hX_def
  have hX := hM.martingale_sq_norm_sub_predQuadVariation
  have hX_cadlag (ω : Ω) : IsCadlag (X · ω) :=
    (hM.cadlag ω).norm_sq.sub (isCadlag_predQuadVariation ω)
  have hX_sup := hM.lintegral_iSup_sq_norm_sub_predQuadVariation_lt_top
  have hm := hS.isStoppingTime.leftMeasurableSpace_le_ambient
  have hB' : MeasurableSet B := hm _ hB
  have h0 := hX.setIntegral_jumpAt_eq_zero hX_cadlag hX_sup hS hB
  set A := jumpAt ⟨L; P, 𝓕⟩ₘ S
  set J := jumpAt L S with hJ_def
  set G := {ω | S ω ≠ ⊤}.indicator (stoppedValue (leftLimProcess L) S) with hG_def
  set D := jumpAt X S
  have hJ : MemLp J 2 P := hM.memLp_jumpAt hS.isStoppingTime
  have hG : MemLp G 2 P := hM.memLp_indicator_stoppedValue_leftLimProcess hS.isStoppingTime
  have hD : Integrable D P := hX.stronglyAdapted.integrable_jumpAt hX_cadlag
    hX_sup hS.isStoppingTime
  -- pointwise, `Δ⟨M⟩_S = ‖ΔM_S‖² + 2 ⟪M_{S-}, ΔM_S⟫ - Δ(‖M‖² - ⟨M⟩)_S`
  have h_eq (ω : Ω) : A ω = ‖J ω‖ ^ 2 + 2 * ⟪G ω, J ω⟫ - D ω := by
    by_cases hω : S ω = ⊤
    · simp [A, D, hJ_def, hG_def, hω]
    have h_mem : ω ∈ {ω | S ω ≠ ⊤} := hω
    simp only [A, D, hJ_def, hG_def, jumpAt_def, indicator_of_mem h_mem, stoppedValue,
      leftLimProcess_apply]
    set s := (S ω).untopA
    have hL_lim := (hM.cadlag ω).tendsto_nhdsLT s
    have hXj : Δ (X · ω) s = Δ (fun x ↦ ‖L x ω‖ ^ 2) s - Δ (⟨L; P, 𝓕⟩ₘ · ω) s :=
      jump_sub ((hM.cadlag ω).norm_sq.tendsto_nhdsLT s)
        ((isCadlag_predQuadVariation ω).tendsto_nhdsLT s)
    rw [hXj, jump_comp_of_continuous (g := fun x : F ↦ ‖x‖ ^ 2) (by fun_prop) hL_lim]
    have h_sq : ‖L s ω‖ ^ 2 = ‖L s ω - Δ (L · ω) s‖ ^ 2
        + 2 * ⟪L s ω - Δ (L · ω) s, Δ (L · ω) s⟫ + ‖Δ (L · ω) s‖ ^ 2 := by
      rw [← norm_add_sq_real, sub_add_cancel]
    rw [h_sq]
    ring
  have hGJ : ∫ ω in B, ⟪G ω, J ω⟫ ∂P = 0 := setIntegral_inner_eq_zero_of_condExp_eq_zero hm
    (hM.martingale.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
      hM.cadlag).stronglyMeasurable_indicator_stoppedValue_left hG hJ
    (hM.martingale.condExp_jumpAt_eq_zero hM.cadlag
      hM.lintegral_iSup_lt_top hS) hB
  have h_int_sq : Integrable (fun ω ↦ ‖J ω‖ ^ 2) P := hJ.integrable_norm_pow two_ne_zero
  have h_int_GJ : Integrable (fun ω ↦ 2 * ⟪G ω, J ω⟫) P := (hG.integrable_inner hJ).const_mul 2
  simp_rw [h_eq]
  have h_int_add : Integrable (fun ω ↦ ‖J ω‖ ^ 2 + 2 * ⟪G ω, J ω⟫) P := h_int_sq.add h_int_GJ
  rw [integral_sub (f := fun ω ↦ ‖J ω‖ ^ 2 + 2 * ⟪G ω, J ω⟫) (g := D)
      h_int_add.integrableOn hD.integrableOn,
    integral_add (f := fun ω ↦ ‖J ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪G ω, J ω⟫) h_int_sq.integrableOn
      h_int_GJ.integrableOn, integral_const_mul, hGJ, h0]
  ring

/-- **The predictable quadratic variation does not jump where the martingale has no predictable
jumps.** If a square-integrable martingale `N` does not jump at any predictable time, then its
predictable quadratic variation `⟨N⟩` has almost surely no jumps. -/
theorem IsSquareIntegrable.ae_jump_predQuadVariation_eq_zero (hM : IsSquareIntegrable L 𝓕 P)
    (h : ∀ S : Ω → WithTop ι, IsPredictableTime 𝓕 S →
      jumpAt L S =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, Δ (⟨L; P, 𝓕⟩ₘ · ω) t = 0 := by
  obtain ⟨T, hT, -, hT_eq⟩ := exists_isPredictableTime_jumpSet_eq P
    (isStronglyPredictable_predQuadVariation (X := L) (P := P) (𝓕 := 𝓕))
    isCadlag_predQuadVariation
  set A : ℕ → Ω → ℝ := fun k ↦ jumpAt ⟨L; P, 𝓕⟩ₘ (T k)
  have hA_nonneg (k : ℕ) (ω : Ω) : 0 ≤ A k ω := by
    simp only [A, jumpAt_def, indicator_apply]
    split_ifs
    · exact jump_nonneg_of_monotone (monotone_predQuadVariation ω)
    · exact le_rfl
  have hA_zero (k : ℕ) : A k =ᵐ[P] 0 := by
    have h_int := hM.setIntegral_jumpAt_predQuadVariation (hT k) (B := univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h_int
    have h_rhs : ∫ ω, ‖jumpAt L (T k) ω‖ ^ 2 ∂P = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [h (T k) (hT k)] with ω hω; simp [hω])
    rw [h_rhs] at h_int
    have hA_int : Integrable (A k) P := by
      have h_pred := isStronglyPredictable_predQuadVariation.isStronglyPredictable_jump
        fun ω ↦ (isCadlag_predQuadVariation (X := L) (P := P) (𝓕 := 𝓕) ω).tendsto_nhdsLT
      refine ⟨((h_pred.stronglyMeasurable_indicator_stoppedValue_left (τ := T k)).mono
        (hT k).isStoppingTime.leftMeasurableSpace_le_ambient).aestronglyMeasurable, ?_⟩
      refine (lintegral_mono fun ω ↦ enorm_jumpAt_le
        isCadlag_predQuadVariation (T k) ω).trans_lt ?_
      rw [lintegral_const_mul' _ _ (by simp)]
      refine ENNReal.mul_lt_top (by simp) ((lintegral_mono fun ω ↦ iSup_mono fun t ↦ ?_).trans_lt
        hM.lintegral_iSup_predQuadVariation_lt_top)
      rw [Real.eNorm_of_nonneg (predQuadVariation_nonneg t ω)]
    exact (integral_eq_zero_iff_of_nonneg (hA_nonneg k) hA_int).1 h_int
  filter_upwards [ae_all_iff.2 hA_zero] with ω hω t
  by_contra h_ne
  have h_mem : (t, ω) ∈ ⋃ k, stochGraph (T k) := hT_eq ▸ h_ne
  obtain ⟨k, hk⟩ := mem_iUnion.1 h_mem
  have hk' : T k ω = t := (mem_stochGraph.1 hk).symm
  have h_ne_top : T k ω ≠ ⊤ := hk' ▸ WithTop.coe_ne_top
  have := hω k
  simp only [A, Pi.zero_apply, jumpAt_def,
    indicator_of_mem (show ω ∈ {ω | T k ω ≠ ⊤} from h_ne_top), stoppedValue, hk',
    WithTop.untopA_coe] at this
  exact h_ne this

end ProbabilityTheory

section Examples

/-! The results apply to discrete and continuous time. On `ℕ`, a predictable time `τ ≥ 1` is
announced by `τ - 1`, and the jump `ΔM_τ = M_τ - M_{τ-1}` has zero conditional mean given
`𝓕_{τ-} = 𝓕_{τ-1}`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {S : Ω → WithTop ℕ} (hS : IsPredictableTime 𝓕 S) :
    P[jumpAt M S | leftMeasurableSpace 𝓕 S] =ᵐ[P] 0 :=
  hM.martingale.condExp_jumpAt_eq_zero hM.cadlag hM.lintegral_iSup_lt_top hS

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {S : Ω → WithTop ℝ≥0} (hS : IsPredictableTime 𝓕 S) :
    IsSquareIntegrable (singleJump S (jumpAt M S)) 𝓕 P :=
  hM.isSquareIntegrable_singleJump_jumpAt hS

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) {S : Ω → WithTop ℕ} (hS : IsPredictableTime 𝓕 S) {B : Set Ω}
    (hB : MeasurableSet[leftMeasurableSpace 𝓕 S] B) :
    ∫ ω in B, jumpAt ⟨M; P, 𝓕⟩ₘ S ω ∂P = ∫ ω in B, ‖jumpAt M S ω‖ ^ 2 ∂P :=
  hM.setIntegral_jumpAt_predQuadVariation hS hB

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P)
    (h : ∀ S : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 S → jumpAt M S =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, Function.jump (⟨M; P, 𝓕⟩ₘ · ω) t = 0 :=
  hM.ae_jump_predQuadVariation_eq_zero h

end Examples

