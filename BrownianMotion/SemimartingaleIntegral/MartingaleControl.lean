/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.FiniteVariation
public import BrownianMotion.Compensator.PredictableVariation
public import BrownianMotion.Integral.Linearity
public import BrownianMotion.MartingaleStructure.QuadraticVariation
public import BrownianMotion.SquareIntegrable.DoobMeyerLocalUnique
public import BrownianMotion.SquareIntegrable.IsometricIntegral

/-! # Control processes of locally square-integrable martingales

Let `M` be an adapted locally square-integrable martingale with càdlàg paths and values in a
Hilbert space `F`, and let `B : E →L[ℝ] F →L[ℝ] G` be a continuous bilinear map into a Hilbert
space `G`. We prove that `1 + 4 ‖B‖² (⟨M⟩ + J)` is a control process for `M`, where
`J_t = Σ_{s ≤ t} ‖ΔM_s‖²` (Métivier, proof of 23.9, with corrected constants).

For a simple process `V`, the elementary integral `N = V ●[B] M` is a locally square-integrable
martingale with `N_⊥ = 0` and jumps `ΔN = B (V, ΔM)`. The maximal inequality strictly before a
stopping time `τ` (`IsLocallySquareIntegrable.lintegral_iSup_lt_le`) gives
`E sup_{t < τ} ‖N_t‖² ≤ 4 E(⟨N⟩_{τ-} + Σ_{s < τ} ‖ΔN_s‖²)`, and we bound both terms:
* `Σ_{s < τ} ‖ΔN_s‖² ≤ ‖B‖² Σ_{s < τ} ‖V_s‖² ‖ΔM_s‖² ≤ ‖B‖² ∫_{(⊥, τ)} ‖V‖² dJ`, since the atom of
  `dJ` at `s` is `‖ΔM_s‖²`;
* `⟨N⟩_t ≤ ‖B‖² ∫_{(⊥, t]} ‖V‖² d⟨M⟩` for all `t`, almost surely. For a square-integrable `M`,
  the process `K = ‖B‖² ∫_{(⊥, ·]} ‖V‖² d⟨M⟩` is predictable and increasing, and `K - ⟨N⟩` is a
  submartingale by the isometry inequality applied to the simple process `1_{(s, t] × A} V`. The
  uniqueness of the Doob-Meyer decomposition then shows that `K - ⟨N⟩` is increasing. The general
  case follows by localization.

## Main definitions

* `ProbabilityTheory.jumpSqSumReal M`: the real process `t ↦ Σ_{s ≤ t} ‖ΔM_s‖²`, set to `0` on the
  paths where one of these sums is infinite.

## Main statements

* `ProbabilityTheory.IsControlProcess.one_add_of_lintegral_iSup_le`: if
  `E sup_{t < τ} ‖(V ●[B] X)_t‖² ≤ E ∫_{(⊥, τ)} ‖V‖² dA` for all simple `V` and stopping times `τ`,
  then `1 + A` is a control process for `X`.
* `ProbabilityTheory.SimpleProcess.isLocallySquareIntegrable_integral`: the elementary integral
  against a locally square-integrable martingale is a locally square-integrable martingale.
* `ProbabilityTheory.IsSquareIntegrable.ae_predQuadVariation_integral_le`,
  `ProbabilityTheory.SimpleProcess.ae_ofReal_predQuadVariation_integral_le`: comparison of
  predictable quadratic variations, `⟨V ●[B] M⟩_t ≤ ‖B‖² ∫_{(⊥, t]} ‖V‖² d⟨M⟩`.
* `ProbabilityTheory.IsLocallySquareIntegrable.isControlProcess`: the control process of a
  locally square-integrable martingale.

## Implementation notes

The constants of Métivier's proof are corrected as in `BrownianMotion.Integral.ControlProcess`, and
the left value `A_{τ-}` of the definition of control processes is handled by the constant `1`.
No assumption `M_⊥ = 0` is needed: the elementary integral does not depend on `M_⊥`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.9.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

/-! ### The atoms of the Stieltjes measure of a monotone function -/

section Atom

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {f : ι → ℝ}

-- TODO: move to `BrownianMotion/Integral/ControlProcess.lean`
/-- The mass of a point for the Stieltjes measure of a monotone right-continuous function is the
jump of the function at that point. -/
lemma stieltjesMeasureOfMono_singleton (hf : Monotone f) (hf_rc : IsRightContinuous f) (a : ι) :
    stieltjesMeasureOfMono f {a} = ENNReal.ofReal (Δ f a) := by
  rw [stieltjesMeasureOfMono_eq hf hf_rc]
  by_cases h : ∃ b, b ⋖ a
  · obtain ⟨b, hb⟩ := h
    rw [StieltjesFunction.measure_singleton_of_covBy _ hb, jump_of_covBy hb]
    rfl
  · simp only [not_exists] at h
    rw [StieltjesFunction.measure_singleton_of_forall_not_covBy _ h, jump_of_not_covBy h]
    rfl

/-- If two monotone right-continuous functions agree on `Iic t`, their Stieltjes measures agree on
`Iic t`. -/
lemma stieltjesMeasureOfMono_restrict_Iic_congr {g : ι → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) (hg : Monotone g) (hg_rc : IsRightContinuous g) {t : ι}
    (h : ∀ s ≤ t, f s = g s) :
    (stieltjesMeasureOfMono f).restrict (Iic t) = (stieltjesMeasureOfMono g).restrict (Iic t) := by
  rw [← stieltjesMeasureOfMono_comp_min hf hf_rc, ← stieltjesMeasureOfMono_comp_min hg hg_rc]
  congr with s
  exact h _ (min_le_right s t)

end Atom

/-! ### The sum of the squared jumps as a real process -/

section JumpSqSum

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup F] {M : ι → Ω → F} {ω : Ω}

open scoped Classical in
/-- The sum of the squared jumps `Σ_{s ≤ t} ‖ΔM_s‖²` of the path of `M` up to time `t`, as a real
process. It is set to `0` on the paths for which one of these sums is infinite, so that all its
paths are monotone and right-continuous. -/
noncomputable def jumpSqSumReal (M : ι → Ω → F) (t : ι) (ω : Ω) : ℝ :=
  if ∀ s, jumpSqSum M s ω ≠ ∞ then (jumpSqSum M t ω).toReal else 0

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma jumpSqSumReal_of_ne_top (h : ∀ s, jumpSqSum M s ω ≠ ∞) (t : ι) :
    jumpSqSumReal M t ω = (jumpSqSum M t ω).toReal := by
  simp [jumpSqSumReal, h]

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma jumpSqSumReal_of_not (h : ¬ ∀ s, jumpSqSum M s ω ≠ ∞) (t : ι) :
    jumpSqSumReal M t ω = 0 := by
  simp only [jumpSqSumReal, ite_eq_right_iff]
  exact fun h' ↦ absurd h' h

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma jumpSqSumReal_nonneg (t : ι) (ω : Ω) : 0 ≤ jumpSqSumReal M t ω := by
  by_cases h : ∀ s, jumpSqSum M s ω ≠ ∞
  · rw [jumpSqSumReal_of_ne_top h]
    exact ENNReal.toReal_nonneg
  · rw [jumpSqSumReal_of_not h]

/-- A process which is constant in time has no jumps. -/
@[simp]
lemma jumpSqSumReal_const (c : Ω → F) (t : ι) (ω : Ω) : jumpSqSumReal (fun _ ↦ c) t ω = 0 := by
  simp [jumpSqSumReal, jumpSqSum, jump_const]

omit [TopologicalSpace ι] [OrderTopology ι] in
lemma monotone_jumpSqSumReal (ω : Ω) : Monotone (jumpSqSumReal M · ω) := by
  intro s t hst
  by_cases h : ∀ s, jumpSqSum M s ω ≠ ∞
  · simp only [jumpSqSumReal_of_ne_top h]
    exact ENNReal.toReal_mono (h t) (jumpSqSum_mono M ω hst)
  · simp only [jumpSqSumReal_of_not h, le_refl]

lemma isRightContinuous_jumpSqSumReal (ω : Ω) : IsRightContinuous (jumpSqSumReal M · ω) := by
  by_cases h : ∀ s, jumpSqSum M s ω ≠ ∞
  · simp only [jumpSqSumReal_of_ne_top h]
    exact continuousWithinAt_jumpSqSum_toReal M ω fun t ↦ (h t).lt_top
  · simp only [jumpSqSumReal_of_not h]
    exact IsRightContinuous.const

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- The sum of the squared jumps up to `a` dominates the sum up to `b < a` plus the squared jump at
`a`. -/
lemma jumpSqSum_add_le {a b : ι} (hba : b < a) :
    jumpSqSum M b ω + ‖Δ (M · ω) a‖ₑ ^ 2 ≤ jumpSqSum M a ω := by
  classical
  rw [jumpSqSum_eq_tsum_indicator M ω hba.le, jumpSqSum]
  set a' : Iic a := ⟨a, mem_Iic.2 le_rfl⟩
  have h_single : ‖Δ (M · ω) a‖ₑ ^ 2
      = ∑' s : Iic a, if s = a' then ‖Δ (M · ω) (s : ι)‖ₑ ^ 2 else 0 :=
    (tsum_ite_eq a' (fun s : Iic a ↦ ‖Δ (M · ω) (s : ι)‖ₑ ^ 2)).symm
  rw [h_single, ← tsum_add]
  refine tsum_le_tsum fun s ↦ ?_
  by_cases hs : s = a'
  · have : (a' : ι) ∉ Iic b := fun h ↦ (not_le.2 hba) h
    simp [indicator_of_notMem this, hs]
  · simp only [hs, ite_false, add_zero]
    exact indicator_le_self _ _ _

variable [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]

/-- The atom of the Stieltjes measure of the sum of the squared jumps at a time `a` dominates the
squared jump at `a`. -/
lemma enorm_jump_sq_le_stieltjesMeasureOfMono_jumpSqSumReal (h : ∀ s, jumpSqSum M s ω ≠ ∞)
    (a : ι) :
    ‖Δ (M · ω) a‖ₑ ^ 2 ≤ stieltjesMeasureOfMono (jumpSqSumReal M · ω) {a} := by
  rcases eq_or_ne a ⊥ with rfl | ha
  · simp
  rw [stieltjesMeasureOfMono_singleton (monotone_jumpSqSumReal ω)
    (isRightContinuous_jumpSqSumReal ω)]
  rw [← ENNReal.ofReal_toReal (by simp : ‖Δ (M · ω) a‖ₑ ^ 2 ≠ ∞)]
  refine ENNReal.ofReal_le_ofReal (le_jump_of_forall_lt (monotone_jumpSqSumReal ω) ha
    fun b hb ↦ ?_)
  simp only [jumpSqSumReal_of_ne_top h]
  rw [← ENNReal.toReal_add (h b) (by simp)]
  exact ENNReal.toReal_mono (h a) (jumpSqSum_add_le hb)

/-- On the paths with finite sums of squared jumps, a sum over a finite set of times strictly
before `u` of `g s ‖ΔM_s‖²` is bounded by the integral of `g` on `(⊥, u)` against the Stieltjes
measure of the sum of the squared jumps. -/
lemma sum_mul_enorm_jump_sq_le (h : ∀ s, jumpSqSum M s ω ≠ ∞) (g : ι → ℝ≥0∞) {u : WithTop ι}
    (S : Finset ι) (hS : ∀ s ∈ S, (s : WithTop ι) < u) :
    ∑ s ∈ S, g s * ‖Δ (M · ω) s‖ₑ ^ 2
      ≤ ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < u}, g s
        ∂(stieltjesMeasureOfMono (jumpSqSumReal M · ω)) := by
  set μ := (stieltjesMeasureOfMono (jumpSqSumReal M · ω)).restrict
    {s | ⊥ < s ∧ (s : WithTop ι) < u}
  calc ∑ s ∈ S, g s * ‖Δ (M · ω) s‖ₑ ^ 2
      ≤ ∑ s ∈ S, g s * μ {s} := by
        refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_right ?_ _
        rcases eq_or_ne s ⊥ with rfl | hs_bot
        · simp
        have h_mem : s ∈ {s : ι | ⊥ < s ∧ (s : WithTop ι) < u} :=
          ⟨bot_lt_iff_ne_bot.2 hs_bot, hS s hs⟩
        rw [Measure.restrict_apply (measurableSet_singleton s), singleton_inter_of_mem h_mem]
        exact enorm_jump_sq_le_stieltjesMeasureOfMono_jumpSqSumReal h s
    _ = ∫⁻ s in (S : Set ι), g s ∂μ := (lintegral_finset S g).symm
    _ ≤ ∫⁻ s, g s ∂μ := setLIntegral_le_lintegral _ _

/-- On the paths with finite sums of squared jumps, the sum over the times strictly before `u` of
`g s ‖ΔM_s‖²` is bounded by the integral of `g` on `(⊥, u)` against the Stieltjes measure of the
sum of the squared jumps. -/
lemma tsum_mul_enorm_jump_sq_le (h : ∀ s, jumpSqSum M s ω ≠ ∞) (g : ι → ℝ≥0∞) (u : WithTop ι) :
    ∑' s : {s : ι // (s : WithTop ι) < u}, g s * ‖Δ (M · ω) s‖ₑ ^ 2
      ≤ ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < u}, g s
        ∂(stieltjesMeasureOfMono (jumpSqSumReal M · ω)) := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  have h_eq : ∑ s ∈ S, g s * ‖Δ (M · ω) s‖ₑ ^ 2
      = ∑ s ∈ S.map (Embedding.subtype _), g s * ‖Δ (M · ω) s‖ₑ ^ 2 := by
    rw [Finset.sum_map]
    rfl
  rw [h_eq]
  refine sum_mul_enorm_jump_sq_le h g _ fun s hs ↦ ?_
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hs
  exact s'.property

end JumpSqSum

section JumpSqSumMeasurable

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {M : ι → Ω → F}

/-- The sum of the squared jumps of an adapted càdlàg process is adapted, if the sums are almost
surely finite. -/
lemma _root_.MeasureTheory.StronglyAdapted.jumpSqSumReal [SFinite P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hM : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (h_fin : ∀ᵐ ω ∂P, ∀ t, jumpSqSum M t ω ≠ ∞) :
    StronglyAdapted 𝓕 (jumpSqSumReal M) := by
  classical
  set G := {ω | ∀ s, jumpSqSum M s ω ≠ ∞}
  intro t
  have h_eq : ProbabilityTheory.jumpSqSumReal M t
      = G.indicator (fun ω ↦ (jumpSqSum M t ω).toReal) := by
    ext ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω, jumpSqSumReal_of_ne_top hω]
    · rw [indicator_of_notMem hω, jumpSqSumReal_of_not hω]
  rw [h_eq]
  exact ((hM.measurable_jumpSqSum P hM_cadlag t).ennreal_toReal.indicator
    (Filtration.IsComplete.measurableSet_of_ae h_fin t)).stronglyMeasurable

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The sums of the squared jumps of a locally square-integrable martingale are almost surely
finite. -/
lemma IsLocallySquareIntegrable.ae_jumpSqSum_ne_top [InnerProductSpace ℝ F] [CompleteSpace F]
    [IsFiniteMeasure P] (hM : IsLocallySquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, jumpSqSum M t ω ≠ ∞ := by
  have hσ := hM.isLocalizingSequence_localSeq
  filter_upwards [hσ.tendsto_top, ae_all_iff.2 fun n ↦
    (hM.stoppedProcess_localSeq n).ae_jumpSqSum_lt_top] with ω hω_top hω t
  obtain ⟨n, hn⟩ := (hω_top.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  have h_eq : jumpSqSum M t ω = jumpSqSum (stopIndicator (hM.localSeq n) M) t ω := by
    simp only [jumpSqSum]
    refine tsum_congr fun s ↦ ?_
    congr 2
    refine jump_congr fun r hr ↦ ?_
    rw [stopIndicator_apply_of_lt ((WithTop.coe_le_coe.2 (hr.trans s.property)).trans_lt hn)]
  rw [h_eq]
  exact (hω n t).ne

end JumpSqSumMeasurable

/-! ### A criterion for control processes -/

section OneAdd

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ}

/-- Let `A` be an adapted process with nonnegative, monotone and right-continuous paths such that
`E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[∫_{(⊥, τ)} ‖V_s‖² dA_s]` for every simple process `V` and every
stopping time `τ`. Then `1 + A` is a control process for `X`. -/
lemma IsControlProcess.one_add_of_lintegral_iSup_le (hA_adapted : Adapted 𝓕 A)
    (hA_nonneg : ∀ t ω, 0 ≤ A t ω) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (h : ∀ (V : SimpleProcess E 𝓕) {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2 ∂P ≤
        ∫⁻ ω, ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (A · ω)) ∂P) :
    IsControlProcess B X (fun t ω ↦ 1 + A t ω) 𝓕 P where
  adapted t := measurable_const.add (hA_adapted t)
  nonneg t ω := add_nonneg zero_le_one (hA_nonneg t ω)
  monotone ω _ _ hst := add_le_add_right (hA_mono ω hst) 1
  isRightContinuous ω := IsRightContinuous.const.add (hA_rc ω)
  lintegral_iSup_le V τ hτ := by
    refine (h V hτ).trans (lintegral_mono fun ω ↦ ?_)
    have h_meas : stieltjesMeasureOfMono (fun t ↦ 1 + A t ω)
        = stieltjesMeasureOfMono (A · ω) := by
      rw [stieltjesMeasureOfMono_add monotone_const IsRightContinuous.const (hA_mono ω)
        (hA_rc ω), stieltjesMeasureOfMono_const, zero_add]
    rw [h_meas]
    by_cases hτ_bot : ((⊥ : ι) : WithTop ι) < τ ω
    · have h_one : 1 ≤ leftValue (fun t ω ↦ 1 + A t ω) τ ω := by
        refine le_trans ?_ (le_leftValue hτ_bot)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hA_nonneg ⊥ ω))
      exact le_mul_of_one_le_left zero_le h_one
    · have h_empty : {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} = ∅ := by
        ext s
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hs h_lt
        exact hτ_bot ((WithTop.coe_lt_coe.2 hs).trans h_lt)
      simp [h_empty]

end OneAdd

/-! ### The elementary integral against a locally square-integrable martingale -/

section Hilbert

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F}

/-- The elementary integral against a locally square-integrable martingale is a locally
square-integrable martingale. -/
lemma SimpleProcess.isLocallySquareIntegrable_integral (V : SimpleProcess E 𝓕)
    (hM : IsLocallySquareIntegrable M 𝓕 P) :
    IsLocallySquareIntegrable (V ●[B] M) 𝓕 P := by
  refine ⟨hM.localSeq, hM.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator, ← integral_stopIndicator]
  exact V.isSquareIntegrable_integral (hM.stoppedProcess_localSeq n)

omit [NormedSpace ℝ E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] [PolishSpace ι] in
/-- The Stieltjes integral of `‖v‖²` against a monotone right-continuous path is the lower Lebesgue
integral of `‖v‖²` against its Stieltjes measure. -/
lemma ofReal_stieltjesIntegral_sq_norm [SecondCountableTopology ι] {A : ι → Ω → ℝ}
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω)) {v : ι → E}
    (hv : StronglyMeasurable v) {C : ℝ} (hvC : ∀ s, ‖v s‖ ≤ C) (ω : Ω) (t : ι) :
    ENNReal.ofReal (stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun s ↦ ‖v s‖ ^ 2)
      (A · ω) t) = ∫⁻ s in Ioc ⊥ t, ‖v s‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) := by
  rw [stieltjesIntegral_eq_setIntegral_of_monotone hA_rc hA_mono,
    StieltjesFunction.measure_rightContMono, ofReal_integral_eq_lintegral_ofReal]
  · congr with s
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · have : IsFiniteMeasure ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    refine Integrable.of_bound (hv.norm.pow 2).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvC s) 2
  · exact ae_of_all _ fun s ↦ by positivity

/-- For a square-integrable martingale `M`, a simple process `V`, `s ≤ t` and `A ∈ 𝓕 s`,
`E[1_A ‖(V ●[B] M)_t - (V ●[B] M)_s‖²] ≤ ‖B‖² E[1_A ∫_{(s, t]} ‖V‖² d⟨M⟩]`. -/
lemma IsSquareIntegrable.setLIntegral_enorm_integral_sub_sq_le (hM : IsSquareIntegrable M 𝓕 P)
    (V : SimpleProcess E 𝓕) {s t : ι} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ ω in A, ∫⁻ r in Ioc s t, ‖V r ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω)) ∂P := by
  classical
  set S := ElementaryPredictableSet.IocProd (𝓕 := 𝓕) s t hA
  set W : SimpleProcess E 𝓕 :=
    SimpleProcess.map₂ (ContinuousLinearMap.lsmul ℝ ℝ) (S.indicator (1 : ℝ)) V
  have hA_meas : MeasurableSet A := 𝓕.le s _ hA
  -- the elementary integral of `W` is `1_A ((V ●[B] M)_t - (V ●[B] M)_s)` at time `t`
  have hW_int (ω : Ω) :
      (W ●[B] M) t ω = A.indicator (fun ω ↦ (V ●[B] M) t ω - (V ●[B] M) s ω) ω := by
    have h := congr_fun (congr_fun (SimpleProcess.integral_assoc
      (B₁ := ContinuousLinearMap.lsmul ℝ ℝ) (B₂ := B) (B₃ := ContinuousLinearMap.lsmul ℝ ℝ)
      (B₄ := B) (fun x y z ↦ by simp) (S.indicator (1 : ℝ)) V M) t) ω
    rw [← h, ElementaryPredictableSet.integral_indicator_apply]
    simp [S, ElementaryPredictableSet.IocProd, hst, stoppedProcess]
  have h_lhs : ∫⁻ ω in A, ‖(V ●[B] M) t ω - (V ●[B] M) s ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ‖(W ●[B] M) t ω‖ₑ ^ 2 ∂P := by
    rw [← lintegral_indicator hA_meas]
    congr with ω
    rw [hW_int]
    by_cases hω : ω ∈ A <;> simp [hω]
  -- the squared norm of `W`
  have hW (r : ι) (ω : Ω) :
      ‖W r ω‖ₑ ^ 2 = (Ioc s t ×ˢ A).indicator (fun q ↦ ‖V q.1 q.2‖ₑ ^ 2) (r, ω) := by
    simp only [W, SimpleProcess.coe_map₂, ElementaryPredictableSet.coe_indicator, S,
      ElementaryPredictableSet.coe_IocProd, curry_apply]
    by_cases h : (r, ω) ∈ Ioc s t ×ˢ A <;> simp [h]
  have hf_meas : Measurable ((Ioc s t ×ˢ A).indicator fun q : ι × Ω ↦ ‖V q.1 q.2‖ₑ ^ 2) :=
    ((V.isStronglyPredictable.mono 𝓕.predictable_le_prod).eNorm.pow_const 2).indicator
      (measurableSet_Ioc.prod hA_meas)
  rw [h_lhs]
  refine (SimpleProcess.lintegral_enorm_integral_sq_le hM W t).trans (mul_le_mul_right ?_ _)
  calc ∫⁻ q in Iic t ×ˢ univ, ‖W q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕)
      ≤ ∫⁻ q, ‖W q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ q, (Ioc s t ×ˢ A).indicator (fun q ↦ ‖V q.1 q.2‖ₑ ^ 2) q
          ∂(predQuadVariationMeasure M P 𝓕) := by
        congr with q
        exact hW q.1 q.2
    _ = ∫⁻ ω, ∫⁻ r, (Ioc s t ×ˢ A).indicator (fun q ↦ ‖V q.1 q.2‖ₑ ^ 2) (r, ω)
          ∂(predQuadVariationKernel M P 𝓕 ω) ∂P := lintegral_predQuadVariationMeasure hf_meas
    _ = ∫⁻ ω in A, ∫⁻ r in Ioc s t, ‖V r ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω)) ∂P := by
        rw [← lintegral_indicator hA_meas]
        congr with ω
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω, predQuadVariationKernel,
            StieltjesFunction.kernelOfRightContAdaptedMono_apply,
            StieltjesFunction.measure_rightContMono, ← lintegral_indicator measurableSet_Ioc]
          congr with r
          by_cases hr : r ∈ Ioc s t <;> simp [hr, hω]
        · rw [indicator_of_notMem hω]
          simp [hω]

/-- **Comparison of predictable quadratic variations** for the elementary integral against a
square-integrable martingale: almost surely, for all `t`,
`⟨V ●[B] M⟩_t ≤ ‖B‖² ∫_{(⊥, t]} ‖V‖² d⟨M⟩`, the right-hand side being written as a pathwise
Stieltjes integral. -/
theorem IsSquareIntegrable.ae_predQuadVariation_integral_le (hM : IsSquareIntegrable M 𝓕 P)
    (V : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, ⟨V ●[B] M; P, 𝓕⟩ₘ t ω ≤ ‖B‖ ^ 2 * stieltjesIntegralProcess
      (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖V t ω‖ ^ 2) ⟨M; P, 𝓕⟩ₘ t ω := by
  have hN : IsSquareIntegrable (V ●[B] M) 𝓕 P := V.isSquareIntegrable_integral hM
  -- the predictable quadratic variation `Q = ⟨M⟩`
  set Q := ⟨M; P, 𝓕⟩ₘ with hQ_def
  have hQ_rc (ω : Ω) : IsRightContinuous (Q · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have hQ_mono (ω : Ω) : Monotone (Q · ω) := monotone_predQuadVariation ω
  have hQ_fv : HasFiniteVariation Q :=
    ⟨hQ_rc, fun ω ↦ ((hQ_mono ω).monotoneOn univ).locallyBoundedVariationOn⟩
  -- the process `I = ∫_{(⊥, ·]} ‖V‖² dQ` and `K = ‖B‖² I`
  obtain ⟨C₀, hC₀⟩ := V.coe_bounded
  set C := max C₀ 0
  have hC (t : ι) (ω : Ω) : ‖V t ω‖ ≤ C := (hC₀ t ω).trans (le_max_left _ _)
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  set v : ι → Ω → ℝ := fun t ω ↦ ‖V t ω‖ ^ 2 with hv_def
  have hv : IsStronglyPredictable 𝓕 v := V.isStronglyPredictable.norm.pow 2
  have hvQ : StieltjesIntegrable v Q := hv.isStronglyProgressive.stieltjesIntegrable hQ_fv
    fun ω t ↦ ⟨C ^ 2, fun s _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC s ω) 2⟩
  set I := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip v Q with hI_def
  have hV_path (ω : Ω) : StronglyMeasurable (V · ω) :=
    (V.isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hI_eq (t : ι) (ω : Ω) : ENNReal.ofReal (I t ω)
      = ∫⁻ r in Ioc ⊥ t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω)) :=
    ofReal_stieltjesIntegral_sq_norm hQ_rc hQ_mono (hV_path ω) (fun s ↦ hC s ω) ω t
  have hI_nonneg (t : ι) (ω : Ω) : 0 ≤ I t ω := by
    rw [hI_def, stieltjesIntegralProcess_apply,
      stieltjesIntegral_eq_setIntegral_of_monotone hQ_rc hQ_mono]
    exact integral_nonneg fun _ ↦ by positivity
  have hI_mono (ω : Ω) : Monotone (I · ω) := by
    intro a b hab
    rw [← ENNReal.ofReal_le_ofReal_iff (hI_nonneg b ω), hI_eq, hI_eq]
    exact lintegral_mono_set (Ioc_subset_Ioc_right hab)
  have hI_le (t : ι) (ω : Ω) : I t ω ≤ C ^ 2 * Q t ω := by
    have hQ_nonneg : 0 ≤ Q t ω := predQuadVariation_nonneg t ω
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hI_eq]
    calc ∫⁻ r in Ioc ⊥ t, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω))
        ≤ ∫⁻ r in Ioc ⊥ t, ENNReal.ofReal (C ^ 2) ∂(stieltjesMeasureOfMono (Q · ω)) := by
          refine lintegral_mono fun r ↦ ?_
          rw [ENNReal.ofReal_pow hC_nonneg, ← ofReal_norm]
          exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (hC r ω)) 2
      _ = ENNReal.ofReal (C ^ 2 * Q t ω) := by
          rw [setLIntegral_const, stieltjesMeasureOfMono_Ioc (hQ_mono ω) (hQ_rc ω),
            hQ_def, predQuadVariation_bot_apply, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hI_pred : IsStronglyPredictable 𝓕 I :=
    hQ_fv.isStronglyPredictable_stieltjesIntegralProcess
      (isStronglyPredictable_predQuadVariation (X := M) (P := P) (𝓕 := 𝓕)) hv hvQ
  have hI_cadlag (ω : Ω) : IsCadlag (I · ω) := isCadlag_stieltjesIntegralProcess hQ_fv hvQ ω
  set K : ι → Ω → ℝ := fun t ω ↦ ‖B‖ ^ 2 * I t ω with hK_def
  have hK_pred : IsStronglyPredictable 𝓕 K := hI_pred.const_mul _
  have hK_cadlag (ω : Ω) : IsCadlag (K · ω) := IsCadlag.const.fun_mul (hI_cadlag ω)
  have hK_mono (ω : Ω) : Monotone (K · ω) :=
    fun a b hab ↦ mul_le_mul_of_nonneg_left (hI_mono ω hab) (by positivity)
  have hK_nonneg (t : ι) (ω : Ω) : 0 ≤ K t ω := mul_nonneg (by positivity) (hI_nonneg t ω)
  have hK_le (t : ι) (ω : Ω) : K t ω ≤ ‖B‖ ^ 2 * C ^ 2 * Q t ω := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hI_le t ω) (by positivity)
  have hK_int (t : ι) : Integrable (K t) P := by
    refine Integrable.mono' ((hM.integrable_predQuadVariation t).const_mul (‖B‖ ^ 2 * C ^ 2))
      ((hK_pred.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hK_nonneg t ω)]
    exact hK_le t ω
  have hK_sup : HasLocallyIntegrableSup K 𝓕 P := by
    refine Locally.of_prop (hasIntegrableSup_of_lintegral_iSup_lt_top P hK_pred.stronglyAdapted
      (fun ω ↦ (hK_cadlag ω).isRightContinuous) ?_)
    calc ∫⁻ ω, ⨆ t, ‖K t ω‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (‖B‖ ^ 2 * C ^ 2) * ⨆ t, ENNReal.ofReal (Q t ω) ∂P := by
          refine lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_
          rw [Real.eNorm_of_nonneg (hK_nonneg t ω)]
          calc ENNReal.ofReal (K t ω) ≤ ENNReal.ofReal (‖B‖ ^ 2 * C ^ 2 * Q t ω) :=
                ENNReal.ofReal_le_ofReal (hK_le t ω)
            _ = ENNReal.ofReal (‖B‖ ^ 2 * C ^ 2) * ENNReal.ofReal (Q t ω) :=
                ENNReal.ofReal_mul (by positivity)
            _ ≤ _ := mul_le_mul_right (le_iSup (fun t ↦ ENNReal.ofReal (Q t ω)) t) _
      _ = ENNReal.ofReal (‖B‖ ^ 2 * C ^ 2) * ∫⁻ ω, ⨆ t, ENNReal.ofReal (Q t ω) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM.lintegral_iSup_predQuadVariation_lt_top
  -- `K - ⟨V ●[B] M⟩` is a submartingale
  have h_incr {a b : ι} (hab : a ≤ b) {A : Set Ω} (hA : MeasurableSet[𝓕 a] A) :
      ∫ ω in A, (⟨V ●[B] M; P, 𝓕⟩ₘ b ω - ⟨V ●[B] M; P, 𝓕⟩ₘ a ω) ∂P
        ≤ ∫ ω in A, (K b ω - K a ω) ∂P := by
    have hA_meas : MeasurableSet A := 𝓕.le a _ hA
    have h_int_N : Integrable (fun ω ↦ ‖(V ●[B] M) b ω - (V ●[B] M) a ω‖ ^ 2) P :=
      ((hN.memLp_two b).sub (hN.memLp_two a)).integrable_norm_pow two_ne_zero
    have h_int_K : Integrable (fun ω ↦ K b ω - K a ω) P := (hK_int b).sub (hK_int a)
    have hK_incr_nonneg (ω : Ω) : 0 ≤ K b ω - K a ω := sub_nonneg.2 (hK_mono ω hab)
    rw [← hN.setIntegral_norm_sub_sq hab hA,
      ← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hA_meas fun ω _ ↦ hK_incr_nonneg ω),
      ofReal_integral_eq_lintegral_ofReal h_int_N.integrableOn
        (ae_of_all _ fun ω ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal h_int_K.integrableOn (ae_of_all _ hK_incr_nonneg)]
    have h_eq_N (ω : Ω) : ENNReal.ofReal (‖(V ●[B] M) b ω - (V ●[B] M) a ω‖ ^ 2)
        = ‖(V ●[B] M) b ω - (V ●[B] M) a ω‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h_eq_K (ω : Ω) : ENNReal.ofReal (K b ω - K a ω)
        = ‖B‖ₑ ^ 2 * ∫⁻ r in Ioc a b, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω)) := by
      have h_split : ∫⁻ r in Ioc ⊥ b, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω))
          = ∫⁻ r in Ioc ⊥ a, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω))
            + ∫⁻ r in Ioc a b, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω)) := by
        rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
          Ioc_union_Ioc_eq_Ioc bot_le hab]
      have h_ne : ∫⁻ r in Ioc ⊥ a, ‖V r ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω)) ≠ ∞ := by
        rw [← hI_eq]
        exact ENNReal.ofReal_ne_top
      simp only [hK_def]
      rw [← mul_sub, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sub _ (hI_nonneg a ω),
        hI_eq, hI_eq, h_split, ENNReal.add_sub_cancel_left h_ne,
        ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm]
    simp_rw [h_eq_N, h_eq_K]
    rw [lintegral_const_mul' _ _ (by simp)]
    exact hM.setLIntegral_enorm_integral_sub_sq_le V hab hA
  have hY : Submartingale (K - ⟨V ●[B] M; P, 𝓕⟩ₘ) 𝓕 P := by
    refine submartingale_of_setIntegral_le
      (hK_pred.stronglyAdapted.sub isStronglyPredictable_predQuadVariation.stronglyAdapted)
      (fun t ↦ (hK_int t).sub (hN.integrable_predQuadVariation t)) fun a b hab A hA ↦ ?_
    have h := h_incr hab hA
    simp only [Pi.sub_apply]
    rw [integral_sub (hK_int a).integrableOn (hN.integrable_predQuadVariation a).integrableOn,
      integral_sub (hK_int b).integrableOn (hN.integrable_predQuadVariation b).integrableOn]
    rw [integral_sub (hN.integrable_predQuadVariation b).integrableOn
        (hN.integrable_predQuadVariation a).integrableOn,
      integral_sub (hK_int b).integrableOn (hK_int a).integrableOn] at h
    linarith
  have hY_cadlag (ω : Ω) : IsCadlag ((K - ⟨V ●[B] M; P, 𝓕⟩ₘ) · ω) :=
    (hK_cadlag ω).sub (isCadlag_predQuadVariation ω)
  have hY_loc : IsLocalSubmartingale (K - ⟨V ●[B] M; P, 𝓕⟩ₘ) 𝓕 P :=
    Locally.of_prop ⟨hY, hY_cadlag⟩
  -- by uniqueness of the Doob-Meyer decomposition, `K = ⟨V ●[B] M⟩ + D` for the predictable part
  -- `D` of `K - ⟨V ●[B] M⟩`, which is nonnegative
  set D := hY_loc.predictablePart _ hY_cadlag
  have hD_rc (ω : Ω) : IsRightContinuous (D · ω) :=
    (hY_loc.cadlag_predictablePart hY_cadlag ω).isRightContinuous
  have h_mart : IsLocalMartingale (K - (⟨V ●[B] M; P, 𝓕⟩ₘ + D)) 𝓕 P := by
    have h_eq : K - (⟨V ●[B] M; P, 𝓕⟩ₘ + D) = hY_loc.martingalePart _ hY_cadlag := by
      have h := hY_loc.martingalePart_add_predictablePart hY_cadlag
      ext t ω
      have h' := congr_fun (congr_fun h t) ω
      simp only [Pi.sub_apply, Pi.add_apply] at h' ⊢
      linarith
    rw [h_eq]
    exact hY_loc.isLocalMartingale_martingalePart hY_cadlag
  have h_ae := indistinguishable_of_isLocalMartingale_sub hK_pred
    (fun ω ↦ (hK_cadlag ω).isRightContinuous) hK_mono hK_sup
    (isStronglyPredictable_predQuadVariation.add
      (hY_loc.isStronglyPredictable_predictablePart hY_cadlag))
    (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous.add (hD_rc ω))
    (fun ω ↦ (monotone_predQuadVariation ω).add (hY_loc.monotone_predictablePart hY_cadlag ω))
    (hasLocallyIntegrableSup_predQuadVariation.add
      (hY_loc.hasLocallyIntegrableSup_predictablePart hY_cadlag)
      isStronglyPredictable_predQuadVariation.stronglyAdapted
      (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous)
      (hY_loc.isStronglyPredictable_predictablePart hY_cadlag).stronglyAdapted hD_rc)
    (ae_of_all _ fun ω ↦ by
      simp [hK_def, hI_def, hY_loc.predictablePart_bot hY_cadlag]) h_mart
  filter_upwards [h_ae] with ω hω t
  have hD_nonneg : 0 ≤ D t ω := by
    have h : D ⊥ ω ≤ D t ω := hY_loc.monotone_predictablePart hY_cadlag ω (bot_le : ⊥ ≤ t)
    rwa [show D ⊥ ω = 0 by simp [D, hY_loc.predictablePart_bot hY_cadlag]] at h
  have := hω t
  simp only [Pi.add_apply] at this
  change _ ≤ K t ω
  linarith

/-- **Comparison of predictable quadratic variations** for the elementary integral against a
locally square-integrable martingale `M` with càdlàg paths: almost surely, for all `t`,
`⟨V ●[B] M⟩_t ≤ ‖B‖² ∫_{(⊥, t]} ‖V‖² d⟨M⟩`. -/
theorem SimpleProcess.ae_ofReal_predQuadVariation_integral_le
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (V : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (⟨V ●[B] M; P, 𝓕⟩ₘ t ω)
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω)) := by
  set σ := hM.localSeq
  have hσ : IsLocalizingSequence 𝓕 σ P := hM.isLocalizingSequence_localSeq
  have hMn (n : ℕ) : IsSquareIntegrable (stopIndicator (σ n) M) 𝓕 P :=
    hM.stoppedProcess_localSeq n
  have hN : IsLocallySquareIntegrable (V ●[B] M) 𝓕 P := V.isLocallySquareIntegrable_integral hM
  have hN_cadlag (ω : Ω) : IsCadlag ((V ●[B] M) · ω) := isCadlag_integral hM_cadlag V ω
  obtain ⟨C₀, hC₀⟩ := V.coe_bounded
  have hV_path (ω : Ω) : StronglyMeasurable (V · ω) :=
    (V.isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  filter_upwards [hσ.tendsto_top,
    ae_all_iff.2 fun n ↦ (hMn n).ae_predQuadVariation_integral_le (B := B) V,
    ae_all_iff.2 fun n ↦ predQuadVariation_stopIndicator hM hM_cadlag (hσ.isStoppingTime n),
    ae_all_iff.2 fun n ↦ predQuadVariation_stopIndicator hN hN_cadlag (hσ.isStoppingTime n)]
    with ω hω_top h_le h_M h_N t
  obtain ⟨n, hn⟩ := (hω_top.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  -- `⟨V ●[B] M⟩` and `⟨V ●[B] M^n⟩` agree at `t`
  have h1 : ⟨V ●[B] M; P, 𝓕⟩ₘ t ω = ⟨V ●[B] stopIndicator (σ n) M; P, 𝓕⟩ₘ t ω := by
    rw [SimpleProcess.integral_stopIndicator, h_N n t, stopIndicator_apply_of_lt hn]
  -- the paths of `⟨M⟩` and `⟨M^n⟩` agree on `Iic t`, hence so do their Stieltjes measures
  have h2 (s : ι) (hs : s ≤ t) :
      ⟨stopIndicator (σ n) M; P, 𝓕⟩ₘ s ω = ⟨M; P, 𝓕⟩ₘ s ω := by
    rw [h_M n s, stopIndicator_apply_of_lt ((WithTop.coe_le_coe.2 hs).trans_lt hn)]
  have h3 : (stieltjesMeasureOfMono (⟨stopIndicator (σ n) M; P, 𝓕⟩ₘ · ω)).restrict (Ioc ⊥ t)
      = (stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω)).restrict (Ioc ⊥ t) := by
    rw [← Measure.restrict_restrict_of_subset Ioc_subset_Iic_self,
      ← Measure.restrict_restrict_of_subset (μ := stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω))
        Ioc_subset_Iic_self,
      stieltjesMeasureOfMono_restrict_Iic_congr (monotone_predQuadVariation ω)
        (isCadlag_predQuadVariation ω).isRightContinuous (monotone_predQuadVariation ω)
        (isCadlag_predQuadVariation ω).isRightContinuous h2]
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal (h_le n t)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm,
    stieltjesIntegralProcess_apply,
    ofReal_stieltjesIntegral_sq_norm (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous)
      monotone_predQuadVariation (hV_path ω) (fun s ↦ hC₀ s ω) ω t, h3]

/-- **Control process of a locally square-integrable martingale** (Métivier, proof of 23.9, with
corrected constants). Let `M` be an adapted locally square-integrable martingale with càdlàg paths
and values in a Hilbert space `F`, and let `B : E →L[ℝ] F →L[ℝ] G` with `G` a Hilbert space. Then
`1 + 4 ‖B‖² (⟨M⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²)` is a control process for `M`. -/
theorem IsLocallySquareIntegrable.isControlProcess (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (B : E →L[ℝ] F →L[ℝ] G) :
    IsControlProcess B M
      (fun t ω ↦ 1 + 4 * ‖B‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω)) 𝓕 P := by
  have h_fin := hM.ae_jumpSqSum_ne_top
  have hQ_rc (ω : Ω) : IsRightContinuous (⟨M; P, 𝓕⟩ₘ · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have hQJ_mono (ω : Ω) : Monotone (fun t ↦ ⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω) :=
    (monotone_predQuadVariation ω).add (monotone_jumpSqSumReal ω)
  have hQJ_rc (ω : Ω) : IsRightContinuous (fun t ↦ ⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω) :=
    (hQ_rc ω).add (isRightContinuous_jumpSqSumReal ω)
  have hc : (0 : ℝ) ≤ 4 * ‖B‖ ^ 2 := by positivity
  refine IsControlProcess.one_add_of_lintegral_iSup_le
    (A := fun t ω ↦ 4 * ‖B‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω))
    (fun t ↦ ((adapted_predQuadVariation M P 𝓕 t).add
      (hM_adapted.jumpSqSumReal hM_cadlag h_fin t).measurable).const_mul _)
    (fun t ω ↦ mul_nonneg hc
      (add_nonneg (predQuadVariation_nonneg t ω) (jumpSqSumReal_nonneg t ω)))
    (fun ω ↦ (hQJ_mono ω).const_mul hc)
    (fun ω x ↦ (continuous_const_mul _).continuousAt.comp_continuousWithinAt (hQJ_rc ω x))
    fun V τ hτ ↦ ?_
  have hN := V.isLocallySquareIntegrable_integral (B := B) hM
  have hN_cadlag (ω : Ω) : IsCadlag ((V ●[B] M) · ω) :=
    SimpleProcess.isCadlag_integral hM_cadlag V ω
  have hN0 : (V ●[B] M) ⊥ =ᵐ[P] 0 := ae_of_all _ fun ω ↦ by simp
  refine (hN.lintegral_iSup_lt_le hN_cadlag hN0 hτ).trans ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ?_
  filter_upwards [V.ae_ofReal_predQuadVariation_integral_le (B := B) hM hM_cadlag, h_fin]
    with ω h_qv h_J
  set U := {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω}
  -- the Stieltjes measure of `4 ‖B‖² (⟨M⟩ + J)`
  have h_meas : stieltjesMeasureOfMono
        (fun t ↦ 4 * ‖B‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω))
      = ENNReal.ofReal (4 * ‖B‖ ^ 2) • (stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω)
        + stieltjesMeasureOfMono (jumpSqSumReal M · ω)) := by
    rw [stieltjesMeasureOfMono_const_mul_of_nonneg (hQJ_mono ω) (hQJ_rc ω) hc,
      stieltjesMeasureOfMono_add (monotone_predQuadVariation ω) (hQ_rc ω)
        (monotone_jumpSqSumReal ω) (isRightContinuous_jumpSqSumReal ω)]
  -- bound on the predictable quadratic variation strictly before `τ`
  have h1 : ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨V ●[B] M; P, 𝓕⟩ₘ t ω)
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ s in U, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω)) :=
    iSup₂_le fun t ht ↦ (h_qv t).trans (mul_le_mul_right (lintegral_mono_set
      fun s (hs : s ∈ Ioc ⊥ t) ↦ show s ∈ U from
        ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩) _)
  -- bound on the jumps strictly before `τ`
  have h2 : ∑' s : {s : ι // (s : WithTop ι) < τ ω}, ‖Δ ((V ●[B] M) · ω) s‖ₑ ^ 2
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ s in U, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (jumpSqSumReal M · ω)) := by
    calc ∑' s : {s : ι // (s : WithTop ι) < τ ω}, ‖Δ ((V ●[B] M) · ω) s‖ₑ ^ 2
        ≤ ∑' s : {s : ι // (s : WithTop ι) < τ ω},
          ‖B‖ₑ ^ 2 * (‖V s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2) := by
          refine tsum_le_tsum fun s ↦ ?_
          rw [SimpleProcess.jump_integral V ((hM_cadlag ω).tendsto_nhdsLT s)]
          calc ‖B (V s ω) (Δ (M · ω) s)‖ₑ ^ 2
              ≤ (‖B‖ₑ * ‖V s ω‖ₑ * ‖Δ (M · ω) s‖ₑ) ^ 2 := by
                gcongr
                exact B.le_opENorm₂ _ _
            _ = _ := by ring
      _ = ‖B‖ₑ ^ 2 * ∑' s : {s : ι // (s : WithTop ι) < τ ω},
          ‖V s ω‖ₑ ^ 2 * ‖Δ (M · ω) s‖ₑ ^ 2 := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right
          (tsum_mul_enorm_jump_sq_le h_J (fun s ↦ ‖V s ω‖ₑ ^ 2) (τ ω)) _
  calc 4 * ((⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨V ●[B] M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ι // (s : WithTop ι) < τ ω}, ‖Δ ((V ●[B] M) · ω) s‖ₑ ^ 2)
      ≤ 4 * (‖B‖ₑ ^ 2 * ∫⁻ s in U, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω))
        + ‖B‖ₑ ^ 2 * ∫⁻ s in U, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (jumpSqSumReal M · ω))) := by
        gcongr
    _ = ∫⁻ s in U, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
          (fun t ↦ 4 * ‖B‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω))) := by
        rw [h_meas, Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_add,
          lintegral_add_measure, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (norm_nonneg B), ofReal_norm, smul_eq_mul, ENNReal.ofReal_ofNat]
        ring

end Hilbert

/-- The real sum of the squared jumps of a path with left limits is invariant under composition
with a linear isometry. -/
lemma jumpSqSumReal_linearIsometry_comp {ι Ω E E' : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →ₗᵢ[ℝ] E') {X : ι → Ω → E} {ω : Ω}
    (hX : ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (t : ι) :
    jumpSqSumReal (fun t ω ↦ L (X t ω)) t ω = jumpSqSumReal X t ω := by
  have h (s : ι) := jumpSqSum_linearIsometry_comp L hX s
  by_cases h' : ∀ s, jumpSqSum X s ω ≠ ∞
  · rw [jumpSqSumReal_of_ne_top h', jumpSqSumReal_of_ne_top (fun s ↦ by rw [h]; exact h' s), h]
  · rw [jumpSqSumReal_of_not h', jumpSqSumReal_of_not fun h'' ↦ h' fun s ↦ by rw [← h]; exact h'' s]

end ProbabilityTheory

section Examples

/-! The control process of a locally square-integrable martingale, in discrete and continuous
time. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    IsControlProcess B M
      (fun t ω ↦ 1 + 4 * ‖B‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω)) 𝓕 P :=
  hM.isControlProcess hM_adapted (fun _ ↦ continuous_of_discreteTopology.isCadlag) B

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsControlProcess B M
      (fun t ω ↦ 1 + 4 * ‖B‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ t ω + jumpSqSumReal M t ω)) 𝓕 P :=
  hM.isControlProcess hM_adapted hM_cadlag B

end Examples
