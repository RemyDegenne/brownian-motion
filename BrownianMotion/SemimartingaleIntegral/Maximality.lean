/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.Semimartingale.QuasimartingaleSemimartingale
public import BrownianMotion.SemimartingaleIntegral.Main
public import BrownianMotion.StochasticIntegral.ElementaryIntegralJump

/-!
# Processes with a control process are semimartingales

A real process with càdlàg paths which admits a control process is a semimartingale
(Métivier, 23.11). Together with the existence of control processes for semimartingales
(`IsSemimartingale.exists_isControlProcess`), this characterizes real semimartingales as the
adapted càdlàg processes against which the elementary integral satisfies the control inequality:
the class of integrators of the control-process construction of the stochastic integral cannot be
enlarged.

The proof stops the process strictly before the first time `σ_k` at which the control process
reaches `k`. The control inequality bounds the elementary integrals of the stopped process by `k` in
`L²`, so that it is a quasimartingale, hence a semimartingale
(`IsRealQuasimartingale.isSemimartingale`). Adding back the jump at `σ_k` and localizing gives the
result.

## Main definitions

* `stoppedProcessBefore X τ`: the process `X^{τ-} = X^τ - ΔX_τ 1_{[[τ, ∞[[}` stopped strictly before
  `τ`.

## Main statements

* `SimpleProcess.enorm_integral_stoppedProcessBefore_le`: the elementary integral against `X^{τ-}`
  is bounded by the supremum of the elementary integral against `X` on `[[⊥, τ[[`.
* `IsControlProcess.isSemimartingale`: a real adapted càdlàg process with a control process is a
  semimartingale.
* `isSemimartingale_iff_exists_isControlProcess`: a real adapted càdlàg process is a semimartingale
  if and only if it has a control process.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.11 and 23.14.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology Function

namespace ProbabilityTheory

open scoped SimpleProcess

section StoppedBefore

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {τ : Ω → WithTop ι} {ω : Ω}

omit [NormedSpace ℝ F] in
-- TODO: move to `StochasticIntegral/Jump.lean`
/-- The left value `f t - Δ f t` of a function with a left limit at `t` and with `f ⊥ = 0` is
bounded by the supremum of the norms of the values of `f` before `t`. -/
lemma enorm_sub_jump_le_iSup_lt {f : ι → F} {t : ι} (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (hf_bot : f ⊥ = 0) :
    ‖f t - Δ f t‖ₑ ≤ ⨆ (s) (_ : s < t), ‖f s‖ₑ := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_sub_cancel]
    exact le_iSup₂ (f := fun s (_ : s < t) ↦ ‖f s‖ₑ) s hs.lt
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rw [jump_of_isBot hb, sub_zero, hb.eq_bot, hf_bot, eNorm_zero]
    exact zero_le
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl]
  exact le_of_tendsto hl.eNorm (eventually_nhdsWithin_of_forall fun s hs ↦
    le_iSup₂ (f := fun s (_ : s < t) ↦ ‖f s‖ₑ) s hs)

namespace SimpleProcess

omit [TopologicalSpace ι] [OrderTopology ι] in
-- TODO: move to `StochasticIntegral/SimpleProcess.lean`
/-- The elementary integral at time `t` depends only on the values of the integrator on `Iic t`. -/
lemma integral_apply_congr_Iic (V : SimpleProcess E 𝓕) {Y Y' : ι → Ω → F} {t : ι}
    (h : ∀ s ≤ t, Y s ω = Y' s ω) :
    (V ●[B] Y) t ω = (V ●[B] Y') t ω := by
  simp_rw [integral_apply_eq_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [h _ (min_le_right _ _), h _ (min_le_right _ _)]

omit [TopologicalSpace ι] [OrderTopology ι] in
-- TODO: move to `StochasticIntegral/SimpleProcess.lean`
/-- The elementary integral does not see an additive term which is constant in time. -/
lemma integral_apply_sub_const (V : SimpleProcess E 𝓕) (Y : ι → Ω → F) (c : Ω → F) (t : ι) :
    (V ●[B] fun s ω ↦ Y s ω - c ω) t ω = (V ●[B] Y) t ω := by
  simp_rw [integral_apply_eq_sum, sub_sub_sub_cancel_right]

omit [TopologicalSpace ι] [OrderTopology ι] in
-- TODO: move to `StochasticIntegral/SimpleProcess.lean`
@[simp]
lemma integral_apply_bot (V : SimpleProcess E 𝓕) (Y : ι → Ω → F) :
    (V ●[B] Y) ⊥ ω = 0 := by
  simp [integral_apply_eq_sum]

end SimpleProcess

/-- The process `X` stopped strictly before the random time `τ`:
`X^{τ-} = X^τ - ΔX_τ 1_{[[τ, ∞[[}`. It is equal to `X` before `τ`, and to the left value
`X_τ - ΔX_τ` of `X` at `τ` from `τ` on. -/
noncomputable def stoppedProcessBefore (X : ι → Ω → F) (τ : Ω → WithTop ι) : ι → Ω → F :=
  stoppedProcess X τ - singleJump τ (jumpAt X τ)

omit [TopologicalSpace ι] [OrderTopology ι] [NormedSpace ℝ F] in
lemma stoppedProcessBefore_of_lt {t : ι} (h : (t : WithTop ι) < τ ω) :
    stoppedProcessBefore X τ t ω = X t ω := by
  simp [stoppedProcessBefore, singleJump_of_lt h, stoppedProcess_eq_of_le h.le]

omit [TopologicalSpace ι] [OrderTopology ι] [NormedSpace ℝ F] in
lemma stoppedProcessBefore_of_le {t r : ι} (hr : τ ω = r) (h : r ≤ t) :
    stoppedProcessBefore X τ t ω = X r ω - Δ (X · ω) r := by
  have h' : τ ω ≤ t := hr ▸ WithTop.coe_le_coe.2 h
  simp [stoppedProcessBefore, singleJump_of_le h', stoppedProcess_of_eq_coe t hr, min_eq_right h,
    jumpAt_of_eq_coe hr]

omit [NormedSpace ℝ F] in
lemma stoppedProcessBefore_bot : stoppedProcessBefore X τ ⊥ ω = X ⊥ ω := by
  rcases eq_or_ne (τ ω) ((⊥ : ι) : WithTop ι) with h | h
  · rw [stoppedProcessBefore_of_le h le_rfl, jump_bot, sub_zero]
  · refine stoppedProcessBefore_of_lt (lt_of_le_of_ne ?_ h.symm)
    rw [WithTop.coe_bot]
    exact bot_le

omit [NormedSpace ℝ F] in
lemma isCadlag_stoppedProcessBefore (hX : IsCadlag (X · ω)) :
    IsCadlag (stoppedProcessBefore X τ · ω) :=
  (hX.stoppedProcess τ).sub (isCadlag_singleJump τ _ ω)

omit [NormedSpace ℝ F] in
/-- The process stopped strictly before `τ` does not jump at `τ`. -/
lemma jump_stoppedProcessBefore (hX : IsCadlag (X · ω)) {r : ι} (hr : τ ω = r) :
    Δ (stoppedProcessBefore X τ · ω) r = 0 := by
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact jump_bot
  have h_stop : Δ (stoppedProcess X τ · ω) r = Δ (X · ω) r := by
    have h_eq : (stoppedProcess X τ · ω) = fun s ↦ X (min r s) ω := by
      ext s
      rw [stoppedProcess_of_eq_coe s hr, min_comm]
    rw [h_eq, jump_comp_min (f := fun s ↦ X s ω) r]
    simp
  rw [show (stoppedProcessBefore X τ · ω)
      = (stoppedProcess X τ · ω) - (singleJump τ (jumpAt X τ) · ω) from rfl,
    jump_sub ((hX.stoppedProcess τ).tendsto_nhdsLT r)
      ((isCadlag_singleJump τ _ ω).tendsto_nhdsLT r),
    h_stop, jump_singleJump τ _ hr_bot ω, jumpAt_of_eq_coe hr]
  simp [hr]

omit [NormedSpace ℝ F] in
/-- The process stopped strictly before `τ` is bounded by any bound of `X` on `[[⊥, τ[[`, when `X`
vanishes at `⊥`. -/
lemma norm_stoppedProcessBefore_le (hX : IsCadlag (X · ω)) (hX_bot : X ⊥ ω = 0) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ s : ι, (s : WithTop ι) < τ ω → ‖X s ω‖ ≤ c) (t : ι) :
    ‖stoppedProcessBefore X τ t ω‖ ≤ c := by
  by_cases ht : (t : WithTop ι) < τ ω
  · rw [stoppedProcessBefore_of_lt ht]
    exact hc t ht
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1
    (ne_top_of_le_ne_top WithTop.coe_ne_top (not_lt.1 ht))
  have hrt : r ≤ t := WithTop.coe_le_coe.1 (hr ▸ not_lt.1 ht)
  rw [stoppedProcessBefore_of_le hr.symm hrt]
  have h1 := enorm_sub_jump_le_iSup_lt (hX.tendsto_nhdsLT r) hX_bot
  have h2 : ⨆ (s) (_ : s < r), ‖X s ω‖ₑ ≤ ENNReal.ofReal c := iSup₂_le fun s hs ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hc s (by rw [← hr]; exact WithTop.coe_lt_coe.2 hs))
  have h3 := h1.trans h2
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hc0] at h3

/-- The elementary integral against the process stopped strictly before `τ` is bounded by the
supremum of the elementary integral against `X` on `[[⊥, τ[[`. -/
lemma SimpleProcess.enorm_integral_stoppedProcessBefore_le (V : SimpleProcess E 𝓕)
    (hX : IsCadlag (X · ω)) (t : ι) :
    ‖(V ●[B] stoppedProcessBefore X τ) t ω‖ₑ
      ≤ ⨆ (s : ι) (_ : (s : WithTop ι) < τ ω), ‖(V ●[B] X) s ω‖ₑ := by
  -- before `τ`, the two integrals agree
  have h_lt (s : ι) (hs : (s : WithTop ι) < τ ω) :
      (V ●[B] stoppedProcessBefore X τ) s ω = (V ●[B] X) s ω :=
    V.integral_apply_congr_Iic fun u hu ↦
      stoppedProcessBefore_of_lt ((WithTop.coe_le_coe.2 hu).trans_lt hs)
  rcases lt_or_ge (t : WithTop ι) (τ ω) with ht | ht
  · rw [h_lt t ht]
    exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) < τ ω) ↦ ‖(V ●[B] X) s ω‖ₑ) t ht
  obtain ⟨r, hr⟩ : ∃ r : ι, τ ω = r :=
    WithTop.ne_top_iff_exists.1 (ht.trans_lt (WithTop.coe_lt_top t)).ne |>.imp fun _ h ↦ h.symm
  have hrt : r ≤ t := WithTop.coe_le_coe.1 (hr ▸ ht)
  -- from `τ` on, the integral is constant
  have h_stop (s : ι) : stoppedProcessBefore X τ s ω
      = stoppedProcess (stoppedProcessBefore X τ) (fun _ ↦ (r : WithTop ι)) s ω := by
    rw [stoppedProcess_of_eq_coe (τ := fun _ ↦ (r : WithTop ι)) (ω := ω) s rfl]
    rcases le_total s r with hs | hs
    · rw [min_eq_left hs]
    · rw [min_eq_right hs, stoppedProcessBefore_of_le hr hs, stoppedProcessBefore_of_le hr le_rfl]
  have h_const : (V ●[B] stoppedProcessBefore X τ) t ω = (V ●[B] stoppedProcessBefore X τ) r ω := by
    rw [V.integral_apply_congr h_stop, ← stoppedProcess_integral,
      stoppedProcess_of_eq_coe (τ := fun _ ↦ (r : WithTop ι)) (ω := ω) t rfl, min_eq_right hrt]
  -- at `τ`, the integral has no jump, so its value is a left value
  have hY : IsCadlag (stoppedProcessBefore X τ · ω) := isCadlag_stoppedProcessBefore hX
  have h_jump : Δ (fun s ↦ (V ●[B] stoppedProcessBefore X τ) s ω) r = 0 := by
    rw [V.jump_integral (hY.tendsto_nhdsLT r), jump_stoppedProcessBefore hX hr, map_zero]
  calc ‖(V ●[B] stoppedProcessBefore X τ) t ω‖ₑ
      = ‖(V ●[B] stoppedProcessBefore X τ) r ω
          - Δ (fun s ↦ (V ●[B] stoppedProcessBefore X τ) s ω) r‖ₑ := by
        rw [h_const, h_jump, sub_zero]
    _ ≤ ⨆ (s) (_ : s < r), ‖(V ●[B] stoppedProcessBefore X τ) s ω‖ₑ :=
        enorm_sub_jump_le_iSup_lt (V.exists_tendsto_nhdsLT_integral (hY.tendsto_nhdsLT r))
          (V.integral_apply_bot _)
    _ ≤ ⨆ (s : ι) (_ : (s : WithTop ι) < τ ω), ‖(V ●[B] X) s ω‖ₑ := by
        refine iSup₂_le fun s hs ↦ ?_
        have hs' : (s : WithTop ι) < τ ω := hr ▸ WithTop.coe_lt_coe.2 hs
        rw [h_lt s hs']
        exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) < τ ω) ↦ ‖(V ●[B] X) s ω‖ₑ) s hs'

end StoppedBefore

section Control

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} {X A : ι → Ω → ℝ}

lemma _root_.ENNReal.le_one_add_sq (a : ℝ≥0∞) : a ≤ 1 + a ^ 2 := by
  rcases le_total a 1 with h | h
  · exact h.trans le_self_add
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ 1 + a ^ 2 := le_add_self

/-- The integral of `1` against `dA` on `(⊥, t]` is finite, for `A` with monotone right-continuous
paths. -/
lemma lintegral_one_Ioc_ne_top (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (ω : Ω) (t : ι) :
    ∫⁻ s in Ioc ⊥ t, ‖(fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
      ≠ ∞ := by
  simp only [eNorm_one, one_pow, setLIntegral_one]
  rw [stieltjesMeasureOfMono_Ioc (hA_mono ω) (hA_rc ω)]
  exact ENNReal.ofReal_ne_top

/-- A control process of `X` is a control process of `X - c`, for any random variable `c`: the
elementary integrals do not see an additive term which is constant in time. -/
lemma IsControlProcess.sub_const {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E →L[ℝ] F →L[ℝ] G} {Y : ι → Ω → F} (hA : IsControlProcess B Y A 𝓕 P) (c : Ω → F) :
    IsControlProcess B (fun t ω ↦ Y t ω - c ω) A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le V τ hτ := by
    simp_rw [V.integral_apply_sub_const]
    exact hA.lintegral_iSup_le V hτ

/-- For a control process `A` of a process `X`, the elementary integrals against `X` stopped
strictly before a stopping time `τ` which is at most the first time `σ_k` at which `A` reaches `k`,
of simple processes bounded by `1`, have expectations of their norms at most `(1 + k²) P(Ω)`. -/
lemma IsControlProcess.lintegral_enorm_integral_stoppedProcessBefore_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {Y : ι → Ω → F}
    (hA : IsControlProcess B Y A 𝓕 P) (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (k : ℕ)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hτk : ∀ ω, τ ω ≤ controlTime A (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) k ω) (V : SimpleProcess E 𝓕)
    (hV : ∀ t ω, ‖V t ω‖ ≤ 1) (t : ι) :
    ∫⁻ ω, ‖(V ●[B] stoppedProcessBefore Y τ) t ω‖ₑ ∂P ≤ (1 + (k : ℝ≥0∞) ^ 2) * P univ := by
  calc ∫⁻ ω, ‖(V ●[B] stoppedProcessBefore Y τ) t ω‖ₑ ∂P
      ≤ ∫⁻ ω, 1 + ⨆ (s : ι) (_ : (s : WithTop ι) < τ ω), ‖(V ●[B] Y) s ω‖ₑ ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦
          (V.enorm_integral_stoppedProcessBefore_le (hY_cadlag ω) t).trans (iSup₂_le fun s hs ↦ ?_)
        refine (ENNReal.le_one_add_sq _).trans ?_
        gcongr
        exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) < τ ω) ↦ ‖(V ●[B] Y) s ω‖ₑ ^ 2) s hs
    _ = P univ + ∫⁻ ω, ⨆ (s : ι) (_ : (s : WithTop ι) < τ ω), ‖(V ●[B] Y) s ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
    _ ≤ P univ + controlNormSq P A τ V := by grw [hA.lintegral_iSup_le V hτ]; rfl
    _ ≤ P univ + controlNormSq P A τ (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) := by
        grw [controlNormSq_mono_process (W := fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) fun s ω ↦ ?_]
        rw [eNorm_one, ← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hV s ω)
    _ ≤ P univ + controlNormSq P A (controlTime A (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) k)
          (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) := by grw [controlNormSq_mono_right hτk]
    _ ≤ P univ + (k : ℝ≥0∞) ^ 2 * P univ := by grw [controlNormSq_controlTime_le]
    _ = (1 + (k : ℝ≥0∞) ^ 2) * P univ := by ring

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

variable [IsFiniteMeasure P]

/-- For a control process `A` of a real adapted càdlàg process `X`, the process `X - X ⊥` stopped
strictly before the first time at which `A` reaches `k` is a quasimartingale. -/
lemma IsControlProcess.isRealQuasimartingale_stoppedProcessBefore
    (hA : IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (k : ℕ) :
    IsRealQuasimartingale 𝓕 (fun t ω ↦
      stoppedProcessBefore X (controlTime A (fun _ _ ↦ (1 : ℝ)) k) t ω - X ⊥ ω) P := by
  set σ := controlTime A (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) k
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_controlTime hA.adapted hA.monotone
    hA.isRightContinuous (isStronglyProgressive_const _ _)
    (lintegral_one_Ioc_ne_top hA.monotone hA.isRightContinuous) k
  set Z : ι → Ω → ℝ := fun t ω ↦ stoppedProcessBefore X σ t ω - X ⊥ ω
  have hZ_adapted : StronglyAdapted 𝓕 Z := by
    have h_stop : StronglyAdapted 𝓕 (MeasureTheory.stoppedProcess X σ) :=
      (hX.isStronglyProgressive_of_rightContinuous fun ω ↦
        (hX_cadlag ω).isRightContinuous).stronglyAdapted_stoppedProcess hσ
    have h_jump : StronglyAdapted 𝓕 (singleJump σ (jumpAt X σ)) :=
      stronglyAdapted_singleJump hσ (hX.stronglyMeasurable_jumpAt P hX_cadlag hσ)
    exact fun t ↦ ((h_stop t).sub (h_jump t)).sub ((hX ⊥).mono (𝓕.mono bot_le))
  -- the elementary integrals against `Z` are bounded in `L¹`
  have h_bound (V : SimpleProcess ℝ 𝓕) (hV : ∀ t ω, ‖V t ω‖ ≤ 1) (t : ι) :
      ∫⁻ ω, ‖(V ● Z) t ω‖ₑ ∂P ≤ (1 + (k : ℝ≥0∞) ^ 2) * P univ := by
    simp_rw [Z, V.integral_apply_sub_const]
    exact hA.lintegral_enorm_integral_stoppedProcessBefore_le hX_cadlag k hσ (fun _ ↦ le_rfl) V hV t
  have h_ne_top : (1 + (k : ℝ≥0∞) ^ 2) * P univ ≠ ∞ := by finiteness
  have h_indicator (S : ElementaryPredictableSet 𝓕) (t : ι) (ω : Ω) :
      ‖(S.indicator (1 : ℝ)) t ω‖ ≤ 1 := by
    rw [ElementaryPredictableSet.coe_indicator]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  refine ⟨fun t ↦ (hZ_adapted t).measurable, fun t ↦ ?_,
    fun t ↦ ⟨((1 + (k : ℝ≥0∞) ^ 2) * P univ).toReal, fun S ↦ ?_⟩⟩
  · -- `Z t` is the elementary integral of `1_{(⊥, t]}` against `Z`
    have h_eq : Z t = ((ElementaryPredictableSet.IocProd (𝓕 := 𝓕) ⊥ t MeasurableSet.univ).indicator
        (1 : ℝ) ● Z) t := by
      ext ω
      simp [ElementaryPredictableSet.integral_indicator_apply,
        ElementaryPredictableSet.IocProd, Z, stoppedProcessBefore_bot]
    refine ⟨((hZ_adapted t).mono (𝓕.le t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, h_eq]
    exact (h_bound _ (h_indicator _) t).trans_lt h_ne_top.lt_top
  · calc P[(S.indicator (1 : ℝ) ● Z) t]
        ≤ ‖P[(S.indicator (1 : ℝ) ● Z) t]‖ := Real.le_norm_self _
      _ ≤ (∫⁻ ω, ENNReal.ofReal ‖(S.indicator (1 : ℝ) ● Z) t ω‖ ∂P).toReal :=
          norm_integral_le_lintegral_norm _
      _ ≤ ((1 + (k : ℝ≥0∞) ^ 2) * P univ).toReal := by
          simp_rw [ofReal_norm]
          exact ENNReal.toReal_mono h_ne_top (h_bound _ (h_indicator S) t)
    exact le_rfl

/-- **A process with a control process is a semimartingale** (Métivier, 23.11): a real adapted
process with càdlàg paths which has a control process for the elementary integral is a
semimartingale. -/
theorem IsControlProcess.isSemimartingale
    (hA : IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P := by
  set σ : ℕ → Ω → WithTop ι := fun k ↦ controlTime A (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) k
  have hσ (k : ℕ) : IsStoppingTime 𝓕 (σ k) := isStoppingTime_controlTime hA.adapted hA.monotone
    hA.isRightContinuous (isStronglyProgressive_const _ _)
    (lintegral_one_Ioc_ne_top hA.monotone hA.isRightContinuous) k
  have h_stop (k : ℕ) : IsSemimartingale (MeasureTheory.stoppedProcess X (σ k)) 𝓕 P := by
    have hZ := (hA.isRealQuasimartingale_stoppedProcessBefore hX hX_cadlag k).isSemimartingale
      fun ω ↦ (isCadlag_stoppedProcessBefore (hX_cadlag ω)).sub IsCadlag.const
    have hJ : IsSemimartingale (singleJump (σ k) (jumpAt X (σ k))) 𝓕 P :=
      (hasFiniteVariation_singleJump _ _).isSemimartingale
        (stronglyAdapted_singleJump (hσ k) (hX.stronglyMeasurable_jumpAt P hX_cadlag (hσ k)))
    have hB : IsSemimartingale (fun _ ↦ X ⊥) 𝓕 P :=
      (hasFiniteVariation_const_fun (X ⊥)).isSemimartingale fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le)
    have h_eq : MeasureTheory.stoppedProcess X (σ k)
        = (fun t ω ↦ stoppedProcessBefore X (σ k) t ω - X ⊥ ω)
          + singleJump (σ k) (jumpAt X (σ k)) + fun _ ↦ X ⊥ := by
      ext t ω
      simp only [stoppedProcessBefore, Pi.add_apply, Pi.sub_apply]
      abel
    rw [h_eq]
    exact (hZ.add hJ).add hB
  refine isSemimartingale_of_locally hX hX_cadlag ⟨σ, ⟨⟨hσ, ae_of_all _ fun ω ↦ ?_⟩,
    ae_of_all _ fun ω ↦ monotone_controlTime A _ ω⟩, fun k ↦ ?_⟩
  · exact (WithTop.tendsto_nhds_top_iff _).2 fun t ↦ eventually_lt_controlTime hA.monotone
      hA.isRightContinuous (lintegral_one_Ioc_ne_top hA.monotone hA.isRightContinuous) ω t
  · rw [stoppedProcess_indicator_eq_stopIndicator, ← stopIndicator_stoppedProcess]
    exact (h_stop k).stopIndicator (hσ k)

/-- **Characterization of real semimartingales by control processes** (Métivier, 23.11 and 23.14):
a real adapted process with càdlàg paths is a semimartingale if and only if it has a control
process for the elementary integral. -/
theorem isSemimartingale_iff_exists_isControlProcess (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  ⟨fun h ↦ h.exists_isControlProcess _, fun ⟨_, hA⟩ ↦ hA.isSemimartingale hX hX_cadlag⟩

end Control

section Examples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  isSemimartingale_iff_exists_isControlProcess hX hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  isSemimartingale_iff_exists_isControlProcess hX hX_cadlag

end Examples

end ProbabilityTheory
