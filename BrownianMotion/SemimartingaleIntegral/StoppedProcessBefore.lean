/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.SemimartingaleIntegral.Main
public import BrownianMotion.StochasticIntegral.ElementaryIntegralJump

/-!
# Processes stopped strictly before a stopping time

The process `X^{τ-} = X^τ - ΔX_τ 1_{[[τ, ∞[[}` stopped strictly before a stopping time `τ`
(`stoppedProcessBefore`) has càdlàg paths when `X` has, does not jump at `τ`, and is bounded by any
bound of `X` on `[[⊥, τ[[` when `X` vanishes at `⊥`. It is used in the proof of the
Bichteler–Dellacherie theorem, in `BrownianMotion.BichtelerDellacherie.Theorem`.

## Main definitions

* `stoppedProcessBefore X τ`: the process `X^{τ-} = X^τ - ΔX_τ 1_{[[τ, ∞[[}` stopped strictly before
  `τ`.

## Main statements

* `norm_stoppedProcessBefore_le`: the process stopped strictly before `τ` is bounded by any bound of
  `X` on `[[⊥, τ[[`, when `X` vanishes at `⊥`.
* `SimpleProcess.integral_apply_congr_Iic`, `SimpleProcess.integral_apply_sub_const`: the elementary
  integral at time `t` depends only on the integrator on `Iic t`, and does not see an additive term
  which is constant in time.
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
-- TODO: unused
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
-- TODO: unused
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

end StoppedBefore

end ProbabilityTheory
