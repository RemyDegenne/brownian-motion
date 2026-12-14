/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.Topology
public import BrownianMotion.Compensator.PredictableLocallyIntegrable
public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.SemimartingaleIntegral.MartingaleControl

/-! # Domination of increasing processes

Inequalities of Lenglart type bounding the probability that an increasing process `C` is large by
the probability that a process `U` dominating it in expectation is large: if `U = L + C` with `L` a
local martingale and `U ≤ g` up to a stopping time `ρ`, for an integrable `g ≥ 0`, then
`P(C_T ≥ b) ≤ P(ρ ≤ T) + E[g] / b`. Stopping at the first exit `ρ` of `U` from the ball of radius
`a` turns this into a bound in probability on `sup_{t ≤ T} |U_t|`, when the jumps of `U` are bounded
by `c`: `|U| < a` before `ρ` and `|U| ≤ a + c` at `ρ`, so that `g = a + c 1_{ρ ≤ T}` and the jump
bound only contributes on the event where `U` leaves the ball.

## Main statements

* `ProbabilityTheory.measure_le_add_div_of_lintegral_stopIndicator_le`: the bound
  `P(C_T ≥ b) ≤ P(ρ ≤ T) + B / b` when `E[C_{T ∧ ρ ∧ σ k}] ≤ B` along stopping times `σ k → ⊤`.
* `ProbabilityTheory.measure_le_add_div_of_isLocalMartingale_of_le`: the bound
  `P(C_T ≥ b) ≤ P(ρ ≤ T) + E[g] / b` for `U = L + C` with `L` a local martingale and `U ≤ g` up to
  `ρ`.
* `ProbabilityTheory.exists_isStoppingTime_abs_lt_and_abs_le_add`: the first time at which
  `|U| ≥ a`, for `U` with jumps bounded by `c`, is a stopping time before which `|U| < a` and up to
  which `|U| ≤ a + c`.
* `ProbabilityTheory.measure_le_add_add_mul_div_of_jump_le`: for `U = L + C` with jumps bounded by
  `c` and `p = P(sup_{t ≤ T} |U_t| ≥ a)`, `P(C_T ≥ b) ≤ p + (a P(Ω) + c p) / b`.
* `ProbabilityTheory.measure_le_add_mul_add_mul_div_of_isLocallySquareIntegrable`: for a locally
  square-integrable martingale `W` with jumps bounded by `c` and `p = P(sup_{t ≤ T} |W_t| ≥ a)`,
  `P(⟨W⟩_T + ∑_{s ≤ T} |ΔW_s|² ≥ b) ≤ p + 2 (a² P(Ω) + (a + c)² p) / b`.
* `ProbabilityTheory.measure_exists_le_le_add_div_of_dominated`: **Lenglart's inequality**, for a
  process `X` dominated by an increasing process `A` at the stopping times,
  `P(∃ t ≤ T, X_t ≥ ε) ≤ (η P(Ω) + E[sup_{t ≤ T} ΔA_t]) / ε + P(A_T ≥ η)`, and without the jump
  term for a predictable `A`
  (`ProbabilityTheory.measure_exists_le_le_add_div_of_dominated_of_isStronglyPredictable`).
* `ProbabilityTheory.measure_eq_top_eq_zero_of_forall_measure_le`: a limit of an increasing
  sequence of random variables bounded in probability uniformly is almost surely finite.

## References

* E. Lenglart, *Relation de domination entre deux processus*, Ann. Inst. H. Poincaré, 1977.
* J. Jacod, A. Shiryaev, *Limit Theorems for Stochastic Processes*, I.3.30.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section BoundedInProbability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- TODO: unused
/-- If the random variables `G n` increase to `F` and are bounded in probability uniformly in `n`,
in the form `P(G n ≥ b) ≤ δ + c / b` for every `δ > 0`, some `c < ∞` and all `b`, then `F` is
almost surely finite. -/
lemma measure_eq_top_eq_zero_of_forall_measure_le {G : ℕ → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞}
    (hG : ∀ ω, Monotone (G · ω)) (hF : ∀ ω, F ω = ⨆ n, G n ω)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      ∀ b : ℝ≥0∞, b ≠ 0 → ∀ n, P {ω | b ≤ G n ω} ≤ δ + c / b) :
    P {ω | F ω = ∞} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  have hδ : 0 < δ := ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne')
  have hδ_top : δ ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)
  obtain ⟨c, hc, h_bound⟩ := h δ hδ
  set b : ℝ≥0∞ := c / δ + 1 with hb_def
  have hb : b ≠ 0 := by simp [hb_def]
  have hb_top : b < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.div_lt_top hc hδ.ne', ENNReal.one_lt_top⟩
  have hcb : c / b ≤ δ := by
    refine ENNReal.div_le_of_le_mul ?_
    calc c = δ * (c / δ) := (ENNReal.mul_div_cancel hδ.ne' hδ_top).symm
      _ ≤ δ * b := mul_le_mul' le_rfl le_self_add
  have h_sub : {ω | F ω = ∞} ⊆ ⋃ n, {ω | b ≤ G n ω} := fun ω hω ↦ by
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show b < ⨆ n, G n ω by
      rw [← hF ω, show F ω = ∞ from hω]
      exact hb_top)
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have h_mono : Monotone fun n ↦ {ω | b ≤ G n ω} := fun n m hnm ω hω ↦ le_trans hω (hG ω hnm)
  calc P {ω | F ω = ∞} ≤ P (⋃ n, {ω | b ≤ G n ω}) := measure_mono h_sub
    _ = ⨆ n, P {ω | b ≤ G n ω} := h_mono.measure_iUnion
    _ ≤ δ + δ := iSup_le fun n ↦ (h_bound b hb n).trans (add_le_add le_rfl hcb)
    _ = ε := ENNReal.add_halves _

end BoundedInProbability

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The left value `y t - Δ y t` of a càdlàg function obeys a bound on `y` on `[⊥, t)` and at
`⊥`. -/
lemma _root_.IsCadlag.norm_sub_jump_le_of_forall_lt {E : Type*} [NormedAddCommGroup E]
    {y : ι → E} (hy : IsCadlag y) {t : ι} {C : ℝ} (hC : ∀ s < t, ‖y s‖ ≤ C)
    (h_bot : ‖y ⊥‖ ≤ C) : ‖y t - Δ y t‖ ≤ C := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simpa [jump_bot] using h_bot
  by_cases hcov : ∃ p, p ⋖ t
  · obtain ⟨p, hp⟩ := hcov
    rw [jump_of_covBy hp, sub_sub_cancel]
    exact hC p hp.lt
  push Not at hcov
  rw [jump_of_not_covBy hcov, sub_sub_cancel]
  have h_ne : 𝓝[<] t ≠ ⊥ := by
    rw [Ne, nhdsLT_eq_bot_iff, not_or, isBot_iff_eq_bot]
    exact ⟨ht, fun ⟨p, hp⟩ ↦ hcov p hp⟩
  have : (𝓝[<] t).NeBot := ⟨h_ne⟩
  obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT t
  rw [leftLim_eq_of_tendsto hl]
  exact le_of_tendsto hl.norm (eventually_nhdsWithin_of_forall fun s hs ↦ hC s hs)

omit [MeasurableSpace ι] [BorelSpace ι] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
/-- **Domination by stopped expectations**: let `C` be an adapted process with right-continuous
paths, `ρ` a stopping time and `σ k` stopping times tending to `⊤` almost surely. If
`E[1_{ρ ⊓ σ k > ⊥} C_{T ∧ ρ ∧ σ k}] ≤ B` for every `k`, then `P(C_T ≥ b) ≤ P(ρ ≤ T) + B / b`. -/
lemma measure_le_add_div_of_lintegral_stopIndicator_le {C : ι → Ω → ℝ}
    (hC : StronglyAdapted 𝓕 C) (hC_rc : ∀ ω, IsRightContinuous (C · ω))
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) {σ : ℕ → Ω → WithTop ι}
    (hσ : ∀ k, IsStoppingTime 𝓕 (σ k)) (hσ_top : ∀ᵐ ω ∂P, Tendsto (σ · ω) atTop (𝓝 ⊤))
    (T : ι) {B : ℝ≥0∞}
    (hB : ∀ k, ∫⁻ ω, ENNReal.ofReal (stopIndicator (ρ ⊓ σ k) C T ω) ∂P ≤ B) {b : ℝ≥0∞}
    (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (C T ω)} ≤ P {ω | ρ ω ≤ T} + B / b := by
  set τ : ℕ → Ω → WithTop ι := fun k ↦ ρ ⊓ σ k with hτ_def
  have hτ (k : ℕ) : IsStoppingTime 𝓕 (τ k) := hρ.min (hσ k)
  have hCk_meas (k : ℕ) : StronglyMeasurable (stopIndicator (τ k) C T) :=
    ((stronglyAdapted_stopIndicator hC hC_rc (hτ k)) T).mono (𝓕.le T)
  -- letting `k → ∞`, `E[C_{T ∧ ρ}] ≤ B`
  have h_lim : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, stopIndicator (τ k) C T ω = stopIndicator ρ C T ω := by
    filter_upwards [hσ_top] with ω hω
    filter_upwards [hω.eventually_const_lt (WithTop.coe_lt_top T)] with k hk
    have h1 : min (T : WithTop ι) (ρ ω ⊓ σ k ω) = min (T : WithTop ι) (ρ ω) := by
      rw [← min_assoc, min_comm (T : WithTop ι) (ρ ω), min_assoc, min_eq_left hk.le, min_comm]
    have h2 : (⊥ < ρ ω ⊓ σ k ω) ↔ ⊥ < ρ ω := by
      rw [lt_inf_iff]
      exact and_iff_left (bot_le.trans_lt hk)
    simp only [stopIndicator_apply, hτ_def, Pi.inf_apply, h1, h2]
  have h_fatou : ∫⁻ ω, ENNReal.ofReal (stopIndicator ρ C T ω) ∂P ≤ B := by
    calc ∫⁻ ω, ENNReal.ofReal (stopIndicator ρ C T ω) ∂P
        = ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (stopIndicator (τ k) C T ω)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_lim] with ω hω
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hω] with k hk
          rw [hk]
      _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (stopIndicator (τ k) C T ω) ∂P) atTop :=
          lintegral_liminf_le fun k ↦ (hCk_meas k).measurable.ennreal_ofReal
      _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hB)
  -- conclusion by Markov's inequality
  have hCρ_meas : StronglyMeasurable (stopIndicator ρ C T) :=
    ((stronglyAdapted_stopIndicator hC hC_rc hρ) T).mono (𝓕.le T)
  calc P {ω | b ≤ ENNReal.ofReal (C T ω)}
      ≤ P ({ω | ρ ω ≤ T} ∪ {ω | b ≤ ENNReal.ofReal (stopIndicator ρ C T ω)}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_cases hρT : ρ ω ≤ T
        · exact Or.inl hρT
        · right
          change b ≤ _
          rw [stopIndicator_apply_of_lt (not_le.1 hρT)]
          exact hω
    _ ≤ P {ω | ρ ω ≤ T} + P {ω | b ≤ ENNReal.ofReal (stopIndicator ρ C T ω)} :=
        measure_union_le _ _
    _ ≤ P {ω | ρ ω ≤ T} + B / b := by
        refine add_le_add le_rfl ?_
        rcases eq_or_ne b ∞ with rfl | hb_top
        · simp
        exact (meas_ge_le_lintegral_div hCρ_meas.measurable.ennreal_ofReal.aemeasurable hb
          hb_top).trans (ENNReal.div_le_div_right h_fatou b)

/-- **Stopping at the first exit from a ball**: for an adapted process `U` with càdlàg paths,
vanishing at `⊥`, with jumps bounded by `c`, the first time `ρ` at which `|U| ≥ a` is a stopping
time, `|U| < a` before `ρ`, `|U| ≤ a + c` up to `ρ`, and `|U_t| ≥ a` for some `t ≤ T` on
`{ρ ≤ T}`. -/
lemma exists_isStoppingTime_abs_lt_and_abs_le_add {U : ι → Ω → ℝ} (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (hU_bot : ∀ᵐ ω ∂P, U ⊥ ω = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (U · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧
      (∀ ω (t : ι), (t : WithTop ι) < ρ ω → |U t ω| < a) ∧
      (∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ ρ ω → |U t ω| ≤ a + c) ∧
      ∀ ω (T : ι), ρ ω ≤ T → ∃ t ≤ T, a ≤ |U t ω| := by
  have hU_prog : IsStronglyProgressive 𝓕 fun t ω ↦ ‖U t ω‖ := fun i ↦
    ((hU.isStronglyProgressive_of_rightContinuous fun ω ↦ (hU_cadlag ω).isRightContinuous) i).norm
  set ρ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (fun t ↦ ‖U t ω‖) (Ici a) ⊥
  have hρ : IsStoppingTime 𝓕 ρ := hU_prog.isStoppingTime_hittingAfter P measurableSet_Ici ⊥
  -- before `ρ`, `|U| < a`
  have h_lt (ω : Ω) (t : ι) (ht : (t : WithTop ι) < ρ ω) : |U t ω| < a := by
    by_contra h
    rw [not_lt] at h
    exact absurd (Function.hittingAfter_le_of_mem (f := fun t ↦ ‖U t ω‖) bot_le
      (show ‖U t ω‖ ∈ Ici a from h)) (not_le.2 ht)
  refine ⟨ρ, hρ, h_lt, ?_, fun ω T hρT ↦ ?_⟩
  · filter_upwards [hU_bot, hc] with ω h_bot hω t ht
    rcases ht.lt_or_eq with ht | ht
    · exact (h_lt ω t ht).le.trans (le_add_of_nonneg_right hc0)
    have h_left : ‖U t ω - Δ (U · ω) t‖ ≤ a :=
      (hU_cadlag ω).norm_sub_jump_le_of_forall_lt (fun s hs ↦
        (h_lt ω s ((WithTop.coe_lt_coe.2 hs).trans_eq ht)).le) (by simpa [h_bot] using ha)
    calc |U t ω| = ‖(U t ω - Δ (U · ω) t) + Δ (U · ω) t‖ := by rw [sub_add_cancel, Real.norm_eq_abs]
      _ ≤ ‖U t ω - Δ (U · ω) t‖ + ‖Δ (U · ω) t‖ := norm_add_le _ _
      _ ≤ a + c := add_le_add h_left ((Real.norm_eq_abs _).trans_le (hω t))
  · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hρT)
    refine ⟨x, WithTop.coe_le_coe.1 (hx ▸ hρT), ?_⟩
    have h_mem := Function.hittingAfter_mem_of_isClosed (f := fun t ↦ ‖U t ω‖)
      (fun s ↦ (continuous_norm.continuousAt).comp_continuousWithinAt
        ((hU_cadlag ω).isRightContinuous s)) isClosed_Ici hx.symm
    simpa [Real.norm_eq_abs] using h_mem

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **Domination of an increasing process by an integrable bound**: let `U = L + C` up to
indistinguishability, with `L` a local martingale vanishing at `⊥` and `C` an adapted process
with nonnegative right-continuous paths. If `U_t ≤ g` for `t ≤ T` up to a stopping time `ρ`, for a
nonnegative integrable `g`, then `P(C_T ≥ b) ≤ P(ρ ≤ T) + E[g] / b`. -/
lemma measure_le_add_div_of_isLocalMartingale_of_le {U L C : ι → Ω → ℝ}
    (hL : IsLocalMartingale L 𝓕 P) (hL_bot : ∀ᵐ ω ∂P, L ⊥ ω = 0) (hC : StronglyAdapted 𝓕 C)
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_nonneg : ∀ t ω, 0 ≤ C t ω)
    (hULC : ∀ᵐ ω ∂P, ∀ t, U t ω = L t ω + C t ω)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (T : ι) {g : Ω → ℝ} (hg : Integrable g P)
    (hg0 : ∀ ω, 0 ≤ g ω)
    (hUg : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ ρ ω → t ≤ T → U t ω ≤ g ω) {b : ℝ≥0∞}
    (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (C T ω)}
      ≤ P {ω | ρ ω ≤ T} + (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) / b := by
  obtain ⟨σ, hσ, hσL⟩ := locally_iff_stopIndicator.1 hL
  -- the stopped processes at `ρ ⊓ σ k`
  set τ : ℕ → Ω → WithTop ι := fun k ↦ ρ ⊓ σ k
  have hτ (k : ℕ) : IsStoppingTime 𝓕 (τ k) := hρ.min (hσ.isStoppingTime k)
  have hM (k : ℕ) : Martingale (stopIndicator (τ k) L) 𝓕 P :=
    (isStable_martingale.stopIndicator_of_le (hσL k) (hτ k) fun _ ↦ inf_le_right).1
  have hCk_meas (k : ℕ) : StronglyMeasurable (stopIndicator (τ k) C T) :=
    ((stronglyAdapted_stopIndicator hC hC_rc (hτ k)) T).mono (𝓕.le T)
  have hU_le (k : ℕ) : ∀ᵐ ω ∂P, stopIndicator (τ k) U T ω ≤ g ω := by
    filter_upwards [hUg] with ω hω
    rw [stopIndicator_apply]
    split_ifs with h
    · have h_ne : min (T : WithTop ι) (τ k ω) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (WithTop.coe_lt_top T)).ne
      refine hω _ ?_ ?_
      · rw [WithTop.coe_untopA h_ne]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [← WithTop.coe_le_coe, WithTop.coe_untopA h_ne]
        exact min_le_left _ _
    · exact hg0 ω
  have h_sum (k : ℕ) : ∀ᵐ ω ∂P, stopIndicator (τ k) U T ω
      = stopIndicator (τ k) L T ω + stopIndicator (τ k) C T ω := by
    filter_upwards [hULC] with ω hω
    simp only [stopIndicator_apply]
    split_ifs
    · exact hω _
    · simp
  -- `E[C_{T ∧ ρ ∧ σ k}] ≤ E[g]`
  have h_int_L (k : ℕ) : Integrable (stopIndicator (τ k) L T) P := (hM k).integrable T
  have h_mean (k : ℕ) : ∫ ω, stopIndicator (τ k) L T ω ∂P = 0 := by
    rw [← setIntegral_univ, ← (hM k).setIntegral_eq bot_le MeasurableSet.univ, setIntegral_univ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hL_bot] with ω hω
    rw [stopIndicator_apply]
    split_ifs
    · have h_min : min ((⊥ : ι) : WithTop ι) (τ k ω) = ((⊥ : ι) : WithTop ι) :=
        min_eq_left (by simp)
      rw [h_min, WithTop.untopA_coe, hω]
      rfl
    · rfl
  have h_C_le (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (stopIndicator (τ k) C T ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
    have hCk_nonneg (ω : Ω) : 0 ≤ stopIndicator (τ k) C T ω := by
      rw [stopIndicator_apply]
      split_ifs
      · exact hC_nonneg _ ω
      · exact le_rfl
    have hCk_int : Integrable (stopIndicator (τ k) C T) P := by
      refine Integrable.mono' ((h_int_L k).norm.add hg) (hCk_meas k).aestronglyMeasurable ?_
      filter_upwards [h_sum k, hU_le k] with ω h1 h2
      rw [Real.norm_of_nonneg (hCk_nonneg ω), Pi.add_apply, Real.norm_eq_abs]
      linarith [neg_abs_le (stopIndicator (τ k) L T ω)]
    rw [← ofReal_integral_eq_lintegral_ofReal hCk_int (ae_of_all _ hCk_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hUk_int : Integrable (stopIndicator (τ k) U T) P :=
      ((h_int_L k).add hCk_int).congr (by filter_upwards [h_sum k] with ω hω using hω.symm)
    calc ∫ ω, stopIndicator (τ k) C T ω ∂P
        = ∫ ω, (stopIndicator (τ k) U T ω - stopIndicator (τ k) L T ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [h_sum k] with ω hω
          rw [hω]
          ring
      _ = ∫ ω, stopIndicator (τ k) U T ω ∂P := by
          rw [integral_sub hUk_int (h_int_L k), h_mean k, sub_zero]
      _ ≤ ∫ ω, g ω ∂P := integral_mono_ae hUk_int hg (hU_le k)
  exact measure_le_add_div_of_lintegral_stopIndicator_le hC hC_rc hρ hσ.isStoppingTime
    hσ.tendsto_top T h_C_le hb

/-- **Domination of an increasing process, with bounded jumps**: let `U = L + C` up to
indistinguishability, with `L` a local martingale vanishing at `⊥` and `C` an adapted process with
nonnegative right-continuous paths, and let `U` have càdlàg paths vanishing at `⊥` and jumps
bounded by `c`. For `a ≥ 0`, with `p = P(sup_{t ≤ T} |U_t| ≥ a)`,
`P(C_T ≥ b) ≤ p + (a P(Ω) + c p) / b`: the jump bound only matters on the event where `U` leaves
the ball of radius `a`. -/
lemma measure_le_add_add_mul_div_of_jump_le {U L C : ι → Ω → ℝ}
    (hL : IsLocalMartingale L 𝓕 P) (hL_bot : ∀ᵐ ω ∂P, L ⊥ ω = 0) (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (hU_bot : ∀ᵐ ω ∂P, U ⊥ ω = 0)
    (hC : StronglyAdapted 𝓕 C) (hC_rc : ∀ ω, IsRightContinuous (C · ω))
    (hC_nonneg : ∀ t ω, 0 ≤ C t ω) (hULC : ∀ᵐ ω ∂P, ∀ t, U t ω = L t ω + C t ω) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (U · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) (T : ι)
    {b : ℝ≥0∞} (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (C T ω)} ≤
      P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ}
        + (ENNReal.ofReal a * P univ + ENNReal.ofReal c
          * P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ}) / b := by
  obtain ⟨ρ, hρ, hρ_lt, hρ_le, hρ_T⟩ :=
    exists_isStoppingTime_abs_lt_and_abs_le_add hU hU_cadlag hU_bot hc0 hc ha
  set S : Set Ω := {ω | ρ ω ≤ T}
  have hS : MeasurableSet S := 𝓕.le T _ (hρ.measurableSet_le T)
  have hS_le : P S ≤ P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ} := by
    refine measure_mono fun ω hω ↦ ?_
    obtain ⟨t, htT, ht⟩ := hρ_T ω T hω
    change ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ
    refine le_trans ?_ (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖U t ω‖ₑ) t htT)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ht
  -- the bound `g = a + c 1_{ρ ≤ T}`
  set g : Ω → ℝ := fun ω ↦ a + S.indicator (fun _ ↦ c) ω with hg_def
  have hg : Integrable g P := (integrable_const a).add ((integrable_const c).indicator hS)
  have hg0 (ω : Ω) : 0 ≤ g ω := add_nonneg ha (Set.indicator_nonneg (fun _ _ ↦ hc0) ω)
  have hUg : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ ρ ω → t ≤ T → U t ω ≤ g ω := by
    filter_upwards [hρ_le] with ω hω t ht htT
    change U t ω ≤ a + S.indicator (fun _ ↦ c) ω
    by_cases hωS : ω ∈ S
    · rw [indicator_of_mem hωS]
      exact (le_abs_self _).trans (hω t ht)
    · rw [indicator_of_notMem hωS, add_zero]
      exact (le_abs_self _).trans
        (hρ_lt ω t ((WithTop.coe_le_coe.2 htT).trans_lt (not_le.1 hωS))).le
  have h_int : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P
      = ENNReal.ofReal a * P univ + ENNReal.ofReal c * P S := by
    have h_eq (ω : Ω) : ENNReal.ofReal (g ω)
        = ENNReal.ofReal a + S.indicator (fun _ ↦ ENNReal.ofReal c) ω := by
      rw [hg_def, ENNReal.ofReal_add ha (Set.indicator_nonneg (fun _ _ ↦ hc0) ω)]
      by_cases hωS : ω ∈ S <;> simp [hωS]
    simp_rw [h_eq]
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hS]
  calc P {ω | b ≤ ENNReal.ofReal (C T ω)}
      ≤ P S + (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) / b :=
        measure_le_add_div_of_isLocalMartingale_of_le hL hL_bot hC hC_rc hC_nonneg hULC hρ T hg
          hg0 hUg hb
    _ ≤ _ := by
        rw [h_int]
        gcongr

/-- **Domination of the quadratic variations** of a locally square-integrable martingale `W`
vanishing at `⊥`, with jumps bounded by `c`: for `a ≥ 0`, with `p = P(sup_{t ≤ T} |W_t| ≥ a)`,
`P(⟨W⟩_T + ∑_{s ≤ T} |ΔW_s|² ≥ b) ≤ p + 2 (a² P(Ω) + (a + c)² p) / b`. -/
lemma measure_le_add_mul_add_mul_div_of_isLocallySquareIntegrable {W : ι → Ω → ℝ}
    (hW : IsLocallySquareIntegrable W 𝓕 P) (hW_ad : StronglyAdapted 𝓕 W)
    (hW_cadlag : ∀ ω, IsCadlag (W · ω)) (hW_bot : ∀ᵐ ω ∂P, W ⊥ ω = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (W · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) (T : ι) {b : ℝ≥0∞}
    (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (predQuadVariation W P 𝓕 T ω + jumpSqSumReal W T ω)} ≤
      P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ}
        + 2 * (ENNReal.ofReal (a ^ 2) * P univ + ENNReal.ofReal ((a + c) ^ 2)
          * P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ}) / b := by
  obtain ⟨ρ, hρ, hρ_lt, hρ_le, hρ_T⟩ :=
    exists_isStoppingTime_abs_lt_and_abs_le_add hW_ad hW_cadlag hW_bot hc0 hc ha
  obtain ⟨σ, hσ, hσW⟩ := locally_iff_stopIndicator.1 hW
  have h_fin := hW.ae_jumpSqSum_ne_top
  set S : Set Ω := {ω | ρ ω ≤ T}
  have hS : MeasurableSet S := 𝓕.le T _ (hρ.measurableSet_le T)
  have hS_le : P S ≤ P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ} := by
    refine measure_mono fun ω hω ↦ ?_
    obtain ⟨t, htT, ht⟩ := hρ_T ω T hω
    change ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ
    refine le_trans ?_ (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖W t ω‖ₑ) t htT)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ht
  set C : ι → Ω → ℝ := fun t ω ↦ predQuadVariation W P 𝓕 t ω + jumpSqSumReal W t ω
  have hC : StronglyAdapted 𝓕 C :=
    isStronglyPredictable_predQuadVariation.stronglyAdapted.add
      (hW_ad.jumpSqSumReal hW_cadlag h_fin)
  have hC_rc (ω : Ω) : IsRightContinuous (C · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous.add (isRightContinuous_jumpSqSumReal ω)
  set B₀ : ℝ≥0∞ := ENNReal.ofReal (a ^ 2) * P univ + ENNReal.ofReal ((a + c) ^ 2) * P S
  refine (measure_le_add_div_of_lintegral_stopIndicator_le hC hC_rc hρ hσ.isStoppingTime
    hσ.tendsto_top T (B := 2 * B₀) (fun k ↦ ?_) hb).trans
    (add_le_add hS_le (by gcongr; exact add_le_add le_rfl (mul_le_mul' le_rfl hS_le)))
  -- the stopped martingale `W^τ`, with `τ = ρ ⊓ σ k`
  set τ := ρ ⊓ σ k
  have hτ : IsStoppingTime 𝓕 τ := hρ.min (hσ.isStoppingTime k)
  have hWτ : IsSquareIntegrable (stopIndicator τ W) 𝓕 P :=
    isStable_isSquareIntegrable.stopIndicator_of_le (hσW k) hτ fun _ ↦ inf_le_right
  -- `|W^τ_T| ≤ a` if `ρ > T`, and `≤ a + c` otherwise
  have hWτ_le : ∀ᵐ ω ∂P, ‖stopIndicator τ W T ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (a ^ 2) + S.indicator (fun _ ↦ ENNReal.ofReal ((a + c) ^ 2)) ω := by
    filter_upwards [hρ_le] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    rw [stopIndicator_apply]
    split_ifs with h
    · have h_ne : min (T : WithTop ι) (τ ω) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (WithTop.coe_lt_top T)).ne
      have h_le_ρ : (((min (T : WithTop ι) (τ ω)).untopA : ι) : WithTop ι) ≤ ρ ω := by
        rw [WithTop.coe_untopA h_ne]
        exact (min_le_right _ _).trans (min_le_left _ _)
      by_cases hωS : ω ∈ S
      · rw [indicator_of_mem hωS]
        refine le_add_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2))
        exact hω _ h_le_ρ
      · rw [indicator_of_notMem hωS, add_zero]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
        refine (hρ_lt ω _ (lt_of_le_of_lt ?_ (not_le.1 hωS))).le
        rw [WithTop.coe_untopA h_ne]
        exact min_le_left _ _
    · simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ENNReal.ofReal_zero]
      exact zero_le
  have hWτ_bot : ∀ᵐ ω ∂P, stopIndicator τ W ⊥ ω = 0 := by
    filter_upwards [hW_bot] with ω hω
    rw [stopIndicator_apply]
    split_ifs
    · have h_min : min ((⊥ : ι) : WithTop ι) (τ ω) = ((⊥ : ι) : WithTop ι) :=
        min_eq_left (by simp)
      rw [h_min, WithTop.untopA_coe, hω]
    · rfl
  have h_mass : ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P ≤ B₀ := by
    refine (lintegral_mono_ae hWτ_le).trans (le_of_eq ?_)
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hS]
  -- `E ⟨W^τ⟩_T ≤ E |W^τ_T|²`
  have h_pqv : ∫⁻ ω, ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω) ∂P
      ≤ ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hWτ.integrable_predQuadVariation T)
      (ae_of_all _ fun ω ↦ predQuadVariation_nonneg T ω)]
    have h_sq : Integrable (fun ω ↦ ‖stopIndicator τ W T ω‖ ^ 2) P := hWτ.integrable_sq T
    calc ENNReal.ofReal (∫ ω, predQuadVariation (stopIndicator τ W) P 𝓕 T ω ∂P)
        ≤ ENNReal.ofReal (∫ ω, ‖stopIndicator τ W T ω‖ ^ 2 ∂P) :=
          ENNReal.ofReal_le_ofReal (hWτ.integral_predQuadVariation_le T)
      _ = ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P := by
          rw [ofReal_integral_eq_lintegral_ofReal h_sq (ae_of_all _ fun ω ↦ by positivity)]
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- `E ∑_{s ≤ T} |ΔW^τ_s|² ≤ E |W^τ_T|²`
  have h_jump : ∫⁻ ω, jumpSqSum (stopIndicator τ W) T ω ∂P
      ≤ ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P := by
    refine (hWτ.lintegral_jumpSqSum_le T).trans (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [hWτ_bot] with ω hω
    rw [hω, sub_zero]
  -- the stopped process `C^τ`
  have h_pt : ∀ᵐ ω ∂P, ENNReal.ofReal (stopIndicator τ C T ω)
      ≤ ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω)
        + jumpSqSum (stopIndicator τ W) T ω := by
    filter_upwards [predQuadVariation_stopIndicator hW hW_cadlag hτ, h_fin] with ω hQ hω
    rw [hQ T, jumpSqSum_stopIndicator, stopIndicator_apply, stopIndicator_apply,
      stopIndicator_apply]
    split_ifs
    · refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
      rw [jumpSqSumReal_of_ne_top hω, ENNReal.ofReal_toReal (hω _)]
    · simp
  calc ∫⁻ ω, ENNReal.ofReal (stopIndicator τ C T ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω)
        + jumpSqSum (stopIndicator τ W) T ω) ∂P := lintegral_mono_ae h_pt
    _ = ∫⁻ ω, ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω) ∂P
        + ∫⁻ ω, jumpSqSum (stopIndicator τ W) T ω ∂P :=
      lintegral_add_left ((isStronglyPredictable_predQuadVariation.stronglyAdapted T).mono
        (𝓕.le T)).measurable.ennreal_ofReal _
    _ ≤ B₀ + B₀ := add_le_add (h_pqv.trans h_mass) (h_jump.trans h_mass)
    _ = 2 * B₀ := (two_mul _).symm

/-! ### Lenglart's inequality -/

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
/-- If a right-continuous path `x` reaches `[ε, ∞)` at a time `t ≤ T`, then `x ≥ ε` at the time
`S ∧ u ∧ T`, where `S` is the first time at which `x ≥ ε` and `u ≥ T`. -/
lemma le_apply_untopA_min_hittingAfter {x : ι → ℝ} (hx : IsRightContinuous x) {ε : ℝ} {t T : ι}
    (htT : t ≤ T) (ht : ε ≤ x t) {u : WithTop ι} (hu : (T : WithTop ι) ≤ u) :
    ε ≤ x (min (min (Function.hittingAfter x (Ici ε) ⊥) u) T).untopA := by
  have hSt : Function.hittingAfter x (Ici ε) ⊥ ≤ t :=
    Function.hittingAfter_le_of_mem bot_le (show x t ∈ Ici ε from ht)
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hSt)
  have hsT : (s : WithTop ι) ≤ T := hs ▸ hSt.trans (WithTop.coe_le_coe.2 htT)
  rw [← hs, min_eq_left (hsT.trans hu), min_eq_left hsT, WithTop.untopA_coe]
  exact Function.hittingAfter_mem_of_isClosed hx isClosed_Ici hs.symm

-- TODO: unused
omit [IsFiniteMeasure P] in
/-- **Lenglart's inequality** (Lenglart 1977, Jacod–Shiryaev I.3.30): let `X` be an adapted
process with right-continuous paths, dominated by an adapted process `A` with nondecreasing
right-continuous paths and `A_⊥ = 0`, in the sense that `E[X_τ] ≤ E[A_τ]` for every stopping time
`τ ≤ T`. Then for `ε, η > 0`,
`P(∃ t ≤ T, X_t ≥ ε) ≤ (η P(Ω) + E[sup_{t ≤ T} ΔA_t]) / ε + P(A_T ≥ η)`.

The proof applies the domination at `τ = S ∧ R ∧ T`, where `S` is the first time at which
`X ≥ ε` and `R` the first time at which `A ≥ η`: on `{A_T < η}`, `R > T` and `X_τ ≥ ε` as soon as
`X` reaches `ε` before `T`, while `A_τ ≤ η + ΔA_R` on `{τ = R}` and `A_τ < η` otherwise. -/
theorem measure_exists_le_le_add_div_of_dominated [SFinite P] {X A : ι → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X)
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hA : StronglyAdapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_bot : ∀ ω, A ⊥ ω = 0) (T : ι)
    (h_dom : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (stoppedValue A τ ω) ∂P)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    P {ω | ∃ t ≤ T, ε ≤ X t ω}
      ≤ (ENNReal.ofReal η * P univ + ∫⁻ ω, ⨆ t ≤ T, ENNReal.ofReal (Δ (A · ω) t) ∂P)
          / ENNReal.ofReal ε + P {ω | η ≤ A T ω} := by
  have hX_prog : IsStronglyProgressive 𝓕 X := hX.isStronglyProgressive_of_rightContinuous hX_rc
  have hA_prog : IsStronglyProgressive 𝓕 A := hA.isStronglyProgressive_of_rightContinuous hA_rc
  have hA_nonneg (t : ι) (ω : Ω) : 0 ≤ A t ω := (hA_bot ω).symm.trans_le (hA_mono ω bot_le)
  -- the first times `S` at which `X ≥ ε` and `R` at which `A ≥ η`, and `τ = S ∧ R ∧ T`
  set S : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (X · ω) (Ici ε) ⊥
  set R : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (A · ω) (Ici η) ⊥
  have hS : IsStoppingTime 𝓕 S := hX_prog.isStoppingTime_hittingAfter P measurableSet_Ici ⊥
  have hR : IsStoppingTime 𝓕 R := hA_prog.isStoppingTime_hittingAfter P measurableSet_Ici ⊥
  set τ : Ω → WithTop ι := fun ω ↦ min (min (S ω) (R ω)) T
  have hτ : IsStoppingTime 𝓕 τ := (hS.min hR).min (isStoppingTime_const 𝓕 T)
  have hτ_le (ω : Ω) : τ ω ≤ T := min_le_right _ _
  -- before `R`, `A < η`
  have hA_lt (ω : Ω) (t : ι) (ht : (t : WithTop ι) < R ω) : A t ω < η :=
    not_le.1 fun h ↦ (not_le.2 ht) (Function.hittingAfter_le_of_mem (f := (A · ω)) bot_le
      (show A t ω ∈ Ici η from h))
  -- the bound `A_τ ≤ η + sup_{t ≤ T} ΔA_t`
  have h_bound (ω : Ω) : ENNReal.ofReal (stoppedValue A τ ω)
      ≤ ENNReal.ofReal η + ⨆ t ≤ T, ENNReal.ofReal (Δ (A · ω) t) := by
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le ω))
    have huT : u ≤ T := WithTop.coe_le_coe.1 (hu ▸ hτ_le ω)
    have huR : (u : WithTop ι) ≤ R ω := hu ▸ (min_le_left _ _).trans (min_le_right _ _)
    rw [stoppedValue, ← hu, WithTop.untopA_coe]
    rcases huR.lt_or_eq with huR | huR
    · exact (ENNReal.ofReal_le_ofReal (hA_lt ω u huR).le).trans le_self_add
    -- at `u = R`, the left value of `A` is at most `η`
    have hA_fv : HasFiniteVariation A :=
      ⟨hA_rc, fun ω ↦ ((hA_mono ω).monotoneOn _).locallyBoundedVariationOn⟩
    have h_left : ‖A u ω - Δ (A · ω) u‖ ≤ η :=
      (hA_fv.isCadlag ω).norm_sub_jump_le_of_forall_lt (fun s hs ↦ by
        rw [Real.norm_of_nonneg (hA_nonneg s ω)]
        exact (hA_lt ω s ((WithTop.coe_lt_coe.2 hs).trans_eq huR)).le)
        (by rw [hA_bot, norm_zero]; exact hη.le)
    calc ENNReal.ofReal (A u ω)
        = ENNReal.ofReal ((A u ω - Δ (A · ω) u) + Δ (A · ω) u) := by rw [sub_add_cancel]
      _ ≤ ENNReal.ofReal (A u ω - Δ (A · ω) u) + ENNReal.ofReal (Δ (A · ω) u) :=
          ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal η + ⨆ t ≤ T, ENNReal.ofReal (Δ (A · ω) t) :=
          add_le_add (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
            (by simpa [Real.norm_eq_abs] using h_left)))
            (le_iSup₂_of_le (f := fun t (_ : t ≤ T) ↦ ENNReal.ofReal (Δ (A · ω) t)) u huT le_rfl)
  -- outside `{A_T ≥ η}`, `X_τ ≥ ε` as soon as `X` reaches `ε` before `T`
  have h_sub : {ω | ∃ t ≤ T, ε ≤ X t ω}
      ⊆ {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (stoppedValue X τ ω)} ∪ {ω | η ≤ A T ω} := by
    rintro ω ⟨t, htT, ht⟩
    by_cases hAT : η ≤ A T ω
    · exact Or.inr hAT
    left
    have hRT : (T : WithTop ι) < R ω := by
      refine not_le.1 fun h ↦ hAT ?_
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      have h_mem := Function.hittingAfter_mem_of_isClosed (hA_rc ω) isClosed_Ici hr.symm
      exact h_mem.trans (hA_mono ω (WithTop.coe_le_coe.1 (hr ▸ h)))
    exact ENNReal.ofReal_le_ofReal
      (le_apply_untopA_min_hittingAfter (hX_rc ω) htT ht hRT.le)
  have hXτ_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (stoppedValue X τ ω)) P :=
    ((stronglyMeasurable_stoppedValue_of_le hX_prog hτ hτ_le).mono
      (𝓕.le T)).measurable
      |>.ennreal_ofReal.aemeasurable
  calc P {ω | ∃ t ≤ T, ε ≤ X t ω}
      ≤ P {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (stoppedValue X τ ω)} + P {ω | η ≤ A T ω} :=
        (measure_mono h_sub).trans (measure_union_le _ _)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂P) / ENNReal.ofReal ε
          + P {ω | η ≤ A T ω} :=
        add_le_add (meas_ge_le_lintegral_div hXτ_meas (ENNReal.ofReal_pos.2 hε).ne'
          ENNReal.ofReal_ne_top) le_rfl
    _ ≤ (∫⁻ ω, ENNReal.ofReal (stoppedValue A τ ω) ∂P) / ENNReal.ofReal ε
          + P {ω | η ≤ A T ω} :=
        add_le_add (ENNReal.div_le_div_right (h_dom τ hτ hτ_le) _) le_rfl
    _ ≤ _ := by
        refine add_le_add (ENNReal.div_le_div_right ((lintegral_mono h_bound).trans_eq ?_) _) le_rfl
        rw [lintegral_add_left measurable_const, lintegral_const]

-- TODO: unused
/-- **Lenglart's inequality for a predictable dominating process** (Lenglart 1977, Jacod–Shiryaev
I.3.30): let `X` be an adapted process with right-continuous paths, dominated by a predictable
process `A` with nondecreasing right-continuous paths and `A_⊥ = 0`, in the sense that
`E[X_τ] ≤ E[A_τ]` for every stopping time `τ ≤ T`. Then for `ε, η > 0`,
`P(∃ t ≤ T, X_t ≥ ε) ≤ η P(Ω) / ε + P(A_T ≥ η)`.

The first time `R` at which `A ≥ η` is a predictable time. Along an announcing sequence `σ n` of
`R`, `A_{σ n} < η`, and the domination is applied at `S ∧ σ n ∧ T`, where `S` is the first time
at which `X ≥ ε`. -/
theorem measure_exists_le_le_add_div_of_dominated_of_isStronglyPredictable {X A : ι → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hA : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_bot : ∀ ω, A ⊥ ω = 0) (T : ι)
    (h_dom : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (stoppedValue X τ ω) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (stoppedValue A τ ω) ∂P)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    P {ω | ∃ t ≤ T, ε ≤ X t ω}
      ≤ ENNReal.ofReal η * P univ / ENNReal.ofReal ε + P {ω | η ≤ A T ω} := by
  have hX_prog : IsStronglyProgressive 𝓕 X := hX.isStronglyProgressive_of_rightContinuous hX_rc
  -- the first time `S` at which `X ≥ ε`, and an announcing sequence of the first time `R` at
  -- which `A ≥ η`
  set S : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (X · ω) (Ici ε) ⊥
  have hS : IsStoppingTime 𝓕 S := hX_prog.isStoppingTime_hittingAfter P measurableSet_Ici ⊥
  set R := debut {p : ι × Ω | η ≤ A p.1 p.2} ⊥
  obtain ⟨σ, hσ⟩ :=
    (isPredictableTime_debut_setOf_le P hA hA_mono hA_rc η).exists_isAnnouncingSequence P
  have hR_lt (ω : Ω) (t : ι) : (t : WithTop ι) < R ω ↔ A t ω < η :=
    lt_debut_setOf_le_iff hA_mono hA_rc η ω t
  have hR_bot (ω : Ω) : ((⊥ : ι) : WithTop ι) < R ω := (hR_lt ω ⊥).2 (by rw [hA_bot]; exact hη)
  set τ : ℕ → Ω → WithTop ι := fun n ω ↦ min (min (S ω) (σ n ω)) T
  have hτ (n : ℕ) : IsStoppingTime 𝓕 (τ n) :=
    (hS.min (hσ.isStoppingTime n)).min (isStoppingTime_const 𝓕 T)
  have hτ_le (n : ℕ) (ω : Ω) : τ n ω ≤ T := min_le_right _ _
  have hσR (n : ℕ) (ω : Ω) : σ n ω < R ω :=
    (hσ.announces ω).lt (by rw [← WithTop.coe_bot]; exact hR_bot ω) n
  -- `A < η` at the times `τ n`, which are strictly before `R`
  have h_bound (n : ℕ) (ω : Ω) : ENNReal.ofReal (stoppedValue A (τ n) ω) ≤ ENNReal.ofReal η := by
    obtain ⟨u, hu⟩ :=
      WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hτ_le n ω))
    have huσ : (u : WithTop ι) ≤ σ n ω := hu ▸ (min_le_left _ _).trans (min_le_right _ _)
    rw [stoppedValue, ← hu, WithTop.untopA_coe]
    exact ENNReal.ofReal_le_ofReal ((hR_lt ω u).1 (huσ.trans_lt (hσR n ω))).le
  -- outside `{A_T ≥ η}`, `σ n ≥ T` for large `n`, and then `X_{τ n} ≥ ε` if `X` reaches `ε`
  -- before `T`
  set E := {ω | ∃ t ≤ T, ε ≤ X t ω} ∩ {ω | η ≤ A T ω}ᶜ
  set K : ℕ → Set Ω := fun n ↦ E ∩ {ω | (T : WithTop ι) ≤ σ n ω}
  have hK_mono : Monotone K := fun m n hmn ω hω ↦
    ⟨hω.1, hω.2.trans ((hσ.announces ω).monotone hmn)⟩
  have hE_sub : E ⊆ ⋃ n, K n := by
    rintro ω ⟨hω₁, hω₂⟩
    have hTR : (T : WithTop ι) < R ω := (hR_lt ω T).2 (not_le.1 hω₂)
    obtain ⟨n, hn⟩ := (announces_iff.1 (hσ.announces ω)).2.2.2 T hTR
    exact mem_iUnion.2 ⟨n, ⟨hω₁, hω₂⟩, hn⟩
  have hK_sub (n : ℕ) :
      K n ⊆ {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (stoppedValue X (τ n) ω)} := by
    rintro ω ⟨⟨⟨t, htT, ht⟩, -⟩, hσT⟩
    exact ENNReal.ofReal_le_ofReal (le_apply_untopA_min_hittingAfter (hX_rc ω) htT ht hσT)
  -- the bound on each `K n`, from the domination at `τ n`
  have hK_le (n : ℕ) : P (K n) ≤ ENNReal.ofReal η * P univ / ENNReal.ofReal ε := by
    have hXτ_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (stoppedValue X (τ n) ω)) P :=
      ((stronglyMeasurable_stoppedValue_of_le hX_prog (hτ n) (hτ_le n)).mono
        (𝓕.le T)).measurable.ennreal_ofReal.aemeasurable
    calc P (K n)
        ≤ P {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (stoppedValue X (τ n) ω)} :=
          measure_mono (hK_sub n)
      _ ≤ (∫⁻ ω, ENNReal.ofReal (stoppedValue X (τ n) ω) ∂P) / ENNReal.ofReal ε :=
          meas_ge_le_lintegral_div hXτ_meas (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top
      _ ≤ (∫⁻ ω, ENNReal.ofReal (stoppedValue A (τ n) ω) ∂P) / ENNReal.ofReal ε :=
          ENNReal.div_le_div_right (h_dom _ (hτ n) (hτ_le n)) _
      _ ≤ _ := ENNReal.div_le_div_right
          ((lintegral_mono (h_bound n)).trans_eq (lintegral_const _)) _
  calc P {ω | ∃ t ≤ T, ε ≤ X t ω} ≤ P E + P {ω | η ≤ A T ω} := by
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
        by_cases h : η ≤ A T ω
        · exact Or.inr h
        · exact Or.inl ⟨hω, h⟩
    _ ≤ ENNReal.ofReal η * P univ / ENNReal.ofReal ε + P {ω | η ≤ A T ω} :=
        add_le_add ((measure_mono hE_sub).trans
          (hK_mono.measure_iUnion.trans_le (iSup_le hK_le))) le_rfl

end ProbabilityTheory
