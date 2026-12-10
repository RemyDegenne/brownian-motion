/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.Topology
public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.SemimartingaleIntegral.MartingaleControl

/-! # Domination of increasing processes

Inequalities of Lenglart type bounding the probability that an increasing process `C` is large by
the probability that a process `U` dominating it in expectation is large: if `U = L + C` with `L` a
local martingale and `U ≤ K` up to a stopping time `ρ`, then `P(C_T ≥ b) ≤ P(ρ ≤ T) + K P(Ω) / b`.
Stopping at the first exit of `U` from a ball turns the bound on `U` into a bound in probability on
`sup_{t ≤ T} |U_t|`, when the jumps of `U` are bounded.

## Main statements

* `ProbabilityTheory.measure_eq_top_eq_zero_of_forall_measure_le`: a limit of an increasing
  sequence of random variables bounded in probability uniformly is almost surely finite.
* `ProbabilityTheory.measure_le_add_div_of_lintegral_stopIndicator_le`: the bound
  `P(C_T ≥ b) ≤ P(ρ ≤ T) + B / b` when `E[C_{T ∧ ρ ∧ σ k}] ≤ B` along stopping times `σ k → ⊤`.
* `ProbabilityTheory.measure_le_add_div_of_isLocalMartingale`: the bound for `U = L + C` with `L` a
  local martingale and `U ≤ K` up to `ρ`.
* `ProbabilityTheory.exists_isStoppingTime_abs_le_add`: the first time at which `|U| ≥ a`, for `U`
  with jumps bounded by `c`, is a stopping time up to which `|U| ≤ a + c`.
* `ProbabilityTheory.measure_le_add_div_of_jump_le`:
  `P(C_T ≥ b) ≤ P(sup_{t ≤ T} |U_t| ≥ a) + (a + c) P(Ω) / b` for `U = L + C` with jumps bounded by
  `c`.
* `ProbabilityTheory.measure_le_add_div_of_isLocallySquareIntegrable`: for a locally
  square-integrable martingale `W` with jumps bounded by `c`,
  `P(⟨W⟩_T + ∑_{s ≤ T} |ΔW_s|² ≥ b) ≤ P(sup_{t ≤ T} |W_t| ≥ a) + 2 (a + c)² P(Ω) / b`.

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
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] in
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
  [𝓕.IsComplete P] [Approximable 𝓕 P] in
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

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **Domination of an increasing process** (a bound of Lenglart type): let `U = L + C` up to
indistinguishability, with `L` a local martingale vanishing at `⊥` and `C` an adapted process
with nonnegative right-continuous paths (in the applications, `C` is nondecreasing). If `U ≤ K`
up to a stopping time `ρ`, then `P(C_T ≥ b) ≤ P(ρ ≤ T) + K P(Ω) / b`. -/
lemma measure_le_add_div_of_isLocalMartingale {U L C : ι → Ω → ℝ}
    (hL : IsLocalMartingale L 𝓕 P) (hL_bot : ∀ᵐ ω ∂P, L ⊥ ω = 0) (hC : StronglyAdapted 𝓕 C)
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_nonneg : ∀ t ω, 0 ≤ C t ω)
    (hULC : ∀ᵐ ω ∂P, ∀ t, U t ω = L t ω + C t ω)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ ρ ω → U t ω ≤ K) (T : ι) {b : ℝ≥0∞}
    (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (C T ω)} ≤ P {ω | ρ ω ≤ T} + ENNReal.ofReal K * P univ / b := by
  obtain ⟨σ, hσ, hσL⟩ := hL
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hσL
  -- the stopped processes at `ρ ⊓ σ k`
  set τ : ℕ → Ω → WithTop ι := fun k ↦ ρ ⊓ σ k with hτ_def
  have hτ (k : ℕ) : IsStoppingTime 𝓕 (τ k) := hρ.min (hσ.isStoppingTime k)
  have hM (k : ℕ) : Martingale (stopIndicator (τ k) L) 𝓕 P := by
    have h := (isStable_martingale (P := P) (𝓕 := 𝓕) _ (hσL k) ρ hρ).1
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator] at h
  have hCk_meas (k : ℕ) : StronglyMeasurable (stopIndicator (τ k) C T) :=
    ((stronglyAdapted_stopIndicator hC hC_rc (hτ k)) T).mono (𝓕.le T)
  have hU_le (k : ℕ) : ∀ᵐ ω ∂P, stopIndicator (τ k) U T ω ≤ K := by
    filter_upwards [hK] with ω hω
    rw [stopIndicator_apply]
    split_ifs with h
    · refine hω _ ?_
      rw [WithTop.coe_untopA]
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact ((min_le_left _ _).trans_lt (WithTop.coe_lt_top T)).ne
    · exact hK0
  have h_sum (k : ℕ) : ∀ᵐ ω ∂P, stopIndicator (τ k) U T ω
      = stopIndicator (τ k) L T ω + stopIndicator (τ k) C T ω := by
    filter_upwards [hULC] with ω hω
    simp only [stopIndicator_apply]
    split_ifs
    · exact hω _
    · simp
  -- `E[C_{T ∧ ρ ∧ σ k}] ≤ K`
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
      ≤ ENNReal.ofReal K * P univ := by
    have hCk_nonneg (ω : Ω) : 0 ≤ stopIndicator (τ k) C T ω := by
      rw [stopIndicator_apply]
      split_ifs
      · exact hC_nonneg _ ω
      · exact le_rfl
    have hCk_int : Integrable (stopIndicator (τ k) C T) P := by
      refine Integrable.mono' ((h_int_L k).norm.add (integrable_const K))
        (hCk_meas k).aestronglyMeasurable ?_
      filter_upwards [h_sum k, hU_le k] with ω h1 h2
      rw [Real.norm_of_nonneg (hCk_nonneg ω), Pi.add_apply, Real.norm_eq_abs]
      linarith [neg_abs_le (stopIndicator (τ k) L T ω)]
    rw [← ofReal_integral_eq_lintegral_ofReal hCk_int (ae_of_all _ hCk_nonneg),
      ← ENNReal.ofReal_toReal (measure_ne_top P univ), ← ENNReal.ofReal_mul hK0]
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
      _ ≤ ∫ _, K ∂P := integral_mono_ae hUk_int (integrable_const K) (hU_le k)
      _ = K * (P univ).toReal := by
          rw [integral_const, smul_eq_mul, measureReal_def, mul_comm]
  exact measure_le_add_div_of_lintegral_stopIndicator_le hC hC_rc hρ hσ.isStoppingTime
    hσ.tendsto_top T h_C_le hb

omit [Approximable 𝓕 P] in
/-- **Stopping at the first exit from a ball**: for an adapted process `U` with càdlàg paths,
vanishing at `⊥`, with jumps bounded by `c`, the first time `ρ` at which `|U| ≥ a` is a stopping
time, `|U| ≤ a + c` up to `ρ`, and `|U_t| ≥ a` for some `t ≤ T` on `{ρ ≤ T}`. -/
lemma exists_isStoppingTime_abs_le_add {U : ι → Ω → ℝ} (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (hU_bot : ∀ᵐ ω ∂P, U ⊥ ω = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (U · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧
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
  refine ⟨ρ, hρ, ?_, fun ω T hρT ↦ ?_⟩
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

omit [Approximable 𝓕 P] in
/-- **Domination of an increasing process, with bounded jumps**: let `U = L + C` up to
indistinguishability, with `L` a local martingale vanishing at `⊥` and `C` an adapted process with
nonnegative right-continuous paths, and let `U` have càdlàg paths vanishing at `⊥` and jumps
bounded by `c`. Then `P(C_T ≥ b) ≤ P(sup_{t ≤ T} |U_t| ≥ a) + (a + c) P(Ω) / b` for `a ≥ 0`. -/
lemma measure_le_add_div_of_jump_le {U L C : ι → Ω → ℝ}
    (hL : IsLocalMartingale L 𝓕 P) (hL_bot : ∀ᵐ ω ∂P, L ⊥ ω = 0) (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (hU_bot : ∀ᵐ ω ∂P, U ⊥ ω = 0)
    (hC : StronglyAdapted 𝓕 C) (hC_rc : ∀ ω, IsRightContinuous (C · ω))
    (hC_nonneg : ∀ t ω, 0 ≤ C t ω) (hULC : ∀ᵐ ω ∂P, ∀ t, U t ω = L t ω + C t ω) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (U · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) (T : ι)
    {b : ℝ≥0∞} (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (C T ω)} ≤
      P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ}
        + ENNReal.ofReal (a + c) * P univ / b := by
  obtain ⟨ρ, hρ, hρ_le, hρ_T⟩ := exists_isStoppingTime_abs_le_add hU hU_cadlag hU_bot hc0 hc ha
  refine (measure_le_add_div_of_isLocalMartingale hL hL_bot hC hC_rc hC_nonneg hULC hρ
    (add_nonneg ha hc0) ?_ T hb).trans (add_le_add (measure_mono fun ω hω ↦ ?_) le_rfl)
  · filter_upwards [hρ_le] with ω hω t ht
    exact (le_abs_self _).trans (hω t ht)
  · obtain ⟨t, htT, ht⟩ := hρ_T ω T hω
    change ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ
    refine le_trans ?_ (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖U t ω‖ₑ) t htT)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ht

/-- **Domination of the quadratic variations** of a locally square-integrable martingale `W`
vanishing at `⊥`, with jumps bounded by `c`: for `a ≥ 0`,
`P(⟨W⟩_T + ∑_{s ≤ T} |ΔW_s|² ≥ b) ≤ P(sup_{t ≤ T} |W_t| ≥ a) + 2 (a + c)² P(Ω) / b`. Up to the first
time `ρ` at which `|W| ≥ a`, `|W| ≤ a + c`, and both `E ⟨W⟩` and `E ∑ |ΔW|²` are bounded by
`E |W|²` on stochastic intervals. -/
lemma measure_le_add_div_of_isLocallySquareIntegrable {W : ι → Ω → ℝ}
    (hW : IsLocallySquareIntegrable W 𝓕 P) (hW_ad : StronglyAdapted 𝓕 W)
    (hW_cadlag : ∀ ω, IsCadlag (W · ω)) (hW_bot : ∀ᵐ ω ∂P, W ⊥ ω = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (W · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) (T : ι) {b : ℝ≥0∞}
    (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (predQuadVariation W P 𝓕 T ω + jumpSqSumReal W T ω)} ≤
      P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ}
        + 2 * ENNReal.ofReal ((a + c) ^ 2) * P univ / b := by
  obtain ⟨ρ, hρ, hρ_le, hρ_T⟩ := exists_isStoppingTime_abs_le_add hW_ad hW_cadlag hW_bot hc0 hc ha
  obtain ⟨σ, hσ, hσW⟩ := id hW
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hσW
  have h_fin := hW.ae_jumpSqSum_ne_top
  set C : ι → Ω → ℝ := fun t ω ↦ predQuadVariation W P 𝓕 t ω + jumpSqSumReal W t ω
  have hC : StronglyAdapted 𝓕 C :=
    isStronglyPredictable_predQuadVariation.stronglyAdapted.add
      (hW_ad.jumpSqSumReal hW_cadlag h_fin)
  have hC_rc (ω : Ω) : IsRightContinuous (C · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous.add (isRightContinuous_jumpSqSumReal ω)
  refine (measure_le_add_div_of_lintegral_stopIndicator_le hC hC_rc hρ hσ.isStoppingTime
    hσ.tendsto_top T (B := 2 * ENNReal.ofReal ((a + c) ^ 2) * P univ) (fun k ↦ ?_) hb).trans
    (add_le_add (measure_mono fun ω hω ↦ ?_) le_rfl)
  swap
  · obtain ⟨t, htT, ht⟩ := hρ_T ω T hω
    change ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ
    refine le_trans ?_ (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖W t ω‖ₑ) t htT)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ht
  -- the stopped martingale `W^τ`, with `τ = ρ ⊓ σ k`
  set τ := ρ ⊓ σ k with hτ_def
  have hτ : IsStoppingTime 𝓕 τ := hρ.min (hσ.isStoppingTime k)
  have hWτ : IsSquareIntegrable (stopIndicator τ W) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (hσW k) ρ hρ
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator] at this
  have hWτ_le : ∀ᵐ ω ∂P, ‖stopIndicator τ W T ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((a + c) ^ 2) := by
    filter_upwards [hρ_le] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
    rw [stopIndicator_apply]
    split_ifs with h
    · refine hω _ ?_
      rw [WithTop.coe_untopA]
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact ((min_le_left _ _).trans_lt (WithTop.coe_lt_top T)).ne
    · simpa using add_nonneg ha hc0
  have hWτ_bot : ∀ᵐ ω ∂P, stopIndicator τ W ⊥ ω = 0 := by
    filter_upwards [hW_bot] with ω hω
    rw [stopIndicator_apply]
    split_ifs
    · have h_min : min ((⊥ : ι) : WithTop ι) (τ ω) = ((⊥ : ι) : WithTop ι) :=
        min_eq_left (by simp)
      rw [h_min, WithTop.untopA_coe, hω]
    · rfl
  have h_mass : ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((a + c) ^ 2) * P univ :=
    (lintegral_mono_ae hWτ_le).trans (by rw [lintegral_const])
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
    _ ≤ ENNReal.ofReal ((a + c) ^ 2) * P univ + ENNReal.ofReal ((a + c) ^ 2) * P univ :=
      add_le_add (h_pqv.trans h_mass) (h_jump.trans h_mass)
    _ = 2 * ENNReal.ofReal ((a + c) ^ 2) * P univ := by rw [← two_mul, mul_assoc]

end ProbabilityTheory
