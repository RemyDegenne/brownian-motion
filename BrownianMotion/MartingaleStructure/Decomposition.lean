/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.CompensatorJump

/-! # The fundamental decomposition of local martingales

Every càdlàg adapted local martingale `M` can be written `M = N + A`, in which `N` is a local
martingale with jumps bounded by any given `ε > 0`, hence locally square integrable, and `A` is a
local martingale with finite variation and locally integrable variation (He-Wang-Yan 7.17,
Métivier 23.5 and 23.6).

The proof follows He, Wang and Yan. Let `B = Σ_{s ≤ ·} ΔM_s 1_{‖ΔM_s‖ > ε/2}` be the sum of the
large jumps of `M`, an adapted process with finite variation. The process `M - B` has jumps bounded
by `ε/2`, hence has locally integrable supremum, and so does `M`: the process `B` has locally
integrable variation (He-Wang-Yan 7.16). Let `C` be a compensator of `B` and `A = B - C`, a local
martingale with finite variation. Then `N = M - A = (M - B) + C` is a local martingale, and the
jumps of the predictable part `C` are bounded by `ε/2` since those of `M - B` are
(`ProbabilityTheory.IsLocalMartingale.ae_norm_jump_le`). Hence the jumps of `N` are bounded by
`ε`.

The sum of the large jumps is built from the exhaustion of the large jumps of `M` by the successive
débuts of the set `{(t, ω) | ‖ΔM_t(ω)‖ > ε/2}`, as a sum of processes `ξ 1_{[[T, ∞[[}`.

As a consequence, every semimartingale (with a local martingale part, as in He-Wang-Yan) admits a
decomposition `X = X ⊥ + N + A'` with `N` locally square integrable and `A'` adapted with finite
variation, as in Métivier's definition of semimartingales.

## Main definitions

* `ProbabilityTheory.sumSingleJump T ξ`: the process `Σ_n ξ n 1_{[[T n, ∞[[}`.

## Main statements

* `ProbabilityTheory.exists_jump_eq_ite_mem`, `ProbabilityTheory.exists_jump_eq_ite_lt_norm_jump`:
  the jumps of a càdlàg adapted process on a progressive set with finite sections, for example its
  large jumps, form an adapted process with finite variation.
* `ProbabilityTheory.IsLocalMartingale.exists_isLocallySquareIntegrable_add`: **fundamental
  decomposition of local martingales**, for processes with values in a Banach space with the
  Radon-Nikodym property (for example a Hilbert space).
* `ProbabilityTheory.IsSemimartingale.exists_isLocallySquareIntegrable`: a semimartingale is the sum
  of its initial value, a locally square-integrable martingale and an adapted process with finite
  variation.
* `ProbabilityTheory.isSemimartingale_iff_exists_isLocallySquareIntegrable`: equivalence of the
  definitions of semimartingales of He-Wang-Yan and of Métivier.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, 7.16 and 7.17.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.5 and 23.6.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Sums of single jumps -/

section SumSingleJump

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] {T : ℕ → Ω → WithTop ι} {ξ : ℕ → Ω → E}

/-- The process `Σ_n ξ n 1_{[[T n, ∞[[}`, sum of the single jumps `ξ n` at the random times `T n`.
If for every `ω` and `t` only finitely many `T n ω` are at most `t`, the sum is finite at every
time and the paths are càdlàg with finite variation. -/
noncomputable def sumSingleJump (T : ℕ → Ω → WithTop ι) (ξ : ℕ → Ω → E) : ι → Ω → E :=
  fun t ω ↦ ∑' n, singleJump (T n) (ξ n) t ω

/-- If only finitely many `T n ω` are at most `t'`, then at times `t ≤ t'`, `Σ_n ξ n 1_{[[T n, ∞[[}`
is the finite sum over these `n`. -/
lemma sumSingleJump_eq_sum (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite) {t t' : ι} (htt' : t ≤ t')
    (ω : Ω) :
    sumSingleJump T ξ t ω = ∑ n ∈ (hT ω t').toFinset, singleJump (T n) (ξ n) t ω := by
  refine tsum_eq_sum fun n hn ↦ singleJump_of_lt ?_
  simp only [Finite.mem_toFinset, mem_ofPred_eq, not_le] at hn
  exact (WithTop.coe_le_coe.2 htt').trans_lt hn

/-- The process `Σ_n ξ n 1_{[[T n, ∞[[}` vanishes at `⊥` if `ξ n = 0` on `{T n = ⊥}`. -/
lemma sumSingleJump_bot (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite)
    (hξ : ∀ n ω, T n ω = ⊥ → ξ n ω = 0) :
    sumSingleJump T ξ ⊥ = 0 := by
  ext ω
  rw [sumSingleJump_eq_sum hT le_rfl ω, Pi.zero_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [singleJump_apply]
  split_ifs with h
  · exact hξ n ω (le_bot_iff.1 (WithTop.coe_bot (α := ι) ▸ h))
  · rfl

/-- The process `Σ_n ξ n 1_{[[T n, ∞[[}` is adapted if the `T n` are stopping times, locally
finite, and each `ξ n` is `𝓕_{T n}`-measurable. -/
lemma stronglyAdapted_sumSingleJump {𝓕 : Filtration ι mΩ}
    (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite) (hT_stop : ∀ n, IsStoppingTime 𝓕 (T n))
    (hξ : ∀ n, StronglyMeasurable[(hT_stop n).measurableSpace] (ξ n)) :
    StronglyAdapted 𝓕 (sumSingleJump T ξ) := by
  intro t
  refine stronglyMeasurable_of_tendsto (m := 𝓕 t) atTop
    (f := fun N ω ↦ ∑ n ∈ Finset.range N, singleJump (T n) (ξ n) t ω)
    (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun n _ ↦
      stronglyAdapted_singleJump (hT_stop n) (hξ n) t) ?_
  rw [tendsto_pi_nhds]
  intro ω
  refine HasSum.tendsto_sum_nat ?_
  rw [sumSingleJump_eq_sum hT le_rfl ω]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ singleJump_of_lt ?_
  simpa using hn

variable [TopologicalSpace ι] [OrderTopology ι]

/-- The paths of `Σ_n ξ n 1_{[[T n, ∞[[}` are càdlàg if the times `T n` are locally finite. -/
lemma isCadlag_sumSingleJump (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite) (ω : Ω) :
    IsCadlag (sumSingleJump T ξ · ω) := by
  have h_sum (s : Finset ℕ) : IsCadlag (fun t ↦ ∑ n ∈ s, singleJump (T n) (ξ n) t ω) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (isCadlag_singleJump _ _ ω).add ih
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : ∃ t', t < t'
    · obtain ⟨t', htt'⟩ := ht
      refine ((h_sum _).isRightContinuous t).congr_of_eventuallyEq ?_
        (sumSingleJump_eq_sum hT htt'.le ω)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htt')] with s hs
      exact sumSingleJump_eq_sum hT (le_of_lt hs) ω
    · push Not at ht
      have h_empty : Ioi t = ∅ := eq_empty_of_forall_notMem fun s hs ↦ (ht s).not_gt hs
      rw [ContinuousWithinAt, h_empty, nhdsWithin_empty]
      exact tendsto_bot
  · obtain ⟨l, hl⟩ := (h_sum (hT ω t).toFinset).tendsto_nhdsLT t
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (sumSingleJump_eq_sum hT (le_of_lt hs) ω).symm

/-- The process `ξ 1_{[[S, ∞[[}` has finite variation. -/
lemma hasFiniteVariation_singleJump [NormedSpace ℝ E] (S : Ω → WithTop ι) (ξ : Ω → E) :
    HasFiniteVariation (singleJump S ξ) where
  isRightContinuous ω := (isCadlag_singleJump S ξ ω).isRightContinuous
  locallyBoundedVariationOn ω := by
    have h_mono : Monotone (fun t : ι ↦ if S ω ≤ t then (1 : ℝ) else 0) := by
      intro a b hab
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans (WithTop.coe_le_coe.2 hab)) h2
      · exact zero_le_one
      · exact le_rfl
    have h_eq : (singleJump S ξ · ω)
        = (ContinuousLinearMap.toSpanSingleton ℝ (ξ ω)) ∘
          (fun t : ι ↦ if S ω ≤ t then (1 : ℝ) else 0) := by
      ext t
      simp only [singleJump_apply, comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      split_ifs <;> simp
    rw [h_eq]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (ξ ω)).lipschitzWith.comp_locallyBoundedVariationOn
      (h_mono.monotoneOn univ).locallyBoundedVariationOn

/-- The process `Σ_n ξ n 1_{[[T n, ∞[[}` has finite variation if the times `T n` are locally
finite. -/
lemma hasFiniteVariation_sumSingleJump [NormedSpace ℝ E]
    (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite) :
    HasFiniteVariation (sumSingleJump T ξ) where
  isRightContinuous ω := (isCadlag_sumSingleJump hT ω).isRightContinuous
  locallyBoundedVariationOn ω a b _ _ := by
    have hF (s : Finset ℕ) : HasFiniteVariation (∑ n ∈ s, singleJump (T n) (ξ n)) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact hasFiniteVariation_const (0 : E)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hasFiniteVariation_singleJump _ _).add ih
    have h := (hF (hT ω b).toFinset).locallyBoundedVariationOn ω a b (mem_univ a) (mem_univ b)
    refine ne_of_eq_of_ne (eVariationOn.eq_of_eqOn fun t ht ↦ ?_) h
    simp only [Finset.sum_apply]
    exact sumSingleJump_eq_sum hT ht.2.2 ω

/-- The jump of `Σ_n ξ n 1_{[[T n, ∞[[}` at `t ≠ ⊥` is the sum of the `ξ n` with `T n = t`. -/
lemma jump_sumSingleJump (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite) (ω : Ω) {t : ι}
    (ht : t ≠ ⊥) :
    Δ (sumSingleJump T ξ · ω) t = ∑ n ∈ (hT ω t).toFinset, if T n ω = t then ξ n ω else 0 := by
  rw [jump_congr (g := fun s ↦ ∑ n ∈ (hT ω t).toFinset, singleJump (T n) (ξ n) s ω)
    fun s hs ↦ sumSingleJump_eq_sum hT hs ω,
    jump_finsetSum fun n _ ↦ (isCadlag_singleJump _ _ ω).tendsto_nhdsLT t]
  exact Finset.sum_congr rfl fun n _ ↦ jump_singleJump _ _ ht ω

/-- If the graphs of the times `T n` are pairwise disjoint, the jump of `Σ_n ξ n 1_{[[T n, ∞[[}`
at `T n = t ≠ ⊥` is `ξ n`. -/
lemma jump_sumSingleJump_of_eq (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite)
    (h_disj : Pairwise fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m))) {n : ℕ}
    {ω : Ω} {t : ι} (hn : T n ω = t) (ht : t ≠ ⊥) :
    Δ (sumSingleJump T ξ · ω) t = ξ n ω := by
  rw [jump_sumSingleJump hT ω ht, Finset.sum_eq_single n]
  · simp [hn]
  · intro m _ hmn
    rw [ite_eq_right]
    intro hm
    exact disjoint_left.1 (h_disj hmn) (show (t, ω) ∈ stochGraph (T m) from hm.symm)
      (show (t, ω) ∈ stochGraph (T n) from hn.symm)
  · intro hn'
    exact absurd (by simp [hn]) hn'

/-- If no `T n` is equal to `t`, the process `Σ_n ξ n 1_{[[T n, ∞[[}` does not jump at `t`. -/
lemma jump_sumSingleJump_of_forall_ne (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite) {ω : Ω} {t : ι}
    (h : ∀ n, T n ω ≠ t) :
    Δ (sumSingleJump T ξ · ω) t = 0 := by
  by_cases ht : t = ⊥
  · rw [ht, jump_bot]
  rw [jump_sumSingleJump hT ω ht]
  exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right (h n)

section StieltjesMeasure

variable [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- The Stieltjes measure on `Iic t` of a path of `ξ 1_{[[S, ∞[[}` is the Dirac mass `ξ δ_S` if
`⊥ < S ≤ t`, and `0` otherwise. -/
lemma stieltjesMeasureIic_singleJump (S : Ω → WithTop ι) (ξ : Ω → E) (ω : Ω) (t : ι) :
    stieltjesMeasureIic (singleJump S ξ · ω) t
      = if ⊥ < S ω ∧ S ω ≤ t then VectorMeasure.dirac (S ω).untopA (ξ ω) else 0 := by
  have hf := (hasFiniteVariation_singleJump S ξ).locallyBoundedVariationOn ω
  have hf_rc := (hasFiniteVariation_singleJump S ξ).isRightContinuous ω
  refine VectorMeasure.ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [stieltjesMeasureIic_Ioc hf hf_rc hab]
    simp only [singleJump_apply]
    induction h : S ω using WithTop.recTopCoe with
    | top => simp
    | coe s₀ =>
      simp only [WithTop.coe_le_coe, WithTop.untopA_coe]
      by_cases hs₀ : s₀ = ⊥
      · subst hs₀
        simp
      have h_pos : ⊥ < (s₀ : WithTop ι) := by
        rw [← WithTop.coe_bot, WithTop.coe_lt_coe]
        exact bot_lt_iff_ne_bot.2 hs₀
      by_cases hs₀t : s₀ ≤ t
      · simp only [h_pos, hs₀t, and_self, ite_true, le_min_iff, and_true]
        by_cases hmem : s₀ ∈ Ioc a b
        · rw [VectorMeasure.dirac_apply_of_mem measurableSet_Ioc hmem]
          simp [hmem.2, not_le.2 hmem.1]
        · rw [VectorMeasure.dirac_apply_of_notMem hmem]
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hmem
          rcases hmem with h1 | h1
          · simp [h1, h1.trans hab]
          · simp [not_le.2 h1, not_le.2 (lt_of_le_of_lt hab h1)]
      · have h1 (c : ι) : ¬ s₀ ≤ min c t := fun h ↦ hs₀t (h.trans (min_le_right _ _))
        simp [hs₀t, h1]
  · rw [stieltjesMeasureIic_botSet hf hf_rc]
    split_ifs with h
    · rw [VectorMeasure.dirac_apply_of_notMem]
      rw [botSet_eq_singleton_of_isBot isBot_bot, mem_singleton_iff]
      intro h_eq
      obtain ⟨s₀, hs₀⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h.2)
      rw [← hs₀, WithTop.untopA_coe] at h_eq
      rw [← hs₀, h_eq, WithTop.coe_bot] at h
      exact lt_irrefl _ h.1
    · rfl

/-- The variation of the Stieltjes measure on `Iic t` of a path of `Σ_n ξ n 1_{[[T n, ∞[[}`, for
locally finite times `T n`, is at most the finite sum of Dirac masses
`Σ_{T n ≤ t} ‖ξ n‖ δ_{T n}`. -/
lemma variation_stieltjesMeasureIic_sumSingleJump_le (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite)
    (ω : Ω) (t : ι) :
    (stieltjesMeasureIic (sumSingleJump T ξ · ω) t).variation
      ≤ ∑ n ∈ (hT ω t).toFinset, ‖ξ n ω‖ₑ • Measure.dirac (T n ω).untopA := by
  classical
  set F := (hT ω t).toFinset
  -- on `Iic t`, the path is a finite sum of single jumps
  have h_eq : stieltjesMeasureIic (sumSingleJump T ξ · ω) t
      = stieltjesMeasureIic (∑ n ∈ F, (singleJump (T n) (ξ n) · ω)) t := by
    have h_min : (fun s ↦ sumSingleJump T ξ (min s t) ω)
        = fun s ↦ (∑ n ∈ F, (singleJump (T n) (ξ n) · ω)) (min s t) := by
      funext s
      rw [sumSingleJump_eq_sum hT (min_le_right s t) ω, Finset.sum_apply]
    simp only [stieltjesMeasureIic, h_min]
  have h_fv (s : Finset ℕ) : HasFiniteVariation (∑ n ∈ s, singleJump (T n) (ξ n)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hasFiniteVariation_const (0 : E)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hasFiniteVariation_singleJump _ _).add ih
  have h_sum (s : Finset ℕ) : stieltjesMeasureIic (∑ n ∈ s, (singleJump (T n) (ξ n) · ω)) t
      = ∑ n ∈ s, stieltjesMeasureIic (singleJump (T n) (ξ n) · ω) t := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact stieltjesMeasureIic_const (0 : E)
    | insert a s ha ih =>
      have hs := h_fv s
      have h_path : (∑ n ∈ s, (singleJump (T n) (ξ n) · ω))
          = ((∑ n ∈ s, singleJump (T n) (ξ n)) · ω) := by
        funext x
        simp [Finset.sum_apply]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, stieltjesMeasureIic_add
        ((hasFiniteVariation_singleJump _ _).locallyBoundedVariationOn ω)
        ((hasFiniteVariation_singleJump _ _).isRightContinuous ω)
        (h_path ▸ hs.locallyBoundedVariationOn ω) (h_path ▸ hs.isRightContinuous ω), ih]
  -- the variation is at most a finite sum of Dirac masses
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun S hS ↦ ?_
  have h_single (n : ℕ) : ‖stieltjesMeasureIic (singleJump (T n) (ξ n) · ω) t S‖ₑ
      ≤ (‖ξ n ω‖ₑ • Measure.dirac (T n ω).untopA) S := by
    rw [stieltjesMeasureIic_singleJump, smul_apply, Measure.dirac_apply' _ hS,
      smul_eq_mul]
    split_ifs with h
    · by_cases hn : (T n ω).untopA ∈ S
      · rw [VectorMeasure.dirac_apply_of_mem hS hn, indicator_of_mem hn, Pi.one_apply,
          mul_one]
      · rw [VectorMeasure.dirac_apply_of_notMem hn, indicator_of_notMem hn]
        simp
    · simp
  have h_ind (s : Finset ℕ) :
      ‖(∑ n ∈ s, stieltjesMeasureIic (singleJump (T n) (ξ n) · ω) t) S‖ₑ
        ≤ (∑ n ∈ s, ‖ξ n ω‖ₑ • Measure.dirac (T n ω).untopA) S := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply,
        add_apply]
      exact (eNorm_add_le _ _).trans (add_le_add (h_single a) ih)
  rw [h_eq, h_sum]
  exact h_ind F

/-- Every measurable function is integrable on `Iic t` against a path of
`Σ_n ξ n 1_{[[T n, ∞[[}`, if the times `T n` are locally finite: the Stieltjes measure is a finite
sum of Dirac masses (`variation_stieltjesMeasureIic_sumSingleJump_le`). -/
lemma integrable_stieltjesMeasureIic_sumSingleJump (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite)
    (ω : Ω) (t : ι) {E' : Type*} [NormedAddCommGroup E'] {v : ι → E'} (hv : StronglyMeasurable v) :
    (stieltjesMeasureIic (sumSingleJump T ξ · ω) t).Integrable v := by
  refine Integrable.mono_measure ⟨hv.aestronglyMeasurable, ?_⟩
    (variation_stieltjesMeasureIic_sumSingleJump_le hT ω t)
  rw [HasFiniteIntegral, lintegral_finsetSum_measure]
  refine ENNReal.sum_lt_top.2 fun n _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hv.eNorm]
  exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top

end StieltjesMeasure

end SumSingleJump

/-! ### The large jumps of a càdlàg adapted process -/

section LargeJumps

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : ι → Ω → E}

open Classical in
/-- **The jumps of a càdlàg adapted process on a progressive set.** For a progressive set `J`
whose sections have finitely many points before any time, there is an adapted process `B` with
finite variation and càdlàg paths, vanishing at `⊥`, whose jumps are the jumps of `X` on `J`:
`B = Σ_{s ≤ ·} ΔX_s 1_J(s, ·)`. It is the sum of the single jumps of `X` at the successive débuts
`nthDebut J n` of `J`, which are locally finite and have disjoint graphs
(`pairwise_disjoint_stochGraph_nthDebut`), so that every measurable function is integrable against
its paths (`integrable_stieltjesMeasureIic_sumSingleJump`). -/
theorem exists_jump_eq_ite_mem [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) {J : Set (ι × Ω)}
    (hJ : ProgMeasurableSet J 𝓕) (hJ_fin : ∀ ω b, ({s | (s, ω) ∈ J} ∩ Iic b).Finite) :
    ∃ B : ι → Ω → E, StronglyAdapted 𝓕 B ∧ HasFiniteVariation B ∧ (∀ ω, IsCadlag (B · ω)) ∧
      B ⊥ = 0 ∧ (∀ ω t, Δ (B · ω) t = if (t, ω) ∈ J then Δ (X · ω) t else 0) ∧
      (∀ ω (t : ι), {n | nthDebut J n ω ≤ t}.Finite) ∧
      B = sumSingleJump (nthDebut J) fun n ↦ jumpAt X (nthDebut J n) := by
  borelize E
  set T : ℕ → Ω → WithTop ι := nthDebut J with hT_def
  have hT_stop (n : ℕ) : IsStoppingTime 𝓕 (T n) := isStoppingTime_nthDebut P hJ n
  have h_disj := pairwise_disjoint_stochGraph_nthDebut hJ_fin
  have h_union : ⋃ n, stochGraph (T n) = J := iUnion_stochGraph_nthDebut hJ_fin
  have h_sub (n : ℕ) : stochGraph (T n) ⊆ J := stochGraph_nthDebut_subset hJ_fin n
  -- only finitely many `T n` are before any time
  have hT_fin : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite := by
    intro ω t
    refine Set.Finite.of_finite_image (f := fun n ↦ T n ω)
      (((hJ_fin ω t).image fun s : ι ↦ (s : WithTop ι)).subset ?_) fun n _ m _ hnm ↦ ?_
    · rintro _ ⟨n, hn, rfl⟩
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1
        (ne_top_of_le_ne_top WithTop.coe_ne_top (show T n ω ≤ t from hn))
      exact ⟨s, ⟨h_sub n (show (s, ω) ∈ stochGraph (T n) from hs),
        WithTop.coe_le_coe.1 (hs ▸ (show T n ω ≤ t from hn))⟩, hs⟩
    · by_contra h
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1
        (ne_top_of_le_ne_top WithTop.coe_ne_top (show T n ω ≤ t from ‹n ∈ _›))
      exact disjoint_left.1 (h_disj h) (show (s, ω) ∈ stochGraph (T n) from hs)
        (show (s, ω) ∈ stochGraph (T m) from hs.trans hnm)
  refine ⟨sumSingleJump T fun n ↦ jumpAt X (T n),
    stronglyAdapted_sumSingleJump hT_fin hT_stop
      fun n ↦ hX.stronglyMeasurable_jumpAt P hX_cadlag (hT_stop n),
    hasFiniteVariation_sumSingleJump hT_fin, isCadlag_sumSingleJump hT_fin,
    sumSingleJump_bot hT_fin fun n ω h ↦ by rw [jumpAt_of_eq_coe (h.trans WithTop.coe_bot.symm),
      jump_bot], fun ω t ↦ ?_, hT_fin, rfl⟩
  by_cases ht : t = ⊥
  · simp [ht]
  split_ifs with hJt
  · have h_mem : (t, ω) ∈ ⋃ n, stochGraph (T n) := by
      rw [h_union]
      exact hJt
    obtain ⟨n, hn⟩ := mem_iUnion.1 h_mem
    rw [jump_sumSingleJump_of_eq hT_fin h_disj hn.symm ht, jumpAt_of_eq_coe hn.symm]
  · refine jump_sumSingleJump_of_forall_ne hT_fin fun n hn ↦ hJt ?_
    exact h_sub n (show (t, ω) ∈ stochGraph (T n) from hn.symm)

/-- **The large jumps of a càdlàg adapted process.** For `c > 0`, there is an adapted process `B`
with finite variation and càdlàg paths, vanishing at `⊥`, whose jumps are the jumps of `X` of norm
larger than `c`: `B = Σ_{s ≤ ·} ΔX_s 1_{‖ΔX_s‖ > c}`. -/
theorem exists_jump_eq_ite_lt_norm_jump [SFinite P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) {c : ℝ} (hc : 0 < c) :
    ∃ B : ι → Ω → E, StronglyAdapted 𝓕 B ∧ HasFiniteVariation B ∧ (∀ ω, IsCadlag (B · ω)) ∧
      B ⊥ = 0 ∧ ∀ ω t, Δ (B · ω) t = if c < ‖Δ (X · ω) t‖ then Δ (X · ω) t else 0 := by
  borelize E
  obtain ⟨B, hB, hB_fv, hB_cadlag, hB_bot, hB_jump, -⟩ := exists_jump_eq_ite_mem (P := P) hX
    hX_cadlag (J := {p | c < ‖Δ (X · p.2) p.1‖})
    (MeasurableSet.progMeasurableSet_preimage (hX.isStronglyProgressive_jump hX_cadlag)
      (measurableSet_lt measurable_const measurable_norm))
    fun ω b ↦ ((hX_cadlag ω).finite_setOf_le_norm_jump_inter_Iic hc b).subset
      (inter_subset_inter_left _ fun s (hs : c < ‖Δ (X · ω) s‖) ↦ hs.le)
  refine ⟨B, hB, hB_fv, hB_cadlag, hB_bot, fun ω t ↦ ?_⟩
  rw [hB_jump ω t]
  by_cases h : c < ‖Δ (X · ω) t‖ <;> simp [h]

end LargeJumps

/-! ### The fundamental decomposition of local martingales -/

section Decomposition

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P]
  [𝓕.IsRightContinuous] [Approximable 𝓕 P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [HasRadonNikodymProp E] {M X : ι → Ω → E}

/-- **Fundamental decomposition of local martingales** (He-Wang-Yan 7.17, Métivier 23.5 and
23.6). Let `ε > 0`. A càdlàg adapted local martingale `M`, with values in a Banach space with the
Radon-Nikodym property (for example `ℝ` or a Hilbert space), is the sum `M = N + A` of an adapted
càdlàg local martingale `N` with jumps almost surely bounded by `ε`, hence locally square
integrable, and of an adapted local martingale `A` with finite variation and locally integrable
variation, vanishing at `⊥`. -/
theorem IsLocalMartingale.exists_isLocallySquareIntegrable_add (hM : IsLocalMartingale M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N A : ι → Ω → E, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧
      (∀ ω, IsCadlag (N · ω)) ∧ (∀ᵐ ω ∂P, ∀ t, ‖Δ (N · ω) t‖ ≤ ε) ∧
      IsLocalMartingale A 𝓕 P ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
      HasLocallyIntegrableVariation A 𝓕 P ∧ A ⊥ = 0 ∧ M = N + A := by
  have := HasRadonNikodymProp.completeSpace E
  -- the large jumps `B` of `M`
  obtain ⟨B, hB, hB_fv, hB_cadlag, hB_bot, hB_jump⟩ :=
    exists_jump_eq_ite_lt_norm_jump (P := P) hM_adapted hM_cadlag (half_pos hε)
  -- `M - B` has jumps bounded by `ε / 2`
  have hMB : StronglyAdapted 𝓕 (M - B) := hM_adapted.sub hB
  have hMB_cadlag (ω : Ω) : IsCadlag ((M - B) · ω) := (hM_cadlag ω).sub (hB_cadlag ω)
  have hMB_jump (ω : Ω) (t : ι) : ‖Δ ((M - B) · ω) t‖ ≤ ε / 2 := by
    rw [show ((M - B) · ω) = (M · ω) - (B · ω) from rfl,
      jump_sub ((hM_cadlag ω).tendsto_nhdsLT t) ((hB_cadlag ω).tendsto_nhdsLT t), hB_jump]
    split_ifs with h
    · simpa using (half_pos hε).le
    · rw [sub_zero]
      exact not_lt.1 h
  -- `B = M - (M - B)` has locally integrable supremum, hence locally integrable variation
  have hB_int : HasLocallyIntegrableVariation B 𝓕 P := by
    have h := hM.hasLocallyIntegrableSup.sub
      (hasLocallyIntegrableSup_of_jump_le hMB hMB_cadlag (C := ε / 2)
        (ae_of_all _ fun ω t ↦ hMB_jump ω t))
      hM_adapted (fun ω ↦ (hM_cadlag ω).isRightContinuous) hMB
      (fun ω ↦ (hMB_cadlag ω).isRightContinuous)
    rw [sub_sub_cancel] at h
    exact h.hasLocallyIntegrableVariation hB hB_fv
  -- a compensator `C` of `B`, whose jumps are bounded by `ε / 2`
  obtain ⟨C, hC⟩ := hB_int.exists_isCompensator hB hB_fv
  have hC_adapted := hC.isStronglyPredictable.stronglyAdapted
  have hC_cadlag := hC.hasFiniteVariation.isCadlag
  have hN_mart : IsLocalMartingale (M - (B - C)) 𝓕 P := hM.sub hC.isLocalMartingale_sub
  have hC_jump : ∀ᵐ ω ∂P, ∀ t, ‖Δ (C · ω) t‖ ≤ ε / 2 := by
    have h_eq : (M - B) - -C = M - (B - C) := by abel
    have h := (h_eq ▸ hN_mart : IsLocalMartingale ((M - B) - -C) 𝓕 P).ae_norm_jump_le hMB
      hMB_cadlag hC.isStronglyPredictable.neg hC.hasFiniteVariation.neg
      hC.hasLocallyIntegrableVariation.neg (ae_of_all _ fun ω t ↦ hMB_jump ω t)
    filter_upwards [h] with ω hω t
    have h' := hω t
    rwa [show ((-C) · ω) = -(C · ω) from rfl, jump_neg, norm_neg] at h'
  -- `N = (M - B) + C` has jumps bounded by `ε`
  have hN_eq (ω : Ω) : ((M - (B - C)) · ω) = ((M - B) · ω) + (C · ω) := by
    ext t
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  have hN_jump : ∀ᵐ ω ∂P, ∀ t, ‖Δ ((M - (B - C)) · ω) t‖ ≤ ε := by
    filter_upwards [hC_jump] with ω hω t
    rw [hN_eq, jump_add ((hMB_cadlag ω).tendsto_nhdsLT t) ((hC_cadlag ω).tendsto_nhdsLT t)]
    calc ‖Δ ((M - B) · ω) t + Δ (C · ω) t‖ ≤ ‖Δ ((M - B) · ω) t‖ + ‖Δ (C · ω) t‖ :=
          norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hMB_jump ω t) (hω t)
      _ = ε := add_halves ε
  refine ⟨M - (B - C), B - C, hN_mart.isLocallySquareIntegrable_of_jump_le hε.le hN_jump,
    hM_adapted.sub (hB.sub hC_adapted), fun ω ↦ hN_eq ω ▸ (hMB_cadlag ω).add (hC_cadlag ω),
    hN_jump, hC.isLocalMartingale_sub, hB.sub hC_adapted, hB_fv.sub hC.hasFiniteVariation,
    hB_int.sub hC.hasLocallyIntegrableVariation hB hB_fv.isRightContinuous, ?_,
    (sub_add_cancel M (B - C)).symm⟩
  rw [Pi.sub_apply, hB_bot, hC.bot_eq_zero, sub_zero]

/-- **Métivier's decomposition of semimartingales**: a semimartingale `X`, with values in a Banach
space with the Radon-Nikodym property (for example `ℝ` or a Hilbert space), admits a
semimartingale decomposition `X = X ⊥ + N + A` in which `N` is a locally square-integrable
martingale. -/
theorem IsSemimartingale.exists_isLocallySquareIntegrable (hX : IsSemimartingale X 𝓕 P) :
    ∃ N A, IsLocallySquareIntegrable N 𝓕 P ∧ IsSemimartingaleDecomposition X N A 𝓕 P := by
  have := HasRadonNikodymProp.completeSpace E
  obtain ⟨M, A₀, h⟩ := hX.exists_isSemimartingaleDecomposition
  have hM_adapted := h.stronglyAdapted_localMartingale hX.stronglyAdapted
  have hM_cadlag (ω : Ω) : IsCadlag (M · ω) := by
    rw [h.localMartingale_eq]
    exact ((hX.isCadlag ω).sub IsCadlag.const).sub (h.hasFiniteVariation.isCadlag ω)
  obtain ⟨N, A, hN, -, -, -, -, hA, hA_fv, -, hA_bot, hMNA⟩ :=
    h.isLocalMartingale.exists_isLocallySquareIntegrable_add hM_adapted hM_cadlag one_pos
  refine ⟨N, A + A₀, hN, ⟨hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩, hA.add h.stronglyAdapted,
    hA_fv.add h.hasFiniteVariation, ?_, ?_, fun t ω ↦ ?_⟩⟩
  · have h_bot := congrFun hMNA ⊥
    rw [h.localMartingale_bot, Pi.add_apply, hA_bot, add_zero] at h_bot
    exact h_bot.symm
  · rw [Pi.add_apply, hA_bot, h.finiteVariation_bot, add_zero]
  · rw [h.eq_add t ω, hMNA]
    simp only [Pi.add_apply]
    abel

/-- **Equivalence of the definitions of semimartingales** of He-Wang-Yan and of Métivier, for
processes with values in a Banach space with the Radon-Nikodym property: a process is a
semimartingale if and only if it is adapted with càdlàg paths and is almost surely
`X = X ⊥ + N + A` for a locally square-integrable martingale `N` and an adapted process `A` with
finite variation. -/
theorem isSemimartingale_iff_exists_isLocallySquareIntegrable :
    IsSemimartingale X 𝓕 P ↔ StronglyAdapted 𝓕 X ∧ (∀ ω, IsCadlag (X · ω)) ∧
      ∃ N A, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
        ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω := by
  have := HasRadonNikodymProp.completeSpace E
  refine ⟨fun hX ↦ ?_, fun ⟨hX, hX_cadlag, N, A, hN, hA, hA_fv, hXNA⟩ ↦
    .of_isLocallySquareIntegrable hX hX_cadlag hN hA hA_fv hXNA⟩
  obtain ⟨N, A, hN, h⟩ := hX.exists_isLocallySquareIntegrable
  exact ⟨hX.stronglyAdapted, hX.isCadlag, N, A, hN, h.stronglyAdapted, h.hasFiniteVariation,
    ae_of_all _ fun ω t ↦ h.eq_add t ω⟩

end Decomposition

end ProbabilityTheory

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`, for real
processes and for processes with values in a Hilbert space. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℕ → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M) :
    ∃ N A : ℕ → Ω → ℝ, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧
      (∀ ω, IsCadlag (N · ω)) ∧ (∀ᵐ ω ∂P, ∀ t, ‖Δ (N · ω) t‖ ≤ 1) ∧
      IsLocalMartingale A 𝓕 P ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
      HasLocallyIntegrableVariation A 𝓕 P ∧ A ⊥ = 0 ∧ M = N + A :=
  hM.exists_isLocallySquareIntegrable_add hM_adapted (fun _ ↦ isCadlag_of_locallyFiniteOrder _)
    one_pos

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → F}
    (hM : IsLocalMartingale M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    ∃ N A : ℝ≥0 → Ω → F, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧
      (∀ ω, IsCadlag (N · ω)) ∧ (∀ᵐ ω ∂P, ∀ t, ‖Δ (N · ω) t‖ ≤ 1) ∧
      IsLocalMartingale A 𝓕 P ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
      HasLocallyIntegrableVariation A 𝓕 P ∧ A ⊥ = 0 ∧ M = N + A :=
  hM.exists_isLocallySquareIntegrable_add hM_adapted hM_cadlag one_pos

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) :
    ∃ N A, IsLocallySquareIntegrable N 𝓕 P ∧ IsSemimartingaleDecomposition X N A 𝓕 P :=
  hX.exists_isLocallySquareIntegrable

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ} :
    IsSemimartingale X 𝓕 P ↔ StronglyAdapted 𝓕 X ∧ (∀ ω, IsCadlag (X · ω)) ∧
      ∃ N A, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
        ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω :=
  isSemimartingale_iff_exists_isLocallySquareIntegrable

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ≥0 → Ω → F, StronglyAdapted 𝓕 B ∧ HasFiniteVariation B ∧
      (∀ ω, IsCadlag (B · ω)) ∧ B ⊥ = 0 ∧
      ∀ ω t, Δ (B · ω) t = if c < ‖Δ (X · ω) t‖ then Δ (X · ω) t else 0 :=
  exists_jump_eq_ite_lt_norm_jump (P := P) hX hX_cadlag hc

end Examples
