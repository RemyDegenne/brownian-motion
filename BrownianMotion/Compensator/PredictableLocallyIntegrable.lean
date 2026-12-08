/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.PredictableVariation
public import BrownianMotion.GeneralTheory.Foretellable
public import BrownianMotion.GeneralTheory.JumpTimes
public import BrownianMotion.Semimartingale.Special

/-! # Predictable processes with finite variation have locally integrable variation

A predictable process `A` with finite variation has locally integrable variation (Jacod-Shiryaev
I.3.10). Its variation process `V` is predictable, increasing and right-continuous,
hence the débuts `T n = inf {t | n + 1 ≤ V t}` are predictable times. An announcing sequence of
`T n` stays in the region `{V < n + 1}`, and a diagonal extraction gives a localizing sequence
along which the variation of `A` is bounded.

## Main statements

* `ProbabilityTheory.isPredictableTime_debut_setOf_le`: the début of a superlevel set of a
  predictable process with increasing right-continuous paths is a predictable time.
* `ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation`: a predictable process
  with finite variation has locally integrable variation.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter V.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, I.3.10.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

section Aux

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]

/-- The superlevel sets of a monotone right-continuous real function are closed. -/
lemma isClosed_setOf_le_of_monotone {f : ι → ℝ} (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (c : ℝ) :
    IsClosed {t | c ≤ f t} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro t ht
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at ht
  rw [← nhdsLE_sup_nhdsGT, mem_sup]
  refine ⟨mem_of_superset self_mem_nhdsWithin fun s (hs : s ≤ t) ↦ ?_, ?_⟩
  · simpa using (hf hs).trans_lt ht
  · filter_upwards [(hf_rc t).eventually (Iio_mem_nhds ht)] with s hs
    simpa using hs

end Aux

namespace ProbabilityTheory

section Debut

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {V : ι → Ω → ℝ}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- For a process with increasing right-continuous paths, the début of a superlevel set is before
`t` iff the level is reached at time `t`. -/
lemma debut_setOf_le_le_iff (hV_mono : ∀ ω, Monotone (V · ω))
    (hV_rc : ∀ ω, IsRightContinuous (V · ω)) [FirstCountableTopology ι] (c : ℝ) (ω : Ω) (t : ι) :
    debut {p : ι × Ω | c ≤ V p.1 p.2} ⊥ ω ≤ t ↔ c ≤ V t ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ debut_le_of_mem bot_le h⟩
  have h_ne : debut {p : ι × Ω | c ≤ V p.1 p.2} ⊥ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
  have h_mem := debut_mem_of_isClosed (s := {p : ι × Ω | c ≤ V p.1 p.2}) (n := ⊥)
    (by simpa using isClosed_setOf_le_of_monotone (hV_mono ω) (hV_rc ω) c) h_ne
  exact h_mem.trans (hV_mono ω (WithTop.untopA_le h))

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- For a process with increasing right-continuous paths, a time is strictly before the début of a
superlevel set iff the level is not reached at that time. -/
lemma lt_debut_setOf_le_iff (hV_mono : ∀ ω, Monotone (V · ω))
    (hV_rc : ∀ ω, IsRightContinuous (V · ω)) [FirstCountableTopology ι] (c : ℝ) (ω : Ω) (t : ι) :
    (t : WithTop ι) < debut {p : ι × Ω | c ≤ V p.1 p.2} ⊥ ω ↔ V t ω < c := by
  rw [← not_le, debut_setOf_le_le_iff hV_mono hV_rc, not_le]

/-- The début of a superlevel set of a predictable process with increasing right-continuous paths
is a predictable time, for a filtration satisfying the usual conditions. -/
lemma isPredictableTime_debut_setOf_le (P : Measure Ω) [SFinite P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (hV : IsStronglyPredictable 𝓕 V) (hV_mono : ∀ ω, Monotone (V · ω))
    (hV_rc : ∀ ω, IsRightContinuous (V · ω)) (c : ℝ) :
    IsPredictableTime 𝓕 (debut {p : ι × Ω | c ≤ V p.1 p.2} ⊥) := by
  set E := {p : ι × Ω | c ≤ V p.1 p.2} with hE_def
  have hE : MeasurableSet[𝓕.predictable] E := measurableSet_le measurable_const hV.measurable
  have hτ := isStoppingTime_debut P
    (progMeasurableSet_of_measurableSet_optional (MeasurableSet.optional_of_predictable hE)) ⊥
  rw [isPredictableTime_iff_measurableSet_stochGraph hτ]
  have h_eq : stochGraph (debut E ⊥) = E ∩ (stochIoo (debut E ⊥) fun _ ↦ ⊤)ᶜ := by
    ext ⟨t, ω⟩
    simp only [mem_stochGraph, mem_inter_iff, mem_compl_iff, mem_stochIoo, WithTop.coe_lt_top,
      and_true, not_lt]
    refine ⟨fun h ↦ ⟨(debut_setOf_le_le_iff hV_mono hV_rc c ω t).1 h.symm.le, h.le⟩,
      fun h ↦ le_antisymm h.2 (debut_le_of_mem bot_le h.1)⟩
  rw [h_eq]
  exact hE.inter (measurableSet_predictable_stochIoo_top hτ).compl

end Debut

section StoppingTime

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [FirstCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

open Classical in
-- TODO: move to `BrownianMotion/Auxiliary/IsStoppingTime.lean`
/-- Replacing the values of a stopping time which are above every time by `⊤` gives a stopping
time. This only changes the values `τ ω = t` with `t` a greatest element of `ι`. -/
lemma IsStoppingTime.ite_forall_le (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 fun ω ↦ if ∀ t : ι, (t : WithTop ι) ≤ τ ω then ⊤ else τ ω := by
  intro t
  by_cases ht : IsMax t
  · have h_eq : {ω | (if ∀ s : ι, (s : WithTop ι) ≤ τ ω then ⊤ else τ ω) ≤ t}
        = {ω | τ ω < t} := by
      ext ω
      simp only [mem_ofPred_eq]
      by_cases h : ∀ s : ι, (s : WithTop ι) ≤ τ ω
      · simp only [h, implies_true, ite_true, top_le_iff, WithTop.coe_ne_top, false_iff, not_lt]
      · simp only [h, ite_false]
        simp only [not_forall, not_le] at h
        obtain ⟨s, hs⟩ := h
        refine ⟨fun h' ↦ lt_of_le_of_ne h' fun h_eq ↦ ?_, le_of_lt⟩
        rw [h_eq, WithTop.coe_lt_coe] at hs
        exact (ht hs.le).not_gt hs
    rw [h_eq]
    exact hτ.measurableSet_lt t
  · obtain ⟨s, hs⟩ := not_isMax_iff.1 ht
    have h_eq : {ω | (if ∀ s : ι, (s : WithTop ι) ≤ τ ω then ⊤ else τ ω) ≤ t}
        = {ω | τ ω ≤ t} := by
      ext ω
      simp only [mem_ofPred_eq]
      by_cases h : ∀ s : ι, (s : WithTop ι) ≤ τ ω
      · simp only [h, implies_true, ite_true, top_le_iff, WithTop.coe_ne_top, false_iff, not_le]
        exact WithTop.coe_lt_coe.2 hs |>.trans_le (h s)
      · simp [h]
    rw [h_eq]
    exact hτ t

end StoppingTime

section LocallyIntegrable

-- TODO: move to `Mathlib/Order/WithBot.lean`
/-- The time `min t c`, as an element of `ι`, is at most `c`. -/
lemma coe_untopA_min_le {ι : Type*} [LinearOrder ι] [Nonempty ι] (t : ι) (c : WithTop ι) :
    ((min (t : WithTop ι) c).untopA : WithTop ι) ≤ c := by
  induction c with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_min, WithTop.untopA_coe]
    exact WithTop.coe_le_coe.2 (min_le_right _ _)

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [NormedAddCommGroup E] [CompleteSpace E]
  {A : ι → Ω → E}

/-- **A predictable process with finite variation has locally integrable variation** (Jacod-Shiryaev
I.3.10), for a filtration satisfying the usual conditions. -/
theorem IsStronglyPredictable.hasLocallyIntegrableVariation (hA : IsStronglyPredictable 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    HasLocallyIntegrableVariation A 𝓕 P := by
  classical
  -- the variation process `V` and the predictable times `T n = inf {t | n + 1 ≤ V t}`
  set V := variationProcess A ⊥ with hV_def
  have hV : IsStronglyPredictable 𝓕 V := hA_fv.isStronglyPredictable_variationProcess hA
  have hV_mono : ∀ ω, Monotone (V · ω) := hA_fv.monotone_variationProcess
  have hV_rc : ∀ ω, IsRightContinuous (V · ω) :=
    hA_fv.hasFiniteVariation_variationProcess.isRightContinuous
  have hV_bot (ω : Ω) : V ⊥ ω = 0 := variationProcess_self _ _ _
  have hV_nonneg (t : ι) (ω : Ω) : 0 ≤ V t ω := variationProcess_nonneg _ bot_le _
  set T : ℕ → Ω → WithTop ι := fun n ↦ debut {p : ι × Ω | (n : ℝ) + 1 ≤ V p.1 p.2} ⊥ with hT_def
  have hT_lt (n : ℕ) (ω : Ω) (t : ι) : (t : WithTop ι) < T n ω ↔ V t ω < n + 1 :=
    lt_debut_setOf_le_iff hV_mono hV_rc _ ω t
  have hT_pos (n : ℕ) (ω : Ω) : ⊥ < T n ω := by
    rw [← WithTop.coe_bot, hT_lt, hV_bot]
    positivity
  have hT_top (ω : Ω) : Tendsto (T · ω) atTop (𝓝 ⊤) := by
    refine (WithTop.tendsto_nhds_top_iff _).2 fun a ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (V a ω)
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [hT_lt]
    exact hn.trans_le (by exact_mod_cast (Nat.le_succ_of_le hk))
  -- announcing sequences `σ n` of the predictable times `T n`
  choose σ hσ using fun n : ℕ ↦ (isPredictableTime_debut_setOf_le P hV hV_mono hV_rc
    ((n : ℝ) + 1)).exists_isAnnouncingSequence P
  have hσ_lt (n m : ℕ) (ω : Ω) (t : ι) (ht : (t : WithTop ι) ≤ σ n m ω) : V t ω < n + 1 :=
    (hT_lt n ω t).1 (ht.trans_lt (((hσ n).announces ω).lt (hT_pos n ω) m))
  have hT_meas (n : ℕ) : Measurable (T n) :=
    (isPredictableTime_debut_setOf_le P hV hV_mono hV_rc ((n : ℝ) + 1)).isStoppingTime.measurable'
  have hσ_meas (n m : ℕ) : Measurable (σ n m) := ((hσ n).isStoppingTime m).measurable'
  -- the events on which `σ n m` has not yet reached the times `s i < T n`, for `i ≤ n`
  obtain ⟨s, -, hs⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set B₀ : ℕ → ℕ → ℕ → Set Ω :=
    fun n i m ↦ {ω | σ n m ω < s i ∧ (s i : WithTop ι) < T n ω} with hB₀_def
  have hB₀_meas (n i m : ℕ) : MeasurableSet (B₀ n i m) :=
    (measurableSet_lt (hσ_meas n m) measurable_const).inter
      (measurableSet_lt measurable_const (hT_meas n))
  have hB₀_tendsto (n i : ℕ) : Tendsto (fun m ↦ P (B₀ n i m)) atTop (𝓝 0) := by
    have h_anti : Antitone (B₀ n i) := fun m m' hmm' ω hω ↦
      ⟨(((hσ n).announces ω).monotone hmm').trans_lt hω.1, hω.2⟩
    have h_inter : ⋂ m, B₀ n i m = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      have hω' := mem_iInter.1 hω
      obtain ⟨m, hm⟩ := (announces_iff.1 ((hσ n).announces ω)).2.2.2 (s i) (hω' 0).2
      exact (hω' m).1.not_ge hm
    have h := tendsto_measure_iInter_atTop (fun m ↦ (hB₀_meas n i m).nullMeasurableSet) h_anti
      ⟨0, measure_ne_top P _⟩
    rwa [h_inter, measure_empty] at h
  set B : ℕ → ℕ → Set Ω := fun n m ↦ ⋃ i ∈ Finset.range (n + 1), B₀ n i m with hB_def
  have hB_tendsto (n : ℕ) : Tendsto (fun m ↦ P (B n m)) atTop (𝓝 0) := by
    have h_sum : Tendsto (fun m ↦ ∑ i ∈ Finset.range (n + 1), P (B₀ n i m)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (n + 1)) fun i _ ↦ hB₀_tendsto n i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum (fun _ ↦ bot_le)
      fun m ↦ measure_biUnion_finset_le _ _
  have h_exists (n : ℕ) : ∃ m, P (B n m) ≤ (1 / 2) ^ n := by
    obtain ⟨m, hm⟩ := ((tendsto_order.1 (hB_tendsto n)).2 _
      (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 1 / 2) n)).exists
    exact ⟨m, hm.le⟩
  choose m hm using h_exists
  -- the stopping times
  set ρ : ℕ → Ω → WithTop ι :=
    fun n ω ↦ if ∀ t : ι, (t : WithTop ι) ≤ σ n (m n) ω then ⊤ else σ n (m n) ω with hρ_def
  have hρ_st (n : ℕ) : IsStoppingTime 𝓕 (ρ n) :=
    IsStoppingTime.ite_forall_le ((hσ n).isStoppingTime (m n))
  have hσ_le_ρ (n : ℕ) (ω : Ω) : σ n (m n) ω ≤ ρ n ω := by
    simp only [hρ_def]
    split_ifs <;> simp
  have hρ_lt (n : ℕ) (ω : Ω) (t : ι) (ht : (t : WithTop ι) ≤ ρ n ω) : V t ω < n + 1 := by
    by_cases h : ∀ t : ι, (t : WithTop ι) ≤ σ n (m n) ω
    · exact hσ_lt n (m n) ω t (h t)
    · simp only [hρ_def, h, ite_false] at ht
      exact hσ_lt n (m n) ω t ht
  -- by Borel-Cantelli, `ρ` is a pre-localizing sequence
  have h_sum : ∑' n, P (B n (m n)) ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_geometric_lt_top.2 (by norm_num)).ne
      (Summable.tsum_mono CompleteLattice.summable CompleteLattice.summable hm)
  have hpre : IsPreLocalizingSequence 𝓕 ρ P := by
    refine ⟨hρ_st, ?_⟩
    filter_upwards [ae_eventually_notMem h_sum] with ω hω
    refine (WithTop.tendsto_nhds_top_iff _).2 fun a ↦ ?_
    -- eventually, `σ n (m n) ω` is above `s i` for any `i`
    have h_ev (i : ℕ) : ∀ᶠ n in atTop, (s i : WithTop ι) ≤ σ n (m n) ω := by
      filter_upwards [hω, eventually_ge_atTop i,
        (WithTop.tendsto_nhds_top_iff _).1 (hT_top ω) (s i)] with n hn hin hT
      simp only [hB_def, hB₀_def, mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists,
        not_and, not_lt] at hn
      exact not_lt.1 ((hn i (Nat.lt_succ_of_le hin)).mt (not_le.2 hT))
    by_cases ha : IsMax a
    · obtain ⟨i, hi⟩ := (hs.eventually_ge_atTop a).exists
      filter_upwards [h_ev i] with n hn
      have h_all : ∀ t : ι, (t : WithTop ι) ≤ σ n (m n) ω := fun t ↦
        (WithTop.coe_le_coe.2 ((ha.isTop t).trans hi)).trans hn
      simp [hρ_def, h_all]
    · obtain ⟨b, hab⟩ := not_isMax_iff.1 ha
      obtain ⟨i, hi⟩ := (hs.eventually_ge_atTop b).exists
      filter_upwards [h_ev i] with n hn
      exact (WithTop.coe_lt_coe.2 (hab.trans_le hi)).trans_le (hn.trans (hσ_le_ρ n ω))
  -- the variation of `A` stopped at `ρ n` is bounded by `n + 1`
  refine isStable_hasIntegrableVariation.locally_of_isPreLocalizingSequence' hpre fun n ↦ ?_
  have hY_fv := isStable_hasFiniteVariation A hA_fv (ρ n) (hρ_st n)
  rw [stoppedProcess_indicator_eq_stopIndicator] at hY_fv ⊢
  refine ⟨hY_fv, ?_⟩
  have h_le (ω : Ω) : eVariationOn (stopIndicator (ρ n) A · ω) univ ≤ ENNReal.ofReal (n + 1) := by
    calc eVariationOn (stopIndicator (ρ n) A · ω) univ
        ≤ eVariationOn (variationProcess (stopIndicator (ρ n) A) ⊥ · ω) univ :=
          eVariationOn_le_eVariationOn_variationProcess (hY_fv.locallyBoundedVariationOn ω) univ
      _ = eVariationOn (stopIndicator (ρ n) V · ω) univ := by rw [variationProcess_stopIndicator]
      _ ≤ ⨆ t, ‖stopIndicator (ρ n) V t ω‖ₑ :=
          eVariationOn_univ_le_iSup_enorm_of_monotone ((hV_mono ω).stoppedProcess_indicator _ _)
            (by simp [stopIndicator_bot, hV_bot])
      _ ≤ ENNReal.ofReal (n + 1) := iSup_le fun t ↦ ?_
    rw [stopIndicator_apply]
    split_ifs
    · rw [Real.eNorm_of_nonneg (hV_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (hρ_lt n ω _ (coe_untopA_min_le t _)).le
    · simp
  calc ∫⁻ ω, eVariationOn (stopIndicator (ρ n) A · ω) univ ∂P
      ≤ ∫⁻ _, ENNReal.ofReal (n + 1) ∂P := lintegral_mono h_le
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end LocallyIntegrable

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [CompleteSpace E]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℕ → Ω → E}
    (hA : IsStronglyPredictable 𝓕 A) (hA_fv : HasFiniteVariation A) :
    HasLocallyIntegrableVariation A 𝓕 P :=
  IsStronglyPredictable.hasLocallyIntegrableVariation hA hA_fv

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℝ≥0 → Ω → E}
    (hA : IsStronglyPredictable 𝓕 A) (hA_fv : HasFiniteVariation A) :
    HasLocallyIntegrableVariation A 𝓕 P :=
  IsStronglyPredictable.hasLocallyIntegrableVariation hA hA_fv

end Examples
