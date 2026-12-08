/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.PredictableVariation
public import BrownianMotion.GeneralTheory.Optional

/-! # Doléans measure of the compensator

For an adapted process `A` with right-continuous increasing paths and locally integrable variation,
the Doléans measures of `A` and of a compensator `Aᵖ` of `A` with increasing paths agree on the
predictable σ-algebra. This characterizes `Aᵖ` as the dual predictable projection of `A`: for every
nonnegative predictable `H`, `E[∫ H dA] = E[∫ H dAᵖ]`, where the pathwise integrals are against the
Stieltjes measures of the paths, over `(⊥, ∞)` (these measures do not charge `⊥`).

The Doléans measure of a process is defined from its increasing paths, while the paths of the
compensator `ProbabilityTheory.compensator A 𝓕 P` are only almost surely increasing: the statements
are for any compensator with increasing paths, for example the predictable part of the Doob-Meyer
decomposition of `A` (`ProbabilityTheory.IsLocalSubmartingale.isCompensator_predictablePart`).

## Main statements

* `ProbabilityTheory.doleansMeasureOfMono_stopIndicator`: the Doléans measure of `1_{τ > ⊥} A^τ` is
  the restriction of the Doléans measure of `A` to `{(t, ω) | t ≤ τ ω}`.
* `ProbabilityTheory.doleansMeasureOfMono_inter_Iic_prod_eq_of_martingale`: if `A - B` is a
  martingale, the Doléans measures of `A` and `B` agree on the predictable subsets of `Iic T × Ω`.
* `ProbabilityTheory.doleansMeasureOfMono_eq_of_isLocalMartingale`: if `A - B` is a local
  martingale, the Doléans measures of `A` and `B` agree on predictable sets.
* `ProbabilityTheory.HasLocallyIntegrableVariation.doleansMeasureOfMono_compensator`,
  `ProbabilityTheory.HasLocallyIntegrableVariation.trim_doleansMeasureOfMono_compensator`: the
  Doléans measures of `A` and of a compensator of `A` with increasing paths agree on the
  predictable σ-algebra.
* `ProbabilityTheory.HasLocallyIntegrableVariation.lintegral_lintegral_compensator`:
  `E[∫ H dA] = E[∫ H dAᵖ]` for every nonnegative predictable `H`.
* `ProbabilityTheory.isLocalMartingale_sub_of_doleansMeasureOfMono_eq`,
  `ProbabilityTheory.HasLocallyIntegrableVariation.compensator_eq_of_doleansMeasureOfMono_eq`:
  conversely, a predictable increasing process whose Doléans measure agrees with that of `A` on
  predictable sets is the compensator of `A`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 14.7, 14.9, 15.2 and 15.3.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, 5.20 and 5.21.
-/

@[expose] public section

open MeasureTheory Filter Set Function StieltjesFunction
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A B : ι → Ω → ℝ}

section Stopping

variable {τ : Ω → WithTop ι}
  (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
  (hA' : Adapted 𝓕 (stopIndicator τ A)) (hA'_rc : ∀ ω, IsRightContinuous (stopIndicator τ A · ω))
  (hA'_mono : ∀ ω, Monotone (stopIndicator τ A · ω))

/-- The Stieltjes measure of a path of `stopIndicator τ A` is the restriction of the Stieltjes
measure of the path of `A` to `{t | t ≤ τ ω}`. -/
lemma kernelOfRightContAdaptedMono_stopIndicator (ω : Ω) :
    kernelOfRightContAdaptedMono hA' hA'_rc hA'_mono ω
      = (kernelOfRightContAdaptedMono hA hA_rc hA_mono ω).restrict
        {t | (t : WithTop ι) ≤ τ ω} := by
  rw [kernelOfRightContAdaptedMono_apply, kernelOfRightContAdaptedMono_apply]
  symm
  refine eq_measure_of_measure_Ioc _ (fun a b hab ↦ ?_) ?_
  · rw [Measure.restrict_apply measurableSet_Ioc, rightContMono_apply, rightContMono_apply]
    rcases eq_bot_or_bot_lt (τ ω) with h | h
    · have h_empty : Ioc a b ∩ {t | (t : WithTop ι) ≤ τ ω} = ∅ := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, h, mem_empty_iff_false, iff_false,
          not_and]
        intro hat ht
        have : t = ⊥ := by
          rw [← WithTop.coe_bot] at ht
          exact le_bot_iff.1 (WithTop.coe_le_coe.1 ht)
        exact absurd (this ▸ hat.1) (not_lt_bot)
      rw [h_empty, measure_empty, stopIndicator_apply_of_eq_bot h,
        stopIndicator_apply_of_eq_bot h, sub_self, ENNReal.ofReal_zero]
    induction h' : τ ω with
    | top =>
      simp only [le_top, ofPred_true, inter_univ]
      rw [stopIndicator_apply_of_eq_top h', stopIndicator_apply_of_eq_top h', measure_Ioc,
        rightContMono_apply, rightContMono_apply]
    | coe c =>
      rw [h'] at h
      have hc : ⊥ < c := WithTop.coe_lt_coe.1 (by simpa using h)
      have h_set : {t : ι | (t : WithTop ι) ≤ (c : WithTop ι)} = Iic c := by
        ext t
        simp
      rw [h_set, Ioc_inter_Iic, measure_Ioc, rightContMono_apply, rightContMono_apply,
        stopIndicator_apply_of_eq_coe h' hc, stopIndicator_apply_of_eq_coe h' hc]
      rcases le_total a c with hac | hca
      · rw [min_eq_left hac]
      · rw [min_eq_right hca, min_eq_right (hca.trans hab.le), sub_self, ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero, sub_nonpos]
        exact hA_mono ω hca
  · rw [Measure.restrict_apply measurableSet_botSet]
    exact measure_mono_null inter_subset_left (measure_botSet _)

variable [SFinite P]

/-- The Doléans measure of `stopIndicator τ A` is the restriction of the Doléans measure of `A` to
`{(t, ω) | t ≤ τ ω}`. -/
lemma doleansMeasureOfMono_stopIndicator (hτ : Measurable τ) :
    doleansMeasureOfMono P (stopIndicator τ A) hA' hA'_rc hA'_mono
      = (doleansMeasureOfMono P A hA hA_rc hA_mono).restrict
        {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} := by
  have hR : MeasurableSet {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} :=
    measurableSet_le (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd)
  ext T hT
  rw [Measure.restrict_apply hT, doleansMeasureOfMono, doleansMeasureOfMono,
    Measure.map_apply measurable_swap hT, Measure.map_apply measurable_swap (hT.inter hR),
    Measure.compProd_apply (measurable_swap hT),
    Measure.compProd_apply (measurable_swap (hT.inter hR))]
  refine lintegral_congr fun ω ↦ ?_
  rw [kernelOfRightContAdaptedMono_stopIndicator hA hA_rc hA_mono hA' hA'_rc hA'_mono,
    Measure.restrict_apply (measurable_prodMk_left (measurable_swap hT))]
  congr 1

end Stopping

section FiniteHorizon

variable [IsFiniteMeasure P]
  (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
  (hB : Adapted 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- If `A - B` is a martingale, the increments of `A` and `B` have the same integral on every
`𝓕 i`-measurable set. -/
lemma Martingale.setIntegral_sub_eq (hA_int : ∀ t, Integrable (A t) P)
    (hB_int : ∀ t, Integrable (B t) P) (hAB : Martingale (A - B) 𝓕 P) {i j : ι} (hij : i ≤ j)
    {F : Set Ω} (hF : MeasurableSet[𝓕 i] F) :
    ∫ ω in F, (A j ω - A i ω) ∂P = ∫ ω in F, (B j ω - B i ω) ∂P := by
  have h := hAB.setIntegral_eq hij hF
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hA_int i).integrableOn (hB_int i).integrableOn,
    integral_sub (hA_int j).integrableOn (hB_int j).integrableOn] at h
  rw [integral_sub (hA_int j).integrableOn (hA_int i).integrableOn,
    integral_sub (hB_int j).integrableOn (hB_int i).integrableOn]
  linarith

include hA hA_rc hA_mono hB hB_rc hB_mono in
/-- If `A - B` is a martingale, the Doléans measures of `A` and `B` agree on the predictable
subsets of `Iic T × Ω`. -/
lemma doleansMeasureOfMono_inter_Iic_prod_eq_of_martingale (hA_int : ∀ t, Integrable (A t) P)
    (hB_int : ∀ t, Integrable (B t) P) (hAB : Martingale (A - B) 𝓕 P) (T : ι) {S : Set (ι × Ω)}
    (hS : MeasurableSet[𝓕.predictable] S) :
    doleansMeasureOfMono P A hA hA_rc hA_mono (S ∩ Iic T ×ˢ univ)
      = doleansMeasureOfMono P B hB hB_rc hB_mono (S ∩ Iic T ×ˢ univ) := by
  set μ := (doleansMeasureOfMono P A hA hA_rc hA_mono).restrict (Iic T ×ˢ univ) with hμ
  set ν := (doleansMeasureOfMono P B hB hB_rc hB_mono).restrict (Iic T ×ˢ univ) with hν
  have hTm : MeasurableSet (Iic T ×ˢ (univ : Set Ω)) := measurableSet_Iic.prod .univ
  have hμ_univ : μ univ = ENNReal.ofReal (∫ ω, (A T ω - A ⊥ ω) ∂P) := by
    rw [hμ, Measure.restrict_apply_univ,
      doleansMeasureOfMono_Iic_prod hA hA_rc hA_mono hA_int T .univ, Measure.restrict_univ]
  have hν_univ : ν univ = ENNReal.ofReal (∫ ω, (B T ω - B ⊥ ω) ∂P) := by
    rw [hν, Measure.restrict_apply_univ,
      doleansMeasureOfMono_Iic_prod hB hB_rc hB_mono hB_int T .univ, Measure.restrict_univ]
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have h_trim : μ.trim 𝓕.predictable_le_prod = ν.trim 𝓕.predictable_le_prod := by
    refine @ext_of_generate_finite (ι × Ω) 𝓕.predictable _ _ _ rfl
      𝓕.isPiSystem_predictable_generators inferInstance ?_ ?_
    · rintro _ (⟨F, hF, rfl⟩ | ⟨i, F, hF, rfl⟩)
      · rw [trim_measurableSet_eq _ (measurableSet_predictable_singleton_bot_prod hF),
          trim_measurableSet_eq _ (measurableSet_predictable_singleton_bot_prod hF),
          hμ, hν, Measure.restrict_apply ((measurableSet_singleton ⊥).prod (𝓕.le ⊥ _ hF)),
          Measure.restrict_apply ((measurableSet_singleton ⊥).prod (𝓕.le ⊥ _ hF)),
          measure_mono_null inter_subset_left (doleansMeasureOfMono_singleton_bot_prod _ _ _ F),
          measure_mono_null inter_subset_left (doleansMeasureOfMono_singleton_bot_prod _ _ _ F)]
      · rw [trim_measurableSet_eq _ (measurableSet_predictable_Ioi_prod hF),
          trim_measurableSet_eq _ (measurableSet_predictable_Ioi_prod hF),
          hμ, hν, Measure.restrict_apply (measurableSet_Ioi.prod (𝓕.le i _ hF)),
          Measure.restrict_apply (measurableSet_Ioi.prod (𝓕.le i _ hF)), prod_inter_prod,
          Ioi_inter_Iic, inter_univ]
        rcases le_or_gt i T with hiT | hTi
        · rw [doleansMeasureOfMono_Ioc_prod hA hA_rc hA_mono hA_int hiT (𝓕.le i _ hF),
            doleansMeasureOfMono_Ioc_prod hB hB_rc hB_mono hB_int hiT (𝓕.le i _ hF),
            Martingale.setIntegral_sub_eq hA_int hB_int hAB hiT hF]
        · rw [Ioc_eq_empty (not_lt.2 hTi.le), empty_prod, measure_empty, measure_empty]
    · rw [trim_measurableSet_eq _ MeasurableSet.univ, trim_measurableSet_eq _ MeasurableSet.univ,
        hμ_univ, hν_univ]
      have h := Martingale.setIntegral_sub_eq hA_int hB_int hAB (bot_le (a := T))
        (F := univ) .univ
      simp only [Measure.restrict_univ] at h
      rw [h]
  have hS' : MeasurableSet S := 𝓕.predictable_le_prod _ hS
  rw [← Measure.restrict_apply hS', ← Measure.restrict_apply hS', ← hμ, ← hν,
    ← trim_measurableSet_eq 𝓕.predictable_le_prod hS, h_trim, trim_measurableSet_eq _ hS]

end FiniteHorizon

section Local

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]
  (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
  (hB : Adapted 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))

omit [𝓕.IsRightContinuous] [Approximable 𝓕 P] in
/-- The Doléans measure of a set is the limit of the Doléans measures of its intersections with
the stochastic intervals `{(t, ω) | t ≤ τ n ω}`, for an everywhere monotone sequence of stopping
times `τ` tending almost surely to `⊤`. -/
lemma doleansMeasureOfMono_eq_iSup_inter {τ : ℕ → Ω → WithTop ι}
    (hτ_mono : ∀ ω, Monotone (τ · ω)) (hτ_top : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (S : Set (ι × Ω)) :
    doleansMeasureOfMono P A hA hA_rc hA_mono S
      = ⨆ n, doleansMeasureOfMono P A hA hA_rc hA_mono
        (S ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ n p.2}) := by
  have h_mono : Monotone fun n ↦ S ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ n p.2} :=
    fun n m hnm ↦ inter_subset_inter_right _ fun p hp ↦ hp.trans (hτ_mono p.2 hnm)
  rw [← h_mono.measure_iUnion]
  refine le_antisymm ?_ (measure_mono (iUnion_subset fun n ↦ inter_subset_left))
  obtain ⟨N, hN_sub, hN_meas, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 hτ_top)
  have h_null : doleansMeasureOfMono P A hA hA_rc hA_mono (univ ×ˢ N) = 0 := by
    rw [doleansMeasureOfMono_prod hA hA_rc hA_mono .univ hN_meas]
    exact setLIntegral_measure_zero _ _ hN
  have h_sub : S ⊆ (⋃ n, S ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ n p.2}) ∪ univ ×ˢ N := by
    rintro ⟨t, ω⟩ hp
    by_cases hω : ω ∈ N
    · exact Or.inr ⟨mem_univ _, hω⟩
    · refine Or.inl ?_
      have h_tendsto : Tendsto (τ · ω) atTop (𝓝 ⊤) := by
        by_contra h
        exact hω (hN_sub h)
      obtain ⟨n, hn⟩ := (h_tendsto.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
      exact mem_iUnion.2 ⟨n, hp, hn.le⟩
  calc doleansMeasureOfMono P A hA hA_rc hA_mono S
      ≤ doleansMeasureOfMono P A hA hA_rc hA_mono
        ((⋃ n, S ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ n p.2}) ∪ univ ×ˢ N) := measure_mono h_sub
    _ ≤ _ := (measure_union_le _ _).trans (by rw [h_null, add_zero])

include hA hA_rc hA_mono hB hB_rc hB_mono in
/-- **Doléans measures and local martingales.** If `A` and `B` are adapted processes with
right-continuous increasing paths and locally integrable supremum such that `A - B` is a local
martingale, then the Doléans measures of `A` and `B` agree on predictable sets. -/
theorem doleansMeasureOfMono_eq_of_isLocalMartingale (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hB_int : HasLocallyIntegrableSup B 𝓕 P) (hAB : IsLocalMartingale (A - B) 𝓕 P)
    {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    doleansMeasureOfMono P A hA hA_rc hA_mono S = doleansMeasureOfMono P B hB hB_rc hB_mono S := by
  have hA' : StronglyAdapted 𝓕 A := hA.stronglyAdapted
  have hB' : StronglyAdapted 𝓕 B := hB.stronglyAdapted
  -- a common, everywhere monotone, localizing sequence
  have hσ := (hA_int.isLocalizingSequence_localSeq.min hB_int.isLocalizingSequence_localSeq).min
    (Locally.isLocalizingSequence_localSeq hAB)
  have hτ := hσ.toIsPreLocalizingSequence.isLocalizingSequence_biInf'
  set σ := hA_int.localSeq ⊓ hB_int.localSeq ⊓ Locally.localSeq hAB with hσ_def
  set τ : ℕ → Ω → WithTop ι := fun n ω ↦ ⨅ j ≥ n, σ j ω with hτ_def
  have hτσ (n : ℕ) : τ n ≤ σ n := fun ω ↦ (iInf_le _ n).trans (iInf_le _ le_rfl)
  have hτ_mono (ω : Ω) : Monotone (τ · ω) := fun n m hnm ↦ biInf_mono fun k hk ↦ hnm.trans hk
  have hτ_st (n : ℕ) : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
  -- properties of the stopped processes
  have hAn_a (n : ℕ) : StronglyAdapted 𝓕 (stopIndicator (τ n) A) :=
    stronglyAdapted_stopIndicator hA' hA_rc (hτ_st n)
  have hBn_a (n : ℕ) : StronglyAdapted 𝓕 (stopIndicator (τ n) B) :=
    stronglyAdapted_stopIndicator hB' hB_rc (hτ_st n)
  have hAn_rc (n : ℕ) := isStable_rightContinuous A hA_rc (τ n) (hτ_st n)
  have hBn_rc (n : ℕ) := isStable_rightContinuous B hB_rc (τ n) (hτ_st n)
  have hAn_mono (n : ℕ) (ω : Ω) : Monotone (stopIndicator (τ n) A · ω) :=
    (hA_mono ω).stoppedProcess_indicator _ _
  have hBn_mono (n : ℕ) (ω : Ω) : Monotone (stopIndicator (τ n) B · ω) :=
    (hB_mono ω).stoppedProcess_indicator _ _
  have hAn_int (n : ℕ) (t : ι) : Integrable (stopIndicator (τ n) A t) P :=
    (isStable_hasIntegrableSup.stopIndicator_of_le (hA_int.stoppedProcess_localSeq n) (hτ_st n)
      fun ω ↦ (hτσ n ω).trans (inf_le_left.trans inf_le_left)).integrable
      (fun t ↦ ((hAn_a n t).mono (𝓕.le t)).aestronglyMeasurable) t
  have hBn_int (n : ℕ) (t : ι) : Integrable (stopIndicator (τ n) B t) P :=
    (isStable_hasIntegrableSup.stopIndicator_of_le (hB_int.stoppedProcess_localSeq n) (hτ_st n)
      fun ω ↦ (hτσ n ω).trans (inf_le_left.trans inf_le_right)).integrable
      (fun t ↦ ((hBn_a n t).mono (𝓕.le t)).aestronglyMeasurable) t
  have hABn (n : ℕ) : Martingale (stopIndicator (τ n) A - stopIndicator (τ n) B) 𝓕 P := by
    rw [← stopIndicator_sub]
    exact (isStable_martingale.stopIndicator_of_le (Locally.stoppedProcess_localSeq hAB n)
      (hτ_st n) fun ω ↦ (hτσ n ω).trans inf_le_right).1
  -- the Doléans measures of the stopped processes agree on predictable sets
  obtain ⟨T, hT_mono, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hT_union : S = ⋃ k, S ∩ Iic (T k) ×ˢ (univ : Set Ω) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_Iic, mem_univ, and_true]
    exact ⟨fun hp ↦ ⟨(hT.eventually_ge_atTop p.1).exists.choose, hp,
      (hT.eventually_ge_atTop p.1).exists.choose_spec⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
  have hT_mono' : Monotone fun k ↦ S ∩ Iic (T k) ×ˢ (univ : Set Ω) :=
    fun k l hkl ↦ inter_subset_inter_right _ (prod_mono (Iic_subset_Iic.2 (hT_mono hkl)) le_rfl)
  have h_stopped (n : ℕ) :
      doleansMeasureOfMono P _ (hAn_a n).adapted (hAn_rc n) (hAn_mono n) S
        = doleansMeasureOfMono P _ (hBn_a n).adapted (hBn_rc n) (hBn_mono n) S := by
    rw [hT_union, hT_mono'.measure_iUnion, hT_mono'.measure_iUnion]
    congr 1
    ext k
    exact doleansMeasureOfMono_inter_Iic_prod_eq_of_martingale _ _ _ _ _ _ (hAn_int n)
      (hBn_int n) (hABn n) (T k) hS
  -- conclusion
  rw [doleansMeasureOfMono_eq_iSup_inter hA hA_rc hA_mono hτ_mono hτ.tendsto_top,
    doleansMeasureOfMono_eq_iSup_inter hB hB_rc hB_mono hτ_mono hτ.tendsto_top]
  congr 1
  ext n
  have hS' : MeasurableSet S := 𝓕.predictable_le_prod _ hS
  rw [← Measure.restrict_apply hS', ← Measure.restrict_apply hS',
    ← doleansMeasureOfMono_stopIndicator hA hA_rc hA_mono (hAn_a n).adapted (hAn_rc n)
      (hAn_mono n) (hτ_st n).measurable',
    ← doleansMeasureOfMono_stopIndicator hB hB_rc hB_mono (hBn_a n).adapted (hBn_rc n)
      (hBn_mono n) (hτ_st n).measurable', h_stopped n]

end Local

section Converse

/-! ### Converse: equal Doléans measures on predictable sets -/

variable [IsFiniteMeasure P]
  (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
  (hB : Adapted 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))

include hA hA_rc hA_mono hB hB_rc hB_mono in
/-- **Converse of `doleansMeasureOfMono_eq_of_isLocalMartingale`**: if `A` and `B` are adapted
processes with right-continuous increasing paths and locally integrable supremum whose Doléans
measures agree on predictable sets, then `A - B` is a local martingale. -/
theorem isLocalMartingale_sub_of_doleansMeasureOfMono_eq (hA_int : HasLocallyIntegrableSup A 𝓕 P)
    (hB_int : HasLocallyIntegrableSup B 𝓕 P)
    (h : ∀ S, MeasurableSet[𝓕.predictable] S →
      doleansMeasureOfMono P A hA hA_rc hA_mono S = doleansMeasureOfMono P B hB hB_rc hB_mono S) :
    IsLocalMartingale (A - B) 𝓕 P := by
  have hA' : StronglyAdapted 𝓕 A := hA.stronglyAdapted
  have hB' : StronglyAdapted 𝓕 B := hB.stronglyAdapted
  have hτ := hA_int.isLocalizingSequence_localSeq.min hB_int.isLocalizingSequence_localSeq
  set τ := hA_int.localSeq ⊓ hB_int.localSeq with hτ_def
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  have hτn : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
  rw [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_sub]
  have hAn_a : StronglyAdapted 𝓕 (stopIndicator (τ n) A) :=
    stronglyAdapted_stopIndicator hA' hA_rc hτn
  have hBn_a : StronglyAdapted 𝓕 (stopIndicator (τ n) B) :=
    stronglyAdapted_stopIndicator hB' hB_rc hτn
  have hAn_rc : ∀ ω, IsRightContinuous (stopIndicator (τ n) A · ω) :=
    isStable_rightContinuous A hA_rc (τ n) hτn
  have hBn_rc : ∀ ω, IsRightContinuous (stopIndicator (τ n) B · ω) :=
    isStable_rightContinuous B hB_rc (τ n) hτn
  have hAn_mono (ω : Ω) : Monotone (stopIndicator (τ n) A · ω) :=
    (hA_mono ω).stoppedProcess_indicator _ _
  have hBn_mono (ω : Ω) : Monotone (stopIndicator (τ n) B · ω) :=
    (hB_mono ω).stoppedProcess_indicator _ _
  have hAn_int (t : ι) : Integrable (stopIndicator (τ n) A t) P :=
    (isStable_hasIntegrableSup.stopIndicator_of_le (hA_int.stoppedProcess_localSeq n) hτn
      fun _ ↦ inf_le_left).integrable
      (fun t ↦ ((hAn_a t).mono (𝓕.le t)).aestronglyMeasurable) t
  have hBn_int (t : ι) : Integrable (stopIndicator (τ n) B t) P :=
    (isStable_hasIntegrableSup.stopIndicator_of_le (hB_int.stoppedProcess_localSeq n) hτn
      fun _ ↦ inf_le_right).integrable
      (fun t ↦ ((hBn_a t).mono (𝓕.le t)).aestronglyMeasurable) t
  -- the increments of the stopped processes have the same integrals on `𝓕 s`-measurable sets
  have hR := hτn.measurableSet_predictable_setOf_le
  have h_incr {s t : ι} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
      ∫ ω in F, (stopIndicator (τ n) A t ω - stopIndicator (τ n) A s ω) ∂P
        = ∫ ω in F, (stopIndicator (τ n) B t ω - stopIndicator (τ n) B s ω) ∂P := by
    have hS : MeasurableSet[𝓕.predictable] (Ioc s t ×ˢ F) :=
      measurableSet_predictable_Ioc_prod s t hF
    have hS' : MeasurableSet (Ioc s t ×ˢ F) := 𝓕.predictable_le_prod _ hS
    have h_eq := h _ (hS.inter hR)
    rw [← Measure.restrict_apply hS', ← Measure.restrict_apply hS',
      ← doleansMeasureOfMono_stopIndicator hA hA_rc hA_mono hAn_a.adapted hAn_rc hAn_mono
        hτn.measurable',
      ← doleansMeasureOfMono_stopIndicator hB hB_rc hB_mono hBn_a.adapted hBn_rc hBn_mono
        hτn.measurable',
      doleansMeasureOfMono_Ioc_prod _ _ _ hAn_int hst (𝓕.le s _ hF),
      doleansMeasureOfMono_Ioc_prod _ _ _ hBn_int hst (𝓕.le s _ hF)] at h_eq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg (𝓕.le s _ hF) fun ω _ ↦ sub_nonneg.2 (hAn_mono ω hst))
      (setIntegral_nonneg (𝓕.le s _ hF) fun ω _ ↦ sub_nonneg.2 (hBn_mono ω hst))).1 h_eq
  refine ⟨⟨hAn_a.sub hBn_a, fun s t hst ↦ ?_⟩,
    fun ω ↦ ((hasFiniteVariation_of_monotone hAn_rc hAn_mono).isCadlag ω).sub
      ((hasFiniteVariation_of_monotone hBn_rc hBn_mono).isCadlag ω)⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) ((hAn_int t).sub (hBn_int t))
    (fun F _ _ ↦ ((hAn_int s).sub (hBn_int s)).integrableOn) (fun F hF _ ↦ ?_)
    ((hAn_a.sub hBn_a) s).aestronglyMeasurable).symm
  have h1 := h_incr hst hF
  simp only [Pi.sub_apply]
  rw [integral_sub (hAn_int t).integrableOn (hAn_int s).integrableOn,
    integral_sub (hBn_int t).integrableOn (hBn_int s).integrableOn] at h1
  rw [integral_sub (hAn_int s).integrableOn (hBn_int s).integrableOn,
    integral_sub (hAn_int t).integrableOn (hBn_int t).integrableOn]
  linarith

end Converse

section SubBot

variable (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hA_mono : ∀ ω, Monotone (A · ω)) (hA' : Adapted 𝓕 (A - fun _ ↦ A ⊥))
  (hA'_rc : ∀ ω, IsRightContinuous ((A - fun _ ↦ A ⊥ : ι → Ω → ℝ) · ω))
  (hA'_mono : ∀ ω, Monotone ((A - fun _ ↦ A ⊥ : ι → Ω → ℝ) · ω))

/-- Subtracting the initial value does not change the Stieltjes measures of the paths. -/
lemma kernelOfRightContAdaptedMono_sub_bot :
    kernelOfRightContAdaptedMono hA' hA'_rc hA'_mono
      = kernelOfRightContAdaptedMono hA hA_rc hA_mono := by
  ext1 ω
  rw [kernelOfRightContAdaptedMono_apply, kernelOfRightContAdaptedMono_apply]
  refine (eq_measure_of_measure_Ioc _ (fun a b _ ↦ ?_) (measure_botSet _)).symm
  rw [measure_Ioc, rightContMono_apply, rightContMono_apply, rightContMono_apply,
    rightContMono_apply]
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right]

/-- Subtracting the initial value does not change the Doléans measure. -/
lemma doleansMeasureOfMono_sub_bot :
    doleansMeasureOfMono P (A - fun _ ↦ A ⊥) hA' hA'_rc hA'_mono
      = doleansMeasureOfMono P A hA hA_rc hA_mono := by
  simp only [doleansMeasureOfMono, kernelOfRightContAdaptedMono_sub_bot hA hA_rc hA_mono]

end SubBot

section Compensator

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]
  (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
  (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
  {C : ι → Ω → ℝ} (hC : IsCompensator A C 𝓕 P) (hC_mono : ∀ ω, Monotone (C · ω))
include hA_int hA hA_rc hA_mono hC hC_mono

/-- **Doléans measure of the compensator** (Métivier, 15.2 and 15.3): the Doléans measures of an
adapted process `A` with right-continuous increasing paths and locally integrable variation, and of
a compensator `C` of `A` with increasing paths, agree on predictable sets. Such a compensator is
given by the predictable part of the Doob-Meyer decomposition of `A`
(`ProbabilityTheory.IsLocalSubmartingale.isCompensator_predictablePart`). -/
theorem HasLocallyIntegrableVariation.doleansMeasureOfMono_compensator {S : Set (ι × Ω)}
    (hS : MeasurableSet[𝓕.predictable] S) :
    doleansMeasureOfMono P A hA.adapted hA_rc hA_mono S
      = doleansMeasureOfMono P C hC.isStronglyPredictable.stronglyAdapted.adapted
        hC.hasFiniteVariation.isRightContinuous hC_mono S := by
  have hA_fv : HasFiniteVariation A := hasFiniteVariation_of_monotone hA_rc hA_mono
  have h_eq : posVariationProcess A = A - fun _ ↦ A ⊥ :=
    funext fun t ↦ funext fun ω ↦ posVariationProcess_of_monotone (hA_mono ω) t
  have hA' : StronglyAdapted 𝓕 (A - fun _ ↦ A ⊥) :=
    h_eq ▸ hA_fv.stronglyAdapted_posVariationProcess hA
  have hA'_rc : ∀ ω, IsRightContinuous ((A - fun _ ↦ A ⊥ : ι → Ω → ℝ) · ω) :=
    h_eq ▸ hA_fv.isRightContinuous_posVariationProcess
  have hA'_mono : ∀ ω, Monotone ((A - fun _ ↦ A ⊥ : ι → Ω → ℝ) · ω) := fun ω _ _ hst ↦ by
    simpa using hA_mono ω hst
  have hA'_int : HasLocallyIntegrableSup (A - fun _ ↦ A ⊥) 𝓕 P :=
    h_eq ▸ hA_int.hasLocallyIntegrableSup_posVariationProcess hA hA_fv
  have h_mart : IsLocalMartingale ((A - fun _ ↦ A ⊥) - C) 𝓕 P := by
    have h := hC.isLocalMartingale_sub.sub
      (isLocalMartingale_const_of_stronglyMeasurable (P := P) (hA ⊥))
    convert h using 1
    abel
  rw [← doleansMeasureOfMono_sub_bot hA.adapted hA_rc hA_mono hA'.adapted hA'_rc hA'_mono]
  exact doleansMeasureOfMono_eq_of_isLocalMartingale _ _ _ _ _ _ hA'_int
    (hC.hasLocallyIntegrableSup_of_monotone hC_mono) h_mart hS

/-- **Doléans measure of the compensator**: the Doléans measures of `A` and of a compensator of `A`
with increasing paths agree on the predictable σ-algebra. -/
theorem HasLocallyIntegrableVariation.trim_doleansMeasureOfMono_compensator :
    (doleansMeasureOfMono P A hA.adapted hA_rc hA_mono).trim 𝓕.predictable_le_prod
      = (doleansMeasureOfMono P C hC.isStronglyPredictable.stronglyAdapted.adapted
        hC.hasFiniteVariation.isRightContinuous hC_mono).trim 𝓕.predictable_le_prod := by
  refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
  rw [trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS,
    hA_int.doleansMeasureOfMono_compensator hA hA_rc hA_mono hC hC_mono hS]

/-- **Characterization of the compensator** (dual predictable projection, Métivier 14.7 and 15.2,
He-Wang-Yan 5.21): for every nonnegative predictable `H`, `E[∫ H dA] = E[∫ H dC]` for a compensator
`C` of `A` with increasing paths, where the pathwise integrals are against the Stieltjes measures of
the paths, over `(⊥, ∞)`. -/
theorem HasLocallyIntegrableVariation.lintegral_lintegral_compensator {H : ι × Ω → ℝ≥0∞}
    (hH : Measurable[𝓕.predictable] H) :
    ∫⁻ ω, ∫⁻ s, H (s, ω) ∂(kernelOfRightContAdaptedMono hA.adapted hA_rc hA_mono ω) ∂P
      = ∫⁻ ω, ∫⁻ s, H (s, ω) ∂(kernelOfRightContAdaptedMono
        hC.isStronglyPredictable.stronglyAdapted.adapted hC.hasFiniteVariation.isRightContinuous
        hC_mono ω) ∂P := by
  have hH' : Measurable H := hH.mono 𝓕.predictable_le_prod le_rfl
  rw [← lintegral_doleansMeasureOfMono _ _ _ hH', ← lintegral_doleansMeasureOfMono _ _ _ hH',
    ← lintegral_trim 𝓕.predictable_le_prod hH, ← lintegral_trim 𝓕.predictable_le_prod hH,
    hA_int.trim_doleansMeasureOfMono_compensator hA hA_rc hA_mono hC hC_mono]

end Compensator

section CompensatorEq

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
  (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
include hA_int hA hA_rc hA_mono

/-- **The compensator is the dual predictable projection** (Métivier 15.3, He-Wang-Yan 5.21): if `C`
is a predictable process with right-continuous increasing paths and locally integrable supremum,
vanishing at `⊥`, whose Doléans measure agrees with that of `A` on predictable sets, then `C` is
indistinguishable from the compensator of `A`. -/
theorem HasLocallyIntegrableVariation.compensator_eq_of_doleansMeasureOfMono_eq
    {C : ι → Ω → ℝ} (hC : IsStronglyPredictable 𝓕 C) (hC_rc : ∀ ω, IsRightContinuous (C · ω))
    (hC_mono : ∀ ω, Monotone (C · ω)) (hC_int : HasLocallyIntegrableSup C 𝓕 P)
    (hC_bot : C ⊥ =ᵐ[P] 0)
    (h : ∀ S, MeasurableSet[𝓕.predictable] S → doleansMeasureOfMono P A hA.adapted hA_rc hA_mono S
      = doleansMeasureOfMono P C hC.stronglyAdapted.adapted hC_rc hC_mono S) :
    ∀ᵐ ω ∂P, ∀ t, compensator A 𝓕 P t ω = C t ω := by
  have hA_fv : HasFiniteVariation A := hasFiniteVariation_of_monotone hA_rc hA_mono
  have h_eq : posVariationProcess A = A - fun _ ↦ A ⊥ :=
    funext fun t ↦ funext fun ω ↦ posVariationProcess_of_monotone (hA_mono ω) t
  have hA' : StronglyAdapted 𝓕 (A - fun _ ↦ A ⊥) :=
    h_eq ▸ hA_fv.stronglyAdapted_posVariationProcess hA
  have hA'_rc : ∀ ω, IsRightContinuous ((A - fun _ ↦ A ⊥ : ι → Ω → ℝ) · ω) :=
    h_eq ▸ hA_fv.isRightContinuous_posVariationProcess
  have hA'_mono : ∀ ω, Monotone ((A - fun _ ↦ A ⊥ : ι → Ω → ℝ) · ω) := fun ω _ _ hst ↦ by
    simpa using hA_mono ω hst
  have hA'_int : HasLocallyIntegrableSup (A - fun _ ↦ A ⊥) 𝓕 P :=
    h_eq ▸ hA_int.hasLocallyIntegrableSup_posVariationProcess hA hA_fv
  have h_mart := isLocalMartingale_sub_of_doleansMeasureOfMono_eq hA'.adapted hA'_rc hA'_mono
    hC.stronglyAdapted.adapted hC_rc hC_mono hA'_int hC_int fun S hS ↦ by
      rw [doleansMeasureOfMono_sub_bot hA.adapted hA_rc hA_mono, h S hS]
  have h_mart' : IsLocalMartingale (A - C) 𝓕 P := by
    have h := h_mart.add (isLocalMartingale_const_of_stronglyMeasurable (P := P) (hA ⊥))
    convert h using 1
    abel
  exact (hA_int.isLocalSubmartingale hA hA_rc hA_mono).compensator_eq_of_isLocalMartingale
    (fun ω ↦ (hA_fv.isCadlag ω)) hC hC_rc hC_mono hC_int hC_bot h_mart'

end CompensatorEq

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℕ → Ω → ℝ}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    {H : ℕ × Ω → ℝ≥0∞} (hH : Measurable[𝓕.predictable] H) :
    let hA_sub := hA_int.isLocalSubmartingale hA hA_rc hA_mono
    let hA_cadlag := fun ω ↦ (hasFiniteVariation_of_monotone hA_rc hA_mono).isCadlag ω
    ∫⁻ ω, ∫⁻ s, H (s, ω) ∂(kernelOfRightContAdaptedMono hA.adapted hA_rc hA_mono ω) ∂P
      = ∫⁻ ω, ∫⁻ s, H (s, ω) ∂(kernelOfRightContAdaptedMono
        (hA_sub.isStronglyPredictable_predictablePart hA_cadlag).stronglyAdapted.adapted
        (fun ω ↦ (hA_sub.cadlag_predictablePart hA_cadlag ω).isRightContinuous)
        (hA_sub.monotone_predictablePart hA_cadlag) ω) ∂P :=
  hA_int.lintegral_lintegral_compensator hA hA_rc hA_mono
    ((hA_int.isLocalSubmartingale hA hA_rc hA_mono).isCompensator_predictablePart _)
    ((hA_int.isLocalSubmartingale hA hA_rc hA_mono).monotone_predictablePart _) hH

end Examples
