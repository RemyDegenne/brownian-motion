/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.Predictable
public import BrownianMotion.StochasticIntegral.MonotoneProcess
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Martingale.Basic

/-! # Doléans measure

For an adapted process `A` with monotone right-continuous paths, the Doléans measure of `A` is the
measure `s ↦ E[∫ 1_s(t, ω) dA_t(ω)]` on `ι × Ω`, where `dA(ω) = stieltjesMeasureOfMono (A · ω)` is
the Stieltjes measure of the path of `A`.

## Main definitions

* `MeasureTheory.doleansMeasureOfMono P A`: the Doléans measure of a process `A`. It is defined
  for every process, and is meaningful for adapted processes with monotone right-continuous paths.

## Main statements

* `MeasureTheory.doleansMeasureOfMono_Ioc_prod`: the Doléans measure of `(a, b] × F` is
  `E[1_F (A b - A a)]`.
* `MeasureTheory.lintegral_doleansMeasureOfMono`: the integral with respect to the Doléans measure
  is the iterated integral `E[∫ f(s, ω) dA_s(ω)]`.
* `MeasureTheory.isFiniteMeasure_doleansMeasureOfMono_of_integral_le`: the Doléans measure is finite
  if `E[A t - A ⊥]` is bounded in `t`.
* `MeasureTheory.doleansMeasureOfMono_inter_Iic_prod_eq_of_martingale`: if `A - B` is a
  martingale, the Doléans measures of `A` and `B` agree on the predictable subsets of `Iic T × Ω`.
* `MeasureTheory.doleansMeasureOfMono_eq_of_martingale`: if the index set has a top element and
  `A - B` is a martingale, then the Doléans measures of `A` and `B` agree on predictable sets.
-/

@[expose] public section

open MeasureTheory Filter Order ProbabilityTheory
open scoped NNReal ENNReal Topology

section General

/-! ### Index set which does not necessarily have a top element -/

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A : ι → Ω → ℝ}
  (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))

namespace MeasureTheory

open StieltjesFunction

/-- The Doléans measure on `ι × Ω` of a process `A`: the measure `s ↦ E[∫ 1_s(t, ω) dA_t(ω)]`,
where `dA(ω) = stieltjesMeasureOfMono (A · ω)` is the Stieltjes measure of the path of `A`.

It is meant for adapted processes with monotone right-continuous paths, for which this formula
holds (see `lintegral_doleansMeasureOfMono`). It is built from the kernel
`kernelOfRightContAdaptedMono A`, which is `0` if `ω ↦ stieltjesMeasureOfMono (A · ω)` is not
measurable. -/
noncomputable def doleansMeasureOfMono (P : Measure Ω) (A : ι → Ω → ℝ) : Measure (ι × Ω) :=
  (P ⊗ₘ kernelOfRightContAdaptedMono A).map Prod.swap

variable [SFinite P]

/-- The Doléans measure does not charge `{⊥} × Ω`. -/
@[simp]
lemma doleansMeasureOfMono_singleton_bot_prod (F : Set Ω) :
    doleansMeasureOfMono P A ({⊥} ×ˢ F) = 0 := by
  refine measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ F)) ?_
  rw [doleansMeasureOfMono,
    Measure.map_apply measurable_swap ((measurableSet_singleton ⊥).prod .univ),
    Set.preimage_swap_prod, Measure.compProd_apply_prod .univ (measurableSet_singleton ⊥)]
  simp

/-- The Doléans measure does not charge `ι × N` for a `P`-null set `N`. -/
lemma doleansMeasureOfMono_univ_prod_eq_zero {N : Set Ω} (hN : P N = 0) :
    doleansMeasureOfMono P A (Set.univ ×ˢ N) = 0 := by
  refine measure_mono_null (Set.prod_mono subset_rfl (subset_toMeasurable P N)) ?_
  rw [doleansMeasureOfMono,
    Measure.map_apply measurable_swap (MeasurableSet.univ.prod (measurableSet_toMeasurable P N)),
    Set.preimage_swap_prod, Measure.compProd_apply_prod (measurableSet_toMeasurable P N) .univ]
  exact setLIntegral_measure_zero _ _ (by rwa [measure_toMeasurable])

include hA hA_rc hA_mono

/-- The Doléans measure of a measurable set is the expectation of the Stieltjes measures of its
sections. -/
lemma doleansMeasureOfMono_apply {C : Set (ι × Ω)} (hC : MeasurableSet C) :
    doleansMeasureOfMono P A C
      = ∫⁻ ω, stieltjesMeasureOfMono (A · ω) ((fun x ↦ (x, ω)) ⁻¹' C) ∂P := by
  rw [doleansMeasureOfMono, Measure.map_apply measurable_swap hC,
    Measure.compProd_apply (measurable_swap hC)]
  refine lintegral_congr fun ω ↦ ?_
  rw [kernelOfRightContAdaptedMono_apply hA hA_rc hA_mono]
  rfl

/-- The Doléans measure of a measurable rectangle. -/
lemma doleansMeasureOfMono_prod {s : Set ι} {F : Set Ω} (hs : MeasurableSet s)
    (hF : MeasurableSet F) :
    doleansMeasureOfMono P A (s ×ˢ F) = ∫⁻ ω in F, stieltjesMeasureOfMono (A · ω) s ∂P := by
  rw [doleansMeasureOfMono, Measure.map_apply measurable_swap (hs.prod hF), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hF hs]
  exact lintegral_congr fun ω ↦ by rw [kernelOfRightContAdaptedMono_apply hA hA_rc hA_mono]

/-- The Doléans measure of `(a, b] × F` is `E[1_F (A b - A a)]`. -/
lemma doleansMeasureOfMono_Ioc_prod (hA_int : ∀ t, Integrable (A t) P) {a b : ι} (hab : a ≤ b)
    {F : Set Ω} (hF : MeasurableSet F) :
    doleansMeasureOfMono P A (Set.Ioc a b ×ˢ F)
      = ENNReal.ofReal (∫ ω in F, (A b ω - A a ω) ∂P) := by
  have h_int : Integrable (fun ω ↦ A b ω - A a ω) P := (hA_int b).sub (hA_int a)
  rw [doleansMeasureOfMono_prod hA hA_rc hA_mono measurableSet_Ioc hF,
    ofReal_integral_eq_lintegral_ofReal h_int.integrableOn
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA_mono ω hab))]
  exact lintegral_congr fun ω ↦ stieltjesMeasureOfMono_Ioc (hA_mono ω) (hA_rc ω) a b

/-- The Doléans measure of `[⊥, b] × F` is `E[1_F (A b - A ⊥)]`. -/
lemma doleansMeasureOfMono_Iic_prod (hA_int : ∀ t, Integrable (A t) P) (b : ι) {F : Set Ω}
    (hF : MeasurableSet F) :
    doleansMeasureOfMono P A (Set.Iic b ×ˢ F)
      = ENNReal.ofReal (∫ ω in F, (A b ω - A ⊥ ω) ∂P) := by
  have h_int : Integrable (fun ω ↦ A b ω - A ⊥ ω) P := (hA_int b).sub (hA_int ⊥)
  rw [doleansMeasureOfMono_prod hA hA_rc hA_mono measurableSet_Iic hF,
    ofReal_integral_eq_lintegral_ofReal h_int.integrableOn
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA_mono ω bot_le))]
  exact lintegral_congr fun ω ↦ stieltjesMeasureOfMono_Iic (hA_mono ω) (hA_rc ω) b

/-- The integral with respect to the Doléans measure is the iterated integral
`E[∫ f(s, ω) dA_s(ω)]`. -/
lemma lintegral_doleansMeasureOfMono {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(doleansMeasureOfMono P A)
      = ∫⁻ ω, ∫⁻ s, f (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) ∂P := by
  rw [doleansMeasureOfMono, lintegral_map hf measurable_swap]
  refine (Measure.lintegral_compProd (hf.comp measurable_swap)).trans (lintegral_congr fun ω ↦ ?_)
  rw [kernelOfRightContAdaptedMono_apply hA hA_rc hA_mono]
  rfl

/-- If `E[A t - A ⊥]` is bounded by `C` for all `t`, then the total mass of the Doléans measure is
at most `C`. -/
lemma doleansMeasureOfMono_univ_le (hA_int : ∀ t, Integrable (A t) P) {C : ℝ}
    (hC : ∀ t, ∫ ω, (A t ω - A ⊥ ω) ∂P ≤ C) :
    doleansMeasureOfMono P A Set.univ ≤ ENNReal.ofReal C := by
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_univ : (Set.univ : Set (ι × Ω)) = ⋃ n, Set.Iic (u n) ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_prod, Set.mem_Iic, and_true, true_iff]
    exact (hu.eventually_ge_atTop p.1).exists
  have h_mono : Monotone fun n ↦ Set.Iic (u n) ×ˢ (Set.univ : Set Ω) :=
    fun n m hnm ↦ Set.prod_mono (Set.Iic_subset_Iic.2 (hu_mono hnm)) subset_rfl
  rw [h_univ, h_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  rw [doleansMeasureOfMono_Iic_prod hA hA_rc hA_mono hA_int (u n) .univ, Measure.restrict_univ]
  exact ENNReal.ofReal_le_ofReal (hC (u n))

/-- The Doléans measure is finite if `E[A t - A ⊥]` is bounded in `t`. -/
lemma isFiniteMeasure_doleansMeasureOfMono_of_integral_le (hA_int : ∀ t, Integrable (A t) P) {C : ℝ}
    (hC : ∀ t, ∫ ω, (A t ω - A ⊥ ω) ∂P ≤ C) :
    IsFiniteMeasure (doleansMeasureOfMono P A) :=
  ⟨(doleansMeasureOfMono_univ_le hA hA_rc hA_mono hA_int hC).trans_lt ENNReal.ofReal_lt_top⟩

section Martingale

open Set

variable [IsFiniteMeasure P] {B : ι → Ω → ℝ} (hB : Adapted 𝓕 B)
  (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))

include hA hA_rc hA_mono hB hB_rc hB_mono in
/-- If `A - B` is a martingale, the Doléans measures of `A` and `B` agree on the predictable
subsets of `Iic T × Ω`. -/
lemma doleansMeasureOfMono_inter_Iic_prod_eq_of_martingale (hA_int : ∀ t, Integrable (A t) P)
    (hB_int : ∀ t, Integrable (B t) P) (hAB : Martingale (A - B) 𝓕 P) (T : ι) {S : Set (ι × Ω)}
    (hS : MeasurableSet[𝓕.predictable] S) :
    doleansMeasureOfMono P A (S ∩ Iic T ×ˢ univ)
      = doleansMeasureOfMono P B (S ∩ Iic T ×ˢ univ) := by
  set μ := (doleansMeasureOfMono P A).restrict (Iic T ×ˢ univ) with hμ
  set ν := (doleansMeasureOfMono P B).restrict (Iic T ×ˢ univ) with hν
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
          measure_mono_null inter_subset_left (doleansMeasureOfMono_singleton_bot_prod F),
          measure_mono_null inter_subset_left (doleansMeasureOfMono_singleton_bot_prod F)]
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

end Martingale

end MeasureTheory

end General

/-! ### Index set with a top element -/

variable {ι Ω : Type*} [CompleteLinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  {A B : ι → Ω → ℝ}

namespace MeasureTheory

open StieltjesFunction

variable (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hA_mono : ∀ ω, Monotone (A · ω))
  (hB : Adapted 𝓕 B) (hB_rc : ∀ ω, IsRightContinuous (B · ω))
  (hB_mono : ∀ ω, Monotone (B · ω))

section DoleansMeasure

include hA hA_rc hA_mono

-- TODO: unused
/-- The Doléans measure of `(i, ⊤] × F` is `E[1_F (A ⊤ - A i)]`. -/
lemma doleansMeasureOfMono_Ioi_prod (hA_int : ∀ t, Integrable (A t) P) (i : ι) {F : Set Ω}
    (hF : MeasurableSet F) :
    doleansMeasureOfMono P A (Set.Ioi i ×ˢ F)
      = ENNReal.ofReal (∫ ω in F, (A ⊤ ω - A i ω) ∂P) := by
  have h_int : Integrable (fun ω ↦ A ⊤ ω - A i ω) P := (hA_int ⊤).sub (hA_int i)
  rw [doleansMeasureOfMono_prod hA hA_rc hA_mono measurableSet_Ioi hF,
    ofReal_integral_eq_lintegral_ofReal h_int.integrableOn
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA_mono ω le_top))]
  exact lintegral_congr fun ω ↦ stieltjesMeasureOfMono_Ioi (hA_mono ω) (hA_rc ω) i

/-- The total mass of the Doléans measure is `E[A ⊤ - A ⊥]`. -/
lemma doleansMeasureOfMono_univ (hA_int : ∀ t, Integrable (A t) P) :
    doleansMeasureOfMono P A Set.univ
      = ENNReal.ofReal (∫ ω, (A ⊤ ω - A ⊥ ω) ∂P) := by
  have h_int : Integrable (fun ω ↦ A ⊤ ω - A ⊥ ω) P := (hA_int ⊤).sub (hA_int ⊥)
  rw [← Set.univ_prod_univ, doleansMeasureOfMono_prod hA hA_rc hA_mono .univ .univ,
    Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal h_int
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (hA_mono ω le_top))]
  exact lintegral_congr fun ω ↦ stieltjesMeasureOfMono_univ (hA_mono ω) (hA_rc ω)

/-- The Doléans measure of an integrable process is finite. -/
lemma isFiniteMeasure_doleansMeasureOfMono (hA_int : ∀ t, Integrable (A t) P) :
    IsFiniteMeasure (doleansMeasureOfMono P A) :=
  ⟨by simp [doleansMeasureOfMono_univ hA hA_rc hA_mono hA_int]⟩

/-- The integral of a bounded jointly measurable function with respect to the Doléans measure is
the iterated integral `E[∫ H(s, ω) dA_s(ω)]`. -/
lemma integral_doleansMeasureOfMono (hA_int : ∀ t, Integrable (A t) P) {H : ι × Ω → ℝ} {C : ℝ}
    (hH : Measurable H) (hC : ∀ p, |H p| ≤ C) :
    ∫ p, H p ∂(doleansMeasureOfMono P A)
      = ∫ ω, ∫ s, H (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) ∂P := by
  have := isFiniteMeasure_doleansMeasureOfMono hA hA_rc hA_mono hA_int
  have h_int : Integrable H (doleansMeasureOfMono P A) :=
    Integrable.of_bound hH.aestronglyMeasurable C (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      exact hC p)
  rw [doleansMeasureOfMono,
    integrable_map_measure hH.aestronglyMeasurable measurable_swap.aemeasurable] at h_int
  rw [doleansMeasureOfMono, integral_map measurable_swap.aemeasurable hH.aestronglyMeasurable]
  refine (Measure.integral_compProd h_int).trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  simp only [kernelOfRightContAdaptedMono_apply hA hA_rc hA_mono]
  rfl

end DoleansMeasure

section Uniqueness

include hA hA_rc hA_mono hB hB_rc hB_mono

/-- If `A - B` is a martingale, then the Doléans measures of `A` and `B` agree on the predictable
σ-algebra. This is `doleansMeasureOfMono_inter_Iic_prod_eq_of_martingale` for `T = ⊤`. -/
lemma doleansMeasureOfMono_trim_eq_of_martingale (hA_int : ∀ t, Integrable (A t) P)
    (hB_int : ∀ t, Integrable (B t) P) (hAB : Martingale (A - B) 𝓕 P) :
    (doleansMeasureOfMono P A).trim 𝓕.predictable_le_prod
      = (doleansMeasureOfMono P B).trim 𝓕.predictable_le_prod := by
  refine @Measure.ext _ 𝓕.predictable _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs]
  simpa using doleansMeasureOfMono_inter_Iic_prod_eq_of_martingale hA hA_rc hA_mono hB hB_rc
    hB_mono hA_int hB_int hAB ⊤ hs

/-- If `A - B` is a martingale, then the Doléans measures of `A` and `B` agree on predictable
sets. -/
lemma doleansMeasureOfMono_eq_of_martingale (hA_int : ∀ t, Integrable (A t) P)
    (hB_int : ∀ t, Integrable (B t) P) (hAB : Martingale (A - B) 𝓕 P) {s : Set (ι × Ω)}
    (hs : MeasurableSet[𝓕.predictable] s) :
    doleansMeasureOfMono P A s = doleansMeasureOfMono P B s := by
  rw [← trim_measurableSet_eq 𝓕.predictable_le_prod hs,
    doleansMeasureOfMono_trim_eq_of_martingale hA hA_rc hA_mono hB hB_rc hB_mono hA_int hB_int hAB,
    trim_measurableSet_eq _ hs]

/-- **Uniqueness of the Doléans measure on predictable integrands**: if `A` and `B` are
right-continuous, monotone, adapted, integrable processes such that `A - B` is a martingale, then
for every bounded predictable `H`, `E[∫ H dA] = E[∫ H dB]`. -/
theorem integral_integral_stieltjesMeasureOfMono_eq_of_martingale
    (hA_int : ∀ t, Integrable (A t) P) (hB_int : ∀ t, Integrable (B t) P)
    (hAB : Martingale (A - B) 𝓕 P) {H : ι × Ω → ℝ} {C : ℝ}
    (hH : StronglyMeasurable[𝓕.predictable] H) (hC : ∀ p, |H p| ≤ C) :
    ∫ ω, ∫ s, H (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) ∂P
      = ∫ ω, ∫ s, H (s, ω) ∂(stieltjesMeasureOfMono (B · ω)) ∂P := by
  have hH' : Measurable H := hH.measurable.mono 𝓕.predictable_le_prod le_rfl
  rw [← integral_doleansMeasureOfMono hA hA_rc hA_mono hA_int hH' hC,
    ← integral_doleansMeasureOfMono hB hB_rc hB_mono hB_int hH' hC,
    integral_trim 𝓕.predictable_le_prod hH, integral_trim 𝓕.predictable_le_prod hH,
    doleansMeasureOfMono_trim_eq_of_martingale hA hA_rc hA_mono hB hB_rc hB_mono hA_int hB_int hAB]

-- TODO: unused
/-- Version of `integral_integral_stieltjesMeasureOfMono_eq_of_martingale` for an integrand which is
`Measurable` with respect to the predictable σ-algebra. -/
theorem integral_integral_stieltjesMeasureOfMono_eq_of_martingale'
    (hA_int : ∀ t, Integrable (A t) P) (hB_int : ∀ t, Integrable (B t) P)
    (hAB : Martingale (A - B) 𝓕 P) {H : ι × Ω → ℝ} {C : ℝ}
    (hH : Measurable[𝓕.predictable] H) (hC : ∀ p, |H p| ≤ C) :
    ∫ ω, ∫ s, H (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) ∂P
      = ∫ ω, ∫ s, H (s, ω) ∂(stieltjesMeasureOfMono (B · ω)) ∂P :=
  integral_integral_stieltjesMeasureOfMono_eq_of_martingale hA hA_rc hA_mono hB hB_rc
    hB_mono hA_int hB_int hAB hH.stronglyMeasurable hC

-- TODO: unused
/-- Version of `integral_integral_stieltjesMeasureOfMono_eq_of_martingale` for a bounded strongly
predictable process. -/
theorem IsStronglyPredictable.integral_integral_stieltjesMeasureOfMono_eq
    (hA_int : ∀ t, Integrable (A t) P) (hB_int : ∀ t, Integrable (B t) P)
    (hAB : Martingale (A - B) 𝓕 P) {u : ι → Ω → ℝ} {C : ℝ}
    (hu : IsStronglyPredictable 𝓕 u) (hC : ∀ s ω, |u s ω| ≤ C) :
    ∫ ω, ∫ s, u s ω ∂(stieltjesMeasureOfMono (A · ω)) ∂P
      = ∫ ω, ∫ s, u s ω ∂(stieltjesMeasureOfMono (B · ω)) ∂P :=
  integral_integral_stieltjesMeasureOfMono_eq_of_martingale hA hA_rc hA_mono hB hB_rc
    hB_mono hA_int hB_int hAB (H := Function.uncurry u) hu (fun p ↦ hC p.1 p.2)

end Uniqueness

end MeasureTheory
