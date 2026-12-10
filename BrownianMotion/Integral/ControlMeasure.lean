/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.Kernel
public import BrownianMotion.Integral.ControlProcess
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Control measures and localizing times of a control process

Let `A` be an adapted process with nonnegative, monotone and right-continuous paths, for example
a control process. For a stopping time `τ`, the right-hand side `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]` of
the control inequality is the integral of `‖V‖²` against the measure
`ν_τ(S) = E[A_{τ-} ∫_{(⊥, τ)} 1_S dA]` on `ι × Ω`. For a process `V` with
`∫_{(⊥, t]} ‖V‖² dA < ∞` for all `t`, the stopping times
`τ_k = inf {t | k ≤ A_t ∨ ∫_{(⊥, t]} ‖V‖² dA}` are such that `ν_{τ_k}` is finite and `V` is square
integrable with respect to `ν_{τ_k}` (Métivier, 24.1, Lemma 2).

## Main definitions

* `ProbabilityTheory.controlNormSq P A τ V`: the quantity `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`.
* `ProbabilityTheory.controlMeasure P A hA hA_rc hA_mono τ`: the measure `ν_τ` on `ι × Ω`.
* `ProbabilityTheory.controlBound A V`: the process `t ↦ A_t ∨ ∫_{(⊥, t]} ‖V‖² dA`, with values in
  `ℝ≥0∞`.
* `ProbabilityTheory.controlTime A V k`: the stopping time `τ_k`, first time at which
  `controlBound A V` reaches `k`.

## Main statements

* `ProbabilityTheory.lintegral_controlMeasure`: `∫ f dν_τ = E[A_{τ-} ∫_{(⊥, τ)} f dA]`.
* `ProbabilityTheory.isStoppingTime_controlTime`: `τ_k` is a stopping time.
* `ProbabilityTheory.leftValue_controlTime_le`, `ProbabilityTheory.lintegral_controlTime_le`:
  `A_{τ_k-} ≤ k` and `∫_{(⊥, τ_k)} ‖V‖² dA ≤ k`.
* `ProbabilityTheory.controlNormSq_controlTime_le`: `E[A_{τ_k-} ∫_{(⊥, τ_k)} ‖V‖² dA] ≤ k² P(Ω)`.
* `ProbabilityTheory.exists_lt_controlTime`: the stopping times `τ_k` tend to `⊤`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §24.1.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Countable

/-! ### Countable approximation of the times before a random time -/

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- For `t < s` in `WithTop ι`, there is a point `d` of the countable set `denseSet ι` with
`t ≤ d < s`. -/
lemma exists_mem_denseSet_le_coe_lt {t : ι} {s : WithTop ι} (hts : (t : WithTop ι) < s) :
    ∃ d ∈ denseSet ι, t ≤ d ∧ (d : WithTop ι) < s := by
  cases s with
  | coe s =>
    obtain ⟨d, hd, htd, hds⟩ := exists_mem_denseSet_Ico (WithTop.coe_lt_coe.1 hts)
    exact ⟨d, hd, htd, WithTop.coe_lt_coe.2 hds⟩
  | top =>
    by_cases ht : ∃ u, t < u
    · obtain ⟨u, htu⟩ := ht
      obtain ⟨d, hd, htd, -⟩ := exists_mem_denseSet_Ico htu
      exact ⟨d, hd, htd, WithTop.coe_lt_top d⟩
    · simp only [not_exists, not_lt] at ht
      refine ⟨t, mem_denseSet_of_nhdsGT_eq_bot ?_, le_rfl, hts⟩
      rw [nhdsGT_eq_bot_iff]
      exact Or.inl ht

/-- The set of times before `s` with values in `(⊥, s)` is the union of the intervals `(⊥, d]` for
`d` in the countable set `denseSet ι` with `d < s`. -/
lemma setOf_bot_lt_coe_lt_eq_biUnion [OrderBot ι] (s : WithTop ι) :
    {x : ι | ⊥ < x ∧ (x : WithTop ι) < s} =
      ⋃ d ∈ {d | d ∈ denseSet ι ∧ (d : WithTop ι) < s}, Ioc ⊥ d := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_Ioc, exists_prop]
  constructor
  · rintro ⟨hx, hxs⟩
    obtain ⟨d, hd, hxd, hds⟩ := exists_mem_denseSet_le_coe_lt hxs
    exact ⟨d, ⟨hd, hds⟩, hx, hxd⟩
  · rintro ⟨d, ⟨-, hds⟩, hx, hxd⟩
    exact ⟨hx, (WithTop.coe_le_coe.2 hxd).trans_lt hds⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

/-- The left value at a stopping time of a process with right-continuous paths is measurable. -/
lemma measurable_leftValue {A : ι → Ω → ℝ} (hA : ∀ t, Measurable (A t))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (leftValue A τ) :=
  measurable_iSup_lt (f := fun t ω ↦ ENNReal.ofReal (A t ω))
    (fun ω ↦ (hA_rc ω).continuous_comp ENNReal.continuous_ofReal)
    (fun t ↦ (hA t).ennreal_ofReal) hτ

variable [MeasurableSpace ι] [BorelSpace ι]

omit [BorelSpace ι] in
/-- If a measure `μ` gives mass at most `c` to `(⊥, t]` for all `t < s`, it gives mass at most `c`
to `(⊥, s)`. -/
lemma measure_setOf_bot_lt_coe_lt_le [OrderBot ι] {μ : Measure ι} {s : WithTop ι} {c : ℝ≥0∞}
    (h : ∀ t : ι, (t : WithTop ι) < s → μ (Ioc ⊥ t) ≤ c) :
    μ {x : ι | ⊥ < x ∧ (x : WithTop ι) < s} ≤ c := by
  rw [setOf_bot_lt_coe_lt_eq_biUnion, measure_biUnion_eq_iSup
    ((denseSet_countable ι).mono fun d (hd : d ∈ {d | d ∈ denseSet ι ∧ (d : WithTop ι) < s}) ↦
      hd.1)]
  · exact iSup₂_le fun d hd ↦ h d hd.2
  · intro a ha b hb
    rcases le_total a b with hab | hba
    · exact ⟨b, hb, Ioc_subset_Ioc_right hab, subset_rfl⟩
    · exact ⟨a, ha, subset_rfl, Ioc_subset_Ioc_right hba⟩

/-- For a stopping time `τ`, the set `{(t, ω) | t < τ ω}` is measurable. -/
lemma _root_.MeasureTheory.IsStoppingTime.measurableSet_setOf_coe_lt (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet {p : ι × Ω | (p.1 : WithTop ι) < τ p.2} := by
  have h_eq : {p : ι × Ω | (p.1 : WithTop ι) < τ p.2} =
      ⋃ d ∈ denseSet ι, Iic d ×ˢ {ω | (d : WithTop ι) < τ ω} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Iic, exists_prop]
    constructor
    · intro hp
      obtain ⟨d, hd, hpd, hdτ⟩ := exists_mem_denseSet_le_coe_lt hp
      exact ⟨d, hd, hpd, hdτ⟩
    · rintro ⟨d, -, hpd, hdτ⟩
      exact (WithTop.coe_le_coe.2 hpd).trans_lt hdτ
  rw [h_eq]
  refine MeasurableSet.biUnion (denseSet_countable ι) fun d _ ↦ measurableSet_Iic.prod ?_
  have := (hτ.measurableSet_le d).compl
  simp only [compl_ofPred, not_le] at this
  exact 𝓕.le d _ this

/-- For a stopping time `τ`, the stochastic interval `{(t, ω) | ⊥ < t < τ ω}` is measurable. -/
lemma _root_.MeasureTheory.IsStoppingTime.measurableSet_setOf_bot_lt_coe_lt [OrderBot ι]
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet {p : ι × Ω | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2} :=
  (measurableSet_Ioi.preimage measurable_fst).inter hτ.measurableSet_setOf_coe_lt

end Countable


section ControlMeasure

/-! ### The control measure -/

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {A A' : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {V W : ι → Ω → E}

/-- The set of times in `(⊥, u)`, for `u : WithTop ι`, is measurable. -/
lemma measurableSet_setOf_bot_lt_coe_lt {ι : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] (u : WithTop ι) :
    MeasurableSet {s : ι | ⊥ < s ∧ (s : WithTop ι) < u} := by
  cases u with
  | top =>
    simp only [WithTop.coe_lt_top, and_true]
    exact measurableSet_Ioi (a := (⊥ : ι))
  | coe x =>
    simp_rw [WithTop.coe_lt_coe]
    exact measurableSet_Ioi.inter measurableSet_Iio

/-- The squared control seminorm `E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]` of a process `V`, for a process
`A` with monotone right-continuous paths and a random time `τ`. This is the right-hand side of the
inequality defining control processes. -/
noncomputable def controlNormSq (P : Measure Ω) (A : ι → Ω → ℝ) (τ : Ω → WithTop ι)
    (V : ι → Ω → E) : ℝ≥0∞ :=
  ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
    ∂(stieltjesMeasureOfMono (A · ω)) ∂P

/-- The squared control seminorm only depends on the norms of the process. -/
lemma controlNormSq_congr_enorm {F : Type*} [NormedAddCommGroup F] {W : ι → Ω → F}
    (h : ∀ t ω, ‖V t ω‖ₑ = ‖W t ω‖ₑ) :
    controlNormSq P A τ V = controlNormSq P A τ W := by
  simp only [controlNormSq, h]

lemma controlNormSq_mono_right (h : ∀ ω, τ ω ≤ σ ω) (V : ι → Ω → E) :
    controlNormSq P A τ V ≤ controlNormSq P A σ V :=
  lintegral_mono fun ω ↦ mul_le_mul' (leftValue_mono_right (h ω))
    (lintegral_mono_set fun _ hs ↦ ⟨hs.1, hs.2.trans_le (h ω)⟩)

lemma controlNormSq_mono_left (h_le : ∀ t ω, A t ω ≤ A' t ω)
    (h_meas : ∀ ω, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω))
    (V : ι → Ω → E) :
    controlNormSq P A τ V ≤ controlNormSq P A' τ V :=
  lintegral_mono fun ω ↦ mul_le_mul' (leftValue_mono (h_le · ω))
    (lintegral_mono' (Measure.restrict_mono subset_rfl (h_meas ω)) le_rfl)

lemma controlNormSq_mono_process {F : Type*} [NormedAddCommGroup F] {W : ι → Ω → F}
    (h : ∀ t ω, ‖V t ω‖ₑ ≤ ‖W t ω‖ₑ) :
    controlNormSq P A τ V ≤ controlNormSq P A τ W :=
  lintegral_mono fun ω ↦ mul_le_mul' le_rfl (lintegral_mono fun s ↦ by gcongr; exact h s ω)

/-- The measure `ν_τ(S) = E[A_{τ-} ∫_{(⊥, τ)} 1_S dA]` on `ι × Ω`, for an adapted process `A` with
right-continuous monotone paths and a random time `τ`. The integral of `‖V‖²` against it is
`controlNormSq P A τ V` (see `lintegral_controlMeasure`). -/
noncomputable def controlMeasure (P : Measure Ω) (A : ι → Ω → ℝ) (hA : Adapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (τ : Ω → WithTop ι) : Measure (ι × Ω) :=
  ((P ⊗ₘ StieltjesFunction.kernelOfRightContAdaptedMono hA hA_rc hA_mono).map Prod.swap).withDensity
    fun p ↦ leftValue A τ p.2 * {p : ι × Ω | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2}.indicator 1 p

/-- The mass of the stochastic interval `(⊥, τ)` for the Stieltjes measure of a nonnegative
monotone right-continuous path is at most its left value at `τ`. -/
lemma stieltjesMeasureOfMono_setOf_le_leftValue (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_nonneg : ∀ t ω, 0 ≤ A t ω) (ω : Ω) :
    stieltjesMeasureOfMono (A · ω) {s | ⊥ < s ∧ (s : WithTop ι) < τ ω} ≤ leftValue A τ ω := by
  refine measure_setOf_bot_lt_coe_lt_le fun t ht ↦ ?_
  rw [stieltjesMeasureOfMono_Ioc (hA_mono ω) (hA_rc ω)]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ (hA_nonneg ⊥ ω))).trans (le_leftValue ht)

variable [SFinite P] (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
  (hA_mono : ∀ ω, Monotone (A · ω))

/-- The integral against the control measure `ν_τ` is `E[A_{τ-} ∫_{(⊥, τ)} f dA]`. -/
lemma lintegral_controlMeasure (hτ : IsStoppingTime 𝓕 τ) {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p ∂(controlMeasure P A hA hA_rc hA_mono τ) =
      ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, f (s, ω)
        ∂(stieltjesMeasureOfMono (A · ω)) ∂P := by
  have hJ := hτ.measurableSet_setOf_bot_lt_coe_lt
  have hg : Measurable fun p : ι × Ω ↦ leftValue A τ p.2 *
      {p : ι × Ω | ⊥ < p.1 ∧ (p.1 : WithTop ι) < τ p.2}.indicator 1 p :=
    ((measurable_leftValue (fun _ ↦ hA.measurable) hA_rc hτ).comp measurable_snd).mul
      (measurable_one.indicator hJ)
  have hJω (ω : Ω) : MeasurableSet {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} :=
    measurable_prodMk_right hJ
  rw [controlMeasure, lintegral_withDensity_eq_lintegral_mul _ hg hf,
    lintegral_map (hg.mul hf) measurable_swap]
  refine (Measure.lintegral_compProd ((hg.mul hf).comp measurable_swap)).trans
    (lintegral_congr fun ω ↦ ?_)
  have hfω : Measurable fun s ↦
      {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω}.indicator (fun s ↦ f (s, ω)) s :=
    (hf.comp measurable_prodMk_right).indicator (hJω ω)
  rw [StieltjesFunction.kernelOfRightContAdaptedMono_apply,
    StieltjesFunction.measure_rightContMono, ← lintegral_indicator (hJω ω),
    ← lintegral_const_mul _ hfω]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : ⊥ < s ∧ (s : WithTop ι) < τ ω <;> simp [Set.indicator, hs]

/-- The integral of `‖V‖²` against the control measure `ν_τ` is `controlNormSq P A τ V`. -/
lemma lintegral_controlMeasure_eq_controlNormSq (hτ : IsStoppingTime 𝓕 τ)
    (hV : Measurable fun p : ι × Ω ↦ ‖V p.1 p.2‖ₑ ^ 2) :
    ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(controlMeasure P A hA hA_rc hA_mono τ) = controlNormSq P A τ V :=
  lintegral_controlMeasure hA hA_rc hA_mono hτ hV

/-- The total mass of the control measure `ν_τ` is at most `E[A_{τ-}²]`. -/
lemma controlMeasure_univ_le (hτ : IsStoppingTime 𝓕 τ) (hA_nonneg : ∀ t ω, 0 ≤ A t ω) :
    controlMeasure P A hA hA_rc hA_mono τ univ ≤ ∫⁻ ω, leftValue A τ ω ^ 2 ∂P := by
  rw [← setLIntegral_one, Measure.restrict_univ,
    lintegral_controlMeasure hA hA_rc hA_mono hτ measurable_const]
  refine lintegral_mono fun ω ↦ ?_
  rw [setLIntegral_one, sq]
  gcongr
  exact stieltjesMeasureOfMono_setOf_le_leftValue hA_rc hA_mono hA_nonneg ω

end ControlMeasure


section ControlTime

/-! ### The localizing times -/

section HittingTime

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι]

/-- For a monotone right-continuous function `Y`, the first time at which `Y` reaches the level `c`
is at most `t` iff `c ≤ Y t`. -/
lemma hittingAfter_Ici_le_iff {Y : ι → ℝ≥0∞} (hY : Monotone Y) (hY_rc : IsRightContinuous Y)
    {c : ℝ≥0∞} {t : ι} :
    Function.hittingAfter Y (Ici c) ⊥ ≤ t ↔ c ≤ Y t := by
  refine ⟨fun h ↦ ?_, fun h ↦ Function.hittingAfter_le_of_mem bot_le h⟩
  by_contra hct
  rw [not_le] at hct
  -- the times at which `Y` is above `c` are after `t`
  have h_gt (s : ι) (hs : c ≤ Y s) : t < s :=
    lt_of_not_ge fun hst ↦ (hct.trans_le' (hY hst)).not_ge hs
  obtain ⟨w, htw, hw⟩ : ∃ w : WithTop ι, (t : WithTop ι) < w ∧ ∀ s, c ≤ Y s → w ≤ s := by
    rcases eq_or_neBot (𝓝[>] t) with h_bot | h_ne
    · rcases nhdsGT_eq_bot_iff.1 h_bot with h_top | ⟨u, htu⟩
      · exact ⟨⊤, WithTop.coe_lt_top t, fun s hs ↦ absurd (h_gt s hs) (h_top s).not_gt⟩
      · exact ⟨u, WithTop.coe_lt_coe.2 htu.lt,
          fun s hs ↦ WithTop.coe_le_coe.2 (htu.ge_of_gt (h_gt s hs))⟩
    · obtain ⟨u, hu, htu⟩ :=
        (((hY_rc t).eventually (gt_mem_nhds hct)).and self_mem_nhdsWithin).exists
      refine ⟨u, WithTop.coe_lt_coe.2 htu, fun s hs ↦ WithTop.coe_le_coe.2 ?_⟩
      exact le_of_not_ge fun hsu ↦ (hu.trans_le' (hY hsu)).not_ge hs
  exact (htw.trans_le ((Function.le_hittingAfter_iff.2 fun s _ hs ↦ hw s hs).trans h)).false

end HittingTime

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {A : ι → Ω → ℝ} {V : ι → Ω → E} {k : ℕ}

/-- The process `t ↦ A_t ∨ ∫_{(⊥, t]} ‖V‖² dA`, with values in `ℝ≥0∞`. -/
noncomputable def controlBound (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (A t ω) ⊔ ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))

/-- The localizing time `τ_k = inf {t | k ≤ A_t ∨ ∫_{(⊥, t]} ‖V‖² dA}` (Métivier, 24.1, Lemma 2):
the first time at which `controlBound A V` reaches `k`. -/
noncomputable def controlTime (A : ι → Ω → ℝ) (V : ι → Ω → E) (k : ℕ) (ω : Ω) : WithTop ι :=
  Function.hittingAfter (controlBound A V · ω) (Ici (k : ℝ≥0∞)) ⊥

/-- The localizing times only depend on the norms of the process. -/
lemma controlTime_congr_enorm {F : Type*} [NormedAddCommGroup F] {W : ι → Ω → F}
    (h : ∀ t ω, ‖V t ω‖ₑ = ‖W t ω‖ₑ) :
    controlTime A V = controlTime A W := by
  funext k ω
  simp only [controlTime, controlBound, h]

lemma monotone_controlBound (hA_mono : ∀ ω, Monotone (A · ω)) (ω : Ω) :
    Monotone (controlBound A V · ω) :=
  fun _ _ hst ↦ sup_le_sup (ENNReal.ofReal_le_ofReal (hA_mono ω hst))
    (lintegral_mono_set (Ioc_subset_Ioc_right hst))

/-- The process `t ↦ ∫_{(⊥, t]} f dμ` is right-continuous if it is finite. -/
lemma isRightContinuous_lintegral_Ioc {μ : Measure ι} {f : ι → ℝ≥0∞}
    (hf : ∀ t, ∫⁻ s in Ioc ⊥ t, f s ∂μ ≠ ∞) :
    IsRightContinuous fun t ↦ ∫⁻ s in Ioc ⊥ t, f s ∂μ := by
  intro a
  rcases eq_or_neBot (𝓝[>] a) with h_bot | h_ne
  · simp [ContinuousWithinAt, h_bot]
  obtain ⟨b, hab⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin (s := Ioi a) (a := a))
  have h_inter : ⋂ r > a, Ioc ⊥ r = Ioc ⊥ a := by
    ext x
    simp only [mem_iInter, mem_Ioc]
    refine ⟨fun h ↦ ⟨(h b hab).1, le_of_not_gt fun hax ↦ ?_⟩,
      fun h r har ↦ ⟨h.1, h.2.trans har.le⟩⟩
    obtain ⟨d, hd⟩ := Filter.nonempty_of_mem (Ioo_mem_nhdsGT hax)
    exact (h d hd.1).2.not_gt hd.2
  have h_tendsto := tendsto_measure_biInter_gt (μ := μ.withDensity f) (s := fun r ↦ Ioc ⊥ r)
    (a := a) (fun _ _ ↦ nullMeasurableSet_Ioc) (fun _ _ _ hij ↦ Ioc_subset_Ioc_right hij)
    ⟨b, hab, by rw [withDensity_apply _ measurableSet_Ioc]; exact hf b⟩
  rw [h_inter] at h_tendsto
  simp_rw [Function.comp_def, withDensity_apply _ measurableSet_Ioc] at h_tendsto
  exact h_tendsto

lemma isRightContinuous_controlBound (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) (ω : Ω) :
    IsRightContinuous (controlBound A V · ω) :=
  ((hA_rc ω).continuous_comp ENNReal.continuous_ofReal).continuous_comp₂
    (isRightContinuous_lintegral_Ioc (hV ω)) continuous_sup

lemma controlTime_le_iff (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    {ω : Ω} {t : ι} :
    controlTime A V k ω ≤ t ↔ (k : ℝ≥0∞) ≤ controlBound A V t ω :=
  hittingAfter_Ici_le_iff (monotone_controlBound hA_mono ω)
    (isRightContinuous_controlBound hA_rc hV ω)

lemma lt_controlTime_iff (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    {ω : Ω} {t : ι} :
    (t : WithTop ι) < controlTime A V k ω ↔ controlBound A V t ω < k := by
  rw [← not_le, controlTime_le_iff hA_mono hA_rc hV, not_le]

lemma controlBound_lt_of_lt_controlTime {ω : Ω} {t : ι}
    (ht : (t : WithTop ι) < controlTime A V k ω) :
    controlBound A V t ω < k :=
  not_le.1 (Function.notMem_of_lt_hittingAfter bot_le ht)

lemma monotone_controlTime (A : ι → Ω → ℝ) (V : ι → Ω → E) (ω : Ω) :
    Monotone (controlTime A V · ω) :=
  fun _ _ hkl ↦ Function.hittingAfter_set_antitone _ _ (Ici_subset_Ici.2 (by exact_mod_cast hkl))

/-- The localizing times `τ_k` tend to `⊤`: every time is before `τ_k` for `k` large enough. -/
lemma exists_lt_controlTime (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (ω : Ω) (t : ι) :
    ∃ k, (t : WithTop ι) < controlTime A V k ω := by
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (r := controlBound A V t ω)
    (max_ne_top ENNReal.ofReal_ne_top (hV ω t))
  exact ⟨k, (lt_controlTime_iff hA_mono hA_rc hV).2 hk⟩

lemma eventually_lt_controlTime (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (ω : Ω) (t : ι) :
    ∀ᶠ k in atTop, (t : WithTop ι) < controlTime A V k ω := by
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA_mono hA_rc hV ω t
  filter_upwards [eventually_ge_atTop k] with l hl
  exact hk.trans_le (monotone_controlTime A V ω hl)

/-- The left value of `A` at `τ_k` is at most `k`. -/
lemma leftValue_controlTime_le (ω : Ω) : leftValue A (controlTime A V k) ω ≤ k :=
  leftValue_le_iff.2 fun _ ht ↦ (le_sup_left.trans (controlBound_lt_of_lt_controlTime ht).le)

/-- The integral of `‖V‖²` against `dA` on `(⊥, τ_k)` is at most `k`. -/
lemma lintegral_controlTime_le (ω : Ω) :
    ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < controlTime A V k ω}, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (A · ω)) ≤ k := by
  rw [← withDensity_apply' _ _]
  refine measure_setOf_bot_lt_coe_lt_le fun t ht ↦ ?_
  rw [withDensity_apply' _ _]
  exact le_sup_right.trans (controlBound_lt_of_lt_controlTime ht).le

/-- The squared control seminorm of `V` at `τ_k` is at most `k² P(Ω)`. -/
lemma controlNormSq_controlTime_le :
    controlNormSq P A (controlTime A V k) V ≤ (k : ℝ≥0∞) ^ 2 * P univ := by
  rw [← lintegral_const, sq]
  exact lintegral_mono fun ω ↦ mul_le_mul' (leftValue_controlTime_le ω) (lintegral_controlTime_le ω)

end ControlTime


section Adapted

/-! ### The localizing times are stopping times -/

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- For a progressively measurable process `V` and an adapted process `A` with monotone
right-continuous paths, the process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is adapted. -/
lemma measurable_lintegral_Ioc_stieltjesMeasureOfMono (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV : IsStronglyProgressive 𝓕 V) (t : ι) :
    Measurable[𝓕 t] fun ω ↦ ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) := by
  -- the process `A` stopped at `t`
  have hA'_mono : ∀ ω, Monotone (fun s ↦ A (min s t) ω) :=
    fun ω a b hab ↦ hA_mono ω (min_le_min_right t hab)
  have hA'_rc : ∀ ω, IsRightContinuous (fun s ↦ A (min s t) ω) :=
    fun ω ↦ (hA_rc ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right t h)
      (continuous_id.min continuous_const)
  have hA'_meas : ∀ s, Measurable[𝓕 t]
      (fun ω ↦ StieltjesFunction.rightContMono hA'_rc hA'_mono ω s) :=
    fun s ↦ (hA (min s t)).mono (𝓕.mono (min_le_right s t)) le_rfl
  have h_eq (ω : Ω) : (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t) =
      (StieltjesFunction.rightContMono hA'_rc hA'_mono ω).measure.restrict (Ioc ⊥ t) := by
    rw [StieltjesFunction.measure_rightContMono,
      stieltjesMeasureOfMono_comp_min (hA_mono ω) (hA_rc ω),
      Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Iic, min_self]
  let _ : MeasurableSpace Ω := 𝓕 t
  -- the kernel `ω ↦ dA(ω)` restricted to `(⊥, t]` is `𝓕 t`-measurable
  let κ : Kernel Ω ι := ⟨fun ω ↦ (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t), by
    simp_rw [h_eq]
    exact StieltjesFunction.measurable_measure_restrict_Ioc hA'_meas ⊥ t⟩
  have (ω : Ω) : IsFiniteMeasure (κ ω) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have : IsSFiniteKernel κ := Kernel.isSFiniteKernel_of_isFiniteMeasure κ
  have hg : Measurable fun p : Ω × ι ↦ ‖V (min p.2 t) p.1‖ₑ ^ 2 := by
    have hφ : Measurable fun p : Ω × ι ↦ ((⟨min p.2 t, min_le_right _ _⟩ : Iic t), p.1) :=
      ((measurable_snd.min measurable_const).subtype_mk).prodMk measurable_fst
    exact ((hV t).comp_measurable hφ).eNorm.pow_const 2
  convert Measurable.lintegral_kernel_prod_right' (κ := κ) hg using 1
  ext ω
  exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [min_eq_left hs.2]

lemma adapted_controlBound (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 (controlBound A V) :=
  fun t ↦ (hA t).ennreal_ofReal.max
    (measurable_lintegral_Ioc_stieltjesMeasureOfMono hA hA_mono hA_rc hV t)

/-- The localizing times `τ_k` are stopping times. -/
lemma isStoppingTime_controlTime (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hV_prog : IsStronglyProgressive 𝓕 V)
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) (k : ℕ) :
    IsStoppingTime 𝓕 (controlTime A V k) := by
  intro t
  simp_rw [controlTime_le_iff hA_mono hA_rc hV]
  exact adapted_controlBound hA hA_mono hA_rc hV_prog t measurableSet_Ici

end Adapted

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

example {𝓕 : Filtration ℕ mΩ} {A : ℕ → Ω → ℝ} {V : ℕ → Ω → E} (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hV_prog : IsStronglyProgressive 𝓕 V)
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) (k : ℕ) :
    IsStoppingTime 𝓕 (controlTime A V k) :=
  isStoppingTime_controlTime hA hA_mono
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hV_prog hV k

example {𝓕 : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E} (hA : Adapted 𝓕 A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hV_prog : IsStronglyProgressive 𝓕 V)
    (hV : ∀ ω t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞) (k : ℕ) :
    IsStoppingTime 𝓕 (controlTime A V k) :=
  isStoppingTime_controlTime hA hA_mono hA_rc hV_prog hV k

end Examples
