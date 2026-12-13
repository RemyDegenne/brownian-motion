/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Greg Neustroev, Shehzad Hathi
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping

/-!
# Predictable processes

This file complements `Mathlib.Probability.Process.Predictable`, which defines the predictable
σ-algebra `Filtration.predictable` of a filtration and predictable processes
`IsStronglyPredictable`.

## Main definitions

* `Filtration.IsComplete`: a filtration is complete with respect to a measure if all its σ-algebras
  contain the null sets.
* `Filtration.predictableRectangles`: the predictable rectangles `(i, j] ×ˢ A` with `A ∈ 𝓕 i`, and
  `{⊥} ×ˢ A` with `A ∈ 𝓕 ⊥`.
* `ProbabilityTheory.leftStep s t`: the largest point of `insert ⊥ s` strictly below `t` (or `⊥` if
  `t = ⊥`).

## Main statements

* `StronglyAdapted.isStronglyPredictable_comp_leftStep`: for a finite set `s`, the step process
  `t ↦ X (leftStep s t)` of an adapted process is predictable.
* `StronglyAdapted.isStronglyPredictable_of_leftContinuous`: a left-continuous adapted process is
  predictable, if the index set is a densely ordered separable linear order.
* `IsStronglyPredictable.stoppedProcess`: a predictable process stopped at a stopping time is
  predictable, for any linearly ordered index set with a bottom element: the map
  `(t, ω) ↦ (t ⊓ τ ω, ω)` is measurable for the predictable σ-algebra
  (`IsStoppingTime.measurable_predictable_stopped`).
* `Filtration.isSetSemiring_predictableRectangles`: the predictable rectangles form a semiring of
  sets.
* `Filtration.isPiSystem_predictable_generators`: the generators of the predictable σ-algebra form
  a π-system.

We also prove that predictable processes are stable under the algebraic operations.
-/

@[expose] public section

open Filter Function MeasureTheory Order Set TopologicalSpace

open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section LeftStep

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

/-- `leftStep s t` is the largest point of `insert ⊥ s` strictly below `t`, or `⊥` if there is
none (that is, if `t = ⊥`). -/
def leftStep (s : Finset ι) (t : ι) : ι := (insert ⊥ {j ∈ s | j < t}).max' (by simp)

@[simp]
lemma leftStep_bot (s : Finset ι) : leftStep s ⊥ = ⊥ :=
  eq_bot_iff.mpr <| Finset.max'_le _ _ _ (by simp)

lemma leftStep_lt {s : Finset ι} {t : ι} (ht : t ≠ ⊥) : leftStep s t < t := by
  refine lt_of_le_of_ne (Finset.max'_le _ _ _ fun _ _ ↦ by grind) fun h_eq ↦ ht ?_
  simp only [leftStep, Finset.max'_eq_iff, Finset.mem_insert, Finset.mem_filter] at h_eq
  aesop

lemma le_leftStep {s : Finset ι} {t d : ι} (hd : d ∈ s) (hdt : d < t) : d ≤ leftStep s t :=
  Finset.le_max' _ _ (by simp [hd, hdt])

lemma leftStep_mono {s s' : Finset ι} (h : s ⊆ s') (t : ι) : leftStep s t ≤ leftStep s' t :=
  Finset.max'_le _ _ _ fun _ _ ↦ Finset.le_max' _ _ (by aesop)

lemma leftStep_insert_of_lt {D : Finset ι} {a d : ι} (h : d < a) :
    leftStep (insert a D) d = leftStep D d := by
  simp only [leftStep, Finset.filter_insert, not_lt.2 h.le, ite_false]

lemma leftStep_insert_of_forall_lt {D : Finset ι} {a : ι} (h : ∀ x ∈ D, x < a) :
    leftStep (insert a D) a = (insert ⊥ D).max' (by simp) := by
  simp only [leftStep, Finset.filter_insert, lt_irrefl, ite_false]
  congr 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_filter]
  exact ⟨fun h' ↦ h'.imp id And.left, fun h' ↦ h'.imp id fun hx ↦ ⟨hx, h x hx⟩⟩

end LeftStep

end ProbabilityTheory

namespace MeasureTheory

open ProbabilityTheory

section IsStronglyPredictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] [TopologicalSpace E] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}

variable (𝓕) in
lemma isStronglyPredictable_const (c : E) :
    IsStronglyPredictable 𝓕 (fun _ _ ↦ c : ι → Ω → E) := by
  unfold IsStronglyPredictable
  fun_prop

@[to_additive (attr := to_fun)]
lemma IsStronglyPredictable.mul [Mul E] [ContinuousMul E] (hX : IsStronglyPredictable 𝓕 X)
    (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (X * Y) := by
  unfold IsStronglyPredictable at hX hY ⊢
  exact hX.mul hY

@[to_additive (attr := to_fun)]
lemma IsStronglyPredictable.inv [Inv E] [ContinuousInv E] (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 X⁻¹ := by
  unfold IsStronglyPredictable at hX ⊢
  exact hX.inv

@[to_additive (attr := to_fun) sub]
lemma IsStronglyPredictable.div' [Div E] [ContinuousDiv E] (hX : IsStronglyPredictable 𝓕 X)
    (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (X / Y) := by
  unfold IsStronglyPredictable at hX hY ⊢
  exact hX.div' hY

@[to_fun]
lemma IsStronglyPredictable.const_smul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] (c : 𝕜)
    (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (c • X) := by
  unfold IsStronglyPredictable at hX ⊢
  exact hX.const_smul c

/-- The product of a predictable scalar process and a predictable process is predictable. -/
lemma IsStronglyPredictable.smul {𝕜 : Type*} [TopologicalSpace 𝕜] [SMul 𝕜 E] [ContinuousSMul 𝕜 E]
    {K : ι → Ω → 𝕜} (hK : IsStronglyPredictable 𝓕 K) (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ K t ω • X t ω) := by
  unfold IsStronglyPredictable at hK hX ⊢
  exact hK.smul hX

/-- The image of a predictable process by a continuous map is predictable. -/
lemma IsStronglyPredictable.continuous_comp {E' : Type*} [TopologicalSpace E'] {g : E → E'}
    (hg : Continuous g) (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ g (X t ω)) :=
  hg.comp_stronglyMeasurable hX

end IsStronglyPredictable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

lemma measurableSet_predictable_univ_prod {s : Set Ω} (hs : MeasurableSet[𝓕 ⊥] s) :
    MeasurableSet[𝓕.predictable] (univ ×ˢ s) := by
  rw [(by simp : univ = {⊥} ∪ Ioi ⊥), union_prod]
  refine MeasurableSet.union ?_ ?_
  · exact measurableSet_predictable_singleton_bot_prod hs
  · exact measurableSet_predictable_Ioi_prod hs

lemma measurableSet_predictable_Iic_prod {s : Set Ω} (hs : MeasurableSet[𝓕 ⊥] s) {i} :
    MeasurableSet[𝓕.predictable] (Iic i ×ˢ s) := by
  rw [(by simp : Iic i = {⊥} ∪ Ioc ⊥ i), union_prod]
  refine MeasurableSet.union ?_ ?_
  · exact measurableSet_predictable_singleton_bot_prod hs
  · exact measurableSet_predictable_Ioc_prod ⊥ i hs

/-- The product of a strongly predictable process with the indicator of a `𝓕 ⊥`-measurable set is
strongly predictable. -/
lemma IsStronglyPredictable.indicator_of_bot {E : Type*} [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} (hX : IsStronglyPredictable 𝓕 X) {s : Set Ω} (hs : MeasurableSet[𝓕 ⊥] s) :
    IsStronglyPredictable 𝓕 (fun i ↦ s.indicator (X i)) := by
  have h_eq : uncurry (fun i ↦ s.indicator (X i)) = (univ ×ˢ s).indicator (uncurry X) := by
    ext ⟨t, ω⟩
    by_cases hp : ω ∈ s <;> simp [hp]
  rw [IsStronglyPredictable, h_eq]
  exact StronglyMeasurable.indicator hX (measurableSet_predictable_univ_prod hs)

/-- The truncations `V 1_{‖V‖ ≤ c}` of a predictable process are predictable. -/
lemma IsStronglyPredictable.ite_norm_le {E : Type*} [NormedAddCommGroup E] {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (c : ℝ) :
    IsStronglyPredictable 𝓕 fun t ω ↦ if ‖V t ω‖ ≤ c then V t ω else 0 := by
  have h_eq : uncurry (fun t ω ↦ if ‖V t ω‖ ≤ c then V t ω else 0)
      = {p | ‖uncurry V p‖ ≤ c}.indicator (uncurry V) := by
    ext ⟨t, ω⟩
    by_cases h : ‖V t ω‖ ≤ c <;> simp [h, indicator_apply]
  rw [IsStronglyPredictable, h_eq]
  exact StronglyMeasurable.indicator hV
    (measurableSet_le (StronglyMeasurable.norm hV).measurable measurable_const)

/-- The truncations `V 1_{|V| ≤ c}` of a predictable process are predictable. -/
lemma IsStronglyPredictable.ite_abs_le {V : ι → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) (c : ℝ) :
    IsStronglyPredictable 𝓕 fun t ω ↦ if |V t ω| ≤ c then V t ω else 0 := by
  have h_eq : uncurry (fun t ω ↦ if |V t ω| ≤ c then V t ω else 0)
      = {p | |uncurry V p| ≤ c}.indicator (uncurry V) := by
    ext ⟨t, ω⟩
    by_cases h : |V t ω| ≤ c <;> simp [h, indicator_apply]
  rw [IsStronglyPredictable, h_eq]
  exact StronglyMeasurable.indicator hV
    (measurableSet_le (continuous_abs.measurable.comp hV.measurable) measurable_const)

/-- The truncations `V 1_{‖V‖ ≤ n}` of a predictable process `V`: predictable processes equal to
`V` or to `0` at each point, bounded by `n`, which converge pointwise to `V`. -/
lemma IsStronglyPredictable.exists_seq_tendsto_norm_le {E : Type*} [NormedAddCommGroup E]
    {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V) :
    ∃ V' : ℕ → ι → Ω → E, (∀ n, IsStronglyPredictable 𝓕 (V' n)) ∧
      (∀ n t ω, V' n t ω = V t ω ∨ V' n t ω = 0) ∧ (∀ n t ω, ‖V' n t ω‖ ≤ ‖V t ω‖) ∧
      (∀ n t ω, ‖V' n t ω‖ ≤ n) ∧ ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω)) := by
  classical
  refine ⟨fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0, fun n ↦ ?_, fun n t ω ↦ ?_,
    fun n t ω ↦ ?_, fun n t ω ↦ ?_, fun t ω ↦ ?_⟩
  · exact StronglyMeasurable.ite (measurableSet_le hV.norm.measurable measurable_const) hV
      stronglyMeasurable_const
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · dsimp only
    split_ifs <;> simp
  · dsimp only
    split_ifs with h
    · exact h
    · simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V t ω‖⌉₊] with n hn
    rw [ite_eq_left (Nat.ceil_le.1 hn)]

/-- A process constant in time with an `𝓕 ⊥`-measurable value is predictable. -/
lemma isStronglyPredictable_const_bot {E : Type*} [TopologicalSpace E] {f : Ω → E}
    (hf : StronglyMeasurable[𝓕 ⊥] f) :
    IsStronglyPredictable 𝓕 fun (_ : ι) ↦ f := by
  have h_meas : Measurable[𝓕.predictable, 𝓕 ⊥] (Prod.snd : ι × Ω → Ω) := fun s hs ↦ by
    rw [← Set.univ_prod]
    exact measurableSet_predictable_univ_prod hs
  exact hf.comp_measurable h_meas

/-- For a stopping time `τ`, the map `(t, ω) ↦ (t ⊓ τ ω, ω)` is measurable for the predictable
σ-algebra. The preimages of the generators `{⊥} ×ˢ A` and `Ioi i ×ˢ A` of the predictable
σ-algebra are `{⊥} ×ˢ A ∪ univ ×ˢ (A ∩ {τ = ⊥})` and `Ioi i ×ˢ (A ∩ {i < τ})`. -/
lemma IsStoppingTime.measurable_predictable_stopped {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) :
    Measurable[𝓕.predictable, 𝓕.predictable]
      fun p : ι × Ω ↦ ((min (p.1 : WithTop ι) (τ p.2)).untopA, p.2) := by
  have h_bot (t : ι) (x : WithTop ι) :
      (min (t : WithTop ι) x).untopA = ⊥ ↔ t = ⊥ ∨ x ≤ ((⊥ : ι) : WithTop ι) := by
    cases x with
    | top => simp
    | coe a =>
      rw [← WithTop.coe_min]
      simp only [WithTop.untopA, WithTop.untopD_coe, WithTop.coe_le_coe, le_bot_iff, min_eq_bot]
  have h_lt (i t : ι) (x : WithTop ι) :
      i < (min (t : WithTop ι) x).untopA ↔ i < t ∧ (i : WithTop ι) < x := by
    cases x with
    | top => simp
    | coe a =>
      rw [← WithTop.coe_min]
      simp only [WithTop.untopA, WithTop.untopD_coe, WithTop.coe_lt_coe, lt_min_iff]
  refine @measurable_generateFrom _ _ 𝓕.predictable _ _ ?_
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have h_eq : (fun p : ι × Ω ↦ ((min (p.1 : WithTop ι) (τ p.2)).untopA, p.2)) ⁻¹' ({⊥} ×ˢ A)
        = {⊥} ×ˢ A ∪ Set.univ ×ˢ (A ∩ {ω | τ ω ≤ ((⊥ : ι) : WithTop ι)}) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, h_bot, Set.mem_union,
        Set.mem_univ, Set.mem_inter_iff, Set.mem_ofPred_eq, true_and]
      tauto
    rw [h_eq]
    exact (measurableSet_predictable_singleton_bot_prod hA).union
      (measurableSet_predictable_univ_prod (hA.inter (hτ ⊥)))
  · have h_eq : (fun p : ι × Ω ↦ ((min (p.1 : WithTop ι) (τ p.2)).untopA, p.2)) ⁻¹' (Set.Ioi i ×ˢ A)
        = Set.Ioi i ×ˢ (A ∩ {ω | (i : WithTop ι) < τ ω}) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, h_lt, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      tauto
    rw [h_eq]
    exact measurableSet_predictable_Ioi_prod (hA.inter (hτ.measurableSet_gt i))

/-- A strongly predictable process stopped at a stopping time is strongly predictable. -/
lemma IsStronglyPredictable.stoppedProcess {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}
    (hX : IsStronglyPredictable 𝓕 X) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (stoppedProcess X τ) :=
  hX.comp_measurable hτ.measurable_predictable_stopped

variable {β : Type*} {mβ : MeasurableSpace β} [TopologicalSpace β] [PseudoMetrizableSpace β]
variable {X : ι → Ω → β}

/-- For a finite set of times `s`, the step process `t ↦ X (leftStep s t)` of an adapted process
is predictable. -/
lemma StronglyAdapted.isStronglyPredictable_comp_leftStep
    (h_adap : StronglyAdapted 𝓕 X) (s : Finset ι) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ X (leftStep s t) ω) := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  -- `X_ap n t` approximates `X t` by simple functions
  let X_ap n t := (h_adap t).approx n
  let Y_ap n s (x : ι × Ω) := X_ap n (leftStep s x.1) x.2
  apply stronglyMeasurable_of_tendsto (u := atTop) (f := fun n x ↦ Y_ap n s x)
  · intro n
    refine SimpleFunc.mk (Y_ap n s) ?_ ?_ |>.stronglyMeasurable
    · intro b
      -- induction on the largest element of `s`
      refine s.induction_on_max ?_ ?_
      · apply MeasurableSet.congr (s := univ ×ˢ (X_ap n ⊥ ⁻¹' {b})) _ (by aesop)
        exact measurableSet_predictable_univ_prod (by measurability)
      intro t s ht_max hm
      apply MeasurableSet.congr
        (s := ((Y_ap n s ⁻¹' {b}) ∩ (Iic t ×ˢ univ)) ∪ (Ioi t) ×ˢ (X_ap n t ⁻¹' {b}))
      · apply MeasurableSet.union
        · apply MeasurableSet.inter (by assumption)
          exact measurableSet_predictable_Iic_prod (by measurability)
        · exact measurableSet_predictable_Ioi_prod (by measurability)
      · ext ⟨i, ω⟩
        simp_rw [Y_ap, mem_preimage]
        by_cases! hi : i ≤ t
        · have : leftStep (insert t s) i = leftStep s i := by
            rw [leftStep]; congr 2; grind
          rw [this]; aesop
        · have : leftStep (insert t s) i = t := by
            rw [leftStep, Finset.max'_eq_iff]; grind
          rw [this]; aesop
    · apply Finite.subset (s := (⋃ i ∈ (range (leftStep s)), range (X_ap n i))) _
        <| fun _ _ ↦ by aesop
      apply Finite.biUnion _ <| fun i _ ↦ by apply @(X_ap n i).finite_range
      apply Finite.subset (s := insert ⊥ s) (by aesop)
      intro i hi
      obtain ⟨j, rfl⟩ := mem_range.mp hi
      rw [← Finset.coe_insert, Finset.mem_coe]
      apply Finset.mem_of_subset (s₁ := insert ⊥ ({u ∈ s | u < j})) (by simp)
      apply Finset.max'_mem
  · simpa [Y_ap, tendsto_pi_nhds] using fun _ ↦ by apply StronglyMeasurable.tendsto_approx

variable [TopologicalSpace ι] [OrderTopology ι] [SeparableSpace ι] [DenselyOrdered ι]

/-- A left-continuous adapted process is predictable, if the index set is a densely ordered
separable linear order with a bottom element. -/
lemma StronglyAdapted.isStronglyPredictable_of_leftContinuous (h_adap : StronglyAdapted 𝓕 X)
    (h_cont : ∀ ω a, ContinuousWithinAt (X · ω) (Iio a) a) :
    IsStronglyPredictable 𝓕 X := by
  obtain ⟨d, hd_count, hd_dense⟩ := exists_countable_dense ι
  let times n := Finset.image (enumerateCountable hd_count ⊥) (Finset.range n)
  rw [IsStronglyPredictable]
  apply stronglyMeasurable_of_tendsto atTop (f := fun n x ↦ X (leftStep (times n) x.1) x.2)
  · exact fun n ↦ h_adap.isStronglyPredictable_comp_leftStep (times n)
  rw [tendsto_pi_nhds]
  intro ⟨i, ω⟩
  apply (h_cont ω i).insert.tendsto.comp
  simp_rw [insert_Iio, tendsto_nhdsWithin_iff]
  by_cases! hi_bot : i = ⊥
  · simp [hi_bot]
  refine ⟨?_, .of_forall <| fun _ ↦ le_of_lt <| leftStep_lt hi_bot⟩
  apply tendsto_atTop_isLUB
    (fun _ _ _ ↦ leftStep_mono (Finset.image_subset_image (by aesop)) _)
  apply (isLUB_congr _).mp (isLUB_Iio (a := i))
  ext j; simp_rw [mem_upperBounds, mem_Iio]
  constructor
  · intro hj k hk
    apply hj
    obtain ⟨y, rfl⟩ := mem_range.mp hk
    apply leftStep_lt hi_bot
  · intro hj k hk
    obtain ⟨r, hr_mem, hr_lt⟩ := hd_dense.exists_between hk
    obtain ⟨n, h_rn⟩ := mem_range.mp <| subset_range_enumerate hd_count ⊥ hr_mem
    trans leftStep (times (n + 1)) i
    · trans r
      · exact le_of_lt (by aesop)
      · apply Finset.le_max' _ _ (by aesop)
    · apply hj _ (by aesop)

end MeasureTheory

namespace MeasureTheory.Filtration

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {E : Type*} [TopologicalSpace E] [PartialOrder ι]

/-- Completeness of a filtration only depends on the null sets of the measure, and `μ.toFinite` has
the same null sets as `μ`. -/
instance IsComplete.toFinite {𝓕 : Filtration ι m} {μ : Measure Ω} [SFinite μ] [𝓕.IsComplete μ] :
    𝓕.IsComplete μ.toFinite :=
  .of_absolutelyContinuous (μ := μ) (absolutelyContinuous_toFinite μ)

/-- The class of **predictable rectangles** associated to a filtration `𝓕` is the family of sets
`(i, j] ×ˢ A` for `i < j` in `ι` and `A ∈ 𝓕 i`, together with `{⊥} ×ˢ A` for `A ∈ 𝓕 ⊥`. -/
def predictableRectangles [OrderBot ι] (𝓕 : Filtration ι m) :
    Set (Set (ι × Ω)) :=
  {s | ∃ A, MeasurableSet[𝓕 ⊥] A ∧ s = {⊥} ×ˢ A} ∪
  {s | ∃ i j, i < j ∧ ∃ A, MeasurableSet[𝓕 i] A ∧ s = Set.Ioc i j ×ˢ A}

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]

lemma singletonBot_prod_mem_predictableRectangles (𝓕 : Filtration ι m) {A : Set Ω}
    (hA : MeasurableSet[𝓕 ⊥] A) :
    {⊥} ×ˢ A ∈ 𝓕.predictableRectangles :=
  Or.inl ⟨A, hA, rfl⟩

lemma Ioc_prod_mem_predictableRectangles (𝓕 : Filtration ι m) (i j : ι) {A : Set Ω}
    (hA : MeasurableSet[𝓕 i] A) :
    Set.Ioc i j ×ˢ A ∈ 𝓕.predictableRectangles := by
  by_cases hij : i < j
  · exact Or.inr ⟨i, j, hij, A, hA, rfl⟩
  · simpa [Set.Ioc_eq_empty hij] using
      singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
        (@MeasurableSet.empty Ω (𝓕 ⊥))

omit [OrderBot ι] in
private lemma disjoint_Ioc_prod_Ioc_prod {i j k l : ι} {A B : Set Ω} (hjk : j ≤ k) :
    Disjoint (Set.Ioc i j ×ˢ A) (Set.Ioc k l ×ˢ B) := by
  rw [Set.disjoint_prod]
  left
  exact Set.disjoint_left.mpr fun x hx hx' ↦ by grind

private lemma disjoint_singletonBot_prod_Ioc_prod {i j : ι} {A B : Set Ω} :
    Disjoint ({⊥} ×ˢ A) (Set.Ioc i j ×ˢ B) := by
  rw [Set.disjoint_prod]
  left
  exact Set.disjoint_left.mpr fun _ hx hx' ↦ (not_lt_of_ge bot_le) (hx ▸ hx'.1)

/-- The predictable rectangles associated with a filtration form a semiring of sets. -/
lemma isSetSemiring_predictableRectangles (𝓕 : Filtration ι m) :
    IsSetSemiring 𝓕.predictableRectangles where
  empty_mem := by
    simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
      (@MeasurableSet.empty Ω (𝓕 ⊥))
  inter_mem := by
    rintro _ (⟨A, hA, rfl⟩ | ⟨i, j, hij, A, hA, rfl⟩)
      _ (⟨B, hB, rfl⟩ | ⟨i', j', hi'j', B, hB, rfl⟩)
    · rw [Set.prod_inter_prod]
      simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (hA.inter hB)
    · rw [disjoint_singletonBot_prod_Ioc_prod.inter_eq]
      simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
        (@MeasurableSet.empty Ω (𝓕 ⊥))
    · rw [disjoint_singletonBot_prod_Ioc_prod.symm.inter_eq]
      simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (A := ∅)
        (@MeasurableSet.empty Ω (𝓕 ⊥))
    · rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc]
      exact Ioc_prod_mem_predictableRectangles 𝓕 _ _
        ((𝓕.mono le_sup_left _ hA).inter (𝓕.mono le_sup_right _ hB))
  sdiff_eq_sUnion' := by
    classical
    rintro _ (⟨A, hA, rfl⟩ | ⟨i, j, hij, A, hA, rfl⟩)
      _ (⟨B, hB, rfl⟩ | ⟨i', j', hi'j', B, hB, rfl⟩)
    · refine ⟨{{⊥} ×ˢ (A \ B)}, ?_, by simp, ?_⟩
      · simpa using singletonBot_prod_mem_predictableRectangles 𝓕 (hA.diff hB)
      · simp only [Finset.coe_singleton, Set.sUnion_singleton]
        simp [Set.prod_sdiff_prod]
    · refine ⟨{{⊥} ×ˢ A}, ?_, by simp, ?_⟩
      · simpa using singletonBot_prod_mem_predictableRectangles 𝓕 hA
      · simp only [Finset.coe_singleton, Set.sUnion_singleton]
        exact sdiff_eq_self_iff_disjoint.mpr disjoint_singletonBot_prod_Ioc_prod.symm
    · refine ⟨{Set.Ioc i j ×ˢ A}, ?_, by simp, ?_⟩
      · simpa using Ioc_prod_mem_predictableRectangles 𝓕 i j hA
      · simp only [Finset.coe_singleton, Set.sUnion_singleton]
        exact sdiff_eq_self_iff_disjoint.mpr disjoint_singletonBot_prod_Ioc_prod
    · let R₁ := Set.Ioc i (min j i') ×ˢ A
      let R₂ := Set.Ioc (max i j') j ×ˢ A
      let R₃ := Set.Ioc (max i i') (min j j') ×ˢ (A \ B)
      refine ⟨{R₁, R₂, R₃}, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨Ioc_prod_mem_predictableRectangles 𝓕 _ _ hA,
          Ioc_prod_mem_predictableRectangles 𝓕 _ _ (𝓕.mono (le_max_left i j') _ hA), ?_⟩
        exact Ioc_prod_mem_predictableRectangles 𝓕 _ _
          ((𝓕.mono (le_max_left i i') _ hA).diff (𝓕.mono (le_max_right i i') _ hB))
      · have h₁₂ : Disjoint R₁ R₂ :=
          disjoint_Ioc_prod_Ioc_prod
            ((min_le_right j i').trans (hi'j'.le.trans (le_max_right i j')))
        have h₁₃ : Disjoint R₁ R₃ :=
          disjoint_Ioc_prod_Ioc_prod
            ((min_le_right j i').trans (le_max_right i i'))
        have h₂₃ : Disjoint R₂ R₃ :=
          (disjoint_Ioc_prod_Ioc_prod
            ((min_le_right j j').trans (le_max_right i j'))).symm
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
          Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_insert]
        refine ⟨⟨Set.pairwiseDisjoint_singleton _ _, ?_⟩, ?_⟩
        · intro R hR _
          rw [Set.mem_singleton_iff] at hR
          subst R
          exact h₂₃
        · intro R hR _
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
          rcases hR with rfl | rfl
          · exact h₁₂
          · exact h₁₃
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert,
          Set.sUnion_singleton]
        ext ⟨t, ω⟩
        simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioc, Set.mem_union, R₁, R₂, R₃]
        grind

/-- The generators of the predictable σ-algebra form a π-system. -/
lemma isPiSystem_predictable_generators (𝓕 : Filtration ι m) :
    IsPiSystem ({s | ∃ A, MeasurableSet[𝓕 ⊥] A ∧ s = {⊥} ×ˢ A} ∪
      {s | ∃ i A, MeasurableSet[𝓕 i] A ∧ s = Set.Ioi i ×ˢ A}) := by
  rintro _ (⟨F, hF, rfl⟩ | ⟨i, F, hF, rfl⟩) _ (⟨G, hG, rfl⟩ | ⟨j, G, hG, rfl⟩) hne
  · exact Or.inl ⟨F ∩ G, hF.inter hG, by rw [Set.prod_inter_prod, Set.inter_self]⟩
  · obtain ⟨p, hp1, hp2⟩ := hne
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi] at hp1 hp2
    exact absurd (hp1.1 ▸ hp2.1) not_lt_bot
  · obtain ⟨p, hp1, hp2⟩ := hne
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi] at hp1 hp2
    exact absurd (hp2.1 ▸ hp1.1) not_lt_bot
  · exact Or.inr ⟨i ⊔ j, F ∩ G,
      (𝓕.mono le_sup_left _ hF).inter (𝓕.mono le_sup_right _ hG),
      by rw [Set.prod_inter_prod, Set.Ioi_inter_Ioi]⟩

/-- The predictable σ-algebra is a sub-σ-algebra of the product σ-algebra. -/
lemma predictable_le_prod {T : Type*} [LinearOrder T] [TopologicalSpace T] [OrderBot T]
    [OrderTopology T] [MeasurableSpace T] [BorelSpace T] (𝓕 : Filtration T m) :
    𝓕.predictable ≤ Prod.instMeasurableSpace := by
  unfold Filtration.predictable
  apply MeasurableSpace.generateFrom_le
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact (measurableSet_singleton _).prod (𝓕.le _ _ hA)
  · exact measurableSet_Ioi.prod (𝓕.le _ _ hA)

end MeasureTheory.Filtration

/-- The paths of a predictable process are strongly measurable. -/
lemma MeasureTheory.IsStronglyPredictable.stronglyMeasurable_apply_right {T Ω E : Type*}
    [LinearOrder T] [TopologicalSpace T] [OrderBot T] [OrderTopology T] [MeasurableSpace T]
    [BorelSpace T] [TopologicalSpace E] {m : MeasurableSpace Ω} {𝓕 : Filtration T m}
    {X : T → Ω → E} (hX : IsStronglyPredictable 𝓕 X) (ω : Ω) :
    StronglyMeasurable (X · ω) :=
  (hX.mono 𝓕.predictable_le_prod).of_uncurry_right
