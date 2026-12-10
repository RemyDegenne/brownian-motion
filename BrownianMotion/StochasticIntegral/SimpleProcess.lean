/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/
module

public import BrownianMotion.Auxiliary.StoppedProcess
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Process.Predictable

/-! # Simple processes and elementary stochastic integral

## Main definitions

- `ElementaryPredictableSet`: the type of elementary predictable sets
- `SimpleProcess`: the type of simple processes, as a Module over ℝ
- `SimpleProcess.toFun`: simple process interpreted as a stochastic process, with a CoeFun instance
- `SimpleProcess.integral`: elementary stochastic integral
- `SimpleProcess.isStronglyPredictable`: simple processes are predictable
- `SimpleProcess.endTime`, `SimpleProcess.restrictIoi`: the time after which a simple process
  vanishes, and the restriction `1_{(s, ∞) × S} W` of a simple process `W`

## Implementation notes

`SimpleProcess` consists of a value function as a `Finsupp`: `value : ι × ι →₀ Ω → E` and a
value at ⊥: `valueBot : Ω → E`. This allows the definition of operations like addition to be
defined naturally.

However, this makes the function `SimpleProcess.toFun` non-injective, so `SimpleProcess` is not
`FunLike`. In other words, two distinct elements `X Y : SimpleProcess E 𝓕` may produce the same
function `(⇑X : ι → Ω → E) = (⇑Y : ι → Ω → E)`.

There are subtleties that are caused by this: for example, by a nonnegative simple
process, we mean `X : SimpleProcess E 𝓕` with `0 ≤ X.valueBot` and `0 ≤ X.value`, which is not the
same as `0 ≤ (⇑X : ι → Ω → E)`.

Similarly, `ElementaryPredictableSet` is a data type that has a coercion to `Set (ι × Ω)`, but
this coercion is not injective, so it is not `SetLike`. This makes it easy to define the indicator
function of an elementary predictable set as a simple process by mapping respective datas
(which is why it also requires disjoint unions).

## TODO

- Generalize instance variables.
-/

@[expose] public section

open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology

noncomputable section

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝓕 : Filtration ι mΩ}

attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod

/-- An **elementary predictable set** is a finite disjoint union of sets of the form `{⊥} × B` for
`B ∈ 𝓕 ⊥` and of the form `(s, t] × B` for `s < t` in `ι` and `B ∈ 𝓕 s`.

Note that we require the union to be disjoint. This is not necessary, but makes it easier to define
the indicator function of an elementary predictable set as a `SimpleProcess`. -/
structure ElementaryPredictableSet (𝓕 : Filtration ι mΩ) where
  /-- The set over `⊥`. -/
  setBot : Set Ω
  /-- The finite index for sets over `(s, t]`. -/
  I : Finset (ι × ι)
  /-- The sets over `(s, t]`. -/
  set : ι × ι → Set Ω
  le_of_mem_I : ∀ p ∈ I, p.1 ≤ p.2
  measurableSet_setBot : MeasurableSet[𝓕 ⊥] setBot
  measurableSet_set : ∀ p ∈ I, MeasurableSet[𝓕 p.1] (set p)
  pairwiseDisjoint : Set.PairwiseDisjoint ↑I (fun p : ι × ι ↦ Set.Ioc p.1 p.2 ×ˢ set p)

namespace ElementaryPredictableSet

attribute [measurability] measurableSet_setBot measurableSet_set

/-- Coercion from an `ElementaryPredictableSet 𝓕` to a `Set (ι × Ω)`. -/
@[coe] def toSet (S : ElementaryPredictableSet 𝓕) : Set (ι × Ω) :=
    {⊥} ×ˢ S.setBot ∪ ⋃ p ∈ S.I, (Set.Ioc p.1 p.2) ×ˢ S.set p

instance : CoeOut (ElementaryPredictableSet 𝓕) (Set (ι × Ω)) where
  coe := toSet

/-- The empty elementary predictable set. -/
@[simps]
protected def empty (𝓕 : Filtration ι mΩ) : ElementaryPredictableSet 𝓕 where
  setBot := ∅
  I := ∅
  set := default
  le_of_mem_I := by simp
  measurableSet_setBot := by simp
  measurableSet_set := by simp
  pairwiseDisjoint := by simp

/-- The set `{⊥} × B₀` as an `ElementaryPredictableSet`. -/
def singletonBotProd {B₀ : Set Ω} (hB₀ : MeasurableSet[𝓕 ⊥] B₀) :
    ElementaryPredictableSet 𝓕 where
  setBot := B₀
  I := ∅
  set := default
  le_of_mem_I := by simp
  measurableSet_setBot := hB₀
  measurableSet_set := by simp
  pairwiseDisjoint := by simp

@[simp] lemma coe_singletonBotProd {B₀ : Set Ω} (hB₀ : MeasurableSet[𝓕 ⊥] B₀) :
    ↑(singletonBotProd hB₀) = {(⊥ : ι)} ×ˢ B₀ := by
  simp [toSet, singletonBotProd]

/-- The set `(i, j] × B` as an `ElementaryPredictableSet`. -/
def IocProd (i j : ι) {B : Set Ω} (hB : MeasurableSet[𝓕 i] B) :
    ElementaryPredictableSet 𝓕 where
  setBot := ∅
  I := if i ≤ j then {(i, j)} else ∅
  set := fun p ↦ B
  le_of_mem_I := by
    split_ifs
    · simpa
    · simp
  measurableSet_setBot := by simp
  measurableSet_set := by
    split_ifs
    · simpa
    · simp
  pairwiseDisjoint := by split_ifs <;> simp

@[simp] lemma coe_IocProd (i j : ι) {B : Set Ω} (hB : MeasurableSet[𝓕 i] B) :
    ↑(IocProd i j hB) = (Set.Ioc i j) ×ˢ B := by
  unfold IocProd
  split_ifs with h
  · simp [toSet]
  · simp [toSet, Set.Ioc_eq_empty_of_le (not_le.1 h).le]

end ElementaryPredictableSet

/-- A **simple process** is defined as a finite sum of indicator functions of intervals `(s, t]`,
each assigned to a bounded `𝓕 s`-measurable random variable `value`, plus a `valueBot` at ⊥.
The values are strongly measurable, so that a simple process can take values in a non-separable
space (for example a space of operators `E →L[ℝ] F`). -/
@[ext]
structure SimpleProcess (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (𝓕 : Filtration ι mΩ) where
  /-- The value at ⊥. -/
  valueBot : Ω → F
  /-- The value on each interval. Note that intervals are not necessarily disjoint. -/
  value : ι × ι →₀ Ω → F
  /-- The intervals in the support of `value` are ordered. -/
  le_of_mem_support_value : ∀ p ∈ value.support, p.1 ≤ p.2
  /-- The value at ⊥ is strongly measurable with respect to the filtration at ⊥. -/
  stronglyMeasurable_valueBot : StronglyMeasurable[𝓕 ⊥] valueBot := by
    first | fun_prop | eta_expand; fun_prop
  /-- The value on each interval is strongly measurable with respect to the filtration at the left
  endpoint.

  Do not use this lemma directly. Use `SimpleProcess.stronglyMeasurable_value` instead. -/
  stronglyMeasurable_value' : ∀ p ∈ value.support, StronglyMeasurable[𝓕 p.1] (value p) := by
    -- Note: some lemmas, like `StronglyMeasurable.neg`, are only recognized by `fun_prop` on
    -- eta-expanded functions `fun x ↦ -f x`, while others need `c • f` rather than
    -- `fun x ↦ c • f x`, so we try both forms.
    intro p hp
    first | fun_prop | eta_expand; fun_prop
  /-- The value at ⊥ is bounded. -/
  bounded_valueBot : ∃ C : ℝ, ∀ ω : Ω, ‖valueBot ω‖ ≤ C
  /-- The value on each interval is bounded. -/
  bounded_value : ∃ C : ℝ, ∀ p ∈ value.support, ∀ ω : Ω, ‖value p ω‖ ≤ C

namespace SimpleProcess

attribute [fun_prop] stronglyMeasurable_valueBot

-- todo: replace the condition on W by IsPredictable
def ofNat {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → E) (n : ℕ)
    (hW0 : StronglyMeasurable[𝓕 0] (W 0)) (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C) :
    SimpleProcess E 𝓕 where
  valueBot := W 0
  value := Finsupp.onFinset ((Finset.range n).map
      ⟨fun k ↦ (k, k + 1), Function.LeftInverse.injective (g := Prod.fst) fun _ ↦ rfl⟩)
      (fun p ↦ if p.1 < n ∧ p.2 = p.1 + 1 then W p.2 else 0)
      (fun p ↦ by simp; grind)
  le_of_mem_support_value p hp := by simp at hp; grind
  bounded_valueBot := ⟨C, by simp [hC 0 zero_le]⟩
  bounded_value := by
    simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply, ne_eq,
      ite_eq_right_iff, and_imp, Classical.not_imp, Prod.forall, forall_eq_apply_imp_iff, and_true]
    use C
    grind
  stronglyMeasurable_value' p hp := by
    simp only [Finsupp.onFinset_apply]
    split_ifs with h
    · rw [h.2]
      exact hW p.1 h.1
    · exact stronglyMeasurable_const

/-- A bound on the value at ⊥. -/
noncomputable def valueBotBound (V : SimpleProcess E 𝓕) : ℝ := max 0 V.bounded_valueBot.choose

/-- The value at ⊥ is bounded by `valueBotBound`. -/
@[simp] lemma valueBot_le_valueBotBound (V : SimpleProcess E 𝓕) (ω : Ω) :
    ‖V.valueBot ω‖ ≤ V.valueBotBound :=
  le_max_of_le_right (V.bounded_valueBot.choose_spec ω)

@[simp] lemma valueBotBound_nonneg (V : SimpleProcess E 𝓕) : 0 ≤ V.valueBotBound := le_max_left _ _

/-- The value of the simple process on an interval is strongly measurable with respect to the
filtration at the left endpoint.

Note that we do not require `p ∈ V.value.support`, because the value is 0 otherwise,
which is measurable. -/
@[fun_prop]
lemma stronglyMeasurable_value (V : SimpleProcess E 𝓕) (p : ι × ι) :
    StronglyMeasurable[𝓕 p.1] (V.value p) := by
  by_cases hp : p ∈ V.value.support
  · exact V.stronglyMeasurable_value' p hp
  · rw [show V.value p = 0 by simpa using hp]
    exact stronglyMeasurable_const

/-- A nonnegative bound on the value on each interval. -/
noncomputable def valueBound (V : SimpleProcess E 𝓕) : ℝ := max 0 (V.bounded_value.choose)

/-- The value on each interval is bounded by `valueBound`. Note that we do not require
`p ∈ V.value.support`. -/
@[simp] lemma value_le_valueBound (V : SimpleProcess E 𝓕) (p : ι × ι) (ω : Ω) :
    ‖V.value p ω‖ ≤ V.valueBound := by
  by_cases hp : p ∈ V.value.support
  · exact le_max_of_le_right (V.bounded_value.choose_spec p hp ω)
  · apply le_max_of_le_left
    rw [show V.value p = 0 by simpa using hp]
    simp

@[simp] lemma valueBound_nonneg (V : SimpleProcess E 𝓕) : 0 ≤ V.valueBound := le_max_left _ _

section Module

@[simps]
instance instZero : Zero (SimpleProcess E 𝓕) where
  zero := {
    valueBot := 0,
    value := 0,
    le_of_mem_support_value := by simp,
    stronglyMeasurable_valueBot := stronglyMeasurable_const,
    stronglyMeasurable_value' := by simp,
    bounded_valueBot := ⟨0, by simp⟩,
    bounded_value := ⟨0, by simp⟩ }

@[simps]
instance instNeg : Neg (SimpleProcess E 𝓕) where
  neg V := {
    valueBot := -V.valueBot,
    value := -V.value,
    le_of_mem_support_value := by simpa using V.le_of_mem_support_value,
    stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.neg,
    stronglyMeasurable_value' p _ := by simpa using (V.stronglyMeasurable_value p).neg,
    bounded_valueBot := ⟨V.valueBotBound, by simp⟩,
    bounded_value := ⟨V.valueBound, by simp⟩ }

@[simps]
instance instAdd : Add (SimpleProcess E 𝓕) where
  add V W := {
    valueBot := V.valueBot + W.valueBot,
    value := V.value + W.value,
    le_of_mem_support_value := fun p hp ↦ (mem_union.1 (Finsupp.support_add hp)).elim
      (V.le_of_mem_support_value p) (W.le_of_mem_support_value p),
    stronglyMeasurable_value' p hp := by
      simp only [Finsupp.coe_add]
      exact (V.stronglyMeasurable_value p).add (W.stronglyMeasurable_value p)
    bounded_valueBot := ⟨V.valueBotBound + W.valueBotBound, fun ω ↦ by
      dsimp
      grw [norm_add_le, V.valueBot_le_valueBotBound, W.valueBot_le_valueBotBound]⟩,
    bounded_value := ⟨V.valueBound + W.valueBound, fun p _ ω ↦ by
      dsimp
      grw [norm_add_le, V.value_le_valueBound, W.value_le_valueBound]⟩ }

@[simps]
instance instSub : Sub (SimpleProcess E 𝓕) where
  sub V W := {
    valueBot := V.valueBot - W.valueBot,
    value := V.value - W.value,
    le_of_mem_support_value := fun p hp ↦ (mem_union.1 (Finsupp.support_sub hp)).elim
      (V.le_of_mem_support_value p) (W.le_of_mem_support_value p),
    stronglyMeasurable_value' p hp := by
      simp only [Finsupp.coe_sub]
      exact (V.stronglyMeasurable_value p).sub (W.stronglyMeasurable_value p)
    bounded_valueBot := ⟨V.valueBotBound + W.valueBotBound, fun ω ↦ by
      dsimp
      grw [norm_sub_le, V.valueBot_le_valueBotBound, W.valueBot_le_valueBotBound]⟩,
    bounded_value := ⟨V.valueBound + W.valueBound, fun p _ ω ↦ by
      dsimp
      grw [norm_sub_le, V.value_le_valueBound, W.value_le_valueBound]⟩ }

@[simps]
instance instSMul : SMul ℝ (SimpleProcess E 𝓕) where
  smul c V := {
    valueBot := c • V.valueBot,
    value := c • V.value,
    le_of_mem_support_value := by simpa using fun p _ ↦ V.le_of_mem_support_value p,
    stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.const_smul c,
    stronglyMeasurable_value' p _ := by
      simpa using (V.stronglyMeasurable_value p).const_smul c,
    bounded_valueBot := ⟨|c| * V.valueBotBound, fun ω ↦ by
      dsimp
      grw [norm_smul, V.valueBot_le_valueBotBound, Real.norm_eq_abs]⟩,
    bounded_value := ⟨|c| * V.valueBound, fun p _ ω ↦ by
      dsimp
      grw [norm_smul, V.value_le_valueBound, Real.norm_eq_abs]⟩ }

instance instAddCommGroup : AddCommGroup (SimpleProcess E 𝓕) where
  sub_eq_add_neg U V := by ext <;> apply sub_eq_add_neg
  add_assoc U V W := by ext <;> apply add_assoc
  add_comm U V := by ext <;> apply add_comm
  zero_add V := by ext <;> apply zero_add
  add_zero V := by ext <;> apply add_zero
  neg_add_cancel V := by ext <;> apply neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ (SimpleProcess E 𝓕) where
  zero_smul V := by ext <;> simp
  smul_zero V := by ext <;> simp
  add_smul U V W := by ext <;> simp [add_smul]
  smul_add U V W := by ext <;> simp [smul_add]
  one_smul V := by ext <;> simp
  mul_smul U V W := by ext <;> simp [mul_smul]

-- TODO: unused
-- TODO: Mathlib's Finset.measurable_prod is wrong because it is currently an exact duplicate of
-- Finset.measurable_fun_sum; we want the following version instead.
@[to_additive (attr := fun_prop)]
theorem Finset.measurable_prod' {M ι α : Type*} [CommMonoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] {m : MeasurableSpace α} {f : ι → α → M} (s : Finset ι)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (∏ i ∈ s, f i) := by
  change Measurable (fun a ↦ (∏ i ∈ s, f i) a)
  measurability

end Module

section ToFun

/-- Coercion from a simple process to a function. Note that this is not injective. -/
@[coe] def toFun (V : SimpleProcess E 𝓕) (i : ι) (ω : Ω) : E :=
  ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) i
    + V.value.sum fun p v => (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) i

instance instCoeFun : CoeFun (SimpleProcess E 𝓕) (fun _ ↦ ι → Ω → E) where
  coe := toFun

lemma apply_eq (V : SimpleProcess E 𝓕) (i : ι) (ω : Ω) :
  ⇑V i ω = ({⊥} : Set ι).indicator (fun _ ↦ V.valueBot ω) i
    + V.value.sum fun p v => (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) i := rfl

@[simp] lemma coe_zero : ⇑(0 : SimpleProcess E 𝓕) = 0 := by ext; simp [apply_eq]

@[simp] lemma coe_neg (V : SimpleProcess E 𝓕) : ⇑(-V) = -⇑V := by
  ext; simp [apply_eq, Set.indicator_neg, Finsupp.sum_neg_index]; abel

@[simp] lemma coe_add (V W : SimpleProcess E 𝓕) :
   ⇑(V + W) = ⇑V + ⇑W := by
  ext; simp [apply_eq, Set.indicator_add, Finsupp.sum_add_index]; abel

@[simp] lemma coe_sub (V W : SimpleProcess E 𝓕) :
   ⇑(V - W) = ⇑V - ⇑W := by
  ext; simp [apply_eq, Set.indicator_sub, Finsupp.sum_sub_index]; abel

@[simp] lemma coe_smul (c : ℝ) (V : SimpleProcess E 𝓕) :
   ⇑(c • V) = c • ⇑V := by
  ext; simp [apply_eq, Set.indicator_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]

lemma coe_bounded (V : SimpleProcess E 𝓕) :
    ∃ C : ℝ, ∀ i : ι, ∀ ω : Ω, ‖⇑V i ω‖ ≤ C := by
  use V.valueBotBound + #V.value.support • V.valueBound
  intro i ω
  dsimp [apply_eq]
  grw [norm_add_le, Finsupp.sum, norm_sum_le, norm_indicator_le_norm_self,
    V.valueBot_le_valueBotBound, Finset.sum_le_card_nsmul]
  · intro p hp
    grw [norm_indicator_le_norm_self, V.value_le_valueBound]

end ToFun

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

section Integral

/-- The **elementary stochastic integral** with respect to a continuous bilinear map `B`. -/
def integral (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    ι → Ω → G :=
  fun i ω ↦ V.value.sum fun p v =>
    B (v ω) (stoppedProcess X (fun _ ↦ i) p.2 ω - stoppedProcess X (fun _ ↦ i) p.1 ω)

@[inherit_doc]
scoped notation:25 V " ●[" B "] " X => integral B V X

/-- The **linear elementary stochastic integral** where the simple process takes values in
`E →L[ℝ] F`, as a special case of `integral` with `B` the evaluation map. -/
abbrev integralEval (V : SimpleProcess (E →L[ℝ] F) 𝓕)
    (X : ι → Ω → E) : ι → Ω → F :=
  V ●[(.id ℝ (E →L[ℝ] F))] X

@[inherit_doc]
scoped notation:25 V " ●L " X => integralEval V X

@[inherit_doc]
scoped notation:25 V " ● " X => integral (ContinuousLinearMap.mul ℝ ℝ) V X

variable {B : E →L[ℝ] F →L[ℝ] G}

@[simp] lemma integral_const_right (c : Ω → F) (V : SimpleProcess E 𝓕) :
    integral B V (fun _ ↦ c) = fun _ ↦ 0 := by ext; simp [integral]

@[simp] lemma integral_neg_right (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B V (-X) = -integral B V X := by
  ext; simp [integral]; abel

@[simp] lemma integral_add_right (V : SimpleProcess E 𝓕) (X Y : ι → Ω → F) :
    integral B V (X + Y) = integral B V X + integral B V Y := by
  ext; simp [integral]; abel

@[simp] lemma integral_sub_right (V : SimpleProcess E 𝓕) (X Y : ι → Ω → F) :
    integral B V (X - Y) = integral B V X - integral B V Y := by
  ext; simp [integral]; abel

@[simp] lemma integral_smul_right (c : ℝ) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B V (c • X) = c • integral B V X := by
  ext; simp [integral, Finsupp.smul_sum, smul_sub]

@[simp] lemma integral_zero_left (X : ι → Ω → F) :
    integral B (0 : SimpleProcess E 𝓕) X = fun _ ↦ 0 := by
  ext; simp [integral]

@[simp] lemma integral_neg_left (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B (-V) X = -integral B V X := by
  ext; simp [integral, Finsupp.sum_neg_index]; abel

@[simp] lemma integral_add_left (V W : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B (V + W) X = integral B V X + integral B W X := by
  ext; simp [integral, Finsupp.sum_add_index]; abel

@[simp] lemma integral_sub_left (V W : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B (V - W) X = integral B V X - integral B W X := by
  ext; simp [integral, Finsupp.sum_sub_index]; abel

@[simp] lemma integral_smul_left (c : ℝ) (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B (c • V) X = c • integral B V X := by
  ext; simp [integral, Finsupp.sum_smul_index', Finsupp.smul_sum, smul_sub]

@[simp] lemma integral_bot (V : SimpleProcess E 𝓕) (X : ι → Ω → F) :
    integral B V X ⊥ = fun _ ↦ 0 := by ext; simp [integral]

-- @[simp] lemma integral_top (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (ω : Ω) :
--     integral B V X ⊤ ω = V.value.sum fun p v ↦ B (v ω) (X p.2 ω - X p.1 ω) := by simp [integral]

/-- The elementary integral at time `i`, as a finite sum over the intervals of `V`. -/
lemma integral_apply_eq_sum (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (i : ι) (ω : Ω) :
    (V ●[B] X) i ω =
      ∑ p ∈ V.value.support, B (V.value p ω) (X (min p.2 i) ω - X (min p.1 i) ω) := by
  simp only [integral, Finsupp.sum, stoppedProcess, ← WithTop.coe_min, WithTop.untopA,
    WithTop.untopD_coe]

lemma stoppedProcess_integral (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (τ : Ω → WithTop ι) :
    stoppedProcess (V ●[B] X) τ = (V ●[B] stoppedProcess X τ) := by
  ext i ω
  rw [stoppedProcess]
  dsimp [integral]
  conv_rhs => rw [stoppedProcess_stoppedProcess]
  simp [stoppedProcess, WithTop.untopA_eq_untop]

lemma integral_ofNat {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → E) (n : ℕ)
    (hW0 : StronglyMeasurable[𝓕 0] (W 0)) (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → F) :
    (SimpleProcess.ofNat W n hW0 hW hC ●[B] X) =
      fun i ω ↦ ∑ k ∈ range n, B (W (k + 1) ω) (X (min (k + 1) i) ω - X (min k i) ω) := by
  ext i ω
  simp only [integral, ofNat, ENat.some_eq_natCast, map_sub, Finsupp.sum_sub, Finset.mem_map,
    mem_range, Function.Embedding.coeFn_mk, Pi.ofNat_apply, map_zero, zero_apply, implies_true,
    Finsupp.sum_onFinset, sum_map, and_true, sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [mem_range] at hk
    simp only [hk, ↓reduceIte]
    congr
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [mem_range] at hk
    simp only [hk, ↓reduceIte]
    congr

lemma integral_ofNat_apply {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → E) (n : ℕ)
    (hW0 : StronglyMeasurable[𝓕 0] (W 0)) (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → F) (i : ℕ) (ω : Ω) :
    (SimpleProcess.ofNat W n hW0 hW hC ●[B] X) i ω =
      ∑ k ∈ range n with k < i, B (W (k + 1) ω) (X (k + 1) ω - X k ω) := by
  simp only [integral_ofNat, sum_filter]
  congr with k
  split_ifs with hki
  · simp [hki, min_eq_left hki.le]
  · rw [min_eq_right (by grind), min_eq_right (by grind)]
    simp

lemma integral_real_ofNat {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → ℝ) (n : ℕ)
    (hW0 : StronglyMeasurable[𝓕 0] (W 0)) (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → ℝ) :
    (SimpleProcess.ofNat W n hW0 hW hC ● X) =
      fun i ω ↦ ∑ k ∈ range n, W (k + 1) ω * (X (min (k + 1) i) ω - X (min k i) ω) := by
  simp [integral_ofNat]

lemma integral_real_ofNat_apply {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → ℝ) (n : ℕ)
    (hW0 : StronglyMeasurable[𝓕 0] (W 0)) (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    (SimpleProcess.ofNat W n hW0 hW hC ● X) i ω =
      ∑ k ∈ range n with k < i, W (k + 1) ω * (X (k + 1) ω - X k ω) := by
  simp [integral_ofNat_apply]

lemma integral_real_ofNat_apply_self {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → ℝ) (n : ℕ)
    (hW0 : StronglyMeasurable[𝓕 0] (W 0)) (hW : ∀ k < n, StronglyMeasurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → ℝ) (ω : Ω) :
    (SimpleProcess.ofNat W n hW0 hW hC ● X) n ω =
      ∑ k ∈ range n, W (k + 1) ω * (X (k + 1) ω - X k ω) := by
  rw [integral_real_ofNat_apply, sum_filter_of_ne]
  grind

section IntegralProperties

variable {X : ι → Ω → F}

/-- The elementary integrals against two processes with the same path are equal. -/
lemma integral_apply_congr (W : SimpleProcess E 𝓕) {Y Y' : ι → Ω → F} {ω : Ω}
    (h : ∀ t, Y t ω = Y' t ω) (t : ι) :
    (W ●[B] Y) t ω = (W ●[B] Y') t ω := by
  simp_rw [integral_apply_eq_sum, h]

/-- The elementary integral is continuous for the pointwise convergence of the integrators. -/
lemma tendsto_integral_apply (W : SimpleProcess E 𝓕) {κ : Type*} {p : Filter κ}
    {Y : κ → ι → Ω → F} {Y' : ι → Ω → F} {ω : Ω}
    (h : ∀ t, Tendsto (fun n ↦ Y n t ω) p (𝓝 (Y' t ω))) (t : ι) :
    Tendsto (fun n ↦ (W ●[B] Y n) t ω) p (𝓝 ((W ●[B] Y') t ω)) := by
  simp_rw [integral_apply_eq_sum]
  exact tendsto_finsetSum _ fun q _ ↦ ((B (W.value q ω)).continuous.tendsto _).comp
    ((h _).sub (h _))

/-- The elementary integral of a process with strongly measurable values has strongly measurable
values. -/
lemma stronglyMeasurable_integral (V : SimpleProcess E 𝓕) (hX : ∀ t, StronglyMeasurable (X t))
    (t : ι) :
    StronglyMeasurable ((V ●[B] X) t) := by
  have h_eq : (V ●[B] X) t = fun ω ↦ ∑ p ∈ V.value.support,
      B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) := by
    ext ω
    exact integral_apply_eq_sum V X t ω
  rw [h_eq]
  refine Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ?_
  exact B.continuous₂.comp_stronglyMeasurable
    (((V.stronglyMeasurable_value p).mono (𝓕.le _)).prodMk ((hX _).sub (hX _)))

/-- The elementary integral of a process with right-continuous paths has right-continuous
paths. -/
lemma isRightContinuous_integral [TopologicalSpace ι] [OrderTopology ι]
    (hX : ∀ ω, IsRightContinuous (X · ω)) (V : SimpleProcess E 𝓕) (ω : Ω) :
    IsRightContinuous ((V ●[B] X) · ω) := by
  have h_eq : (fun t ↦ (V ●[B] X) t ω) = fun t ↦ ∑ p ∈ V.value.support,
      B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) := by
    ext t
    exact integral_apply_eq_sum V X t ω
  have h_min (a : ι) : IsRightContinuous (fun t ↦ X (min a t) ω) :=
    (hX ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_left a h)
      (continuous_const.min continuous_id)
  rw [h_eq]
  intro t
  refine tendsto_finsetSum _ fun p _ ↦ ?_
  exact (B (V.value p ω)).continuous.continuousAt.comp_continuousWithinAt
    (((h_min p.2) t).sub ((h_min p.1) t))

/-- The elementary integral against an adapted process is adapted. -/
lemma stronglyAdapted_integral (hX : StronglyAdapted 𝓕 X)
    (V : SimpleProcess E 𝓕) :
    StronglyAdapted 𝓕 (V ●[B] X) := by
  intro t
  have h_eq : (V ●[B] X) t = fun ω ↦ ∑ p ∈ V.value.support,
      B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) := by
    ext ω
    exact integral_apply_eq_sum V X t ω
  rw [h_eq]
  refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
  by_cases hpt : p.1 ≤ t
  · exact B.continuous₂.comp_stronglyMeasurable
      (((V.stronglyMeasurable_value p).mono (𝓕.mono hpt)).prodMk
        (((hX _).mono (𝓕.mono (min_le_right _ _))).sub ((hX _).mono (𝓕.mono (min_le_right _ _)))))
  · have h1 : min p.1 t = t := min_eq_right (not_le.1 hpt).le
    have h2 : min p.2 t = t :=
      min_eq_right ((not_le.1 hpt).le.trans (V.le_of_mem_support_value p hp))
    simp_rw [h1, h2, sub_self, map_zero]
    exact stronglyMeasurable_const

/-- The elementary integral commutes with the stopping `X ↦ 1_{τ > ⊥} X^τ` of the integrator. -/
lemma integral_stopIndicator (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (τ : Ω → WithTop ι) :
    (V ●[B] stopIndicator τ X) = stopIndicator τ (V ●[B] X) := by
  rw [stopIndicator, ← stoppedProcess_integral, stopIndicator]
  congr 1
  ext t ω
  by_cases hω : ⊥ < τ ω
  · simp [integral_apply_eq_sum, Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from hω)]
  · simp [integral_apply_eq_sum, Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from hω)]

end IntegralProperties

end Integral

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The image of a simple process under a continuous linear map. -/
noncomputable def map (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕) : SimpleProcess E' 𝓕 where
  valueBot ω := L (V.valueBot ω)
  value := V.value.mapRange (fun f ω ↦ L (f ω)) (by funext ω; simp)
  le_of_mem_support_value p hp := V.le_of_mem_support_value p (Finsupp.support_mapRange hp)
  stronglyMeasurable_valueBot := L.continuous.comp_stronglyMeasurable V.stronglyMeasurable_valueBot
  stronglyMeasurable_value' p _ := by
    rw [Finsupp.mapRange_apply]
    exact L.continuous.comp_stronglyMeasurable (V.stronglyMeasurable_value p)
  bounded_valueBot := by
    obtain ⟨C, hC⟩ := V.bounded_valueBot
    exact ⟨‖L‖ * C, fun ω ↦ (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _))⟩
  bounded_value := by
    obtain ⟨C, hC⟩ := V.bounded_value
    refine ⟨‖L‖ * C, fun p hp ω ↦ ?_⟩
    rw [Finsupp.mapRange_apply]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hC p (Finsupp.support_mapRange hp) ω) (norm_nonneg _))

lemma coe_map (L : E →L[ℝ] E') (V : SimpleProcess E 𝓕) :
    ⇑(V.map L) = fun t ω ↦ L (V t ω) := by
  ext t ω
  rw [apply_eq, apply_eq, map_add]
  simp only [map]
  rw [Finsupp.sum_mapRange_index (fun p ↦ by simp)]
  congr 1
  · by_cases h : t ∈ ({⊥} : Set ι) <;> simp [h]
  · rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : t ∈ Set.Ioc p.1 p.2 <;> simp [h]

lemma integral_map (L : E →L[ℝ] E') (B : E' →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕)
    (X : ι → Ω → F) :
    (V.map L ●[B] X) = (V ●[B.comp L] X) := by
  ext t ω
  simp only [integral, map]
  rw [Finsupp.sum_mapRange_index (by simp)]
  rfl

end Map

section Assoc

section Bilin

section map₂

/-- Application of a bounded bilinear map pointwise to two simple processes. -/
@[simps] def map₂ (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) :
    SimpleProcess G 𝓕 where
  valueBot := fun ω ↦ B (V.valueBot ω) (W.valueBot ω)
  value := V.value.sum fun p v ↦ W.value.sum fun q w ↦
    Finsupp.single (p.1 ⊔ q.1, p.2 ⊓ q.2)
      (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then (fun ω ↦ B (v ω) (w ω)) else 0)
  le_of_mem_support_value := by
    intro p' hp'
    obtain ⟨p, hp, h⟩ := mem_biUnion.1 (Finsupp.support_sum hp')
    obtain ⟨q, hq, h⟩ := mem_biUnion.1 (Finsupp.support_sum h)
    split_ifs at h with h_le
    · simpa [(Finsupp.mem_support_single _ _ _).1 h] using
        ⟨⟨V.le_of_mem_support_value p hp, h_le.1⟩, ⟨h_le.2, W.le_of_mem_support_value q hq⟩⟩
    · simp at h
  bounded_valueBot := by
    refine ⟨‖B‖ * V.valueBotBound * W.valueBotBound, fun ω ↦ ?_⟩
    grw [B.le_opNorm₂, V.valueBot_le_valueBotBound, W.valueBot_le_valueBotBound]
    exact mul_nonneg B.opNorm_nonneg V.valueBotBound_nonneg
  bounded_value := by
    refine ⟨#V.value.support • #W.value.support • (‖B‖ * V.valueBound * W.valueBound),
      fun p _ ω ↦ ?_⟩
    simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    grw [norm_sum_le, Finset.sum_le_card_nsmul]
    intro p hp
    grw [norm_sum_le, Finset.sum_le_card_nsmul]
    intro q hq
    split_ifs
    · dsimp
      grw [B.le_opNorm₂, V.value_le_valueBound, W.value_le_valueBound]
      exact mul_nonneg B.opNorm_nonneg V.valueBound_nonneg
    all_goals
      simpa using mul_nonneg (mul_nonneg B.opNorm_nonneg V.valueBound_nonneg) W.valueBound_nonneg
  stronglyMeasurable_valueBot :=
    B.continuous₂.comp_stronglyMeasurable
      (V.stronglyMeasurable_valueBot.prodMk W.stronglyMeasurable_valueBot)
  stronglyMeasurable_value' := by
    simp only [Finsupp.sum_apply]
    refine fun p' hp' ↦ Finset.stronglyMeasurable_sum _ fun p hp ↦
      Finset.stronglyMeasurable_sum _ fun q hq ↦ ?_
    simp_rw [Finsupp.single_apply]
    split_ifs with h h_le
    · have hV : StronglyMeasurable[𝓕 p'.1] (V.value p) :=
        (V.stronglyMeasurable_value p).mono (𝓕.mono (by simp [← h]))
      have hW : StronglyMeasurable[𝓕 p'.1] (W.value q) :=
        (W.stronglyMeasurable_value q).mono (𝓕.mono (by simp [← h]))
      exact B.continuous₂.comp_stronglyMeasurable (hV.prodMk hW)
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const

lemma map₂_swap (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) :
    map₂ B V W = map₂ B.flip W V := by
  ext
  · simp
  · simp [W.value.sum_comm, min_comm, max_comm, and_comm]

-- Analogous to LinearMap.finsupp_sum_apply and AddMonoidHom.finsuppSum_apply:
@[simp]
lemma _root_.ContinuousLinearMap.finsuppSum_apply {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    {σ₁₂ : R₁ →+* R₂} {M₁ : Type*} [TopologicalSpace M₁] [AddCommMonoid M₁] {M₂ : Type*}
    [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂] [ContinuousAdd M₂]
    {ι A : Type*} [Zero A] (g : ι →₀ A) (f : ι → A → M₁ →SL[σ₁₂] M₂) (b : M₁) :
    g.sum f b = g.sum fun i a ↦ f i a b :=
  sum_apply _ _ _

/-- Interpreted as functions, `map₂` is just applying `B` pointwise. -/
@[simp] lemma coe_map₂ (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕)
    (W : SimpleProcess F 𝓕) : ⇑(map₂ B V W) = fun i ω ↦ B (⇑V i ω) (⇑W i ω) := by
  ext i ω
  calc
    _ = ({⊥} : Set ι).indicator (fun _ ↦ B (V.valueBot ω) (W.valueBot ω)) i +
      V.value.sum fun p v ↦ W.value.sum fun q w ↦
        (Finsupp.single (p.1 ⊔ q.1, p.2 ⊓ q.2)
          (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then fun ω ↦ B (v ω) (w ω) else 0)).sum
          fun p' v' ↦ (Set.Ioc p'.1 p'.2).indicator (fun _ ↦ v' ω) i := by
      simp [apply_eq, Finsupp.sum_sum_index, Set.indicator_add]
    _ = ({⊥} : Set ι).indicator (fun _ ↦ B (V.valueBot ω) (W.valueBot ω)) i +
      V.value.sum fun p v ↦ W.value.sum fun q w ↦
        (Set.Ioc (p.1 ⊔ q.1) (p.2 ⊓ q.2)).indicator (fun _ ↦ B (v ω) (w ω)) i := by
      congr! with p v q w
      split_ifs with h_le
      · simp
      · have : p.2 < q.1 ∨ q.2 < p.1 := by contrapose! h_le; exact h_le
        have : p.2 ⊓ q.2 < p.1 ⊔ q.1 := by simp; tauto
        simp [Set.Ioc_eq_empty_of_le this.le]
    _ = B (V i ω) (W i ω) := by
      have h1 (s t : Set ι) (f : ι → E) (g : ι → F) (i : ι) :
          B (s.indicator f i) (t.indicator g i) = (s ∩ t).indicator (fun j ↦ B (f j) (g j)) i := by
        rw [← Set.indicator_indicator]
        unfold Set.indicator
        split_ifs <;> simp
      by_cases hi : i = ⊥
      · simp [hi, apply_eq]
      · simp [apply_eq, map_finsuppSum, h1, Set.Ioc_inter_Ioc, Pi.single_apply]
        simp [hi]

end map₂

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- The most general case of associativity of the elementary stochastic integral. -/
theorem integral_assoc {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
    {B₄ : J →L[ℝ] G →L[ℝ] I} (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) (X : ι → Ω → G) :
    integral B₁ V (integral B₂ W X) = integral B₄ (map₂ B₃ V W) X := by
  ext i ω
  let Xi := stoppedProcess X (fun _ ↦ i)
  calc
    _ = V.value.sum fun p v ↦ W.value.sum fun q w ↦ B₄ (B₃ (v ω) (w ω))
        ((Xi (p.2 ⊓ q.2) ω - Xi (p.2 ⊓ q.1) ω) - (Xi (p.1 ⊓ q.2) ω - Xi (p.1 ⊓ q.1) ω)) := by
      simp only [integral, stoppedProcess_integral,
        stoppedProcess_stoppedProcess, map_sub, Finsupp.sum_sub, map_finsuppSum]
      congr! 6 with p v q w <;> simp [Xi, hB, stoppedProcess, min_left_comm, min_assoc,
        -stoppedProcess_of_eq_coe]
    _ = V.value.sum fun p v ↦ W.value.sum fun q w ↦ if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then
        B₄ (B₃ (v ω) (w ω)) (Xi (p.2 ⊓ q.2) ω - Xi (p.1 ⊔ q.1) ω) else 0 := by
      refine Finsupp.sum_congr fun p hp ↦ ?_
      refine Finsupp.sum_congr fun q hq ↦ ?_
      split_ifs with h_le
      · by_cases h_le' : p.1 ≤ q.1
        · simp [h_le, h_le']
        · simp [h_le, (not_le.1 h_le').le]
      · have : p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by contrapose! h_le; exact ⟨h_le.1.le, h_le.2.le⟩
        rcases this with h_le | h_le
        · have h : p.1 ≤ p.2 ∧ p.2 ≤ q.1 ∧ q.1 ≤ q.2 := by
            simp [h_le, V.le_of_mem_support_value p hp, W.le_of_mem_support_value q hq]
          simp [h, h.2.1.trans h.2.2, h.1.trans h.2.1, (h.1.trans h.2.1).trans h.2.2]
        · have h : q.1 ≤ q.2 ∧ q.2 ≤ p.1 ∧ p.1 ≤ p.2 := by
            simp [h_le, W.le_of_mem_support_value q hq, V.le_of_mem_support_value p hp]
          simp [h, h.2.1.trans h.2.2, h.1.trans h.2.1, (h.1.trans h.2.1).trans h.2.2]
    _ = _ := by
      simp [integral, Finsupp.sum_sum_index, Xi, -map_sub, ite_apply, apply_ite (α := J),
        DFunLike.ite_apply]

end Bilin

section Comp

/-- Composition of simple processes taking values in continuous linear maps. -/
@[simps!] def comp (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    SimpleProcess (E →L[ℝ] G) 𝓕 :=
  map₂ (compL ℝ E F G) V W

@[simp] lemma coe_comp (V : SimpleProcess (F →L[ℝ] G) 𝓕) (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
   ⇑(V.comp W) = fun i ω ↦ ⇑V i ω ∘L ⇑W i ω := by
  simp [comp]

lemma integralEval_assoc (X : ι → Ω → E) (V : SimpleProcess (F →L[ℝ] G) 𝓕)
    (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    integralEval V (integralEval W X) = integralEval (comp V W) X := by
  apply integral_assoc
  simp

end Comp

section SMul

-- TODO: cor:elemStochIntegral_assoc_real_bilin and lem:elemStochIntegral_assoc

end SMul

end Assoc

end SimpleProcess

section Indicator

namespace ElementaryPredictableSet

/-- The indicator function of an elementary predictable set as a simple process.
This takes value `0` at time not in `S`, and `e` at time `S`. -/
def indicator (S : ElementaryPredictableSet 𝓕) (e : E) : SimpleProcess E 𝓕 where
  valueBot := S.setBot.indicator fun _ ↦ e
  value := Finsupp.onFinset S.I (fun p ↦ if p ∈ S.I then (S.set p).indicator fun _ ↦ e else 0)
    (by simp +contextual)
  le_of_mem_support_value := fun p hp ↦ S.le_of_mem_I p (Finsupp.support_onFinset_subset hp)
  bounded_valueBot := ⟨‖e‖, fun _ ↦ norm_indicator_le_norm_self _ _⟩
  bounded_value := ⟨‖e‖, fun _ _ _ ↦ by
    rw [Finsupp.onFinset_apply]
    split_ifs
    · exact norm_indicator_le_norm_self _ _
    · simp⟩
  stronglyMeasurable_valueBot := stronglyMeasurable_const.indicator S.measurableSet_setBot
  stronglyMeasurable_value' := fun p hp ↦ by
    rw [Finsupp.onFinset_apply]
    split_ifs with hpI
    · exact stronglyMeasurable_const.indicator (S.measurableSet_set p hpI)
    · exact stronglyMeasurable_const

@[simp] lemma coe_indicator (S : ElementaryPredictableSet 𝓕) (e : E) :
    ⇑(S.indicator e) = Function.curry ((S : Set (ι × Ω)).indicator fun _ ↦ e) := by
  classical
  ext i ω
  rw [ElementaryPredictableSet.toSet, Set.indicator_union_of_disjoint, Finset.indicator_biUnion]
  · simp only [ElementaryPredictableSet.indicator, SimpleProcess.apply_eq, Pi.zero_apply,
      Set.indicator_zero, implies_true, Finsupp.onFinset_sum, Function.curry_apply]
    congr 1
    · simp [Set.indicator, ite_and]
    · apply Finset.sum_congr rfl
      intro p hp
      simp [Set.indicator, ite_and, hp]
  · exact S.pairwiseDisjoint
  · rw [Set.disjoint_iff]
    intro (i, ω)
    simp +contextual

@[simp]
lemma indicator_empty (e : E) : (ElementaryPredictableSet.empty 𝓕).indicator e = 0 := by
  ext <;> simp [ElementaryPredictableSet.indicator]

@[simp]
lemma value_indicator (S : ElementaryPredictableSet 𝓕) (c : E) (p : ι × ι) :
    (S.indicator c).value p = if p ∈ S.I then (S.set p).indicator fun _ ↦ c else 0 := by
  unfold ElementaryPredictableSet.indicator SimpleProcess.value
  simp only [Finsupp.onFinset_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Explicit formula for `1_S ● X` where `S` is an elementary predictable set. -/
lemma integral_indicator_apply (S : ElementaryPredictableSet 𝓕)
    (e : E) (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (i : ι) (ω : Ω) :
    (S.indicator e).integral B X i ω = ∑ p ∈ S.I, (S.set p).indicator (fun ω ↦
      B e (stoppedProcess X (fun _ ↦ i) p.2 ω - stoppedProcess X (fun _ ↦ i) p.1 ω)) ω := by
  rw [SimpleProcess.integral, indicator, Finsupp.onFinset_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [ite_eq_left hp, Set.indicator, Set.indicator]
    split_ifs <;> simp
  simp

open scoped SimpleProcess

lemma integrable_integral_real {μ : Measure Ω} {X : ι → Ω → ℝ}
    (hXint : ∀ s, Integrable (X s) μ) (S : ElementaryPredictableSet 𝓕) (c : ℝ) (t : ι) :
    Integrable (((S.indicator c) ● X) t) μ := by
  refine integrable_finsetSum _ fun p hp ↦ Integrable.bdd_mul
    (((hXint _).sub (hXint _))) ?_ (c := ‖c‖) (ae_of_all _ fun ω ↦ ?_)
  · simp only [ElementaryPredictableSet.value_indicator]
    split_ifs with hp
    swap; · fun_prop
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine StronglyMeasurable.indicator (by fun_prop) ?_
    have hmeas : MeasurableSet[𝓕 p.1] (S.set p) := S.measurableSet_set p hp
    exact 𝓕.le _ _ hmeas
  · simp only [ElementaryPredictableSet.value_indicator, Real.norm_eq_abs]
    split_ifs with hp
    · by_cases hω : ω ∈ S.set p <;> simp [hω]
    · simp

lemma integral_integral_indicator {μ : Measure Ω} {X : ι → Ω → ℝ}
    (hXint : ∀ s, Integrable (X s) μ) (S : ElementaryPredictableSet 𝓕) (c : ℝ) (t : ι) :
    ∫ ω, (S.indicator c ● X) t ω ∂μ
      = ∑ p ∈ S.I, ∫ ω in S.set p, c * (X (min p.2 t) ω - X (min p.1 t) ω) ∂μ := by
  have h_eq : (S.indicator c ● X) t = fun ω ↦ ∑ p ∈ S.I,
      (S.set p).indicator (fun ω ↦ c * (X (min p.2 t) ω - X (min p.1 t) ω)) ω := by
    ext ω
    rw [ElementaryPredictableSet.integral_indicator_apply]
    simp
  rw [h_eq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [integral_indicator (𝓕.le _ _ (S.measurableSet_set p hp))]
  · intro p hp
    exact (((hXint _).sub (hXint _)).const_mul _).indicator (𝓕.le _ _ (S.measurableSet_set p hp))

lemma integral_integral_indicator_one {μ : Measure Ω} {X : ι → Ω → ℝ}
    (hXint : ∀ s, Integrable (X s) μ) (S : ElementaryPredictableSet 𝓕) (t : ι) :
    ∫ ω, (S.indicator (1 : ℝ) ● X) t ω ∂μ
      = ∑ p ∈ S.I, ∫ ω in S.set p, (X (min p.2 t) ω - X (min p.1 t) ω) ∂μ := by
  simp [integral_integral_indicator hXint S 1 t]

end ElementaryPredictableSet

end Indicator

section Predictable

namespace ElementaryPredictableSet

@[measurability]
lemma measurableSet_predictable (S : ElementaryPredictableSet 𝓕) :
    MeasurableSet[𝓕.predictable] ↑S := by
  apply MeasurableSet.union
  · measurability
  · apply MeasurableSet.biUnion (Finset.countable_toSet _)
    measurability

variable (ι Ω) in
/-- The elementary predictable sets generate the predictable σ-algebra. Note that we require the
time domain to have countably generated `atTop` so that each `(t, ∞]` can be written as a countable
union of intervals `(t, s]`. -/
lemma generateFrom_eq_predictable [(Filter.atTop : Filter ι).IsCountablyGenerated] :
    MeasurableSpace.generateFrom {↑S | S : ElementaryPredictableSet 𝓕} = 𝓕.predictable := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨S, rfl⟩
    exact S.measurableSet_predictable
  · apply measurableSpace_le_predictable_of_measurableSet
    · intro B₀ hB₀
      apply MeasurableSpace.measurableSet_generateFrom
      use singletonBotProd hB₀, coe_singletonBotProd hB₀
    · intro t B hB
      obtain ⟨seq, _, tendsto⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop ι
      have : Set.Ioi t = ⋃ n : ℕ, Set.Ioc t (seq n) := by
        ext s
        suffices ∃ n, s ≤ seq n by simpa using fun _ ↦ this
        rw [Filter.tendsto_atTop_atTop] at tendsto
        obtain ⟨n, h⟩ := tendsto s
        exact ⟨n, h n le_rfl⟩
      rw [this, Set.iUnion_prod_const]
      refine MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom ?_
      use IocProd t (seq n) hB, coe_IocProd _ _ hB

end ElementaryPredictableSet

namespace SimpleProcess

-- TODO: move to Mathlib
/-- If `v` is strongly measurable for `mβ` and `T ×ˢ A` is measurable for every `mβ`-measurable set
`A`, then `(t, ω) ↦ 1_T(t) v(ω)` is strongly measurable. -/
lemma _root_.MeasureTheory.StronglyMeasurable.indicator_of_measurableSet_prod {α β F : Type*}
    [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F] [Zero F]
    {m : MeasurableSpace (α × β)}
    {mβ : MeasurableSpace β} {T : Set α} {v : β → F} (hv : StronglyMeasurable[mβ] v)
    (hT : ∀ A, MeasurableSet[mβ] A → MeasurableSet[m] (T ×ˢ A)) :
    StronglyMeasurable[m] fun p : α × β ↦ T.indicator (fun _ ↦ v p.2) p.1 := by
  classical
  borelize F
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun U hU ↦ ?_, ?_⟩
  · have h_eq : (fun p : α × β ↦ T.indicator (fun _ ↦ v p.2) p.1) ⁻¹' U =
        T ×ˢ (v ⁻¹' U) ∪ if (0 : F) ∈ U then (T ×ˢ Set.univ)ᶜ else ∅ := by
      ext p
      by_cases hp : p.1 ∈ T <;> by_cases h0 : (0 : F) ∈ U <;> simp [hp, h0]
    rw [h_eq]
    refine (hT _ (hv.measurable hU)).union ?_
    split_ifs
    · exact (hT _ MeasurableSet.univ).compl
    · exact MeasurableSet.empty
  · refine (hv.isSeparable_range.union (Set.finite_singleton (0 : F)).isSeparable).mono ?_
    rintro _ ⟨p, rfl⟩
    by_cases hp : p.1 ∈ T <;> simp [hp]

lemma isStronglyPredictable (V : SimpleProcess E 𝓕) : IsStronglyPredictable 𝓕 V := by
  refine StronglyMeasurable.add ?_ (Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ?_)
  · exact V.stronglyMeasurable_valueBot.indicator_of_measurableSet_prod
      fun _ ↦ measurableSet_predictable_singleton_bot_prod
  · exact (V.stronglyMeasurable_value p).indicator_of_measurableSet_prod
      fun _ ↦ measurableSet_predictable_Ioc_prod p.1 p.2

variable (E 𝓕) in
lemma iSup_comap_eq_predictable [(Filter.atTop : Filter ι).IsCountablyGenerated]
    [mE : MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E] [Nontrivial E] :
    (⨆ V : SimpleProcess E 𝓕, mE.comap (Function.uncurry ⇑V)) = 𝓕.predictable := by
  apply le_antisymm
  · rw [iSup_le_iff]
    intro V
    simp [(isStronglyPredictable V).measurable.comap_le]
  · rw [← ElementaryPredictableSet.generateFrom_eq_predictable]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨S, rfl⟩
    simp_rw [MeasurableSpace.measurableSet_iSup, MeasurableSpace.measurableSet_comap]
    apply MeasurableSpace.GenerateMeasurable.basic
    let ⟨(e : E), f_ne⟩ := exists_ne 0
    use S.indicator e, {e}, measurableSet_singleton e
    simp only [ElementaryPredictableSet.coe_indicator, ElementaryPredictableSet.toSet,
      Function.uncurry_curry]
    classical
    erw [Set.indicator_const_preimage_eq_union]
    simp [f_ne.symm]

end SimpleProcess

end Predictable

end ProbabilityTheory

namespace ProbabilityTheory

open scoped SimpleProcess
open Set Function

section Restrict

/-! ### Restriction of a simple process to `(s, ∞) × F` -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}

namespace SimpleProcess

/-- The supremum of the right endpoints of the intervals of a simple process: the process vanishes
after it. -/
noncomputable def endTime (W : SimpleProcess E 𝓕) : ι := W.value.support.sup Prod.snd

/-- The right endpoints of the intervals of a simple process are before its end time. -/
lemma le_endTime (W : SimpleProcess E 𝓕) {p : ι × ι} (hp : p ∈ W.value.support) :
    p.2 ≤ W.endTime :=
  Finset.le_sup (f := Prod.snd) hp

/-- A simple process vanishes after its end time. -/
lemma apply_eq_zero_of_endTime_lt (W : SimpleProcess E 𝓕) {t : ι} (ht : W.endTime < t) (ω : Ω) :
    W t ω = 0 := by
  have ht_bot : t ≠ ⊥ := (bot_le.trans_lt ht).ne'
  rw [apply_eq, indicator_of_notMem (by simpa using ht_bot), zero_add, Finsupp.sum]
  refine Finset.sum_eq_zero fun p hp ↦ indicator_of_notMem ?_ _
  exact fun h ↦ (h.2.trans (W.le_endTime hp)).not_gt ht

/-- The elementary integral of a simple process is constant after its end time. -/
lemma integral_min_of_endTime_le (W : SimpleProcess E 𝓕) (X : ι → Ω → F) {u : ι}
    (hu : W.endTime ≤ u) (t : ι) :
    (W ●[B] X) (min u t) = (W ●[B] X) t := by
  ext ω
  rw [integral_apply_eq_sum, integral_apply_eq_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h2 : p.2 ≤ u := (W.le_endTime hp).trans hu
  have h1 : p.1 ≤ u := (W.le_of_mem_support_value p hp).trans h2
  rw [← min_assoc, min_eq_left h2, ← min_assoc, min_eq_left h1]

/-- The simple process `1_{(s, ∞) × S} W`, for `S ∈ 𝓕 s`. -/
noncomputable def restrictIoi (W : SimpleProcess E 𝓕) (s : ι) {S : Set Ω}
    (hS : MeasurableSet[𝓕 s] S) : SimpleProcess E 𝓕 :=
  map₂ (ContinuousLinearMap.lsmul ℝ ℝ)
    ((ElementaryPredictableSet.IocProd s (max s W.endTime) hS).indicator (1 : ℝ)) W

open scoped Classical in
/-- The value of `1_{(s, ∞) × S} W` at `(t, ω)`. -/
lemma restrictIoi_apply (W : SimpleProcess E 𝓕) (s : ι) {S : Set Ω}
    (hS : MeasurableSet[𝓕 s] S) (t : ι) (ω : Ω) :
    W.restrictIoi s hS t ω = if ω ∈ S ∧ s < t then W t ω else 0 := by
  rw [restrictIoi, coe_map₂, ElementaryPredictableSet.coe_indicator,
    ElementaryPredictableSet.coe_IocProd]
  simp only [curry_apply, ContinuousLinearMap.lsmul_apply, indicator, mem_prod, Set.mem_Ioc]
  by_cases hωS : ω ∈ S
  · by_cases hst : s < t
    · by_cases htT : t ≤ max s W.endTime
      · simp [hωS, hst, htT]
      · rw [W.apply_eq_zero_of_endTime_lt ((le_max_right _ _).trans_lt (not_le.1 htT))]
        simp
    · simp [hωS, hst]
  · simp [hωS]

/-- The elementary integral of `1_{(s, ∞) × S} W` is `1_S ((W ● X)_t - (W ● X)_{t ∧ s})`. -/
lemma integral_restrictIoi (W : SimpleProcess E 𝓕) (s : ι) {S : Set Ω}
    (hS : MeasurableSet[𝓕 s] S) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (W.restrictIoi s hS ●[B] X) t ω =
      S.indicator (fun ω ↦ (W ●[B] X) t ω - (W ●[B] X) (min t s) ω) ω := by
  have hB (x : ℝ) (y : E) (z : F) : ContinuousLinearMap.lsmul ℝ ℝ x (B y z) =
      B (ContinuousLinearMap.lsmul ℝ ℝ x y) z := by
    simp [map_smul]
  rw [restrictIoi, ← integral_assoc hB, ElementaryPredictableSet.integral_indicator_apply]
  simp only [ElementaryPredictableSet.IocProd, le_max_left, ↓reduceIte, Finset.sum_singleton,
    stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe,
    ContinuousLinearMap.lsmul_apply, one_smul]
  rw [integral_min_of_endTime_le W X (le_max_right _ _), min_comm s t]

end SimpleProcess

end Restrict

end ProbabilityTheory
