/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Properties

/-! # A monotone class principle for integrable processes

Let `A` be a process with monotone paths. A property of processes which holds for simple processes,
is stable under sums of processes integrable with respect to `A`, and is stable under dominated
pointwise limits, holds for all processes integrable with respect to `A`
(`ProbabilityTheory.IsControlIntegrable.induction`).

This is the tool used to extend identities from the elementary integral to the stochastic integral
(jumps, stopping, associativity): the dominated convergence theorem
`ProbabilityTheory.exists_subseq_tendstoUniformlyOn_stochIntegral` gives the stability under
dominated limits.

## Main statements

* `ProbabilityTheory.IsControlIntegrable.of_norm_le`: a predictable process dominated by an
  integrable process is integrable.
* `ProbabilityTheory.IsControlIntegrable.of_bound`: a bounded predictable process is integrable
  with respect to every process.
* `ProbabilityTheory.IsControlIntegrable.induction_of_norm_le`: the monotone class principle for
  bounded predictable processes.
* `ProbabilityTheory.IsControlIntegrable.induction`: the monotone class principle.

## Implementation notes

The proof goes through indicators of predictable sets (by the `π`-`λ` theorem applied to the
predictable rectangles, which form a semiring of sets generating the predictable `σ`-algebra), then
bounded predictable processes (approximated by simple functions with the same bound) and finally
integrable processes (truncated at level `n`).
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {A : ι → Ω → ℝ} {V : ι → Ω → E}

namespace IsControlIntegrable

/-- A predictable process dominated by an integrable process is integrable. -/
lemma of_norm_le {Φ : ι → Ω → ℝ} (hΦ : IsControlIntegrable 𝓕 A Φ)
    (hV : IsStronglyPredictable 𝓕 V) (h_le : ∀ t ω, ‖V t ω‖ ≤ Φ t ω) :
    IsControlIntegrable 𝓕 A V where
  isStronglyPredictable := hV
  lintegral_ne_top ω t := ne_top_of_le_ne_top (hΦ.lintegral_ne_top ω t)
    (lintegral_mono fun s ↦ by
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((h_le s ω).trans (Real.le_norm_self _)))

/-- A constant process is integrable with respect to every process. -/
lemma const (c : E) : IsControlIntegrable 𝓕 A (fun _ _ ↦ c) where
  isStronglyPredictable := stronglyMeasurable_const
  lintegral_ne_top ω t := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) measure_Ioc_lt_top.ne

/-- A bounded predictable process is integrable with respect to every process. -/
lemma of_bound (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    IsControlIntegrable 𝓕 A V :=
  (const (𝓕 := 𝓕) (A := A) C).of_norm_le hV h_le

/-- The norm of an integrable process is integrable. -/
lemma norm (hV : IsControlIntegrable 𝓕 A V) :
    IsControlIntegrable 𝓕 A (fun t ω ↦ ‖V t ω‖) where
  isStronglyPredictable := hV.isStronglyPredictable.norm
  lintegral_ne_top ω t := by simpa using hV.lintegral_ne_top ω t

variable [NormedSpace ℝ E]
  {p : (ι → Ω → E) → Prop}

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The monotone class principle for constant processes. -/
private lemma induction_const (simple : ∀ V : SimpleProcess E 𝓕, p ⇑V)
    (lim : ∀ ⦃V' : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃C : ℝ⦄,
      (∀ n, IsStronglyPredictable 𝓕 (V' n)) → (∀ n t ω, ‖V' n t ω‖ ≤ C) →
      (∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) → (∀ n, p (V' n)) → p V)
    (c : E) :
    p (fun _ _ ↦ c) := by
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  -- the simple processes `c 1_{{⊥} ∪ (⊥, u n]}`
  let W : ℕ → SimpleProcess E 𝓕 := fun n ↦
    (ElementaryPredictableSet.singletonBotProd (𝓕 := 𝓕) (B₀ := univ) MeasurableSet.univ).indicator
      c + (ElementaryPredictableSet.IocProd (𝓕 := 𝓕) ⊥ (u n) (B := univ)
        MeasurableSet.univ).indicator c
  have hW (n : ℕ) (t : ι) (ω : Ω) :
      W n t ω = if t = ⊥ then c else if t ≤ u n then c else 0 := by
    simp only [W, SimpleProcess.coe_add, Pi.add_apply,
      ElementaryPredictableSet.coe_indicator, ElementaryPredictableSet.coe_singletonBotProd,
      ElementaryPredictableSet.coe_IocProd, curry_apply, indicator, mem_prod, mem_singleton_iff,
      mem_univ, and_true, mem_Ioc]
    rcases eq_or_ne t ⊥ with rfl | ht
    · simp
    · simp [ht, bot_lt_iff_ne_bot.2 ht]
  refine lim (V' := fun n ↦ ⇑(W n)) (C := ‖c‖) (fun n ↦ (W n).isStronglyPredictable)
    (fun n t ω ↦ ?_) (fun t ω ↦ ?_) (fun n ↦ simple (W n))
  · rw [hW]
    split_ifs <;> simp
  · rcases eq_or_ne t ⊥ with rfl | ht
    · simp only [hW, ↓reduceIte]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu.eventually_ge_atTop t] with n hn
      simp only [hW, ht, hn, ↓reduceIte]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The monotone class principle for indicators of predictable sets. -/
private lemma induction_indicator (simple : ∀ V : SimpleProcess E 𝓕, p ⇑V)
    (add : ∀ ⦃V₁ V₂ : ι → Ω → E⦄, IsStronglyPredictable 𝓕 V₁ → IsStronglyPredictable 𝓕 V₂ →
      (∃ C, ∀ t ω, ‖V₁ t ω‖ ≤ C) → (∃ C, ∀ t ω, ‖V₂ t ω‖ ≤ C) → p V₁ → p V₂ → p (V₁ + V₂))
    (lim : ∀ ⦃V' : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃C : ℝ⦄,
      (∀ n, IsStronglyPredictable 𝓕 (V' n)) → (∀ n t ω, ‖V' n t ω‖ ≤ C) →
      (∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) → (∀ n, p (V' n)) → p V)
    {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) (c : E) :
    p (curry (S.indicator fun _ ↦ c)) := by
  have h_pred {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) (c : E) :
      IsStronglyPredictable 𝓕 (curry (S.indicator fun _ ↦ c)) :=
    stronglyMeasurable_const.indicator hS
  have h_bdd (S : Set (ι × Ω)) (c : E) :
      ∃ C, ∀ t ω, ‖curry (S.indicator fun _ ↦ c) t ω‖ ≤ C :=
    ⟨‖c‖, fun t ω ↦ norm_indicator_le_norm_self _ _⟩
  induction S, hS using MeasurableSpace.induction_on_inter
    (𝓕.generateFrom_predictableRectangles).symm 𝓕.isSetSemiring_predictableRectangles.isPiSystem
    generalizing c with
  | empty =>
    convert simple 0
    ext t ω
    simp
  | basic R hR =>
    obtain ⟨W, hW⟩ := SimpleProcess.exists_eq_indicator_of_mem_predictableRectangles hR c
    convert simple W
    rw [← hW, curry_uncurry]
  | compl S hS ih =>
    -- `1_{Sᶜ} c = c + 1_S (-c)`
    have h_eq : curry (Sᶜ.indicator fun _ ↦ c) =
        (fun _ _ ↦ c) + curry (S.indicator fun _ ↦ -c) := by
      ext t ω
      by_cases h : (t, ω) ∈ S <;> simp [h]
    rw [h_eq]
    exact add stronglyMeasurable_const (h_pred hS (-c)) ⟨‖c‖, fun _ _ ↦ le_rfl⟩ (h_bdd S (-c))
      (induction_const simple lim c) (ih (-c))
  | iUnion f hf_disj hf ih =>
    -- the indicators of the finite unions
    have h_fin (n : ℕ) : p (curry ((⋃ i ∈ Finset.range n, f i).indicator fun _ ↦ c)) := by
      induction n with
      | zero =>
        convert simple 0
        ext t ω
        simp
      | succ n ihn =>
        have h_disj : Disjoint (⋃ i ∈ Finset.range n, f i) (f n) := by
          refine disjoint_iUnion₂_left.2 fun i hi ↦ hf_disj ?_
          exact (Finset.mem_range.1 hi).ne
        have h_eq : curry ((⋃ i ∈ Finset.range (n + 1), f i).indicator fun _ ↦ c) =
            curry ((⋃ i ∈ Finset.range n, f i).indicator fun _ ↦ c) +
              curry ((f n).indicator fun _ ↦ c) := by
          rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
            indicator_union_of_disjoint h_disj]
          rfl
        rw [h_eq]
        exact add (h_pred (Finset.measurableSet_biUnion _ fun i _ ↦ hf i) c) (h_pred (hf n) c)
          (h_bdd _ c) (h_bdd _ c) ihn (ih n c)
    refine lim (V' := fun n ↦ curry ((⋃ i ∈ Finset.range n, f i).indicator fun _ ↦ c))
      (C := ‖c‖)
      (fun n ↦ stronglyMeasurable_const.indicator (Finset.measurableSet_biUnion _ fun i _ ↦ hf i))
      (fun n t ω ↦ norm_indicator_le_norm_self _ _) (fun t ω ↦ ?_) h_fin
    by_cases h : (t, ω) ∈ ⋃ i, f i
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop j] with n hn
      simp only [curry_apply]
      rw [indicator_of_mem h, indicator_of_mem]
      exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hn, hj⟩
    · simp only [curry_apply]
      rw [indicator_of_notMem h]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      refine (indicator_of_notMem (fun h' ↦ h ?_) _).symm
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h'
      exact mem_iUnion.2 ⟨i, hi⟩

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Monotone class principle for bounded predictable processes**: let `p` be a property of
processes which holds for simple processes, is stable under sums of bounded predictable processes,
and is stable under pointwise limits of uniformly bounded predictable processes. Then `p` holds for
every bounded predictable process. -/
theorem induction_of_norm_le (simple : ∀ V : SimpleProcess E 𝓕, p ⇑V)
    (add : ∀ ⦃V₁ V₂ : ι → Ω → E⦄, IsStronglyPredictable 𝓕 V₁ → IsStronglyPredictable 𝓕 V₂ →
      (∃ C, ∀ t ω, ‖V₁ t ω‖ ≤ C) → (∃ C, ∀ t ω, ‖V₂ t ω‖ ≤ C) → p V₁ → p V₂ → p (V₁ + V₂))
    (lim : ∀ ⦃V' : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃C : ℝ⦄,
      (∀ n, IsStronglyPredictable 𝓕 (V' n)) → (∀ n t ω, ‖V' n t ω‖ ≤ C) →
      (∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) → (∀ n, p (V' n)) → p V)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    p V := by
  -- simple functions for the predictable `σ`-algebra
  have h_simple (g : @SimpleFunc (ι × Ω) 𝓕.predictable E) : p (curry ⇑g) := by
    let : MeasurableSpace (ι × Ω) := 𝓕.predictable
    induction g using SimpleFunc.induction with
    | const c hs =>
      convert induction_indicator simple add lim hs c using 2
      ext q
      simp [SimpleFunc.coe_piecewise, piecewise, indicator]
    | @add f g _ hf hg =>
      have h_bdd (g : SimpleFunc (ι × Ω) E) : ∃ C, ∀ t ω, ‖curry ⇑g t ω‖ ≤ C := by
        obtain ⟨C, hC⟩ := g.exists_forall_norm_le
        exact ⟨C, fun t ω ↦ hC (t, ω)⟩
      exact add f.stronglyMeasurable g.stronglyMeasurable (h_bdd f) (h_bdd g) hf hg
  have hC : ∀ t ω, ‖V t ω‖ ≤ max C 0 := fun t ω ↦ (h_le t ω).trans (le_max_left _ _)
  refine lim (V' := fun n ↦ curry ⇑(hV.approxBounded (max C 0) n)) (C := max C 0)
    (fun n ↦ (hV.approxBounded (max C 0) n).stronglyMeasurable)
    (fun n t ω ↦ hV.norm_approxBounded_le (le_max_right _ _) n (t, ω))
    (fun t ω ↦ hV.tendsto_approxBounded_of_norm_le (x := (t, ω)) (hC t ω))
    fun n ↦ h_simple _

/-- **Monotone class principle for integrable processes**: let `p` be a property of processes which
holds for simple processes, is stable under sums of processes integrable with respect to `A`, and
is stable under dominated pointwise limits (with a dominating process integrable with respect to
`A`). Then `p` holds for every process integrable with respect to `A`. -/
theorem induction
    (simple : ∀ V : SimpleProcess E 𝓕, p ⇑V)
    (add : ∀ ⦃V₁ V₂ : ι → Ω → E⦄, IsControlIntegrable 𝓕 A V₁ → IsControlIntegrable 𝓕 A V₂ →
      p V₁ → p V₂ → p (V₁ + V₂))
    (lim : ∀ ⦃V' : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃Φ : ι → Ω → ℝ⦄,
      (∀ n, IsStronglyPredictable 𝓕 (V' n)) → IsControlIntegrable 𝓕 A Φ →
      (∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω) → (∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) →
      (∀ n, p (V' n)) → p V)
    (hV : IsControlIntegrable 𝓕 A V) :
    p V := by
  -- truncation at level `n`
  have hV_pred := hV.isStronglyPredictable
  have h_meas (n : ℕ) : MeasurableSet[𝓕.predictable] {q : ι × Ω | ‖uncurry V q‖ ≤ n} :=
    measurableSet_le hV_pred.norm.measurable measurable_const
  refine lim (V' := fun n ↦ curry ({q | ‖uncurry V q‖ ≤ n}.indicator (uncurry V)))
    (Φ := fun t ω ↦ ‖V t ω‖) (fun n ↦ hV_pred.indicator (h_meas n)) hV.norm
    (fun n t ω ↦ norm_indicator_le_norm_self _ _) (fun t ω ↦ ?_) fun n ↦ ?_
  · obtain ⟨n, hn⟩ := exists_nat_ge ‖V t ω‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [curry_apply]
    rw [indicator_of_mem]
    · rfl
    · exact hn.trans (Nat.cast_le.2 hm)
  · refine induction_of_norm_le simple
      (fun V₁ V₂ h₁ h₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hp₁ hp₂ ↦
        add (of_bound h₁ hC₁) (of_bound h₂ hC₂) hp₁ hp₂)
      (fun V' V C hV' hC h_lim hp ↦ lim (Φ := fun _ _ ↦ C) hV' (const C) hC h_lim hp)
      (hV_pred.indicator (h_meas n)) (C := n) fun t ω ↦ ?_
    simp only [curry_apply, indicator]
    split_ifs with h
    · exact h
    · simp

end IsControlIntegrable

end ProbabilityTheory

section Examples

open ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

example {𝓕 : Filtration ℕ mΩ} {A : ℕ → Ω → ℝ} {V : ℕ → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    IsControlIntegrable 𝓕 A V :=
  .of_bound hV h_le

example {𝓕 : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    IsControlIntegrable 𝓕 A V :=
  .of_bound hV h_le

end Examples
