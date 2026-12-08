/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import BrownianMotion.Auxiliary.DenseCountable
public import BrownianMotion.StochasticIntegral.Cadlag
public import BrownianMotion.StochasticIntegral.UniformIntegrable

/-! # Discrete approximation of a stopping time

A discrete approximation sequence of a random time `τ` is a sequence of stopping times with
countable range that decreases to `τ` almost surely. A time index is *approximable* if every
stopping time has such a sequence.

## Main definitions

* `MeasureTheory.DiscreteApproxSequence 𝓕 τ μ`: discrete approximation sequences of `τ`.
* `MeasureTheory.Approximable 𝓕 μ`: every stopping time has a discrete approximation sequence.
* `MeasureTheory.IsStoppingTime.discreteApproxSequence`: a choice of discrete approximation
  sequence of a stopping time, for an approximable time index.
* `MeasureTheory.denseCeil n τ`: the discretization of `τ` from the right along the first `n`
  points of the countable dense set `denseSet ι`.

## Main statements

* `MeasureTheory.approximable_of_secondCountableTopology`: a second-countable time index with a
  least element (for example `ℕ`, `ℝ≥0` or a closed interval of `ℝ`) is approximable.
-/

@[expose] public section

open Filter TopologicalSpace Function Bornology
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → E} {τ σ : Ω → WithTop ι} {i : ι}

/-- Given a random time `τ`, a discrete approximation sequence `τn` of `τ` is a sequence of
stopping times with countable range that converges to `τ` from above almost surely. -/
@[ext]
structure DiscreteApproxSequence (𝓕 : Filtration ι mΩ) (τ : Ω → WithTop ι)
    (μ : Measure Ω := by volume_tac) where
  /-- The sequence of stopping times approximating `τ`. -/
  seq : ℕ → Ω → WithTop ι
  /-- Each `τn` is a stopping time. -/
  isStoppingTime : ∀ n, IsStoppingTime 𝓕 (seq n)
  /-- Each `τn` has countable range. -/
  countable : ∀ n, (Set.range (seq n)).Countable
  /-- The sequence is antitone. -/
  antitone : Antitone seq
  /-- Each `τn` is greater than or equal to `τ`. -/
  le : ∀ n, τ ≤ seq n
  /-- The sequence converges to `τ` almost surely. -/
  tendsto : ∀ᵐ ω ∂μ, Tendsto (seq · ω) atTop (𝓝 (τ ω))

instance : FunLike (DiscreteApproxSequence 𝓕 τ μ) ℕ (Ω → WithTop ι) where
  coe s := s.seq
  coe_injective s t h := by cases s; cases t; congr

-- Should replace `isStoppingTime_const`
lemma isStoppingTime_const' {ι : Type*} [Preorder ι] (f : Filtration ι mΩ) (i : WithTop ι) :
    IsStoppingTime f fun _ => i := fun j => by simp only [MeasurableSet.const]

/-- A time index `ι` is said to be approximable if for any stopping time `τ` on `ι`, there exists
a discrete approximation sequence of `τ`. -/
class Approximable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace ι] [LinearOrder ι]
    [OrderTopology ι] (𝓕 : Filtration ι mΩ) (μ : Measure Ω := by volume_tac) : Prop where
  /-- For any stopping time `τ`, there exists a discrete approximation sequence of `τ`. -/
  nonempty_approxSeq : ∀ τ : Ω → WithTop ι, IsStoppingTime 𝓕 τ →
    Nonempty (DiscreteApproxSequence 𝓕 τ μ)

/-- Given a stopping time `τ` on an approximable time index, we obtain an associated discrete
approximation sequence. -/
noncomputable def IsStoppingTime.discreteApproxSequence
    (h : IsStoppingTime 𝓕 τ) (μ : Measure Ω) [Approximable 𝓕 μ] :
    DiscreteApproxSequence 𝓕 τ μ := Classical.choice (Approximable.nonempty_approxSeq τ h)

section DenseCeil

/-! ### Discretization of a stopping time along a countable dense set -/

variable [OrderBot ι] [SecondCountableTopology ι]

/-- The discretization of a random time `τ` from the right along the first `n` points of the
enumeration `denseEnum ι` of the countable dense set `denseSet ι`: the smallest of these points
which is at least `τ`, or `⊤` if there is none. -/
noncomputable def denseCeil (n : ℕ) (τ : Ω → WithTop ι) : Ω → WithTop ι :=
  fun ω ↦ (((Finset.range n).image (denseEnum ι)).filter fun u : ι ↦ τ ω ≤ (u : WithTop ι)).min

lemma le_denseCeil (n : ℕ) (ω : Ω) : τ ω ≤ denseCeil n τ ω :=
  Finset.le_min fun _ hu ↦ (Finset.mem_filter.1 hu).2

lemma denseCeil_le {n k : ℕ} (hkn : k < n) {ω : Ω} (hτ : τ ω ≤ (denseEnum ι k : WithTop ι)) :
    denseCeil n τ ω ≤ (denseEnum ι k : WithTop ι) :=
  Finset.min_le (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 hkn), hτ⟩)

lemma exists_of_denseCeil_eq_coe {n : ℕ} {ω : Ω} {u : ι}
    (h : denseCeil n τ ω = (u : WithTop ι)) :
    ∃ k < n, denseEnum ι k = u ∧ τ ω ≤ (u : WithTop ι) := by
  obtain ⟨hu, hτu⟩ := Finset.mem_filter.1 (Finset.mem_of_min h)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
  exact ⟨k, Finset.mem_range.1 hk, rfl, hτu⟩

lemma countable_range_denseCeil (n : ℕ) (τ : Ω → WithTop ι) :
    (Set.range (denseCeil n τ)).Countable := by
  refine ((Set.countable_range fun k : ℕ ↦ ((denseEnum ι k : ι) : WithTop ι)).insert ⊤).mono ?_
  rintro x ⟨ω, rfl⟩
  rcases eq_or_ne (denseCeil n τ ω) ⊤ with h | h
  · exact h ▸ Set.mem_insert _ _
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h
    obtain ⟨k, -, rfl, -⟩ := exists_of_denseCeil_eq_coe hu.symm
    exact hu ▸ Set.mem_insert_of_mem _ ⟨k, rfl⟩

/-- The discretization of a stopping time along the countable dense set is a stopping time. -/
lemma isStoppingTime_denseCeil (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    IsStoppingTime 𝓕 (denseCeil n τ) := by
  intro t
  have h_eq : {ω | denseCeil n τ ω ≤ t}
      = ⋃ k ∈ {k ∈ Finset.range n | denseEnum ι k ≤ t},
        {ω | τ ω ≤ (denseEnum ι k : WithTop ι)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
    constructor
    · intro h
      rcases eq_or_ne (denseCeil n τ ω) ⊤ with htop | htop
      · rw [htop] at h
        exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
      · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 htop
        obtain ⟨k, hk, rfl, hτu⟩ := exists_of_denseCeil_eq_coe hu.symm
        exact ⟨k, ⟨hk, WithTop.coe_le_coe.1 (hu.le.trans h)⟩, hτu⟩
    · rintro ⟨k, ⟨hk, hkt⟩, hτk⟩
      exact (denseCeil_le hk hτk).trans (WithTop.coe_le_coe.2 hkt)
  rw [h_eq]
  exact Finset.measurableSet_biUnion _ fun k hk ↦ 𝓕.mono (Finset.mem_filter.1 hk).2 _ (hτ _)

/-- The discretizations of a random time along the countable dense set decrease with `n`. -/
lemma denseCeil_anti (τ : Ω → WithTop ι) : Antitone (fun n ↦ denseCeil n τ) := fun _ _ hmn _ ↦
  Finset.min_mono (Finset.filter_subset_filter _
    (Finset.image_subset_image (Finset.range_subset_range.2 hmn)))

/-- The discretizations of a random time along the countable dense set converge to it. -/
lemma tendsto_denseCeil (τ : Ω → WithTop ι) (ω : Ω) :
    Tendsto (fun n ↦ denseCeil n τ ω) atTop (𝓝 (τ ω)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (le_denseCeil n ω),
    fun b hb ↦ ?_⟩
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hb.trans_le le_top).ne
  -- a point `d` of the dense set with `t ≤ d < b`
  obtain ⟨d, hd, htd, hdb⟩ : ∃ d ∈ denseSet ι, t ≤ d ∧ (d : WithTop ι) < b := by
    induction b using WithTop.recTopCoe with
    | top =>
      by_cases h_max : IsMax t
      · exact ⟨t, mem_denseSet_of_nhdsGT_eq_bot (by rw [h_max.Ioi_eq, nhdsWithin_empty]), le_rfl,
          WithTop.coe_lt_top t⟩
      · obtain ⟨b', hb'⟩ := not_isMax_iff.1 h_max
        obtain ⟨d, hd, htd, -⟩ := exists_mem_denseSet_Ico hb'
        exact ⟨d, hd, htd, WithTop.coe_lt_top d⟩
    | coe b' =>
      obtain ⟨d, hd, htd, hdb⟩ := exists_mem_denseSet_Ico (WithTop.coe_lt_coe.1 (ht ▸ hb))
      exact ⟨d, hd, htd, WithTop.coe_lt_coe.2 hdb⟩
  obtain ⟨k, rfl⟩ := exists_denseEnum_eq ι hd
  filter_upwards [eventually_gt_atTop k] with n hn
  exact (denseCeil_le hn (ht ▸ WithTop.coe_le_coe.2 htd)).trans_lt hdb

/-- The discretizations of a stopping time along the countable dense set form a discrete
approximation sequence. -/
noncomputable def IsStoppingTime.denseCeilApproxSequence (hτ : IsStoppingTime 𝓕 τ)
    (μ : Measure Ω) :
    DiscreteApproxSequence 𝓕 τ μ where
  seq n := denseCeil n τ
  isStoppingTime := isStoppingTime_denseCeil hτ
  countable n := countable_range_denseCeil n τ
  antitone := denseCeil_anti τ
  le n ω := le_denseCeil n ω
  tendsto := ae_of_all _ (tendsto_denseCeil τ)

/-- A second-countable time index with a least element (for example `ℕ`, `ℝ≥0` or a closed
interval of `ℝ`) is approximable: every stopping time is the limit of its discretizations along
the countable dense set `denseSet ι`. -/
instance approximable_of_secondCountableTopology : Approximable 𝓕 μ :=
  ⟨fun _ hτ ↦ ⟨hτ.denseCeilApproxSequence μ⟩⟩

end DenseCeil

section NNRealApprox

/-- The approximation sequence for a stopping time `τ` taking values in `ℝ≥0` defined by
`nnrealApproxSeq τ n ω = ⌈(τ ω) * 2^n⌉ / 2^n`. -/
noncomputable def nnrealApproxSeq (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :
    WithTop ℝ≥0 :=
  WithTop.map (fun x : ℝ≥0 ↦ ⌈x * (2 : ℝ≥0) ^ n⌉₊ / (2 : ℝ≥0) ^ n) (τ ω)

lemma nnrealApproxSeq_le_iff (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    nnrealApproxSeq τ n ω ≤ t ↔ τ ω ≤ (⌊t * (2 : ℝ≥0) ^ n⌋₊ / (2 : ℝ≥0) ^ n : ℝ≥0) := by
  unfold nnrealApproxSeq
  cases hτ : τ ω with
  | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
  | coe x =>
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    exact ⟨fun h ↦ le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_floor h)),
           fun h ↦ le_trans (Nat.cast_le.mpr (Nat.ceil_le.mpr h)) (Nat.floor_le (by positivity))⟩

lemma nnrealApproxSeq_isStoppingTime (𝓕 : Filtration ℝ≥0 mΩ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    IsStoppingTime 𝓕 (nnrealApproxSeq τ n) := by
  intro t
  have h2 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  set s := ((⌊t * (2 : ℝ≥0) ^ n⌋₊ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
  suffices MeasurableSet[𝓕 t] {ω | τ ω ≤ s} by
    convert this using 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact nnrealApproxSeq_le_iff τ n ω t
  exact 𝓕.mono' (div_le_of_le_mul₀ h2.le (by positivity) (Nat.floor_le (by positivity))) _ (hτ s)

lemma nnrealApproxSeq_countable (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    (Set.range (nnrealApproxSeq τ n)).Countable := by
  apply (Set.countable_range
    (fun k : ℕ ↦ ((k : ℝ≥0) / (2 : ℝ≥0) ^ n : WithTop ℝ≥0)) |>.insert ⊤).mono
  rintro _ ⟨ω, rfl⟩
  simp only [nnrealApproxSeq]
  cases hτ : τ ω with
  | top => simp [Set.mem_insert_iff]
  | coe x =>
    simp only [WithTop.map_coe, Set.mem_insert_iff, WithTop.coe_ne_top, false_or]
    exact ⟨⌈x * 2 ^ n⌉₊, rfl⟩

lemma nnrealApproxSeq_antitone (τ : Ω → WithTop ℝ≥0) :
    Antitone (nnrealApproxSeq τ) := by
  intro m n hmn ω
  simp only [nnrealApproxSeq]
  cases hτ : τ ω with
  | top => simp
  | coe x =>
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    erw [div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (⌈x * 2 ^ n⌉₊ : ℕ) ≤ ⌈x * 2 ^ m⌉₊ * 2 ^ (n - m) := by
      rw [Nat.ceil_le]
      calc x * (2 : ℝ≥0) ^ n = x * (2 : ℝ≥0) ^ m * (2 : ℝ≥0) ^ (n - m) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
        _ ≤ (⌈x * 2 ^ m⌉₊ : ℝ≥0) * (2 : ℝ≥0) ^ (n - m) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
        _ = ((⌈x * 2 ^ m⌉₊ * 2 ^ (n - m) : ℕ) : ℝ≥0) := by push_cast; ring
    calc (⌈x * 2 ^ n⌉₊ : ℝ≥0) * 2 ^ m
        ≤ ((⌈x * 2 ^ m⌉₊ * 2 ^ (n - m) : ℕ) : ℝ≥0) * 2 ^ m :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr key) (by positivity)
      _ = (⌈x * 2 ^ m⌉₊ : ℝ≥0) * ((2 : ℝ≥0) ^ (n - m) * 2 ^ m) := by
          push_cast; ring
      _ = (⌈x * 2 ^ m⌉₊ : ℝ≥0) * 2 ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hmn]

lemma nnrealApproxSeq_le (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    τ ≤ nnrealApproxSeq τ n := by
  intro ω
  simp only [nnrealApproxSeq]
  cases hτ : τ ω with
  | top => simp
  | coe x =>
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)]
    exact Nat.le_ceil _

lemma nnrealApproxSeq_tendsto (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Tendsto (nnrealApproxSeq τ · ω) atTop (𝓝 (τ ω)) := by
  simp only [nnrealApproxSeq]
  cases hτ : τ ω with
  | top => simp
  | coe x =>
    simp only [WithTop.map_coe]
    apply (WithTop.continuous_coe.tendsto x).comp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    · conv_rhs => rw [← add_zero x]
      exact tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
          (by norm_num : (1 : ℝ≥0) < 2))).congr (fun n => (one_mul _).symm))
    · intro n
      rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)]
      exact Nat.le_ceil _
    · intro n
      calc (⌈x * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n
          ≤ (x * 2 ^ n + 1) / 2 ^ n :=
            div_le_div_of_nonneg_right (Nat.ceil_lt_add_one <| by positivity).le (by positivity)
        _ = x + 1 / 2 ^ n := by
            rw [add_div, mul_div_cancel_of_imp]
            exact fun h ↦ absurd h (by positivity)

/-- The dyadic discretizations `⌈τ 2ⁿ⌉ / 2ⁿ` of a stopping time with values in `ℝ≥0` form a
discrete approximation sequence. -/
noncomputable def _root_.MeasureTheory.IsStoppingTime.nnrealApproxSequence
    {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (μ : Measure Ω) :
    DiscreteApproxSequence 𝓕 τ μ :=
  ⟨nnrealApproxSeq τ, nnrealApproxSeq_isStoppingTime 𝓕 hτ, nnrealApproxSeq_countable τ,
    nnrealApproxSeq_antitone τ, nnrealApproxSeq_le τ, ae_of_all _ <| nnrealApproxSeq_tendsto τ⟩

end NNRealApprox

/-- The constant discrete approximation sequence. -/
def discreteApproxSequence_const (𝓕 : Filtration ι mΩ) (i : WithTop ι) :
    DiscreteApproxSequence 𝓕 (Function.const _ i) μ where
  seq := fun _ ↦ fun _ ↦ i
  isStoppingTime := fun n ↦ isStoppingTime_const' 𝓕 i
  countable := fun n ↦ by
    by_cases h : Nonempty Ω
    · simp
    · rw [not_nonempty_iff] at h
      rw [Set.range_eq_empty]
      exact Set.countable_empty
  antitone := antitone_const
  le := fun n ω ↦ le_rfl
  tendsto := by simp

lemma tendsto_stoppedValue_discreteApproxSequence [Nonempty ι] [TopologicalSpace E]
    (τn : DiscreteApproxSequence 𝓕 τ μ) (hX : ∀ ω, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue X (τn.seq n) ω) atTop (𝓝 (stoppedValue X τ ω)) := by
  filter_upwards [τn.tendsto] with ω hω
  simp only [stoppedValue]
  by_cases hτ : τ ω = ⊤
  · have (n : ℕ) : τn.seq n ω = ⊤ := by simpa [hτ] using τn.le n ω
    simp [hτ, this, tendsto_const_nhds]
  · have : Tendsto (WithTop.untopA ∘ fun x ↦ τn.seq x ω) atTop (𝓝[≥] (τ ω).untopA) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ((WithTop.untopA ∘ fun x ↦
        τn.seq x ω)) ((WithTop.tendsto_untopA hτ).comp hω) ?_
      have : {n : ℕ | τn.seq n ω ≠ ⊤} ∈ atTop := by
        simp only [ne_eq, mem_atTop_sets, Set.mem_ofPred_eq]
        by_contra!
        have : Tendsto (fun x ↦ τn.seq x ω) atTop (𝓝 ⊤) := by
          simp only [tendsto_atTop_nhds]
          intro _ _ _
          obtain ⟨N, hN⟩ := this 0
          refine ⟨N, fun n hn => ?_⟩
          obtain ⟨M, hM⟩ := this n
          have : τn.seq n ω = ⊤ := by simpa [hM.2] using (τn.antitone hM.1 ω)
          grind
        exact hτ (tendsto_nhds_unique hω this)
      filter_upwards [this] with n hn
      simpa using WithTop.untopA_mono hn (τn.le n ω)
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hX ω (τ ω).untopA)).tendsto.comp this

/-- For `τ` a time bounded by `i` and `τn` a discrete approximation sequence of `τ`,
`discreteApproxSequence_of` is the discrete approximation sequence of `τ` defined by `τn ∧ i`. -/
def discreteApproxSequence_of {i : ι}
    (𝓕 : Filtration ι mΩ) (hτ : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) :
    DiscreteApproxSequence 𝓕 τ μ where
  seq := fun m ↦ min (τn m) (Function.const _ i)
  isStoppingTime := fun m ↦ (τn.isStoppingTime m).min (isStoppingTime_const _ _)
  countable := fun m ↦ by
    have : Set.range ((τn m) ⊓ (Function.const _ i))
      ⊆ Set.range (τn m) ∪ {(i : WithTop ι)} := fun _ ↦ by simp; grind
    · refine Set.Countable.mono (this) ?_
      rw [Set.union_singleton, Set.countable_insert]
      exact τn.countable m
  antitone := τn.antitone.inf antitone_const
  le := fun m ↦ le_inf (τn.le m) <| fun ω ↦ hτ ω
  tendsto := by
    filter_upwards [τn.tendsto] with ω hω
    convert hω.min (tendsto_const_nhds (x := (i : WithTop ι)))
    · rfl
    exact (min_eq_left (hτ ω)).symm

lemma discreteApproxSequence_of_le {i : ι}
    (hτ : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) (m : ℕ) (ω : Ω) :
    discreteApproxSequence_of 𝓕 hτ τn m ω ≤ i :=
  min_le_right _ _

/-- The minimum of two discrete approximation sequences is a discrete approximation sequence of the
minimum of the two stopping times. -/
def DiscreteApproxSequence.inf
    (τn : DiscreteApproxSequence 𝓕 τ μ) (σn : DiscreteApproxSequence 𝓕 σ μ) :
    DiscreteApproxSequence 𝓕 (τ ⊓ σ) μ where
  seq := fun m ↦ min (τn m) (σn m)
  isStoppingTime := fun m ↦ (τn.isStoppingTime m).min (σn.isStoppingTime m)
  countable := fun m ↦ by
    refine ((τn.countable m).union (σn.countable m)).mono <| fun i ↦ ?_
    simp only [Set.mem_range, Pi.inf_apply, Set.mem_union, forall_exists_index, min_eq_iff]
    rintro ω (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact Or.inl ⟨ω, rfl⟩
    · exact Or.inr ⟨ω, rfl⟩
  antitone := τn.antitone.inf σn.antitone
  le := fun m ↦ inf_le_inf (τn.le m) (σn.le m)
  tendsto := by
    filter_upwards [τn.tendsto, σn.tendsto] with ω hωτ hωσ using hωτ.min hωσ

/-- The minimum of two discrete approximation sequence of the same stopping time. -/
def DiscreteApproxSequence.inf'
    (τn : DiscreteApproxSequence 𝓕 τ μ) (τn' : DiscreteApproxSequence 𝓕 τ μ) :
    DiscreteApproxSequence 𝓕 τ μ where
  seq := fun m ↦ min (τn m) (τn' m)
  isStoppingTime := fun m ↦ (τn.isStoppingTime m).min (τn'.isStoppingTime m)
  countable := fun m ↦ by
    refine ((τn.countable m).union (τn'.countable m)).mono <| fun i ↦ ?_
    simp only [Set.mem_range, Pi.inf_apply, Set.mem_union, forall_exists_index, min_eq_iff]
    rintro ω (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact Or.inl ⟨ω, rfl⟩
    · exact Or.inr ⟨ω, rfl⟩
  antitone := τn.antitone.inf τn'.antitone
  le := fun m ↦ le_inf (τn.le m) (τn'.le m)
  tendsto := by
    filter_upwards [τn.tendsto, τn'.tendsto] with ω hωτ hωσ using min_self (a := τ ω) ▸ hωτ.min hωσ

@[simp] lemma DiscreteApproxSequence.inf'_eq
    (τn : DiscreteApproxSequence 𝓕 τ μ) (τn' : DiscreteApproxSequence 𝓕 τ μ) (n : ℕ) :
    τn.inf' τn' n = min (τn n) (τn' n) :=
  rfl

@[simp] lemma DiscreteApproxSequence.inf'_apply
    (τn : DiscreteApproxSequence 𝓕 τ μ) (τn' : DiscreteApproxSequence 𝓕 τ μ) (n : ℕ) (ω : Ω) :
    τn.inf' τn' n ω = min (τn n ω) (τn' n ω) :=
  rfl

instance : LE (DiscreteApproxSequence 𝓕 τ μ) :=
  ⟨fun τn σn ↦ ∀ n, τn n ≤ σn n⟩

instance : PartialOrder (DiscreteApproxSequence 𝓕 τ μ) where
  le_refl := fun τn n ↦ le_rfl
  le_trans := fun τn σn ρn h₁ h₂ n ↦ (h₁ n).trans (h₂ n)
  le_antisymm := fun τn σn h₁ h₂ ↦ by
    ext n ω; exact le_antisymm (h₁ n ω) (h₂ n ω)

instance : SemilatticeInf (DiscreteApproxSequence 𝓕 τ μ) where
  inf := DiscreteApproxSequence.inf'
  inf_le_left := fun a₁ a₂ n ω ↦ by simp
  inf_le_right := fun a₁ a₂ n ω ↦ by simp
  le_inf := fun a₁ a₂ a₃ h₁ h₂ n ω ↦ by aesop

lemma DiscreteApproxSequence.discreteApproxSequence_of_le_inf_le_of_left {i : ι}
    (τn : DiscreteApproxSequence 𝓕 τ μ) (σn : DiscreteApproxSequence 𝓕 σ μ)
    (hτ : ∀ ω, τ ω ≤ i) (m : ℕ) (ω : Ω) :
    (discreteApproxSequence_of 𝓕 hτ τn).inf σn m ω ≤ i :=
  (min_le_left _ _).trans <| discreteApproxSequence_of_le hτ τn m ω

variable [Nonempty ι] [OrderBot ι] [FirstCountableTopology ι] [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma uniformIntegrable_stoppedValue_discreteApproxSequence_of_le
    (h : Martingale X 𝓕 μ) (τn : DiscreteApproxSequence 𝓕 τ μ) (hτn_le : ∀ n ω, τn n ω ≤ i) :
    UniformIntegrable (fun m ↦ stoppedValue X (τn m)) 1 μ :=
  h.uniformIntegrable_stoppedValue_of_countable_range _
    (τn.isStoppingTime) (fun n ω ↦ hτn_le n ω) (τn.countable)

lemma uniformIntegrable_stoppedValue_discreteApproxSequence
    (h : Martingale X 𝓕 μ) (hτ_le : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) :
    UniformIntegrable (fun m ↦ stoppedValue X (discreteApproxSequence_of 𝓕 hτ_le τn m)) 1 μ :=
  uniformIntegrable_stoppedValue_discreteApproxSequence_of_le h _
    (discreteApproxSequence_of_le hτ_le τn)

lemma integrable_stoppedValue_of_discreteApproxSequence
    (h : Martingale X 𝓕 μ) (hτ_le : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) (m : ℕ) :
    Integrable (stoppedValue X (discreteApproxSequence_of 𝓕 hτ_le τn m)) μ :=
  ((uniformIntegrable_stoppedValue_discreteApproxSequence h hτ_le τn).memLp one_ne_zero
    m).integrable le_rfl

lemma aestronglyMeasurable_stoppedValue_of_discreteApproxSequence
    (h : Martingale X 𝓕 μ) (hRC : ∀ ω, IsRightContinuous (X · ω))
    (hτ_le : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) :
    AEStronglyMeasurable (stoppedValue X τ) μ :=
  aestronglyMeasurable_of_tendsto_ae _
    (fun m ↦ (integrable_stoppedValue_of_discreteApproxSequence h hτ_le τn m).1)
    (tendsto_stoppedValue_discreteApproxSequence (discreteApproxSequence_of 𝓕 hτ_le τn) hRC)

lemma stoppedValue_ae_eq_condExp_discreteApproxSequence_of
    (h : Martingale X 𝓕 μ) (hτ_le : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) (m : ℕ) :
    stoppedValue X (discreteApproxSequence_of 𝓕 hτ_le τn m)
    =ᵐ[μ] μ[X i|((discreteApproxSequence_of 𝓕 hτ_le τn).isStoppingTime m).measurableSpace] :=
  h.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (DiscreteApproxSequence.isStoppingTime _ m)
      (fun ω ↦ discreteApproxSequence_of_le hτ_le τn m ω) (DiscreteApproxSequence.countable _ m)

lemma tendsto_eLpNorm_stoppedValue_of_discreteApproxSequence
    (h : Martingale X 𝓕 μ) (hRC : ∀ ω, IsRightContinuous (X · ω))
    (hτ_le : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) :
    Tendsto (fun i ↦
      eLpNorm (stoppedValue X (discreteApproxSequence_of 𝓕 hτ_le τn i) - stoppedValue X τ) 1 μ)
      atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun m ↦ (integrable_stoppedValue_of_discreteApproxSequence h hτ_le τn m).1)
    ((uniformIntegrable_stoppedValue_discreteApproxSequence h hτ_le
    τn).memLp_of_tendstoInMeasure (tendstoInMeasure_of_tendsto_ae
      (fun m ↦ (integrable_stoppedValue_of_discreteApproxSequence h hτ_le τn m).1)
      (tendsto_stoppedValue_discreteApproxSequence _ hRC)) one_ne_zero)
    (uniformIntegrable_stoppedValue_discreteApproxSequence h hτ_le τn).unifIntegrable
    (tendstoInMeasure_of_tendsto_ae
      (fun m ↦ (integrable_stoppedValue_of_discreteApproxSequence h hτ_le τn m).1) <|
      tendsto_stoppedValue_discreteApproxSequence _ hRC)

lemma integrable_stoppedValue_of_discreteApproxSequence'
    (h : Martingale X 𝓕 μ) (hRC : ∀ ω, IsRightContinuous (X · ω))
    (hτ_le : ∀ ω, τ ω ≤ i) (τn : DiscreteApproxSequence 𝓕 τ μ) :
    Integrable (stoppedValue X τ) μ :=
  let τn' := discreteApproxSequence_of 𝓕 hτ_le τn
  UniformIntegrable.integrable_of_tendstoInMeasure
    (h.uniformIntegrable_stoppedValue_of_countable_range τn' τn'.isStoppingTime
      (discreteApproxSequence_of_le hτ_le τn) τn'.countable)
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
      tendsto_eLpNorm_stoppedValue_of_discreteApproxSequence h hRC hτ_le τn)

lemma tendsto_eLpNorm_stoppedValue_of_discreteApproxSequence_of_le
    (h : Martingale X 𝓕 μ) (hRC : ∀ ω, IsRightContinuous (X · ω))
    (τn : DiscreteApproxSequence 𝓕 τ μ) (hτn_le : ∀ n ω, τn n ω ≤ i) :
    Tendsto (fun i ↦ eLpNorm (stoppedValue X (τn i) - stoppedValue X τ) 1 μ) atTop (𝓝 0) := by
  have hτ_le : ∀ ω, τ ω ≤ i := fun ω ↦ (τn.le 0 ω).trans (hτn_le 0 ω)
  refine tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun m ↦ (((uniformIntegrable_stoppedValue_discreteApproxSequence_of_le
      h τn hτn_le).memLp one_ne_zero m).integrable le_rfl).1) ?_
    (h.uniformIntegrable_stoppedValue_of_countable_range τn τn.isStoppingTime
      hτn_le τn.countable).unifIntegrable
    (tendstoInMeasure_of_tendsto_ae
      (fun m ↦ (((uniformIntegrable_stoppedValue_discreteApproxSequence_of_le
      h τn hτn_le).memLp one_ne_zero m).integrable le_rfl).1) <|
      tendsto_stoppedValue_discreteApproxSequence _ hRC)
  rw [memLp_one_iff_integrable]
  exact integrable_stoppedValue_of_discreteApproxSequence' h hRC hτ_le τn

end MeasureTheory
