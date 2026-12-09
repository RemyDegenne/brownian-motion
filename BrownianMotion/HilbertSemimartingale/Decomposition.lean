/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.HilbertSemimartingale.Domination
public import BrownianMotion.HilbertSemimartingale.StoppedValue
public import BrownianMotion.Semimartingale.Stability
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert-valued quasimartingales are semimartingales

Let `X` be a càdlàg quasimartingale with values in a separable Hilbert space `H` and `T` a
time. The drifts `c i` of the real processes `⟪b i, X^T⟫`, for a Hilbert basis `b`, are dominated
in `ℓ²` by a single predictable increasing process `B` (`ae_norm_sum_le_of_dominated`), so that
`A t = ∑ i, c i t • b i` defines an `H`-valued process with finite variation
(`exists_of_ae_norm_sum_le`). Then `X^T - X ⊥ - A` is a local martingale: its coordinates are local
martingales, and, stopped at `ρ`, the first time at which `‖X^T - X_⊥‖` reaches `n` or `B` stops
having an integrable supremum, it is dominated by `n + ‖X_{ρ ∧ T}‖ + ‖X_⊥‖ + B^ρ`, which is
integrable (`IsQuasimartingale.integrable_stoppedValue`, `martingale_of_forall_inner`,
`IsLocalMartingale.martingale_of_norm_le`). Hence `X` is a semimartingale.

## Main statements

* `ae_norm_sum_le_of_dominated`: the drifts of the coordinates are dominated in `ℓ²`.
* `exists_of_ae_norm_sum_le`: an `H`-valued process with finite variation from coordinates
  dominated in `ℓ²`.
* `IsLocalMartingale.martingale_of_norm_le`: a local martingale dominated on each interval
  `Iic t` by an integrable random variable is a martingale.
* `martingale_of_forall_inner`: an integrable adapted `H`-valued process whose coordinates in a
  countable Hilbert basis are martingales is a martingale.
* `isSemimartingale_of_forall_min`: a process all of whose stoppings at deterministic times are
  semimartingales is a semimartingale.
* `IsQuasimartingale.isSemimartingale`: a càdlàg quasimartingale with values in a separable Hilbert
  space is a semimartingale.
* `IsQuasimartingale.hasLocallyIntegrableSup`, `IsQuasimartingale.isSpecialSemimartingale`: it is a
  special semimartingale.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §10.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A finite sum of compensators is a compensator of the sum. -/
lemma IsCompensator.finsetSum {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (s : Finset κ) {A C : κ → ι → Ω → E} (h : ∀ i ∈ s, IsCompensator (A i) (C i) 𝓕 P) :
    IsCompensator (∑ i ∈ s, A i) (∑ i ∈ s, C i) 𝓕 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isLocalMartingale_zero.isCompensator_zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (h k (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

omit [CompleteSpace H] in
lemma _root_.Orthonormal.norm_sum_smul_sq {κ : Type*} {b : κ → H} (hb : Orthonormal ℝ b)
    (s : Finset κ) (a : κ → ℝ) :
    ‖∑ i ∈ s, a i • b i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hb.inner_sum]
  simp [sq]

variable [TopologicalSpace.SeparableSpace H]

omit [CompleteSpace H] in
/-- **The drifts of the coordinates are dominated in `ℓ²`**: if the increments of the compensators
of the real processes `⟪h, X^T⟫`, for `‖h‖ ≤ 1`, are dominated by those of `B`, then for an
orthonormal family `b` and compensators `c i` of the coordinates `⟪b i, X^T⟫`, almost surely
`‖∑_{i ∈ J} (c i t - c i s) • b i‖ ≤ B t - B s` for all finite `J` and `s ≤ t`. -/
theorem ae_norm_sum_le_of_dominated {X : ι → Ω → H} {T : ι} {κ : Type*} [Countable κ]
    {b : κ → H} (hb : Orthonormal ℝ b) {B : ι → Ω → ℝ} (hB_mono : ∀ ω, Monotone (B · ω))
    (hdom : ∀ φ : H →L[ℝ] ℝ, ‖φ‖ ≤ 1 → ∀ C, IsCompensator (fun t ω ↦ φ (X (min t T) ω)) C 𝓕 P →
      ∀ᵐ ω ∂P, ∀ s t, s ≤ t → |C t ω - C s ω| ≤ B t ω - B s ω)
    {c : κ → ι → Ω → ℝ} (hc : ∀ i, IsCompensator (fun t ω ↦ ⟪b i, X (min t T) ω⟫) (c i) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ J : Finset κ, ∀ s t, s ≤ t →
      ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω := by
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Metric.closedBall (0 : H) 1)
      ).exists_countable_dense_subset
  have : Countable D := hD_count.to_subtype
  -- the domination for the directions `∑ i ∈ J, ⟪b i, h⟫ • b i`, with `h ∈ D`
  have h_each (J : Finset κ) (h : D) : ∀ᵐ ω ∂P, ∀ s t, s ≤ t →
      |∑ i ∈ J, ⟪b i, (h : H)⟫ * (c i t ω - c i s ω)| ≤ B t ω - B s ω := by
    set v : H := ∑ i ∈ J, ⟪b i, (h : H)⟫ • b i
    have hv : ‖v‖ ≤ 1 := by
      have h1 : ‖v‖ ^ 2 ≤ ‖(h : H)‖ ^ 2 := by
        rw [hb.norm_sum_smul_sq]
        simpa [Real.norm_eq_abs, sq_abs] using hb.sum_inner_products_le (x := (h : H)) (s := J)
      have h2 : ‖(h : H)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hD_sub h.prop)
      nlinarith [norm_nonneg v, norm_nonneg (h : H)]
    have hφ : ‖innerSL ℝ v‖ ≤ 1 := by rwa [innerSL_apply_norm]
    have hC : IsCompensator (fun t ω ↦ innerSL ℝ v (X (min t T) ω))
        (∑ i ∈ J, ⟪b i, (h : H)⟫ • c i) 𝓕 P := by
      convert IsCompensator.finsetSum J fun i _ ↦ (hc i).const_smul ⟪b i, (h : H)⟫ using 1
      ext t ω
      simp only [innerSL_apply_apply, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_inner,
        real_inner_smul_left]
    filter_upwards [hdom _ hφ _ hC] with ω hω s t hst
    convert hω s t hst using 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, mul_sub]
  have h_all : ∀ᵐ ω ∂P, ∀ (J : Finset κ) (h : D), ∀ s t, s ≤ t →
      |∑ i ∈ J, ⟪b i, (h : H)⟫ * (c i t ω - c i s ω)| ≤ B t ω - B s ω := by
    rw [ae_all_iff]
    intro J
    rw [ae_all_iff]
    exact h_each J
  filter_upwards [h_all] with ω hω J s t hst
  set x := ∑ i ∈ J, (c i t ω - c i s ω) • b i
  have hβ : 0 ≤ B t ω - B s ω := sub_nonneg.2 (hB_mono ω hst)
  -- `⟪x, y⟫ ≤ B t - B s` on the closed unit ball, by density
  have h_inner (y : H) (hy : y ∈ Metric.closedBall (0 : H) 1) : ⟪x, y⟫ ≤ B t ω - B s ω := by
    have h_closed : IsClosed {y : H | ⟪x, y⟫ ≤ B t ω - B s ω} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal (fun y hyD ↦ ?_) h_closed (hD_dense hy)
    have h1 := hω J ⟨y, hyD⟩ s t hst
    change ⟪x, y⟫ ≤ B t ω - B s ω
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
    simp only [x, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, mul_comm]
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, norm_zero]
    exact hβ
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h1 := h_inner (‖x‖⁻¹ • x) (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'])
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by
      field_simp
    linarith

omit [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- **An `H`-valued process with finite variation from coordinates dominated in `ℓ²`**: if the
increments of adapted real processes `c i`, vanishing at `⊥`, are almost surely dominated in `ℓ²` by
those of an increasing right-continuous process `B` vanishing at `⊥`, then there is an adapted
`H`-valued process `A` with finite variation, vanishing at `⊥` and bounded by `B`, whose
coordinates in the Hilbert basis `b` are almost surely the `c i`. -/
theorem exists_of_ae_norm_sum_le [𝓕.IsComplete P] {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℝ H) {c : κ → ι → Ω → ℝ} {B : ι → Ω → ℝ}
    (hc : ∀ i, StronglyAdapted 𝓕 (c i)) (hc_bot : ∀ i, c i ⊥ = 0)
    (hB_mono : ∀ ω, Monotone (B · ω)) (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_bot : B ⊥ = 0)
    (h : ∀ᵐ ω ∂P, ∀ J : Finset κ, ∀ s t, s ≤ t →
      ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω) :
    ∃ A : ι → Ω → H, StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧ A ⊥ = 0 ∧
      (∀ t ω, ‖A t ω‖ ≤ B t ω) ∧ ∀ᵐ ω ∂P, ∀ t i, ⟪b i, A t ω⟫ = c i t ω := by
  classical
  set Ω₀ : Set Ω := {ω | ∀ J : Finset κ, ∀ s t, s ≤ t →
    ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω}
  have hB_bot' (ω : Ω) : B ⊥ ω = 0 := by simp [hB_bot]
  have hc_bot' (i : κ) (ω : Ω) : c i ⊥ ω = 0 := by simp [hc_bot]
  have hB_nonneg (t : ι) (ω : Ω) : 0 ≤ B t ω := by
    have h0 : B ⊥ ω ≤ B t ω := hB_mono ω bot_le
    rwa [hB_bot'] at h0
  -- on `Ω₀`, the coordinates are square summable
  have h_mem (ω : Ω) (hω : ω ∈ Ω₀) (t : ι) : Memℓp (fun i ↦ c i t ω) 2 := by
    refine memℓp_gen (summable_of_sum_le (c := (B t ω) ^ 2) (fun i ↦ by positivity) fun J ↦ ?_)
    have h1 := hω J ⊥ t bot_le
    simp only [hc_bot', sub_zero, hB_bot'] at h1
    have h2 := b.orthonormal.norm_sum_smul_sq J (fun i ↦ c i t ω)
    have h3 : ∑ i ∈ J, (c i t ω) ^ 2 ≤ (B t ω) ^ 2 := by
      rw [← h2]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [Real.rpow_two, sq_abs] using h3
  set A : ι → Ω → H := fun t ω ↦
    if hω : ω ∈ Ω₀ then b.repr.symm ⟨fun i ↦ c i t ω, h_mem ω hω t⟩ else 0
  have hA_sum (ω : Ω) (hω : ω ∈ Ω₀) (t : ι) : HasSum (fun i ↦ c i t ω • b i) (A t ω) := by
    simp only [A, dite_eq_left hω]
    exact b.hasSum_repr_symm _
  have hA_off (ω : Ω) (hω : ω ∉ Ω₀) (t : ι) : A t ω = 0 := by simp only [A, dite_eq_right hω]
  have hA_coord (ω : Ω) (hω : ω ∈ Ω₀) (t : ι) (i : κ) : ⟪b i, A t ω⟫ = c i t ω := by
    simp only [A, dite_eq_left hω]
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  -- an exhausting sequence of finite sets of indices
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → Finset κ, Tendsto J atTop atTop := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · exact ⟨fun _ ↦ ∅, tendsto_atTop_finset_of_monotone monotone_const fun x ↦ isEmptyElim x⟩
    · obtain ⟨e, he⟩ := exists_surjective_nat κ
      refine ⟨fun n ↦ (Finset.range n).image e, tendsto_atTop_finset_of_monotone
        (fun m n hmn ↦ Finset.image_subset_image (Finset.range_mono hmn)) fun x ↦ ?_⟩
      obtain ⟨m, rfl⟩ := he x
      exact ⟨m + 1, Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_succ_self m))⟩
  have hA_lip (ω : Ω) (hω : ω ∈ Ω₀) {s t : ι} (hst : s ≤ t) :
      ‖A t ω - A s ω‖ ≤ B t ω - B s ω := by
    have hsum : HasSum (fun i ↦ (c i t ω - c i s ω) • b i) (A t ω - A s ω) := by
      simpa [sub_smul] using (hA_sum ω hω t).sub (hA_sum ω hω s)
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp (hsum.comp hJ))
      fun n ↦ hω (J n) s t hst
  have hA_bot (ω : Ω) : A ⊥ ω = 0 := by
    by_cases hω : ω ∈ Ω₀
    · have h0 := hA_sum ω hω ⊥
      simp only [hc_bot', zero_smul] at h0
      exact h0.unique hasSum_zero
    · exact hA_off ω hω ⊥
  have hA_le (t : ι) (ω : Ω) : ‖A t ω‖ ≤ B t ω := by
    by_cases hω : ω ∈ Ω₀
    · have := hA_lip ω hω (bot_le : ⊥ ≤ t)
      rwa [hA_bot, sub_zero, hB_bot', sub_zero] at this
    · rw [hA_off ω hω, norm_zero]
      exact hB_nonneg t ω
  refine ⟨A, fun t ↦ ?_, ⟨fun ω t ↦ ?_, fun ω ↦ ?_⟩, funext hA_bot, hA_le, ?_⟩
  · -- adaptedness, as a limit of finite sums
    have hΩ₀ : MeasurableSet[𝓕 t] Ω₀ := Filtration.IsComplete.measurableSet_of_ae h t
    refine stronglyMeasurable_of_tendsto atTop (f := fun n ↦ Ω₀.indicator
      (fun ω ↦ ∑ i ∈ J n, c i t ω • b i)) (fun n ↦ (Finset.stronglyMeasurable_fun_sum _
        fun i _ ↦ (hc i t).smul_const (b i)).indicator hΩ₀) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ Ω₀
    · simp only [Set.indicator_of_mem hω]
      exact (hA_sum ω hω t).comp hJ
    · simp only [Set.indicator_of_notMem hω, hA_off ω hω]
      exact tendsto_const_nhds
  · -- right-continuity
    by_cases hω : ω ∈ Ω₀
    · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun u ↦ B u ω - B t ω)
        (Eventually.of_forall fun u ↦ norm_nonneg _) ?_ ?_)
      · filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
        exact hA_lip ω hω hu.le
      · have h_lim := ((hB_rc ω t).tendsto).sub_const (B t ω)
        rwa [sub_self] at h_lim
    · have : (A · ω) = fun _ ↦ 0 := funext fun u ↦ hA_off ω hω u
      rw [this]
      exact continuousWithinAt_const
  · -- locally bounded variation
    by_cases hω : ω ∈ Ω₀
    · intro a c' ha hc'
      have h_B : eVariationOn (B · ω) (Set.univ ∩ Set.Icc a c') = ENNReal.ofReal (B c' ω - B a ω) :=
        ((hB_mono ω).monotoneOn _).eVariationOn_eq ha hc'
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (B c' ω - B a ω)) ENNReal.ofReal_ne_top
        (h_B ▸ eVariationOn_le_of_edist_le (g := (B · ω)) fun x _ y _ hxy ↦ ?_)
      rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (hB_mono ω hxy)), norm_sub_rev]
      exact ENNReal.ofReal_le_ofReal (hA_lip ω hω hxy)
    · have : (A · ω) = fun _ ↦ 0 := funext fun u ↦ hA_off ω hω u
      rw [this]
      exact (boundedVariationOn_const _ Set.univ).locallyBoundedVariationOn
  · filter_upwards [h] with ω hω t i using hA_coord ω hω t i

section Martingale

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [TopologicalSpace.SeparableSpace H]
  [CompleteSpace H] in
/-- **A dominated local martingale is a martingale**: an adapted local martingale whose norm is
bounded on each interval `Iic t` by an integrable random variable is a martingale. -/
lemma IsLocalMartingale.martingale_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M : ι → Ω → E} (hM : IsLocalMartingale M 𝓕 P)
    (hM_adapted : StronglyAdapted 𝓕 M)
    (hG : ∀ t, ∃ G : Ω → ℝ, Integrable G P ∧ ∀ s ≤ t, ∀ ω, ‖M s ω‖ ≤ G ω) :
    Martingale M 𝓕 P := by
  obtain ⟨τ, hτ, hτM⟩ := hM
  simp_rw [stoppedProcess_indicator_eq_stopIndicator] at hτM
  refine ⟨hM_adapted, fun s t hst ↦ ?_⟩
  obtain ⟨G, hG_int, hG⟩ := hG t
  have hM_int (u : ι) (hu : u ≤ t) : Integrable (M u) P :=
    hG_int.mono' ((hM_adapted u).mono (𝓕.le u)).aestronglyMeasurable
      (ae_of_all _ (hG u hu))
  have hG_nonneg (ω : Ω) : 0 ≤ G ω := (norm_nonneg _).trans (hG t le_rfl ω)
  -- the set integrals of `M s` and `M t` over `S ∈ 𝓕 s` agree, by dominated convergence
  have h_lim (S : Set Ω) (u : ι) (hu : u ≤ t) :
      Tendsto (fun n ↦ ∫ ω in S, MeasureTheory.stopIndicator (τ n) M u ω ∂P) atTop
        (𝓝 (∫ ω in S, M u ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence G
      (fun n ↦ (((hτM n).1.stronglyAdapted u).mono (𝓕.le u)).aestronglyMeasurable)
      hG_int.integrableOn (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_restrict_of_ae ?_)
    · rw [stopIndicator_apply]
      split_ifs
      · refine hG _ (le_trans ?_ hu) ω
        rcases le_total (u : WithTop ι) (τ n ω) with h | h
        · rw [min_eq_left h, WithTop.untopA_coe]
        · rw [min_eq_right h]
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
          rw [← hr, WithTop.untopA_coe]
          exact WithTop.coe_le_coe.1 (hr ▸ h)
      · rw [norm_zero]
        exact hG_nonneg ω
    · filter_upwards [hτ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(WithTop.tendsto_nhds_top_iff _).1 hω u] with n hn
      rw [stopIndicator_apply_of_lt hn]
  have h_eq (S : Set Ω) (hS : MeasurableSet[𝓕 s] S) :
      ∫ ω in S, M s ω ∂P = ∫ ω in S, M t ω ∂P :=
    tendsto_nhds_unique ((h_lim S s hst).congr fun n ↦ (hτM n).1.setIntegral_eq hst hS)
      (h_lim S t le_rfl)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hM_int t le_rfl)
    (fun S _ _ ↦ (hM_int s hst).integrableOn) (fun S hS _ ↦ h_eq S hS)
    ((hM_adapted s).aestronglyMeasurable)).symm

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] [TopologicalSpace.SeparableSpace H] in
/-- An integrable adapted process with values in a Hilbert space whose coordinates in a countable
Hilbert basis are martingales is a martingale. -/
lemma martingale_of_forall_inner {κ : Type*} [Countable κ] (b : HilbertBasis κ ℝ H)
    {M : ι → Ω → H} (hM : StronglyAdapted 𝓕 M) (hM_int : ∀ t, Integrable (M t) P)
    (h : ∀ i, Martingale (fun t ω ↦ ⟪b i, M t ω⟫) 𝓕 P) :
    Martingale M 𝓕 P := by
  refine ⟨hM, fun s t hst ↦ ?_⟩
  have h_coord (i : κ) : (fun ω ↦ ⟪b i, P[M t | 𝓕 s] ω⟫) =ᵐ[P] fun ω ↦ ⟪b i, M s ω⟫ :=
    ((innerSL ℝ (b i)).comp_condExp_comm (hM_int t)).trans ((h i).2 s t hst)
  have h_all : ∀ᵐ ω ∂P, ∀ i, ⟪b i, P[M t | 𝓕 s] ω⟫ = ⟪b i, M s ω⟫ := ae_all_iff.2 h_coord
  filter_upwards [h_all] with ω hω
  refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact hω i

end Martingale

omit [CompleteSpace H] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P] in
/-- The index set of a Hilbert basis of a separable space is countable. -/
lemma _root_.HilbertBasis.countable {κ : Type*} (b : HilbertBasis κ ℝ H) : Countable κ := by
  have h := Set.PairwiseDisjoint.countable_of_isOpen (a := (Set.univ : Set κ))
    (s := fun i ↦ Metric.ball (b i) (1 / 2)) (fun i _ j _ hij ↦ ?_)
    (fun i _ ↦ Metric.isOpen_ball) (fun i _ ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  · exact Set.countable_univ_iff.1 h
  · refine Set.disjoint_left.2 fun y hyi hyj ↦ ?_
    have h_dist : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) y + dist y (b j) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (by rw [dist_comm]; exact hyi) hyj
        _ = 1 := by norm_num
    have h_sq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j,
        b.orthonormal.inner_eq_zero hij]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]

omit [MeasurableSpace ι] [BorelSpace ι] [TopologicalSpace.SeparableSpace H] [CompleteSpace H] in
/-- A process all of whose stoppings at deterministic times are semimartingales is a
semimartingale. -/
theorem isSemimartingale_of_forall_min [𝓕.IsRightContinuous] [𝓕.IsComplete P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (h : ∀ T, IsSemimartingale (fun t ω ↦ X (min t T) ω) 𝓕 P) :
    IsSemimartingale X 𝓕 P := by
  by_cases h_max : ∃ m : ι, IsMax m
  · obtain ⟨m, hm⟩ := h_max
    have h_eq : (fun t ω ↦ X (min t m) ω) = X := by
      ext t ω
      rw [min_eq_left ((le_total t m).elim id fun h ↦ hm h)]
    simpa [h_eq] using h m
  push Not at h_max
  have : NoMaxOrder ι := ⟨fun a ↦ not_isMax_iff.1 (h_max a)⟩
  obtain ⟨T, hT_mono, hT_tendsto⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  refine isSemimartingale_of_locally hX hX_cadlag
    ⟨fun n _ ↦ (T n : WithTop ι), ⟨⟨fun n ↦ isStoppingTime_const _ _,
      ae_of_all _ fun _ ↦ WithTop.tendsto_coe_atTop.comp hT_tendsto⟩,
      ae_of_all _ fun _ n m hnm ↦ WithTop.coe_le_coe.2 (hT_mono hnm)⟩, fun n ↦ ?_⟩
  by_cases hTn : ⊥ < T n
  · have hlt : (⊥ : WithTop ι) < (T n : WithTop ι) := by
      rw [← WithTop.coe_bot]
      exact WithTop.coe_lt_coe.2 hTn
    have h_eq : stoppedProcess (fun i ↦ {ω | (⊥ : WithTop ι) < (T n : WithTop ι)}.indicator (X i))
        (fun _ ↦ (T n : WithTop ι)) = fun t ω ↦ X (min t (T n)) ω := by
      ext t ω
      simp only [stoppedProcess, Set.indicator, Set.mem_ofPred_eq, hlt, ite_true,
        ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rw [h_eq]
    exact h (T n)
  · have h_eq : stoppedProcess (fun i ↦ {ω | (⊥ : WithTop ι) < (T n : WithTop ι)}.indicator (X i))
        (fun _ ↦ (T n : WithTop ι)) = 0 := by
      ext t ω
      have : ¬ (⊥ : WithTop ι) < (T n : WithTop ι) := by
        rwa [← WithTop.coe_bot, WithTop.coe_lt_coe]
      simp [stoppedProcess, this]
    rw [h_eq]
    exact isLocalMartingale_zero.isSemimartingale (stronglyAdapted_zero E 𝓕)
      fun _ ↦ IsCadlag.const

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Hilbert-valued quasimartingales are semimartingales** (Métivier, §10): a càdlàg
quasimartingale with values in a separable Hilbert space is a semimartingale. -/
theorem IsQuasimartingale.isSemimartingale {X : ι → Ω → H} (hX : IsQuasimartingale 𝓕 X P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P := by
  refine isSemimartingale_of_forall_min hX.stronglyAdapted hX_cadlag fun T ↦ ?_
  obtain ⟨B, hB_pred, hB_mono, hB_rc, hB_int, hB_bot, hB_dom⟩ := hX.exists_dominating hX_cadlag T
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := b.countable
  set Y : w → ι → Ω → ℝ := fun i t ω ↦ ⟪b i, X (min t T) ω⟫
  have hc (i : w) : IsCompensator (Y i) (compensator (Y i) 𝓕 P) 𝓕 P := by
    obtain ⟨C, hC⟩ := (hB_dom (innerSL ℝ (b i))
      (by rw [innerSL_apply_norm, b.orthonormal.norm_eq_one i])).1
    exact hC.isCompensator_compensator
  set c : w → ι → Ω → ℝ := fun i ↦ compensator (Y i) 𝓕 P
  have hgood := ae_norm_sum_le_of_dominated b.orthonormal hB_mono
    (fun φ hφ C hC ↦ (hB_dom φ hφ).2 C hC) hc
  obtain ⟨A, hA_adapted, hA_fv, hA_bot, hA_le, hA_coord⟩ := exists_of_ae_norm_sum_le (P := P) b
    (fun i ↦ (hc i).isStronglyPredictable.stronglyAdapted) (fun i ↦ (hc i).bot_eq_zero) hB_mono
    hB_rc hB_bot hgood
  set XT : ι → Ω → H := fun t ω ↦ X (min t T) ω
  have hXT_adapted : StronglyAdapted 𝓕 XT := fun t ↦
    (hX.stronglyAdapted _).mono (𝓕.mono (min_le_left _ _))
  have hXT_cadlag (ω : Ω) : IsCadlag (XT · ω) :=
    (hX_cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
      (continuous_id.min continuous_const)
  have hX0 : StronglyMeasurable[𝓕 ⊥] (X ⊥) := hX.stronglyAdapted ⊥
  set M : ι → Ω → H := fun t ω ↦ XT t ω - X ⊥ ω - A t ω
  have hM_adapted : StronglyAdapted 𝓕 M := fun t ↦
    ((hXT_adapted t).sub (hX0.mono (𝓕.mono bot_le))).sub (hA_adapted t)
  have hM_cadlag (ω : Ω) : IsCadlag (M · ω) :=
    ((hXT_cadlag ω).sub IsCadlag.const).sub (hA_fv.isCadlag ω)
  -- the coordinates of `M` are local martingales
  have hM_coord (i : w) : IsLocalMartingale (fun t ω ↦ ⟪b i, M t ω⟫) 𝓕 P := by
    have h1 : IsLocalMartingale (Y i - c i) 𝓕 P := (hc i).isLocalMartingale_sub
    have h2 : IsLocalMartingale (fun (_ : ι) ω ↦ ⟪b i, X ⊥ ω⟫) 𝓕 P :=
      isLocalMartingale_const_of_stronglyMeasurable
        ((innerSL ℝ (b i)).continuous.comp_stronglyMeasurable hX0)
    refine (h1.sub h2).congr
      (fun t ↦ (innerSL ℝ (b i)).continuous.comp_stronglyMeasurable (hM_adapted t))
      (fun ω ↦ (hM_cadlag ω).continuous_comp (innerSL ℝ (b i)).continuous) ?_
    filter_upwards [hA_coord] with ω hω t
    simp only [Pi.sub_apply, M, XT, Y, inner_sub_right, hω t i]
    ring
  have hM_le (u : ι) (ω : Ω) : ‖M u ω‖ ≤ ‖XT u ω - X ⊥ ω‖ + B u ω :=
    (norm_sub_le _ _).trans (by gcongr; exact hA_le u ω)
  have hB_nonneg (u : ι) (ω : Ω) : 0 ≤ B u ω := by
    have h0 : B ⊥ ω ≤ B u ω := hB_mono ω bot_le
    rwa [show B ⊥ ω = 0 by simp [hB_bot]] at h0
  -- localization by the integrable supremum of `B` and the first times `‖X^T - X_⊥‖` reaches `n`
  obtain ⟨σ, hσ, hσB⟩ := hB_int.hasLocallyIntegrableSup hB_pred.stronglyAdapted hB_rc hB_bot
  set π : ℕ → Ω → WithTop ι := fun n ↦ leastGE (fun t ω ↦ ‖XT t ω - X ⊥ ω‖) n
  have hπ : IsLocalizingSequence 𝓕 π P := isLocalizingSequence_leastGE 𝓕
    (fun t ↦ ((hXT_adapted t).sub (hX0.mono (𝓕.mono bot_le))).norm)
    fun ω ↦ ((hXT_cadlag ω).sub IsCadlag.const).norm
  have hπ_lt (n : ℕ) (ω : Ω) (s : ι) (hs : (s : WithTop ι) < π n ω) :
      ‖XT s ω - X ⊥ ω‖ ≤ n := by
    have h := Function.notMem_of_lt_hittingAfter (f := fun t ↦ ‖XT t ω - X ⊥ ω‖)
      (A := Set.Ici ((n : ℕ) : ℝ)) bot_le hs
    simp only [Set.mem_Ici, not_le] at h
    exact h.le
  set ρ : ℕ → Ω → WithTop ι := min σ π
  have hρ : IsLocalizingSequence 𝓕 ρ P := hσ.min hπ
  have hM : IsLocalMartingale M 𝓕 P := by
    refine ⟨ρ, hρ, fun n ↦ ?_⟩
    rw [stoppedProcess_indicator_eq_stopIndicator]
    have hρn := hρ.isStoppingTime n
    have hσn := hσ.isStoppingTime n
    have hρ_def (ω : Ω) : ρ n ω = min (σ n ω) (π n ω) := rfl
    set N := MeasureTheory.stopIndicator (ρ n) M
    set Bn := MeasureTheory.stopIndicator (σ n) B
    have hBn : HasIntegrableSup Bn P := by
      have := hσB n
      rwa [stoppedProcess_indicator_eq_stopIndicator] at this
    have hBn_adapted : StronglyAdapted 𝓕 Bn :=
      stronglyAdapted_stopIndicator hB_pred.stronglyAdapted hB_rc hσn
    have hBn_int (t : ι) : Integrable (Bn t) P := by
      refine ⟨((hBn_adapted t).mono (𝓕.le t)).aestronglyMeasurable,
        (lintegral_mono fun ω ↦ ?_).trans_lt (hBn.2 t).2⟩
      rw [eNorm_eq_self]
      exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Bn s ω‖ₑ) t le_rfl
    -- `B` before `σ n` is bounded by `Bn`
    have hB_le (t u : ι) (ω : Ω) (hut : u ≤ t) (huσ : (u : WithTop ι) ≤ σ n ω) :
        B u ω ≤ Bn t ω := by
      simp only [Bn]
      rcases eq_or_ne (σ n ω) ⊤ with htop | htop
      · rw [stopIndicator_apply_of_eq_top htop B t]
        exact hB_mono ω hut
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with h | h
      · have hσ0 : σ n ω = ⊥ := by rw [← ha, ← h, WithTop.coe_bot]
        have hu : u = ⊥ :=
          le_bot_iff.1 ((WithTop.coe_le_coe.1 (huσ.trans_eq ha.symm)).trans h.ge)
        rw [stopIndicator_apply_of_eq_bot hσ0 B t, hu]
        simp [hB_bot]
      · rw [stopIndicator_apply_of_eq_coe ha.symm h B t]
        exact hB_mono ω (le_min hut (WithTop.coe_le_coe.1 (huσ.trans_eq ha.symm)))
    have hBn_nonneg (t : ι) (ω : Ω) : 0 ≤ Bn t ω := by
      simp only [Bn, stopIndicator_apply]
      split_ifs
      · exact hB_nonneg _ ω
      · exact le_rfl
    -- `X` at the stopping time `ρ n ∧ T`
    set ρT : Ω → WithTop ι := fun ω ↦ min (ρ n ω) (T : WithTop ι)
    have hρT : IsStoppingTime 𝓕 ρT := hρn.min_const T
    have hXρ_int : Integrable (stoppedValue X ρT) P :=
      hX.integrable_stoppedValue (fun ω ↦ (hX_cadlag ω).isRightContinuous) hρT
        fun ω ↦ min_le_right _ _
    have hG (t : ι) : ∃ G : Ω → ℝ, Integrable G P ∧ ∀ s ≤ t, ∀ ω, ‖N s ω‖ ≤ G ω := by
      refine ⟨fun ω ↦ n + ‖stoppedValue X ρT ω‖ + ‖X ⊥ ω‖ + Bn t ω,
        (((integrable_const _).add hXρ_int.norm).add (hX.integrable ⊥).norm).add (hBn_int t),
        fun s hst ω ↦ ?_⟩
      simp only [N]
      have h_nn := norm_nonneg (stoppedValue X ρT ω)
      have h_nn' := norm_nonneg (X ⊥ ω)
      have h_n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h_Bn := hBn_nonneg t ω
      rcases eq_or_ne (ρ n ω) ⊥ with h0 | h0
      · rw [stopIndicator_apply_of_eq_bot h0 M s, norm_zero]
        linarith
      rcases eq_or_ne (ρ n ω) ⊤ with htop | htop
      · rw [stopIndicator_apply_of_eq_top htop M s]
        rw [hρ_def, _root_.min_eq_top] at htop
        have h1 := hπ_lt n ω s (htop.2 ▸ WithTop.coe_lt_top s)
        have h2 := hB_le t s ω hst (htop.1 ▸ le_top)
        linarith [hM_le s ω]
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
      have ha' : ⊥ < a := by
        refine bot_lt_iff_ne_bot.2 fun h ↦ h0 ?_
        rw [← ha, h, WithTop.coe_bot]
      rw [stopIndicator_apply_of_eq_coe ha.symm ha' M s]
      have haσ : (a : WithTop ι) ≤ σ n ω := ha ▸ (hρ_def ω ▸ min_le_left _ _)
      have haπ : (a : WithTop ι) ≤ π n ω := ha ▸ (hρ_def ω ▸ min_le_right _ _)
      have h2 : B (min s a) ω ≤ Bn t ω := hB_le t _ ω ((min_le_left _ _).trans hst)
        ((WithTop.coe_le_coe.2 (min_le_right _ _)).trans haσ)
      have h1 : ‖XT (min s a) ω - X ⊥ ω‖ ≤ n + ‖stoppedValue X ρT ω‖ + ‖X ⊥ ω‖ := by
        rcases lt_or_ge s a with hsa | has
        · rw [min_eq_left hsa.le]
          have := hπ_lt n ω s ((WithTop.coe_lt_coe.2 hsa).trans_le haπ)
          linarith
        · rw [min_eq_right has]
          have h_eq : XT a ω = stoppedValue X ρT ω := by
            simp only [XT, ρT, stoppedValue, ← ha, ← WithTop.coe_min]
            rfl
          rw [h_eq]
          linarith [norm_sub_le (stoppedValue X ρT ω) (X ⊥ ω)]
      linarith [hM_le (min s a) ω]
    have hN_adapted : StronglyAdapted 𝓕 N :=
      stronglyAdapted_stopIndicator hM_adapted (fun ω ↦ (hM_cadlag ω).isRightContinuous) hρn
    refine ⟨martingale_of_forall_inner b hN_adapted (fun t ↦ ?_) fun i ↦ ?_,
      isCadlag_stopIndicator hM_cadlag hρn⟩
    · obtain ⟨G, hG_int, hGb⟩ := hG t
      exact hG_int.mono' ((hN_adapted t).mono (𝓕.le t)).aestronglyMeasurable
        (ae_of_all _ (hGb t le_rfl))
    · have h_eq : (fun t ω ↦ ⟪b i, N t ω⟫)
          = MeasureTheory.stopIndicator (ρ n) (fun t ω ↦ ⟪b i, M t ω⟫) := by
        ext t ω
        simp only [N, stopIndicator_apply]
        split_ifs <;> simp
      rw [h_eq]
      refine ((hM_coord i).stopIndicator hρn).martingale_of_norm_le
        (stronglyAdapted_stopIndicator
          (fun t ↦ (innerSL ℝ (b i)).continuous.comp_stronglyMeasurable (hM_adapted t))
          (fun ω ↦ ((hM_cadlag ω).continuous_comp (innerSL ℝ (b i)).continuous).isRightContinuous)
          hρn) fun t ↦ ?_
      obtain ⟨G, hG_int, hGb⟩ := hG t
      refine ⟨G, hG_int, fun s hst ω ↦ ?_⟩
      rw [← congrFun (congrFun h_eq s) ω]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.norm_eq_one i, one_mul]
      exact hGb s hst ω
  refine ⟨hXT_adapted, hXT_cadlag, M, A, ⟨hM, hA_adapted, hA_fv, ?_, hA_bot, fun t ω ↦ ?_⟩⟩
  · ext ω
    simp [M, XT, hA_bot]
  · simp only [M, XT, min_eq_left (bot_le : ⊥ ≤ T)]
    abel

omit [TopologicalSpace.SeparableSpace H] [CompleteSpace H] in
/-- **Quasimartingales have locally integrable supremum**: for a càdlàg quasimartingale `X` with
values in a Hilbert space, `sup_{s ≤ t} ‖X_s - X_⊥‖` is locally integrable. Stopped at the first
time `ρ` at which `‖X - X_⊥‖` reaches `n`, it is bounded on `[⊥, t]` by
`n + ‖X_{ρ ∧ t}‖ + ‖X_⊥‖`, which is integrable (`IsQuasimartingale.integrable_stoppedValue`). -/
theorem IsQuasimartingale.hasLocallyIntegrableSup {X : ι → Ω → H} (hX : IsQuasimartingale 𝓕 X P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P := by
  set Y : ι → Ω → H := X - fun _ ↦ X ⊥
  have hY_apply (t : ι) (ω : Ω) : Y t ω = X t ω - X ⊥ ω := rfl
  have hY : StronglyAdapted 𝓕 Y :=
    fun t ↦ (hX.stronglyAdapted t).sub ((hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le))
  have hY_cadlag (ω : Ω) : IsCadlag (Y · ω) := (hX_cadlag ω).sub IsCadlag.const
  have hτ := isLocalizingSequence_leastGE (P := P) 𝓕 (fun t ↦ (hY t).norm)
    fun ω ↦ (hY_cadlag ω).norm
  refine ⟨_, hτ, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator]
  set ρ : Ω → WithTop ι := leastGE (fun t ω ↦ ‖Y t ω‖) (n : ℝ)
  have hρ : IsStoppingTime 𝓕 ρ := hτ.isStoppingTime n
  have hρ_lt (ω : Ω) (s : ι) (hs : (s : WithTop ι) < ρ ω) : ‖Y s ω‖ ≤ n := by
    have h := Function.notMem_of_lt_hittingAfter (f := fun t ↦ ‖Y t ω‖)
      (A := Set.Ici ((n : ℕ) : ℝ)) bot_le hs
    simp only [Set.mem_Ici, not_le] at h
    exact h.le
  set W := MeasureTheory.stopIndicator ρ Y
  have hW : StronglyAdapted 𝓕 W :=
    stronglyAdapted_stopIndicator hY (fun ω ↦ (hY_cadlag ω).isRightContinuous) hρ
  have hW_rc (ω : Ω) : IsRightContinuous (W · ω) :=
    (isCadlag_stopIndicator hY_cadlag hρ ω).isRightContinuous
  have h_sup :=
    (hW.isStronglyProgressive_of_rightContinuous hW_rc).hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  -- the bound `n + ‖X_{ρ ∧ t}‖ + ‖X_⊥‖`
  set ρt : Ω → WithTop ι := fun ω ↦ min (ρ ω) t
  have hXρ : Integrable (stoppedValue X ρt) P :=
    hX.integrable_stoppedValue (fun ω ↦ (hX_cadlag ω).isRightContinuous) (hρ.min_const t)
      fun ω ↦ min_le_right _ _
  set g : Ω → ℝ := fun ω ↦ n + ‖stoppedValue X ρt ω‖ + ‖X ⊥ ω‖
  have hg : Integrable g P := ((integrable_const _).add hXρ.norm).add (hX.integrable ⊥).norm
  have h_le (ω : Ω) : ⨆ s ≤ t, ‖W s ω‖ₑ ≤ ‖g ω‖ₑ := by
    refine iSup₂_le fun s hst ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.le_norm_self _))
    have h_nn := norm_nonneg (stoppedValue X ρt ω)
    have h_nn' := norm_nonneg (X ⊥ ω)
    have h_n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [W, g]
    rcases eq_or_ne (ρ ω) ⊥ with h0 | h0
    · rw [stopIndicator_apply_of_eq_bot h0 Y s, norm_zero]
      linarith
    rcases eq_or_ne (ρ ω) ⊤ with htop | htop
    · rw [stopIndicator_apply_of_eq_top htop Y s]
      linarith [hρ_lt ω s (htop ▸ WithTop.coe_lt_top s)]
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
    have ha' : ⊥ < a := by
      refine bot_lt_iff_ne_bot.2 fun h ↦ h0 ?_
      rw [← ha, h, WithTop.coe_bot]
    rw [stopIndicator_apply_of_eq_coe ha.symm ha' Y s]
    rcases lt_or_ge s a with hsa | has
    · rw [min_eq_left hsa.le]
      linarith [hρ_lt ω s (ha ▸ WithTop.coe_lt_coe.2 hsa)]
    · rw [min_eq_right has]
      have h_eq : X a ω = stoppedValue X ρt ω := by
        simp only [ρt, stoppedValue, ← ha, ← WithTop.coe_min, min_eq_left (has.trans hst)]
        rfl
      rw [hY_apply, h_eq]
      linarith [norm_sub_le (stoppedValue X ρt ω) (X ⊥ ω)]
  simp only [HasFiniteIntegral, eNorm_eq_self]
  exact (lintegral_mono h_le).trans_lt hg.2

/-- **Quasimartingales are special semimartingales**: a càdlàg quasimartingale with values in a
separable Hilbert space is a special semimartingale. -/
theorem IsQuasimartingale.isSpecialSemimartingale {X : ι → Ω → H} (hX : IsQuasimartingale 𝓕 X P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSpecialSemimartingale X 𝓕 P :=
  (hX.isSemimartingale hX_cadlag).isSpecialSemimartingale_iff.2
    (hX.hasLocallyIntegrableSup hX_cadlag)

end ProbabilityTheory
