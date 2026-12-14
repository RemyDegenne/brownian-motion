/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.Pathwise
public import BrownianMotion.Ito.RiemannSum
public import BrownianMotion.SemimartingaleIntegral.Main

/-!
# The quadratic variation of a semimartingale

The quadratic variation of a semimartingale `X` with values in a Hilbert space is
`[X]_t = ‖X_t‖² - ‖X_⊥‖² - 2 ∫_{(⊥, t]} ⟪X₋, dX⟫` (Métivier, 25.2 and 26.5). Along the partitions
`partitionIic n t` of `[⊥, t]` by the finite sets `Dₙ` increasing to a countable dense set, the
sums of the squared increments of `X` are `‖X_t‖² - ‖X_⊥‖² - 2 ∫_{(⊥, t]} ⟪X_{leftStep Dₙ ·}, dX⟫`
(`IsSemimartingale.ae_sumSqIncrement_eq`), and they converge to `[X]_t`, almost surely along a
subsequence (`IsSemimartingale.exists_subseq_tendsto_sumSqIncrement`).

## Main definitions

* `semimartQuadVariation X 𝓕 P`: the quadratic variation `[X]` of a semimartingale.

## Main statements

* `IsSemimartingale.ae_sumSqIncrement_eq`: the sums of the squared increments along partitions.
* `IsSemimartingale.exists_subseq_tendsto_sumSqIncrement`: `[X]` is their limit.
* `IsSemimartingale.stronglyAdapted_semimartQuadVariation`,
  `IsSemimartingale.ae_isCadlag_semimartQuadVariation`,
  `IsSemimartingale.ae_monotone_semimartQuadVariation`: `[X]` is an adapted increasing process with
  càdlàg paths, vanishing at `⊥`.
* `IsSemimartingale.ae_jump_semimartQuadVariation`: `Δ[X] = ‖ΔX‖²`.
* `IsSemimartingale.ae_jumpSqSum_le`, `IsSemimartingale.ae_jumpSqSum_lt_top`:
  `∑_{s ≤ t} ‖ΔX_s‖² ≤ [X]_t < ∞`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 25.1, 25.2 and 26.5.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology RealInnerProductSpace Function

namespace ProbabilityTheory

open scoped SimpleProcess

section Algebra

variable {ι F : Type*} [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The backward increments along a finite set `G` containing `⊥` telescope:
`∑_{d ∈ G} (f d - f d⁻) = f t - f ⊥` for the largest element `t` of `G`. -/
lemma sum_sub_leftStep {M : Type*} [AddCommGroup M] {G : Finset ι} (f : ι → M) {t : ι}
    (hbot : ⊥ ∈ G) (ht : t ∈ G) (hle : ∀ d ∈ G, d ≤ t) :
    ∑ d ∈ G, (f d - f (leftStep G d)) = f t - f ⊥ := by
  classical
  rw [← sum_gridNext_eq_sum_leftStep hbot (fun a b ↦ f b - f a) fun _ ↦ sub_self _,
    ← sum_gridNext_sub f hbot ht bot_le]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hd' ↦ ?_).symm
  have hdt : ¬ d < t := fun h ↦ hd' (Finset.mem_filter.2 ⟨hd, bot_le, h⟩)
  rw [le_antisymm (hle d hd) (not_lt.1 hdt), gridNext_eq_self hle, sub_self]

/-- The sum of the squared backward increments of `f` along a finite set `G` containing `⊥`, with
largest element `t`, is `‖f t‖² - ‖f ⊥‖² - 2 ∑_{d ∈ G} ⟪f d⁻, f d - f d⁻⟫`. -/
lemma sum_norm_sub_leftStep_sq {G : Finset ι} (f : ι → F) {t : ι} (hbot : ⊥ ∈ G) (ht : t ∈ G)
    (hle : ∀ d ∈ G, d ≤ t) :
    ∑ d ∈ G, ‖f d - f (leftStep G d)‖ ^ 2
      = ‖f t‖ ^ 2 - ‖f ⊥‖ ^ 2 - 2 * ∑ d ∈ G, ⟪f (leftStep G d), f d - f (leftStep G d)⟫ := by
  rw [← sum_sub_leftStep (fun d ↦ ‖f d‖ ^ 2) hbot ht hle, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  ring

end Algebra

section SumSqIncrement

variable {ι E : Type*} [ConditionallyCompleteLinearOrderBot ι] [NormedAddCommGroup E]

/-- The sum of the squared increments along the points of `G` before `s` is at most the sum along
`G`. -/
lemma sumSqIncrement_filter_le_le (f : ι → E) (G : Finset ι) (s : ι) :
    sumSqIncrement f (G.filter (· ≤ s)) ≤ sumSqIncrement f G := by
  classical
  have h_eq (d : ι) (hd : d ≤ s) : leftStep (G.filter (· ≤ s)) d = leftStep G d := by
    simp only [leftStep]
    congr 1
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (h | ⟨⟨hj, -⟩, hjd⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hj, hjd⟩
    · rintro (h | ⟨hj, hjd⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨hj, hjd.le.trans hd⟩, hjd⟩
  unfold sumSqIncrement
  rw [Finset.sum_congr rfl fun d hd ↦ by rw [h_eq d (Finset.mem_filter.1 hd).2]]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end SumSqIncrement

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {X : ι → Ω → F}

/-- The **quadratic variation** `[X]_t = ‖X_t‖² - ‖X_⊥‖² - 2 ∫_{(⊥, t]} ⟪X₋, dX⟫` of a process with
values in a Hilbert space (Métivier, 25.2 and 26.5). It is meaningful for a semimartingale `X`. -/
noncomputable def semimartQuadVariation (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    ι → Ω → ℝ :=
  fun t ω ↦ ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2
    - 2 * stochIntegral (innerSL ℝ) (leftLimProcess X) X 𝓕 P t ω

omit [CompleteSpace F] in
@[simp]
lemma semimartQuadVariation_bot : semimartQuadVariation X 𝓕 P ⊥ = 0 := by
  ext ω
  simp [semimartQuadVariation, stochIntegral_bot]

omit [MeasurableSpace ι] [BorelSpace ι] in
lemma insert_insert_filter_lt_denseFinset (n : ℕ) (t : ι) :
    insert ⊥ (insert t ((denseFinset ι n).filter (· < t))) = partitionIic n t := by
  ext x
  simp only [partitionIic, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2.le⟩)
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases h2.lt_or_eq with h2 | h2
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl h2)

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- For a point `s ≤ t` of `Dₙ`, the partition of `[⊥, s]` is the part of the partition of `[⊥, t]`
before `s`. -/
lemma partitionIic_eq_filter {n : ℕ} {s t : ι} (hs : s ∈ denseFinset ι n) (hst : s ≤ t) :
    partitionIic n s = (partitionIic n t).filter (· ≤ s) := by
  ext x
  simp only [partitionIic, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | rfl | ⟨hx, hxs⟩)
    · exact ⟨Or.inl rfl, bot_le⟩
    · exact ⟨Or.inr (Or.inr ⟨hs, hst⟩), le_rfl⟩
    · exact ⟨Or.inr (Or.inr ⟨hx, hxs.trans hst⟩), hxs⟩
  · rintro ⟨rfl | rfl | ⟨hx, -⟩, hxs⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (le_antisymm hxs hst))
    · exact Or.inr (Or.inr ⟨hx, hxs⟩)

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- For `s` in the `n`-th finite set `denseFinset ι n` and `s ≤ t`, a sum along the partition
`partitionIic n t` minus the sum along `partitionIic n s` is the sum over the cells above `s`. -/
lemma sum_partitionIic_sub_sum_partitionIic {M : Type*} [AddCommGroup M] (g : ι → ι → M)
    {n : ℕ} {s t : ι} (hs : s ∈ denseFinset ι n) (hst : s ≤ t) :
    ∑ d ∈ partitionIic n t, g (leftStep (partitionIic n t) d) d
        - ∑ d ∈ partitionIic n s, g (leftStep (partitionIic n s) d) d
      = ∑ d ∈ (partitionIic n t).filter (fun d ↦ ¬ d ≤ s),
          g (leftStep (partitionIic n t) d) d := by
  classical
  have h : ∑ d ∈ (partitionIic n t).filter (· ≤ s),
        g (leftStep ((partitionIic n t).filter (· ≤ s)) d) d
      = ∑ d ∈ (partitionIic n t).filter (· ≤ s), g (leftStep (partitionIic n t) d) d :=
    Finset.sum_congr rfl fun d hd ↦ by rw [leftStep_filter_le (Finset.mem_filter.1 hd).2]
  rw [partitionIic_eq_filter hs hst, h,
    ← Finset.sum_filter_add_sum_filter_not (partitionIic n t) (· ≤ s), add_sub_cancel_left]

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Sums of squared increments along partitions**: for a semimartingale `X`, almost surely, the
sum of the squared increments of `X` along the partition `partitionIic n t` of `[⊥, t]` is
`‖X_t‖² - ‖X_⊥‖² - 2 ∫_{(⊥, t]} ⟪X_{leftStep Dₙ ·}, dX⟫`. -/
lemma IsSemimartingale.ae_sumSqIncrement_eq (hX : IsSemimartingale X 𝓕 P) (n : ℕ) (t : ι) :
    ∀ᵐ ω ∂P, (sumSqIncrement (X · ω) (partitionIic n t)).toReal
      = ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * stochIntegral (innerSL ℝ)
        (fun s ω ↦ X (leftStep (denseFinset ι n) s) ω) X 𝓕 P t ω := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess (innerSL ℝ)
  filter_upwards [ae_stochIntegral_comp_leftStep hX.isCadlag hX.stronglyMeasurable hA
    hX.stronglyAdapted (denseFinset ι n) t] with ω hω
  rw [hω, insert_insert_filter_lt_denseFinset,
    sum_gridNext_eq_sum_leftStep (bot_mem_partitionIic n t)
      (fun a b ↦ (innerSL ℝ) (X a ω) (X b ω - X a ω)) fun _ ↦ by simp,
    sumSqIncrement, ENNReal.toReal_sum fun d _ ↦ by finiteness]
  simp_rw [ENNReal.toReal_pow, toReal_eNorm, coe_innerSL_apply]
  exact sum_norm_sub_leftStep_sq (X · ω) (bot_mem_partitionIic n t) (mem_partitionIic_self n t)
    fun _ hd ↦ le_of_mem_partitionIic hd

/-- **The quadratic variation is the limit of the sums of squared increments** (Métivier, 25.1):
for a semimartingale `X`, along a subsequence of the partitions `partitionIic n t`, the sums of the
squared increments of `X` converge to `[X]_t` almost surely, for every `t`. -/
theorem IsSemimartingale.exists_subseq_tendsto_sumSqIncrement (hX : IsSemimartingale X 𝓕 P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (sumSqIncrement (X · ω) (partitionIic (φ n) t)).toReal) atTop
        (𝓝 (semimartQuadVariation X 𝓕 P t ω)) := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess (innerSL ℝ)
  obtain ⟨φ, hφ, h_lim⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral_comp_leftStep
    hX.isRightContinuous hX.stronglyMeasurable hA hX.stronglyAdapted hX.isCadlag
  refine ⟨φ, hφ, fun t ↦ ?_⟩
  filter_upwards [h_lim, ae_all_iff.2 fun n ↦ hX.ae_sumSqIncrement_eq (φ n) t] with ω hω h_eq
  simp_rw [h_eq]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
    ((hω t).tendsto_at (Set.mem_Iic.2 le_rfl)))

section Properties

/-- The left-limit process of a semimartingale is integrable against it. -/
lemma IsSemimartingale.isStochIntegrable_leftLimProcess {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → E} (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (B : E →L[ℝ] F →L[ℝ] G) :
    IsStochIntegrable B (leftLimProcess Y) X 𝓕 P := by
  obtain ⟨Φ, -, hΦ_bdd, -, hΦ_le⟩ := exists_isStronglyPredictable_norm_comp_leftStep_le hY hY_cadlag
  refine hX.isStochIntegrable_of_bddAbove (hY.isStronglyPredictable_leftLimProcess_of_isCadlag
    hY_cadlag) fun ω t ↦ ?_
  obtain ⟨C, hC⟩ := hΦ_bdd ω t
  refine ⟨C, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (hΦ_le s ω).trans ((Real.le_norm_self _).trans (hC ⟨s, hs, rfl⟩))

omit [CompleteSpace F] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The quadratic variation of a semimartingale is adapted. -/
lemma IsSemimartingale.stronglyAdapted_semimartQuadVariation (hX : IsSemimartingale X 𝓕 P) :
    StronglyAdapted 𝓕 (semimartQuadVariation X 𝓕 P) := fun t ↦
  ((((hX.stronglyAdapted t).norm.pow 2).sub
    (((hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le)).norm.pow 2)).sub
    (stronglyMeasurable_const.mul (stronglyAdapted_stochIntegral hX.stronglyAdapted t)))

/-- The quadratic variation of a semimartingale has almost surely càdlàg paths. -/
theorem IsSemimartingale.ae_isCadlag_semimartQuadVariation (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (semimartQuadVariation X 𝓕 P · ω) := by
  filter_upwards [hX.ae_isCadlag_stochIntegral (hX.isStochIntegrable_leftLimProcess
    hX.stronglyAdapted hX.isCadlag (innerSL ℝ))] with ω hω
  exact (((hX.isCadlag ω).continuous_comp (continuous_norm.pow 2)).sub IsCadlag.const).sub
    (hω.continuous_comp (continuous_const.mul continuous_id))

/-- **Jumps of the quadratic variation**: almost surely, `Δ[X]_t = ‖ΔX_t‖²` for all `t`. -/
theorem IsSemimartingale.ae_jump_semimartQuadVariation (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, Δ (semimartQuadVariation X 𝓕 P · ω) t = ‖Δ (X · ω) t‖ ^ 2 := by
  have hV := hX.isStochIntegrable_leftLimProcess hX.stronglyAdapted hX.isCadlag (innerSL ℝ)
  filter_upwards [hX.ae_isCadlag_stochIntegral hV, hX.ae_jump_stochIntegral hV] with ω hc hj t
  set I : ι → ℝ := (stochIntegral (innerSL ℝ) (leftLimProcess X) X 𝓕 P · ω)
  have hX_lim : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l) := (hX.isCadlag ω).tendsto_nhdsLT t
  have h_sq_lim : ∃ l, Tendsto (fun s ↦ ‖X s ω‖ ^ 2) (𝓝[<] t) (𝓝 l) :=
    ((hX.isCadlag ω).continuous_comp (continuous_norm.pow 2)).tendsto_nhdsLT t
  have hI_lim : ∃ l, Tendsto (fun s ↦ 2 * I s) (𝓝[<] t) (𝓝 l) :=
    (hc.continuous_comp (continuous_const.mul continuous_id)).tendsto_nhdsLT t
  have h_eq : (semimartQuadVariation X 𝓕 P · ω)
      = ((fun s ↦ ‖X s ω‖ ^ 2) - fun _ ↦ ‖X ⊥ ω‖ ^ 2) - fun s ↦ 2 * I s := rfl
  have h_sub_lim : ∃ l, Tendsto ((fun s ↦ ‖X s ω‖ ^ 2) - fun _ ↦ ‖X ⊥ ω‖ ^ 2) (𝓝[<] t) (𝓝 l) := by
    obtain ⟨l, hl⟩ := h_sq_lim
    exact ⟨l - ‖X ⊥ ω‖ ^ 2, hl.sub_const _⟩
  rw [h_eq, jump_sub h_sub_lim hI_lim]
  rw [jump_sub h_sq_lim ⟨_, tendsto_const_nhds⟩, jump_const, sub_zero]
  rw [jump_comp_of_continuous (g := fun x : F ↦ ‖x‖ ^ 2) (by fun_prop) hX_lim,
    jump_comp_of_continuous (g := fun x : ℝ ↦ 2 * x) (by fun_prop) (hc.tendsto_nhdsLT t), hj t,
    leftLimProcess_apply, coe_innerSL_apply]
  set x := X t ω
  set δ := Δ (X · ω) t
  rw [norm_sub_sq_real]
  simp only [inner_sub_left, real_inner_self_eq_norm_sq]
  ring

/-- **The quadratic variation is increasing** (Métivier, 25.1): almost surely, the paths of `[X]`
are monotone. -/
theorem IsSemimartingale.ae_monotone_semimartQuadVariation (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, Monotone (semimartQuadVariation X 𝓕 P · ω) := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess (innerSL ℝ)
  obtain ⟨φ, hφ, h_lim⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral_comp_leftStep
    hX.isRightContinuous hX.stronglyMeasurable hA hX.stronglyAdapted hX.isCadlag
  have h_riem : ∀ᵐ ω ∂P, ∀ n, ∀ s ∈ denseSet ι,
      (sumSqIncrement (X · ω) (partitionIic n s)).toReal
        = ‖X s ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * stochIntegral (innerSL ℝ)
          (fun s ω ↦ X (leftStep (denseFinset ι n) s) ω) X 𝓕 P s ω :=
    ae_all_iff.2 fun n ↦ (ae_ball_iff (denseSet_countable ι)).2 fun s _ ↦
      hX.ae_sumSqIncrement_eq n s
  filter_upwards [h_lim, h_riem, hX.ae_isCadlag_semimartQuadVariation] with ω hω h_riem h_cadlag
  refine (denseSet_dense ι).monotone_of_isRightContinuous (fun _ ↦ mem_denseSet_of_nhdsGT_eq_bot)
    (fun ⟨s, hs⟩ ⟨t, ht⟩ hst ↦ ?_) h_cadlag.isRightContinuous
  -- on the dense set, `[X]` is the limit of the sums of the squared increments
  have h_tend (u : ι) (hu : u ∈ denseSet ι) :
      Tendsto (fun n ↦ (sumSqIncrement (X · ω) (partitionIic (φ n) u)).toReal) atTop
        (𝓝 (semimartQuadVariation X 𝓕 P u ω)) := by
    simp_rw [h_riem _ u hu]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((hω u).tendsto_at (Set.mem_Iic.2 le_rfl)))
  refine le_of_tendsto_of_tendsto (h_tend s hs) (h_tend t ht) ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_mem_denseFinset hs)] with n hn
  rw [partitionIic_eq_filter hn hst]
  exact ENNReal.toReal_mono (by simp [sumSqIncrement]) (sumSqIncrement_filter_le_le _ _ _)

/-- The quadratic variation of a semimartingale is almost surely nonnegative. -/
lemma IsSemimartingale.ae_semimartQuadVariation_nonneg (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ semimartQuadVariation X 𝓕 P t ω := by
  filter_upwards [hX.ae_monotone_semimartQuadVariation] with ω hω t
  have h : semimartQuadVariation X 𝓕 P ⊥ ω ≤ semimartQuadVariation X 𝓕 P t ω := hω bot_le
  rwa [semimartQuadVariation_bot, Pi.zero_apply] at h

/-- **The squared jumps are dominated by the quadratic variation** (Métivier, 25.5): for every `t`,
almost surely, `∑_{s ≤ t} ‖ΔX_s‖² ≤ [X]_t`. -/
theorem IsSemimartingale.ae_jumpSqSum_le (hX : IsSemimartingale X 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, jumpSqSum X t ω ≤ ENNReal.ofReal (semimartQuadVariation X 𝓕 P t ω) := by
  obtain ⟨φ, hφ, h⟩ := hX.exists_subseq_tendsto_sumSqIncrement
  filter_upwards [h t] with ω hω
  have h1 := (hX.isCadlag ω).tsum_enorm_jump_sq_le_liminf t
  have h2 := hφ.tendsto_atTop.liminf_le_liminf_comp
    (u := fun n ↦ sumSqIncrement (X · ω) (partitionIic n t))
  have h3 : Tendsto (fun n ↦ sumSqIncrement (X · ω) (partitionIic (φ n) t)) atTop
      (𝓝 (ENNReal.ofReal (semimartQuadVariation X 𝓕 P t ω))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hω).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    exact ENNReal.ofReal_toReal (by simp [sumSqIncrement])
  exact h1.trans (h2.trans_eq h3.liminf_eq)

/-- **The squared jumps of a semimartingale are summable**: almost surely, `∑_{s ≤ t} ‖ΔX_s‖²` is
finite for every `t`. -/
theorem IsSemimartingale.ae_jumpSqSum_lt_top (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, jumpSqSum X t ω < ∞ := by
  filter_upwards [(ae_ball_iff (denseSet_countable ι)).2 fun s _ ↦ hX.ae_jumpSqSum_le s]
    with ω hω t
  -- a point of the dense set after `t`
  obtain ⟨s, hs, hts, -⟩ := exists_mem_denseSet_coe_Ico (WithTop.coe_lt_top t)
  exact ((jumpSqSum_mono X ω (WithTop.coe_le_coe.1 hts)).trans (hω s hs)).trans_lt
    ENNReal.ofReal_lt_top

end Properties

end ProbabilityTheory
