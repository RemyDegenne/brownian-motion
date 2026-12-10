/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.Local
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # The quadratic variation of a square-integrable martingale

For a martingale `M` with square-integrable values in a Hilbert space and càdlàg paths, the sum of
the squared jumps satisfies `E Σ_{s ≤ t} ‖ΔM_s‖² ≤ E ‖M_t - M_⊥‖²` (He-Wang-Yan 6.22). In
particular, the sum of the squared jumps of a square-integrable martingale is almost surely finite,
which allows to define the quadratic variation `[M] = ⟨Mᶜ⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²`, an adapted
increasing process with càdlàg paths.

The proof of the inequality compares the sum of the squared jumps with the sums of the squared
increments of `M` along finite partitions `Dₙ` of `[⊥, t]` increasing to a countable dense set: by
orthogonality of the increments of a martingale, `E Σ_{Dₙ} ‖M_{d} - M_{d⁻}‖² = E ‖M_t - M_⊥‖²`,
and along the paths, the liminf of these sums dominates the sum of the squared jumps. Fatou's lemma
concludes.

## Main definitions

* `ProbabilityTheory.jumpSqSum X t ω`: the sum `Σ_{s ≤ t} ‖ΔX_s‖²` of the squared jumps of the
  path of `X` up to time `t`, in `ℝ≥0∞`.
* `ProbabilityTheory.quadVariation M P 𝓕`: the quadratic variation `[M] = ⟨Mᶜ⟩ + Σ_{s ≤ ·} ‖ΔM_s‖²`.

## Main statements

* `ProbabilityTheory.lintegral_sumSqIncrement_eq`: the orthogonality of the increments of a
  martingale along a finite partition.
* `IsCadlag.tsum_enorm_jump_sq_le_liminf`: the sum of the squared jumps of a càdlàg path is
  dominated by the liminf of the sums of the squared increments along the partitions `Dₙ`.
* `MeasureTheory.Martingale.lintegral_jumpSqSum_le`: `E Σ_{s ≤ t} ‖ΔM_s‖² ≤ E ‖M_t - M_⊥‖²`.
* `ProbabilityTheory.IsSquareIntegrable.stronglyAdapted_quadVariation`,
  `ProbabilityTheory.IsSquareIntegrable.ae_isCadlag_quadVariation`,
  `ProbabilityTheory.IsSquareIntegrable.ae_monotone_quadVariation`: `[M]` is an adapted increasing
  process with càdlàg paths.
* `ProbabilityTheory.IsSquareIntegrable.lintegral_iSup_lt_le_quadVariation`: the maximal
  inequality `E sup_{t < τ} ‖M_t‖² ≤ 4 E(⟨M⟩_{τ-} + [M]_{τ-})` (Métivier 19.4).

## Implementation notes

The identities `E [M]_τ = E ⟨M⟩_τ` and the martingale property of `‖M‖² - [M]` require the
structure of purely discontinuous martingales (the compensated jumps at totally inaccessible times,
Métivier 17.7), which is not formalized yet.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Theorem 6.22.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 18.6, 19.4, 20.5.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι]

/-! ### Sums of squared increments along finite partitions -/

section Partition

variable [NormedAddCommGroup F]

/-- The sum of the squared jumps `Σ_{s ≤ t} ‖ΔX_s‖²` of the path of `X` up to time `t`. -/
noncomputable def jumpSqSum (X : ι → Ω → F) (t : ι) (ω : Ω) : ℝ≥0∞ :=
  ∑' s : Iic t, ‖Δ (X · ω) s‖ₑ ^ 2

/-- The sum of the squared increments of `f` along a finite set `D`, with the convention that the
increment at the least element of `D` is taken with respect to `⊥`. -/
noncomputable def sumSqIncrement (f : ι → F) (D : Finset ι) : ℝ≥0∞ :=
  ∑ d ∈ D, ‖f d - f (leftStep D d)‖ₑ ^ 2

end Partition

section Pathwise

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [NormedAddCommGroup F]

variable (ι) in
/-- The finite set of the first `n` elements of an enumeration of the countable dense set
`denseSet ι`. -/
noncomputable def denseFinset (n : ℕ) : Finset ι :=
  (Finset.range n).image (enumerateCountable (denseSet_countable ι) ⊥)

/-- The finite partition `{⊥, t} ∪ (Dₙ ∩ [⊥, t])` of `[⊥, t]`, where `Dₙ` is the set of the first
`n` elements of an enumeration of `denseSet ι`. -/
noncomputable def partitionIic (n : ℕ) (t : ι) : Finset ι :=
  insert ⊥ (insert t ((denseFinset ι n).filter (· ≤ t)))

lemma eventually_mem_denseFinset {d : ι} (hd : d ∈ denseSet ι) :
    ∀ᶠ n in atTop, d ∈ denseFinset ι n := by
  obtain ⟨k, hk⟩ := mem_range.mp (subset_range_enumerate (denseSet_countable ι) ⊥ hd)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hn, hk⟩

lemma eventually_mem_partitionIic {d t : ι} (hd : d ∈ denseSet ι) (hdt : d ≤ t) :
    ∀ᶠ n in atTop, d ∈ partitionIic n t := by
  filter_upwards [eventually_mem_denseFinset hd] with n hn
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hn, hdt⟩))

lemma mem_partitionIic_self (n : ℕ) (t : ι) : t ∈ partitionIic n t :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma bot_mem_partitionIic (n : ℕ) (t : ι) : ⊥ ∈ partitionIic n t := Finset.mem_insert_self _ _

lemma le_of_mem_partitionIic {n : ℕ} {t d : ι} (hd : d ∈ partitionIic n t) : d ≤ t := by
  rcases Finset.mem_insert.1 hd with rfl | hd
  · exact bot_le
  rcases Finset.mem_insert.1 hd with rfl | hd
  · exact le_rfl
  · exact (Finset.mem_filter.1 hd).2

lemma partitionIic_eq_insert (n : ℕ) (t : ι) :
    partitionIic n t = insert ⊥ (insert t ((denseFinset ι n).filter (· ≤ t))) := rfl

lemma max'_partitionIic (n : ℕ) (t : ι) (h : (partitionIic n t).Nonempty) :
    (partitionIic n t).max' h = t :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hd ↦ le_of_mem_partitionIic hd)
    (Finset.le_max' _ _ (mem_partitionIic_self n t))

/-- The least point of the partition `partitionIic n t` which is at least `s`. -/
noncomputable def rightStep (n : ℕ) (t s : ι) : ι :=
  if h : ((partitionIic n t).filter (s ≤ ·)).Nonempty
    then ((partitionIic n t).filter (s ≤ ·)).min' h else t

lemma rightStep_spec {n : ℕ} {s t : ι} (hst : s ≤ t) :
    rightStep n t s ∈ partitionIic n t ∧ s ≤ rightStep n t s ∧
      ∀ d ∈ partitionIic n t, s ≤ d → rightStep n t s ≤ d := by
  have h : ((partitionIic n t).filter (s ≤ ·)).Nonempty :=
    ⟨t, Finset.mem_filter.2 ⟨mem_partitionIic_self n t, hst⟩⟩
  simp only [rightStep, h, dite_true]
  refine ⟨(Finset.mem_filter.1 (Finset.min'_mem _ h)).1,
    (Finset.mem_filter.1 (Finset.min'_mem _ h)).2, fun d hd hsd ↦ ?_⟩
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hd, hsd⟩)

/-- For `s ≤ t`, the points `rightStep n t s` converge to `s` from the right: below any `u > s`
eventually. -/
lemma eventually_rightStep_lt {s t u : ι} (hst : s ≤ t) (hsu : s < u) :
    ∀ᶠ n in atTop, rightStep n t s < u := by
  rcases hst.lt_or_eq with hst | rfl
  · obtain ⟨d, hd_mem, hsd, hdu⟩ := exists_mem_denseSet_Ico (lt_min hsu hst)
    filter_upwards [eventually_mem_partitionIic hd_mem (hdu.le.trans (min_le_right _ _))]
      with n hn
    exact ((rightStep_spec hst.le).2.2 d hn hsd).trans_lt (hdu.trans_le (min_le_left _ _))
  · refine Eventually.of_forall fun n ↦ ?_
    have h := (rightStep_spec (le_refl s)).2.2 s (mem_partitionIic_self n s) le_rfl
    exact h.trans_lt hsu

lemma leftStep_rightStep {n : ℕ} {s t : ι} (hst : s ≤ t) :
    leftStep (partitionIic n t) (rightStep n t s) = leftStep (partitionIic n t) s := by
  obtain ⟨-, hs_le, h_min⟩ := rightStep_spec (n := n) hst
  simp only [leftStep]
  congr 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_filter]
  refine or_congr_right ⟨fun ⟨hx, hxr⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxs⟩ ↦ ⟨hx, hxs.trans_le hs_le⟩⟩
  by_contra h
  exact absurd (h_min x hx (not_lt.1 h)) (not_le.2 hxr)

/-- The values of a càdlàg path at `rightStep n t s` converge to its value at `s`. -/
lemma _root_.IsCadlag.tendsto_rightStep {f : ι → F} (hf : IsCadlag f) {s t : ι} (hst : s ≤ t) :
    Tendsto (fun n ↦ f (rightStep n t s)) atTop (𝓝 (f s)) := by
  have h_tendsto : Tendsto (fun n ↦ rightStep n t s) atTop (𝓝[≥] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a has ↦ Eventually.of_forall fun n ↦
      has.trans_le (rightStep_spec hst).2.1, fun u hu ↦ eventually_rightStep_lt hst hu⟩,
      Eventually.of_forall fun n ↦ (rightStep_spec hst).2.1⟩
  exact (continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous s)).tendsto.comp h_tendsto

/-- The values of a càdlàg path at `leftStep (partitionIic n t) s` converge to its left value
`f s - Δ f s` at `s`. -/
lemma _root_.IsCadlag.tendsto_leftStep_partitionIic {f : ι → F} (hf : IsCadlag f) {s t : ι}
    (hst : s ≤ t) :
    Tendsto (fun n ↦ f (leftStep (partitionIic n t) s)) atTop (𝓝 (f s - Δ f s)) := by
  rcases eq_or_ne s ⊥ with rfl | hs
  · simp
  by_cases h_cov : ∃ p, p ⋖ s
  · obtain ⟨p, hp⟩ := h_cov
    rw [jump_of_covBy hp, sub_sub_cancel]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_partitionIic (mem_denseSet_of_nhdsGT_eq_bot
      (nhdsGT_eq_bot_iff.2 (.inr ⟨s, hp⟩))) (hp.le.trans hst)] with n hn
    rw [le_antisymm (hp.le_of_lt (leftStep_lt hs)) (le_leftStep hn hp.lt)]
  · push Not at h_cov
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT s
    have hne : (𝓝[<] s).NeBot := by
      rw [neBot_iff, ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
      exact ⟨fun h_bot ↦ hs h_bot.eq_bot, h_cov⟩
    rw [jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl]
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ leftStep_lt hs⟩)
    refine tendsto_order.2 ⟨fun u hu ↦ ?_,
      fun u hu ↦ .of_forall fun n ↦ (leftStep_lt hs).trans hu⟩
    obtain ⟨c, huc, hcs⟩ : ∃ c, u < c ∧ c < s := by
      by_contra! h
      exact h_cov u ⟨hu, fun c huc hcs ↦ (h c huc).not_gt hcs⟩
    obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo ⟨c, huc, hcs⟩
    filter_upwards [eventually_mem_partitionIic hd_mem (hd.2.le.trans hst)] with n hn
    exact hd.1.trans_le (le_leftStep hn hd.2)

/-- **The sum of the squared jumps of a càdlàg path is dominated by the sums of its squared
increments along the partitions `partitionIic n t`**, in the limit. -/
theorem _root_.IsCadlag.tsum_enorm_jump_sq_le_liminf {f : ι → F} (hf : IsCadlag f) (t : ι) :
    ∑' s : Iic t, ‖Δ f s‖ₑ ^ 2 ≤ liminf (fun n ↦ sumSqIncrement f (partitionIic n t)) atTop := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  set S' : Finset ι := S.map (Embedding.subtype _) with hS'
  have hS'_le (s : ι) (hs : s ∈ S') : s ≤ t := by
    obtain ⟨⟨s', hs'⟩, -, rfl⟩ := Finset.mem_map.1 hs
    exact hs'
  have h_sum_eq : ∑ s ∈ S, ‖Δ f s‖ₑ ^ 2 = ∑ s ∈ S', ‖Δ f s‖ₑ ^ 2 := by
    rw [hS', Finset.sum_map]
    rfl
  rw [h_sum_eq]
  -- the lower bounds along the partitions
  set g : ℕ → ι → ℝ≥0∞ := fun n x ↦ ‖f x - f (leftStep (partitionIic n t) x)‖ₑ ^ 2 with hg
  have h_lim : Tendsto (fun n ↦ ∑ s ∈ S', g n (rightStep n t s)) atTop
      (𝓝 (∑ s ∈ S', ‖Δ f s‖ₑ ^ 2)) := by
    refine tendsto_finsetSum _ fun s hs ↦ ?_
    have h := (hf.tendsto_rightStep (hS'_le s hs)).sub
      (hf.tendsto_leftStep_partitionIic (hS'_le s hs))
    rw [sub_sub_cancel] at h
    simp only [hg, leftStep_rightStep (hS'_le s hs)]
    exact ((ENNReal.continuous_pow 2).tendsto _).comp h.eNorm
  have h_inj : ∀ᶠ n in atTop, Set.InjOn (rightStep n t) S' := by
    have h_pairs : ∀ p ∈ S' ×ˢ S', ∀ᶠ n in atTop, p.1 < p.2 → rightStep n t p.1 < p.2 :=
      fun p hp ↦ by
        by_cases h : p.1 < p.2
        · filter_upwards [eventually_rightStep_lt (hS'_le _ (Finset.mem_product.1 hp).1) h]
            with n hn _ using hn
        · exact .of_forall fun n h' ↦ absurd h' h
    filter_upwards [(eventually_all_finset _).2 h_pairs] with n hn
    intro s hs s' hs' h_eq
    by_contra h_ne
    rcases lt_or_gt_of_ne h_ne with h | h
    · have := hn (s, s') (Finset.mem_product.2 ⟨hs, hs'⟩) h
      exact absurd (h_eq ▸ this) (not_lt.2 (rightStep_spec (hS'_le s' hs')).2.1)
    · have := hn (s', s) (Finset.mem_product.2 ⟨hs', hs⟩) h
      exact absurd (h_eq.symm ▸ this) (not_lt.2 (rightStep_spec (hS'_le s hs)).2.1)
  refine (h_lim.liminf_eq.symm.le).trans (liminf_le_liminf ?_)
  filter_upwards [h_inj] with n hn
  rw [← Finset.sum_image (f := g n) hn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ zero_le
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
  exact (rightStep_spec (hS'_le s hs)).1

end Pathwise

section Martingale

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} {M : ι → Ω → F}

omit [IsFiniteMeasure P] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- The second moment of a square-integrable random variable, as a lower Lebesgue integral. -/
lemma lintegral_enorm_sq_eq_ofReal {X : Ω → F} (hX : MemLp X 2 P) :
    ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hX.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun ω ↦ by positivity)]
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Orthogonality of the increments of a martingale along a finite partition**: for a martingale
with square-integrable values in a Hilbert space and a finite set `D`, the sum of the second
moments of the increments of `M` along `{⊥} ∪ D` is the second moment of `M_{max D} - M_⊥`. -/
lemma lintegral_sumSqIncrement_eq (hM : Martingale M 𝓕 P) (hM2 : ∀ t, MemLp (M t) 2 P)
    (D : Finset ι) :
    ∫⁻ ω, sumSqIncrement (M · ω) (insert ⊥ D) ∂P
      = ∫⁻ ω, ‖M ((insert ⊥ D).max' (by simp)) ω - M ⊥ ω‖ₑ ^ 2 ∂P := by
  classical
  -- the martingale `M - M_⊥`
  have h_bot : StronglyAdapted 𝓕 fun _ : ι ↦ M ⊥ := fun t ↦
    (hM.stronglyAdapted ⊥).mono (𝓕.mono bot_le)
  have hY : Martingale (fun t ω ↦ M t ω - M ⊥ ω) 𝓕 P :=
    hM.sub ⟨h_bot, fun s t _ ↦ (condExp_of_stronglyMeasurable (𝓕.le s) (h_bot s)
      (hM.integrable ⊥)).eventuallyEq⟩
  have hY2 (t : ι) : MemLp (fun ω ↦ M t ω - M ⊥ ω) 2 P := (hM2 t).sub (hM2 ⊥)
  have h_meas (t s : ι) : Measurable fun ω ↦ ‖M t ω - M s ω‖ₑ ^ 2 :=
    ((((hM.stronglyAdapted t).mono (𝓕.le t)).sub
      ((hM.stronglyAdapted s).mono (𝓕.le s))).eNorm).pow_const 2
  induction D using Finset.induction_on_max with
  | empty => simp [sumSqIncrement, leftStep]
  | insert a D h_lt ih =>
    rcases eq_or_ne a ⊥ with rfl | ha
    · have hD : D = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ not_lt_bot (h_lt x hx)
      subst hD
      simp [sumSqIncrement, leftStep]
    set Q := insert ⊥ D with hQ_def
    have hQ : insert ⊥ (insert a D) = insert a Q := Finset.insert_comm _ _ _
    have h_ltQ (x : ι) (hx : x ∈ Q) : x < a := by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact bot_lt_iff_ne_bot.2 ha
      · exact h_lt x hx
    have haQ : a ∉ Q := fun h ↦ lt_irrefl a (h_ltQ a h)
    have h_max : (insert a Q).max' (Finset.insert_nonempty _ _) = a :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact le_rfl
        · exact (h_ltQ x hx).le) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    set c := Q.max' (by simp [hQ_def]) with hc
    have hca : c ≤ a := (h_ltQ c (Q.max'_mem _)).le
    have h_left : leftStep (insert a Q) a = c := by
      rw [leftStep_insert_of_forall_lt h_ltQ]
      congr 1
      simp [hQ_def]
    have h_sum (ω : Ω) : sumSqIncrement (M · ω) (insert a Q)
        = ‖M a ω - M c ω‖ₑ ^ 2 + sumSqIncrement (M · ω) Q := by
      simp only [sumSqIncrement]
      rw [Finset.sum_insert haQ, h_left]
      congr 1
      exact Finset.sum_congr rfl fun d hd ↦ by rw [leftStep_insert_of_lt (h_ltQ d hd)]
    simp_rw [hQ, h_sum]
    rw [lintegral_add_left (h_meas a c), ih]
    simp only [h_max]
    -- orthogonality of the increments
    have h_orth := hY.integral_norm_sq_eq_add hY2 hca
    simp only [sub_sub_sub_cancel_right] at h_orth
    rw [lintegral_enorm_sq_eq_ofReal (X := fun ω ↦ M a ω - M c ω) ((hM2 a).sub (hM2 c)),
      lintegral_enorm_sq_eq_ofReal (hY2 c), lintegral_enorm_sq_eq_ofReal (hY2 a), h_orth,
      ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity)
        (integral_nonneg fun _ ↦ by positivity), add_comm]

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

omit [IsFiniteMeasure P] [InnerProductSpace ℝ F] [CompleteSpace F] in
lemma _root_.MeasureTheory.StronglyAdapted.measurable_sumSqIncrement_partitionIic
    (hM : StronglyAdapted 𝓕 M) (n : ℕ) (t : ι) :
    Measurable fun ω ↦ sumSqIncrement (M · ω) (partitionIic n t) :=
  Finset.measurable_sum _ fun d _ ↦ ((((hM d).mono (𝓕.le d)).sub ((hM _).mono
    (𝓕.le _))).eNorm).pow_const 2

lemma _root_.MeasureTheory.Martingale.lintegral_sumSqIncrement_partitionIic
    (hM : Martingale M 𝓕 P) (hM2 : ∀ t, MemLp (M t) 2 P) (n : ℕ) (t : ι) :
    ∫⁻ ω, sumSqIncrement (M · ω) (partitionIic n t) ∂P = ∫⁻ ω, ‖M t ω - M ⊥ ω‖ₑ ^ 2 ∂P := by
  refine (lintegral_sumSqIncrement_eq hM hM2
    (insert t ((denseFinset ι n).filter (· ≤ t)))).trans ?_
  congr 3 with ω
  rw [show (insert ⊥ (insert t ((denseFinset ι n).filter (· ≤ t)))).max' (by simp) = t from
    max'_partitionIic n t _]

/-- The liminf of the sums of the squared increments along the partitions `partitionIic n t`,
which dominates the sum of the squared jumps up to `t`, has integral at most
`E ‖M_t - M_⊥‖²`. -/
lemma _root_.MeasureTheory.Martingale.lintegral_liminf_sumSqIncrement_le
    (hM : Martingale M 𝓕 P) (hM2 : ∀ t, MemLp (M t) 2 P) (t : ι) :
    ∫⁻ ω, liminf (fun n ↦ sumSqIncrement (M · ω) (partitionIic n t)) atTop ∂P
      ≤ ∫⁻ ω, ‖M t ω - M ⊥ ω‖ₑ ^ 2 ∂P := by
  refine (lintegral_liminf_le' fun n ↦
    (hM.stronglyAdapted.measurable_sumSqIncrement_partitionIic n t).aemeasurable).trans
    (le_of_eq ?_)
  simp_rw [hM.lintegral_sumSqIncrement_partitionIic hM2]
  exact liminf_const _

/-- **Bessel's inequality for the jumps of a martingale** (He-Wang-Yan 6.22): for a martingale with
square-integrable values in a Hilbert space and càdlàg paths,
`E Σ_{s ≤ t} ‖ΔM_s‖² ≤ E ‖M_t - M_⊥‖²`. -/
theorem _root_.MeasureTheory.Martingale.lintegral_jumpSqSum_le (hM : Martingale M 𝓕 P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (t : ι) :
    ∫⁻ ω, jumpSqSum M t ω ∂P ≤ ∫⁻ ω, ‖M t ω - M ⊥ ω‖ₑ ^ 2 ∂P :=
  (lintegral_mono fun ω ↦ (hM_cadlag ω).tsum_enorm_jump_sq_le_liminf t).trans
    (hM.lintegral_liminf_sumSqIncrement_le hM2 t)

/-- The sum of the squared jumps up to time `t` of a martingale with square-integrable values in a
Hilbert space and càdlàg paths is almost surely finite. -/
theorem _root_.MeasureTheory.Martingale.ae_jumpSqSum_lt_top (hM : Martingale M 𝓕 P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (t : ι) :
    ∀ᵐ ω ∂P, jumpSqSum M t ω < ∞ := by
  have h_meas :
      Measurable fun ω ↦ liminf (fun n ↦ sumSqIncrement (M · ω) (partitionIic n t)) atTop :=
    Measurable.liminf fun n ↦ hM.stronglyAdapted.measurable_sumSqIncrement_partitionIic n t
  have h_int := (hM.lintegral_liminf_sumSqIncrement_le hM2 t).trans_lt
    (lintegral_enorm_sq_eq_ofReal ((hM2 t).sub (hM2 ⊥)) ▸ ENNReal.ofReal_lt_top)
  filter_upwards [ae_lt_top h_meas h_int.ne] with ω hω
  exact ((hM_cadlag ω).tsum_enorm_jump_sq_le_liminf t).trans_lt hω

end Martingale

/-! ### The quadratic variation of a square-integrable martingale -/

section QuadVariation

variable [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} {M : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] [IsFiniteMeasure P] [OrderTopology ι] [TopologicalSpace ι] in
lemma jumpSqSum_mono (M : ι → Ω → F) (ω : Ω) : Monotone (jumpSqSum M · ω) := by
  intro s t hst
  simp only [jumpSqSum]
  refine tsum_comp_le_tsum_of_injective (f := fun x : Iic s ↦ (⟨x, x.property.trans hst⟩ : Iic t))
    (fun x y h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun x : Iic t ↦ ‖Δ (M · ω) x‖ₑ ^ 2)

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] [IsFiniteMeasure P] [OrderTopology ι] [TopologicalSpace ι] in
/-- The sum of the squared jumps strictly before `u` is bounded by the supremum of the sums of the
squared jumps up to the times strictly before `u`. -/
lemma tsum_lt_le_iSup_jumpSqSum (M : ι → Ω → F) (ω : Ω) (u : WithTop ι) :
    ∑' s : {s : ι // (s : WithTop ι) < u}, ‖Δ (M · ω) s‖ₑ ^ 2
      ≤ ⨆ (t : ι) (_ : (t : WithTop ι) < u), jumpSqSum M t ω := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  set m := S.max' hS
  refine le_iSup₂_of_le (m : ι) m.property ?_
  simp only [jumpSqSum]
  rw [tsum_subtype (Iic (m : ι)) (fun s ↦ ‖Δ (M · ω) s‖ₑ ^ 2)]
  refine le_trans (le_of_eq ?_) (sum_le_tsum (S.map (Embedding.subtype _)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [Embedding.coe_subtype]
  rw [indicator_of_mem (show (x : ι) ∈ Iic (m : ι) from S.le_max' x hx)]

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] [IsFiniteMeasure P] [OrderTopology ι] [TopologicalSpace ι] in
/-- The sum of the squared jumps up to `v ≤ u`, as a sum over `Iic u`. -/
lemma jumpSqSum_eq_tsum_indicator (M : ι → Ω → F) (ω : Ω) {u v : ι} (hvu : v ≤ u) :
    jumpSqSum M v ω = ∑' s : Iic u, (Iic v).indicator (fun s ↦ ‖Δ (M · ω) s‖ₑ ^ 2) s := by
  simp only [jumpSqSum]
  rw [tsum_subtype (Iic v) (fun s ↦ ‖Δ (M · ω) s‖ₑ ^ 2),
    tsum_subtype (Iic u) ((Iic v).indicator fun s ↦ ‖Δ (M · ω) s‖ₑ ^ 2),
    indicator_indicator, inter_eq_right.2 (Iic_subset_Iic.2 hvu)]

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] [IsFiniteMeasure P] in
/-- The sum of the squared jumps of a path is right-continuous where it is finite. -/
lemma continuousWithinAt_jumpSqSum_toReal (M : ι → Ω → F) (ω : Ω)
    (h_fin : ∀ t, jumpSqSum M t ω < ∞) (t : ι) :
    ContinuousWithinAt (fun v ↦ (jumpSqSum M v ω).toReal) (Ioi t) t := by
  rcases eq_or_neBot (𝓝[>] t) with h_bot | h_ne
  · rw [ContinuousWithinAt, h_bot]
    exact tendsto_bot
  obtain ⟨u, htu⟩ := h_ne.nonempty_of_mem (self_mem_nhdsWithin (s := Ioi t) (a := t))
  set a : Iic u → ℝ := fun s ↦ (‖Δ (M · ω) s‖ₑ ^ 2).toReal with ha
  have h_ne_top (s : Iic u) : ‖Δ (M · ω) s‖ₑ ^ 2 ≠ ∞ := by simp
  have ha_sum : Summable a := ENNReal.summable_toReal (by
    simpa [jumpSqSum] using (h_fin u).ne)
  have h_eq {v : ι} (hvu : v ≤ u) : (jumpSqSum M v ω).toReal
      = ∑' s : Iic u, (Iic v).indicator (fun s ↦ (‖Δ (M · ω) s‖ₑ ^ 2).toReal) s := by
    rw [jumpSqSum_eq_tsum_indicator M ω hvu, ENNReal.tsum_toReal_eq]
    · refine tsum_congr fun s ↦ ?_
      by_cases hs : (s : ι) ∈ Iic v <;> simp [hs]
    · intro s
      by_cases hs : (s : ι) ∈ Iic v <;> simp [hs]
  rw [ContinuousWithinAt, h_eq htu.le]
  have h_ev : ∀ᶠ v in 𝓝[>] t, v ≤ u := mem_of_superset (Ioc_mem_nhdsGT htu) fun v hv ↦ hv.2
  refine Tendsto.congr' (f₁ := fun v ↦ ∑' s : Iic u,
    (Iic v).indicator (fun s ↦ (‖Δ (M · ω) s‖ₑ ^ 2).toReal) s) ?_ ?_
  · filter_upwards [h_ev] with v hv
    exact (h_eq hv).symm
  refine tendsto_tsum_of_dominated_convergence ha_sum (fun s ↦ ?_) (.of_forall fun v s ↦ ?_)
  · by_cases hst : (s : ι) ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [indicator_of_mem (show (s : ι) ∈ Iic v from hst.trans hv.le),
        indicator_of_mem (show (s : ι) ∈ Iic t from hst)]
    · rw [not_le] at hst
      rw [indicator_of_notMem (show (s : ι) ∉ Iic t from fun h ↦ (not_le.2 hst) h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hst] with v hv
      rw [indicator_of_notMem (show (s : ι) ∉ Iic v from fun h ↦ (not_le.2 hv.2) h)]
  · simp only [ha]
    by_cases hs : (s : ι) ∈ Iic v
    · rw [indicator_of_mem hs, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    · rw [indicator_of_notMem hs, norm_zero]
      exact ENNReal.toReal_nonneg

omit [InnerProductSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure P] in
/-- The sum of the squared jumps up to time `t` of an adapted càdlàg process is
`𝓕_t`-measurable, for a filtration satisfying the usual conditions. -/
lemma _root_.MeasureTheory.StronglyAdapted.measurable_jumpSqSum (P : Measure Ω) [SFinite P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hM : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (t : ι) :
    Measurable[𝓕 t] (jumpSqSum M t) := by
  classical
  obtain ⟨T, hT, h_disj, h_eq⟩ := exists_isStoppingTime_jumpSet_eq P hM hM_cadlag
  set g : Ω → ℕ → ℝ≥0∞ := fun ω n ↦ ‖{ω | T n ω ≤ t}.indicator (jumpAt M (T n)) ω‖ₑ ^ 2
    with hg_def
  have h_le {ω : Ω} {n : ℕ} (hn : n ∈ support (g ω)) : T n ω ≤ t := by
    by_contra h
    exact hn (by simp [hg_def, h])
  have h_repr (ω : Ω) : jumpSqSum M t ω = ∑' n, g ω n := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ ⟨(T n.val ω).untopA, ?_⟩) ?_ ?_ ?_
    · have h := h_le n.property
      rwa [← WithTop.coe_untopA (ne_top_of_le_ne_top WithTop.coe_ne_top h),
        WithTop.coe_le_coe] at h
    · intro n m hnm
      have h1 : (T n.val ω).untopA = (T m.val ω).untopA := congrArg Subtype.val hnm
      have hn := ne_top_of_le_ne_top WithTop.coe_ne_top (h_le n.property)
      have hm := ne_top_of_le_ne_top WithTop.coe_ne_top (h_le m.property)
      refine Subtype.ext ?_
      by_contra h_ne
      refine hn (eq_top_of_disjoint_stochGraph (h_disj h_ne) ?_)
      rw [← WithTop.coe_untopA hn, ← WithTop.coe_untopA hm, h1]
    · intro s hs
      have h_mem : ((s : ι), ω) ∈ ⋃ n, stochGraph (T n) := by
        rw [h_eq]
        intro h
        exact hs (by simp [h])
      obtain ⟨n, hn⟩ := mem_iUnion.1 h_mem
      have hTn : T n ω = (s : ι) := (mem_stochGraph.1 hn).symm
      refine ⟨⟨n, ?_⟩, Subtype.ext ?_⟩
      · simp only [mem_support, hg_def, hTn, mem_ofPred_eq, WithTop.coe_le_coe.2 s.property,
          indicator_of_mem, jumpAt_of_eq_coe hTn]
        exact hs
      · simp [hTn]
    · intro n
      have hn := h_le n.property
      have h_ne := ne_top_of_le_ne_top WithTop.coe_ne_top hn
      simp only [hg_def, indicator_of_mem (show ω ∈ {ω | T n ω ≤ t} from hn),
        jumpAt_of_eq_coe (WithTop.coe_untopA h_ne).symm]
  rw [show jumpSqSum M t = fun ω ↦ ∑' n, g ω n from funext h_repr]
  exact @Measurable.tsum Ω ℝ≥0∞ ℕ (𝓕 t) _ _ _ _ _ _ _ _ _ _ _ (fun n ω ↦ g ω n) fun n ↦
    ((hT n).stronglyMeasurable_indicator_le
      (hM.stronglyMeasurable_jumpAt P hM_cadlag (hT n)) t).eNorm.pow_const 2

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- For a square-integrable martingale, `E Σ_{s ≤ t} ‖ΔM_s‖² ≤ E ‖M_t - M_⊥‖²`. -/
lemma IsSquareIntegrable.lintegral_jumpSqSum_le (hM : IsSquareIntegrable M 𝓕 P) (t : ι) :
    ∫⁻ ω, jumpSqSum M t ω ∂P ≤ ∫⁻ ω, ‖M t ω - M ⊥ ω‖ₑ ^ 2 ∂P :=
  hM.martingale.lintegral_jumpSqSum_le hM.memLp_two hM.cadlag t

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- The sum of the squared jumps of a square-integrable martingale up to any time is almost surely
finite. -/
lemma IsSquareIntegrable.ae_jumpSqSum_lt_top (hM : IsSquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, jumpSqSum M t ω < ∞ := by
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun n ↦ hM.martingale.ae_jumpSqSum_lt_top hM.memLp_two hM.cadlag
    (u n)] with ω hω t
  obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
  exact (jumpSqSum_mono M ω hn).trans_lt (hω n)

/-- The **quadratic variation** `[M]_t = ⟨Mᶜ⟩_t + Σ_{s ≤ t} ‖ΔM_s‖²` of a square-integrable
martingale `M` (Métivier 18.6 and 20.5), where `Mᶜ` is the continuous part of `M`. The sum of the
squared jumps is almost surely finite (`IsSquareIntegrable.ae_jumpSqSum_lt_top`); where it is
infinite, it is replaced by `0`. -/
noncomputable def quadVariation (M : ι → Ω → F) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ι mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] :
    ι → Ω → ℝ :=
  fun t ω ↦ ⟨continuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω + (jumpSqSum M t ω).toReal

lemma quadVariation_apply (t : ι) (ω : Ω) :
    quadVariation M P 𝓕 t ω = ⟨continuousPart M 𝓕 P; P, 𝓕⟩ₘ t ω + (jumpSqSum M t ω).toReal :=
  rfl

lemma quadVariation_nonneg (t : ι) (ω : Ω) : 0 ≤ quadVariation M P 𝓕 t ω :=
  add_nonneg (predQuadVariation_nonneg t ω) ENNReal.toReal_nonneg

/-- The quadratic variation of a square-integrable martingale has almost surely monotone paths. -/
lemma IsSquareIntegrable.ae_monotone_quadVariation (hM : IsSquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, Monotone (quadVariation M P 𝓕 · ω) := by
  filter_upwards [hM.ae_jumpSqSum_lt_top] with ω hω s t hst
  exact add_le_add (monotone_predQuadVariation ω hst)
    ((ENNReal.toReal_le_toReal (hω s).ne (hω t).ne).2 (jumpSqSum_mono M ω hst))

/-- The quadratic variation of a square-integrable martingale is adapted. -/
lemma IsSquareIntegrable.stronglyAdapted_quadVariation (hM : IsSquareIntegrable M 𝓕 P) :
    StronglyAdapted 𝓕 (quadVariation M P 𝓕) := fun t ↦
  (isStronglyPredictable_predQuadVariation.stronglyAdapted t).add
    (hM.martingale.stronglyAdapted.measurable_jumpSqSum P hM.cadlag
      t).ennreal_toReal.stronglyMeasurable

/-- The quadratic variation of a square-integrable martingale has almost surely càdlàg paths. -/
lemma IsSquareIntegrable.ae_isCadlag_quadVariation (hM : IsSquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (quadVariation M P 𝓕 · ω) := by
  filter_upwards [hM.ae_jumpSqSum_lt_top, hM.ae_monotone_quadVariation] with ω hω h_mono
  exact ⟨fun t ↦ ((isCadlag_predQuadVariation ω).isRightContinuous t).add
    (continuousWithinAt_jumpSqSum_toReal M ω hω t), fun t ↦ ⟨_, h_mono.tendsto_leftLim t⟩⟩

/-- The sum of the squared jumps of a square-integrable martingale strictly before `u` is bounded by
the left value `[M]_{u-}` of its quadratic variation. -/
lemma IsSquareIntegrable.ae_tsum_lt_le_iSup_quadVariation (hM : IsSquareIntegrable M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ u : WithTop ι, ∑' s : {s : ι // (s : WithTop ι) < u}, ‖Δ (M · ω) s‖ₑ ^ 2
      ≤ ⨆ (t : ι) (_ : (t : WithTop ι) < u), ENNReal.ofReal (quadVariation M P 𝓕 t ω) := by
  filter_upwards [hM.ae_jumpSqSum_lt_top] with ω hω u
  refine (tsum_lt_le_iSup_jumpSqSum M ω u).trans (iSup₂_mono fun t _ ↦ ?_)
  rw [← ENNReal.ofReal_toReal (hω t).ne]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (predQuadVariation_nonneg t ω))

/-- **Maximal inequality strictly before a stopping time** (Métivier 19.4 and 20.6, Métivier and
Pellaumail). Let `M` be a square-integrable martingale with values in a Hilbert space, with
`M_⊥ = 0`, and let `τ` be a stopping time. Then
`E sup_{t < τ} ‖M_t‖² ≤ 4 E(⟨M⟩_{τ-} + [M]_{τ-})`, where `X_{τ-} = sup_{t < τ} X_t` for the
increasing processes `⟨M⟩` and `[M]` (which is `0` on `{τ = ⊥}`). -/
theorem IsSquareIntegrable.lintegral_iSup_lt_le_quadVariation (hM : IsSquareIntegrable M 𝓕 P)
    (hM0 : M ⊥ =ᵐ[P] 0) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (quadVariation M P 𝓕 t ω)) ∂P := by
  refine (hM.lintegral_iSup_lt_le hM0 hτ).trans (mul_le_mul_right (lintegral_mono_ae ?_) 4)
  filter_upwards [hM.ae_tsum_lt_le_iSup_quadVariation] with ω hω
  exact add_le_add le_rfl (hω (τ ω))

end QuadVariation

/-- The sum of the squared jumps of a path with left limits is invariant under composition with a
linear isometry. -/
lemma jumpSqSum_linearIsometry_comp {ι Ω E E' : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →ₗᵢ[ℝ] E') {X : ι → Ω → E} {ω : Ω}
    (hX : ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) (t : ι) :
    jumpSqSum (fun t ω ↦ L (X t ω)) t ω = jumpSqSum X t ω := by
  simp only [jumpSqSum]
  refine tsum_congr fun s ↦ ?_
  rw [jump_comp_of_continuous L.continuous (hX s), ← map_sub, sub_sub_cancel, L.eNorm_map]

end ProbabilityTheory

section Examples

/-! The results apply to discrete and continuous time. On `ℕ`, the continuous part of a
square-integrable martingale is constant, and `[M]_n = Σ_{k ≤ n} ‖M_k - M_{k-1}‖²`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → F} (hM : Martingale M 𝓕 P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (t : ℕ) :
    ∫⁻ ω, jumpSqSum M t ω ∂P ≤ ∫⁻ ω, ‖M t ω - M 0 ω‖ₑ ^ 2 ∂P :=
  hM.lintegral_jumpSqSum_le hM2 (fun _ ↦ continuous_of_discreteTopology.isCadlag) t

example {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → F} (hM : Martingale M 𝓕 P)
    (hM2 : ∀ t, MemLp (M t) 2 P) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (t : ℝ≥0) :
    ∫⁻ ω, jumpSqSum M t ω ∂P ≤ ∫⁻ ω, ‖M t ω - M 0 ω‖ₑ ^ 2 ∂P :=
  hM.lintegral_jumpSqSum_le hM2 hM_cadlag t

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℕ) (_ : (t : WithTop ℕ) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ℕ) (_ : (t : WithTop ℕ) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ⨆ (t : ℕ) (_ : (t : WithTop ℕ) < τ ω), ENNReal.ofReal (quadVariation M P 𝓕 t ω)) ∂P :=
  hM.lintegral_iSup_lt_le_quadVariation hM0 hτ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) < τ ω),
          ENNReal.ofReal (quadVariation M P 𝓕 t ω)) ∂P :=
  hM.lintegral_iSup_lt_le_quadVariation hM0 hτ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) :
    StronglyAdapted 𝓕 (quadVariation M P 𝓕) ∧ ∀ᵐ ω ∂P, IsCadlag (quadVariation M P 𝓕 · ω) ∧
      Monotone (quadVariation M P 𝓕 · ω) := by
  refine ⟨hM.stronglyAdapted_quadVariation, ?_⟩
  filter_upwards [hM.ae_isCadlag_quadVariation, hM.ae_monotone_quadVariation] with ω h1 h2
  exact ⟨h1, h2⟩

end Examples

