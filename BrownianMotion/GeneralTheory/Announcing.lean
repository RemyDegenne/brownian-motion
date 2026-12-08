/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.GeneralTheory.LeftSigmaAlgebra
public import BrownianMotion.StochasticIntegral.Jump

/-!
# Announcing sequences

A sequence of times `u` **announces** a time `t` if it is nondecreasing, `u n ≤ t`, `u n < t` when
`⊥ < t`, and for every real path `f` with left limits, `f (u n)` converges to the left value of
`f` at `t`, with the order convention of `Function.jump`: the value of `f` at the predecessor of `t`
if `t` covers some point, the left limit of `f` at `t` otherwise, and `f ⊥` at `⊥`. When `t = ∞`,
we ask instead that `u n` eventually exceeds every time.

In continuous time this is the usual notion `u n ↑ t` with `u n < t`. Strict convergence is
impossible on `ℕ`, where the natural announcing sequence of a predictable time `τ` is `τ - 1`.
We prove that the condition on paths is equivalent to the order condition: every `v < t` is
eventually below `u n` (`MeasureTheory.announces_iff`).

## Main definitions

* `MeasureTheory.Announces u t`: the sequence `u : ℕ → WithTop ι` announces `t : WithTop ι`.
* `MeasureTheory.IsAnnouncingSequence 𝓕 σ τ`: the stopping times `σ n` announce `τ` pathwise.

## Main statements

* `MeasureTheory.announces_iff`: order characterization of announcing sequences.
* `MeasureTheory.Announces.tendsto_sub_jump`: convergence along an announcing sequence of a path
  with values in a normed group to its left value.
* `MeasureTheory.IsAnnouncingSequence.isPredictableTime`: a stopping time with an announcing
  sequence of stopping times is predictable.
* `MeasureTheory.isPredictableTime_of_ae_announces`: for a complete filtration, a stopping time
  which is almost surely announced by a sequence of stopping times is predictable.
* `MeasureTheory.IsPredictableTime.isAnnouncingSequence_nat`: on `ℕ`, a predictable time `τ` is
  announced by the stopping times `min (τ - 1) n`.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
* [C. Dellacherie and P.-A. Meyer, *Probabilities and potential B*][dellacherie1982]
-/

@[expose] public section

open Filter Set Function ProbabilityTheory
open scoped Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

section Announces

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {u : ℕ → WithTop ι} {t : WithTop ι}

/-- A sequence `u` of times **announces** the time `t` if it is nondecreasing, `u n ≤ t`,
`u n < t` when `⊥ < t`, and

* if `t = s` is finite: for every real path `f` with left limits, `f (u n)` tends to the left value
  `f s - Δ f s` of `f` at `s`, with the order convention of `Function.jump` (the value of `f` at
  the predecessor of `s` if `s` covers some point, the left limit at `s` otherwise, `f ⊥` at `⊥`);
* if `t = ∞`: every time is eventually below `u n`.

On `ℕ`, `u n = t - 1` announces any `t ≠ ⊤`. See `announces_iff` for an order characterization. -/
structure Announces (u : ℕ → WithTop ι) (t : WithTop ι) : Prop where
  monotone : Monotone u
  le : ∀ n, u n ≤ t
  lt : ⊥ < t → ∀ n, u n < t
  tendsto : ∀ s : ι, t = s → ∀ f : ι → ℝ, (∀ r, ∃ l, Tendsto f (𝓝[<] r) (𝓝 l)) →
    Tendsto (fun n ↦ f (u n).untopA) atTop (𝓝 (f s - Δ f s))
  exists_le_of_eq_top : t = ⊤ → ∀ v : ι, ∃ n, (v : WithTop ι) ≤ u n

/-- The indicator function of `[v, ∞)` has left limits everywhere. -/
private lemma exists_tendsto_indicator_Ici (v r : ι) :
    ∃ l, Tendsto (fun x : ι ↦ if v ≤ x then (1 : ℝ) else 0) (𝓝[<] r) (𝓝 l) := by
  by_cases hvr : v < r
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hvr] with x hx
    simp [hx.1.le]
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < r)
    have : ¬ v ≤ x := fun h ↦ hvr (h.trans_lt hx)
    simp [this]

/-- The left value of the indicator function of `[v, ∞)` at `s > v` is `1`. -/
private lemma indicator_Ici_sub_jump {v s : ι} (hvs : v < s) :
    (fun x : ι ↦ if v ≤ x then (1 : ℝ) else 0) s
      - Δ (fun x : ι ↦ if v ≤ x then (1 : ℝ) else 0) s = 1 := by
  by_cases h_cov : ∃ r, r ⋖ s
  · obtain ⟨r, hr⟩ := h_cov
    rw [jump_of_covBy hr, sub_sub_cancel]
    simp [hr.le_of_lt hvs]
  · have h_ne : 𝓝[<] s ≠ ⊥ := by
      rw [ne_eq, nhdsLT_eq_bot_iff, not_or]
      exact ⟨fun h_bot ↦ (h_bot v).not_gt hvs, h_cov⟩
    have : (𝓝[<] s).NeBot := ⟨h_ne⟩
    rw [jump_of_nhdsLT_ne_bot h_ne, sub_sub_cancel]
    refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hvs] with x hx
    simp [hx.1.le]

/-- **Order characterization of announcing sequences**: `u` announces `t` iff it is nondecreasing,
`u n ≤ t`, `u n < t` when `⊥ < t`, and every time `v < t` is eventually below `u n`. -/
lemma announces_iff :
    Announces u t ↔ Monotone u ∧ (∀ n, u n ≤ t) ∧ (⊥ < t → ∀ n, u n < t) ∧
      ∀ v : ι, (v : WithTop ι) < t → ∃ n, (v : WithTop ι) ≤ u n := by
  refine ⟨fun h ↦ ⟨h.monotone, h.le, h.lt, fun v hvt ↦ ?_⟩, fun ⟨hu_mono, hu_le, hu_lt, hu⟩ ↦ ?_⟩
  · -- test the definition against the indicator function of `[v, ∞)`
    cases t with
    | top => exact h.exists_le_of_eq_top rfl v
    | coe s =>
      have hvs : v < s := WithTop.coe_lt_coe.mp hvt
      have h_tendsto := h.tendsto s rfl _ (exists_tendsto_indicator_Ici v)
      rw [indicator_Ici_sub_jump hvs] at h_tendsto
      obtain ⟨n, hn⟩ := (h_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
      refine ⟨n, ?_⟩
      have hn_top : u n ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (h.le n)
      lift u n to ι using hn_top with w hw
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at hn
      by_contra hvw
      rw [WithTop.coe_le_coe] at hvw
      simp [hvw] at hn
      norm_num at hn
  refine ⟨hu_mono, hu_le, hu_lt, fun s hts f hf ↦ ?_, fun ht v ↦ hu v (ht ▸ WithTop.coe_lt_top v)⟩
  subst hts
  -- all the `u n` are finite
  have hu_ne_top n : u n ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hu_le n)
  have hu_coe n : ((u n).untopA : WithTop ι) = u n := by
    rw [WithTop.untopA_eq_untop (hu_ne_top n), WithTop.coe_untop]
  by_cases hs_bot : IsBot s
  · -- `t = ⊥`: the sequence is constant equal to `⊥`
    rw [jump_of_isBot hs_bot, sub_zero]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have : (u n).untopA ≤ s := by rw [← WithTop.coe_le_coe, hu_coe]; exact hu_le n
    rw [le_antisymm this (hs_bot _)]
  have hu_lt' n : (u n).untopA < s := by
    rw [← WithTop.coe_lt_coe, hu_coe]
    refine hu_lt ?_ n
    rw [← WithTop.coe_bot, WithTop.coe_lt_coe]
    exact not_isMin_iff_bot_lt.mp fun h ↦ hs_bot fun x ↦ h.eq_bot ▸ bot_le
  by_cases h_cov : ∃ r, r ⋖ s
  · -- `s` covers `r`: the sequence is eventually equal to `r`
    obtain ⟨r, hr⟩ := h_cov
    rw [jump_of_covBy hr, sub_sub_cancel]
    obtain ⟨n₀, hn₀⟩ := hu r (WithTop.coe_lt_coe.mpr hr.lt)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have h1 : r ≤ (u n).untopA := by
      rw [← WithTop.coe_le_coe, hu_coe]
      exact hn₀.trans (hu_mono hn)
    rw [le_antisymm (hr.le_of_lt (hu_lt' n)) h1]
  · -- otherwise the sequence tends to `s` from the left
    have h_ne : 𝓝[<] s ≠ ⊥ := by
      rw [ne_eq, nhdsLT_eq_bot_iff, not_or]
      exact ⟨hs_bot, h_cov⟩
    have : (𝓝[<] s).NeBot := ⟨h_ne⟩
    obtain ⟨l, hl⟩ := hf s
    rw [jump_of_nhdsLT_ne_bot h_ne, sub_sub_cancel, leftLim_eq_of_tendsto hl]
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a has ↦ ?_, fun a hsa ↦ ?_⟩,
      .of_forall hu_lt'⟩)
    · obtain ⟨c, hac, hcs⟩ := (not_covBy_iff has).mp fun h ↦ h_cov ⟨a, h⟩
      obtain ⟨n₀, hn₀⟩ := hu c (WithTop.coe_lt_coe.mpr hcs)
      filter_upwards [eventually_ge_atTop n₀] with n hn
      refine hac.trans_le ?_
      rw [← WithTop.coe_le_coe, hu_coe]
      exact hn₀.trans (hu_mono hn)
    · exact .of_forall fun n ↦ (hu_lt' n).trans hsa

/-- If `u` announces `t`, then `t ≤ s` iff `t ≤ ⊥` or every `u n` is smaller than `s`. -/
lemma Announces.le_coe_iff (h : Announces u t) (s : ι) :
    t ≤ s ↔ t ≤ (⊥ : ι) ∨ ∀ n, u n < s := by
  obtain ⟨-, -, h_lt, h_le⟩ := announces_iff.mp h
  refine ⟨fun hts ↦ ?_, fun hts ↦ ?_⟩
  · by_cases h_bot : t ≤ (⊥ : ι)
    · exact .inl h_bot
    · refine .inr fun n ↦ (h_lt ?_ n).trans_le hts
      rw [WithTop.coe_bot] at h_bot
      exact not_le.mp h_bot
  · rcases hts with hts | hts
    · exact hts.trans (WithTop.coe_le_coe.mpr bot_le)
    · by_contra h_lt_s
      obtain ⟨n, hn⟩ := h_le s (not_le.mp h_lt_s)
      exact (hts n).not_ge hn

/-- If `u` announces `s`, then for every path `f` with values in a normed group which has a left
limit at `s`, `f (u n)` tends to the left value `f s - Δ f s` of `f` at `s`. This is the defining
property of `Announces` for real paths, extended to any normed group. -/
lemma Announces.tendsto_sub_jump {E : Type*} [NormedAddCommGroup E] {s : ι} (h : Announces u s)
    {f : ι → E} (hf : ∃ l, Tendsto f (𝓝[<] s) (𝓝 l)) :
    Tendsto (fun n ↦ f (u n).untopA) atTop (𝓝 (f s - Δ f s)) := by
  obtain ⟨hu_mono, hu_le, hu_lt, hu⟩ := announces_iff.mp h
  -- all the `u n` are finite
  have hu_ne_top n : u n ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hu_le n)
  have hu_coe n : ((u n).untopA : WithTop ι) = u n := by
    rw [WithTop.untopA_eq_untop (hu_ne_top n), WithTop.coe_untop]
  by_cases hs_bot : IsBot s
  · -- `s = ⊥`: the sequence is constant equal to `⊥`
    rw [jump_of_isBot hs_bot, sub_zero]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have : (u n).untopA ≤ s := by rw [← WithTop.coe_le_coe, hu_coe]; exact hu_le n
    rw [le_antisymm this (hs_bot _)]
  have hu_lt' n : (u n).untopA < s := by
    rw [← WithTop.coe_lt_coe, hu_coe]
    refine hu_lt ?_ n
    rw [← WithTop.coe_bot, WithTop.coe_lt_coe]
    exact not_isMin_iff_bot_lt.mp fun h ↦ hs_bot fun x ↦ h.eq_bot ▸ bot_le
  by_cases h_cov : ∃ r, r ⋖ s
  · -- `s` covers `r`: the sequence is eventually equal to `r`
    obtain ⟨r, hr⟩ := h_cov
    rw [jump_of_covBy hr, sub_sub_cancel]
    obtain ⟨n₀, hn₀⟩ := hu r (WithTop.coe_lt_coe.mpr hr.lt)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have h1 : r ≤ (u n).untopA := by
      rw [← WithTop.coe_le_coe, hu_coe]
      exact hn₀.trans (hu_mono hn)
    rw [le_antisymm (hr.le_of_lt (hu_lt' n)) h1]
  · -- otherwise the sequence tends to `s` from the left
    have h_ne : 𝓝[<] s ≠ ⊥ := by
      rw [ne_eq, nhdsLT_eq_bot_iff, not_or]
      exact ⟨hs_bot, h_cov⟩
    have : (𝓝[<] s).NeBot := ⟨h_ne⟩
    obtain ⟨l, hl⟩ := hf
    rw [jump_of_nhdsLT_ne_bot h_ne, sub_sub_cancel, leftLim_eq_of_tendsto hl]
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a has ↦ ?_, fun a hsa ↦ ?_⟩,
      .of_forall hu_lt'⟩)
    · obtain ⟨c, hac, hcs⟩ := (not_covBy_iff has).mp fun h ↦ h_cov ⟨a, h⟩
      obtain ⟨n₀, hn₀⟩ := hu c (WithTop.coe_lt_coe.mpr hcs)
      filter_upwards [eventually_ge_atTop n₀] with n hn
      refine hac.trans_le ?_
      rw [← WithTop.coe_le_coe, hu_coe]
      exact hn₀.trans (hu_mono hn)
    · exact .of_forall fun n ↦ (hu_lt' n).trans hsa

end Announces

section AnnouncingSequence

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]

/-- A sequence `σ` of stopping times **announces** the random time `τ` if `σ n ω` announces `τ ω`
for every `ω` (see `Announces`). -/
structure IsAnnouncingSequence (𝓕 : Filtration ι mΩ) (σ : ℕ → Ω → WithTop ι)
    (τ : Ω → WithTop ι) : Prop where
  isStoppingTime : ∀ n, IsStoppingTime 𝓕 (σ n)
  announces : ∀ ω, Announces (σ · ω) (τ ω)

variable [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {σ : ℕ → Ω → WithTop ι}
  {τ : Ω → WithTop ι}

/-- A stopping time with an announcing sequence of stopping times is predictable. -/
theorem IsAnnouncingSequence.isPredictableTime (h : IsAnnouncingSequence 𝓕 σ τ)
    (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ := by
  have h_eq : stochIco τ (fun _ ↦ ⊤)
      = (univ ×ˢ {ω | τ ω ≤ (⊥ : ι)}) ∪ ⋂ n, stochIoo (σ n) (fun _ ↦ ⊤) := by
    ext ⟨t, ω⟩
    simp only [mem_stochIco, WithTop.coe_lt_top, and_true, mem_union, mem_prod, mem_univ,
      true_and, mem_ofPred_eq, mem_iInter, mem_stochIoo]
    exact (h.announces ω).le_coe_iff t
  rw [IsPredictableTime, h_eq]
  exact (measurableSet_predictable_univ_prod (hτ.measurableSet_le ⊥)).union
    (.iInter fun n ↦ measurableSet_predictable_stochIoo_top (h.isStoppingTime n))

/-- For a filtration which is complete for `P`, a stopping time which is almost surely announced by
a sequence of stopping times is predictable. -/
theorem isPredictableTime_of_ae_announces {P : Measure Ω} [𝓕.IsComplete P]
    (hσ : ∀ n, IsStoppingTime 𝓕 (σ n)) (h : ∀ᵐ ω ∂P, Announces (σ · ω) (τ ω))
    (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ := by
  -- the null set where `σ` does not announce `τ`; all its subsets belong to `𝓕 ⊥`
  set N := {ω | ¬ Announces (σ · ω) (τ ω)} with hN_def
  have hN : P N = 0 := ae_iff.1 h
  have hN_meas {s : Set Ω} (hs : s ⊆ N) : MeasurableSet[𝓕 ⊥] s :=
    Filtration.IsComplete.measurableSet_of_null (measure_mono_null hs hN) ⊥
  have h_eq : stochIco τ (fun _ ↦ ⊤)
      = (((univ ×ˢ {ω | τ ω ≤ (⊥ : ι)}) ∪ ⋂ n, stochIoo (σ n) (fun _ ↦ ⊤)) ∩ (univ ×ˢ Nᶜ)) ∪
        ⋂ d ∈ denseSet ι, ((univ ×ˢ (N ∩ {ω | τ ω ≤ d})) ∪ (Ioi d ×ˢ N)) := by
    ext ⟨t, ω⟩
    simp only [mem_stochIco, WithTop.coe_lt_top, and_true, mem_union, mem_inter_iff, mem_prod,
      mem_univ, true_and, mem_ofPred_eq, mem_iInter, mem_stochIoo, mem_compl_iff, mem_Ioi]
    by_cases hω : ω ∈ N
    · simp only [hω, not_true_eq_false, and_false, false_or, true_and, and_true]
      refine ⟨fun hτt d _ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hτd : τ ω ≤ d
        · exact .inl hτd
        · exact .inr (WithTop.coe_lt_coe.mp ((not_le.mp hτd).trans_le hτt))
      · by_contra hlt
        obtain ⟨d, hd, htd, hdτ⟩ := exists_mem_denseSet_coe_Ico (not_le.mp hlt)
        rcases h d hd with h1 | h1
        · exact (not_le.2 hdτ) h1
        · exact (not_lt.2 (WithTop.coe_le_coe.mp htd)) h1
    · have hω' : Announces (σ · ω) (τ ω) := not_not.mp hω
      simp only [hω, not_false_eq_true, and_true, and_false, false_and]
      refine ⟨fun hτt ↦ .inl ((hω'.le_coe_iff t).mp hτt), fun h ↦ ?_⟩
      rcases h with h | h
      · exact (hω'.le_coe_iff t).mpr h
      · exact absurd (h ⊥ (bot_mem_denseSet ι)) (by simp)
  rw [IsPredictableTime, h_eq]
  refine (((measurableSet_predictable_univ_prod (hτ.measurableSet_le ⊥)).union
    (.iInter fun n ↦ measurableSet_predictable_stochIoo_top (hσ n))).inter
    (measurableSet_predictable_univ_prod (hN_meas subset_rfl).compl)).union ?_
  refine .biInter (denseSet_countable ι) fun d _ ↦ ?_
  exact (measurableSet_predictable_univ_prod (hN_meas inter_subset_left)).union
    (measurableSet_predictable_Ioi_prod (𝓕.mono bot_le _ (hN_meas subset_rfl)))

end AnnouncingSequence

section Nat

variable {𝓕 : Filtration ℕ mΩ} {τ : Ω → ℕ∞}

/-- On `ℕ`, every time `t` is announced by the sequence `min (t - 1) n`. -/
lemma announces_min_sub_one_nat (t : ℕ∞) : Announces (fun n : ℕ ↦ (min (t - 1) n : ℕ∞)) t := by
  have h1 : Monotone (fun n : ℕ ↦ (min (t - 1) n : ℕ∞)) :=
    fun n m hnm ↦ min_le_min le_rfl (mod_cast hnm)
  have h2 (n : ℕ) : (min (t - 1) n : ℕ∞) ≤ t := (min_le_left _ _).trans tsub_le_self
  have h3 (ht : ⊥ < t) (n : ℕ) : (min (t - 1) n : ℕ∞) < t := by
    induction t using ENat.recTopCoe with
    | top => exact (min_le_right _ _).trans_lt (ENat.natCast_lt_top n)
    | coe m =>
      refine (min_le_left _ _).trans_lt ?_
      have hm : 0 < m := by
        rw [← ENat.natCast_lt_natCast]
        exact ht
      rw [← ENat.natCast_one, ← ENat.natCast_sub, ENat.natCast_lt_natCast]
      exact Nat.sub_lt hm one_pos
  have h4 (v : ℕ) (hv : (v : ℕ∞) < t) : ∃ n : ℕ, (v : ℕ∞) ≤ min (t - 1) n := by
    refine ⟨v, le_min ?_ le_rfl⟩
    induction t using ENat.recTopCoe with
    | top => simp
    | coe m =>
      have hvm : v < m := by exact_mod_cast hv
      rw [← ENat.natCast_one, ← ENat.natCast_sub, ENat.natCast_le_natCast]
      omega
  exact announces_iff.2 ⟨h1, h2, h3, h4⟩

/-- On `ℕ`, a predictable time `τ` is announced by the stopping times `min (τ - 1) n`. -/
lemma IsPredictableTime.isAnnouncingSequence_nat (hτ : IsPredictableTime 𝓕 τ) :
    IsAnnouncingSequence 𝓕 (fun n ω ↦ (min (τ ω - 1) n : ℕ∞)) τ := by
  refine ⟨fun n k ↦ ?_, fun ω ↦ announces_min_sub_one_nat (τ ω)⟩
  have h_mem : {ω | (k + 1, ω) ∈ stochIco τ (fun _ ↦ ⊤)} = {ω | τ ω ≤ ((k + 1 : ℕ) : ℕ∞)} := by
    ext ω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_lt_top _⟩⟩
  have h_eq : {ω | (min (τ ω - 1) n : ℕ∞) ≤ (k : ℕ∞)}
      = {ω | τ ω ≤ ((k + 1 : ℕ) : ℕ∞)} ∪ {_ω | n ≤ k} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, min_le_iff, tsub_le_iff_right, Nat.cast_le]
    push_cast
    rfl
  change MeasurableSet[𝓕 k] {ω | (min (τ ω - 1) n : ℕ∞) ≤ (k : ℕ∞)}
  rw [h_eq, ← h_mem]
  exact (measurableSet_prodMk_add_one_of_predictable hτ k).union (MeasurableSet.const _)

end Nat

section Examples

/-! The results of this file apply to discrete time `ℕ` and to continuous time `ℝ≥0`. -/

open scoped NNReal

example {𝓕 : Filtration ℕ mΩ} {σ : ℕ → Ω → WithTop ℕ} {τ : Ω → WithTop ℕ}
    (h : IsAnnouncingSequence 𝓕 σ τ) (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ :=
  h.isPredictableTime hτ

example {𝓕 : Filtration ℝ≥0 mΩ} {σ : ℕ → Ω → WithTop ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (h : IsAnnouncingSequence 𝓕 σ τ) (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ :=
  h.isPredictableTime hτ

example {𝓕 : Filtration ℕ mΩ} {P : Measure Ω} [𝓕.IsComplete P] {σ : ℕ → Ω → WithTop ℕ}
    {τ : Ω → WithTop ℕ} (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (h : ∀ᵐ ω ∂P, Announces (σ · ω) (τ ω)) (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ :=
  isPredictableTime_of_ae_announces hσ h hτ

example {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [𝓕.IsComplete P] {σ : ℕ → Ω → WithTop ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} (hσ : ∀ n, IsStoppingTime 𝓕 (σ n))
    (h : ∀ᵐ ω ∂P, Announces (σ · ω) (τ ω)) (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableTime 𝓕 τ :=
  isPredictableTime_of_ae_announces hσ h hτ

example {u : ℕ → WithTop ℝ≥0} {t : WithTop ℝ≥0} :
    Announces u t ↔ Monotone u ∧ (∀ n, u n ≤ t) ∧ (⊥ < t → ∀ n, u n < t) ∧
      ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < t → ∃ n, (v : WithTop ℝ≥0) ≤ u n :=
  announces_iff

end Examples

end MeasureTheory
