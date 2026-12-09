/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.QuadraticVariation

/-!
# Pathwise sums along partitions

For a càdlàg function `f` and a function `r` with `r a b = o(‖b - a‖²)` locally uniformly, the sums
`∑_{d} r (f d⁻) (f d)` along the partitions `partitionIic n t` converge to the sum of `r` over the
jumps of `f` in `[⊥, t]`, along any sequence of partitions along which the sums of the squared
increments of `f` stay bounded (`IsCadlag.tendsto_sum_partitionIic_of_isLittleO`). This is the
pathwise part of the proof of Itô's formula, applied to the remainder of the second-order Taylor
expansion.

## Main statements

* `IsCadlag.eventually_norm_sub_lt`: near a point `s`, the increments of a càdlàg function are
  small, except for the jump at `s`.
* `IsCadlag.totallyBounded_image`: a càdlàg function maps compact sets to totally bounded sets.
* `IsCadlag.eventually_norm_sub_leftStep_le`: for fine partitions, the increments of a càdlàg
  function over the cells which do not contain a large jump are small.
* `IsCadlag.tendsto_sum_partitionIic_of_isLittleO`: convergence of the sums of a remainder.
* `eq_of_forall_mem_denseSet`, `tendsto_tsum_Iic_nhdsGT`, `tendsto_setIntegral_Ioc_nhdsGT`:
  right-continuity tools, used to pass from a fixed time to all times.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 27.1.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology

section LocalEstimate

variable {X E : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X]
  [NormedAddCommGroup E] {f : X → E}

/-- **Local increments of a càdlàg function**: near a point `s`, the increments of a càdlàg function
over intervals `(a, b]` which do not contain `s` are smaller than `ε`, and the increments over
intervals which contain `s` are smaller than the norm of the jump at `s` plus `ε`. -/
lemma IsCadlag.eventually_norm_sub_lt (hf : IsCadlag f) (s : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (s, s), p.1 < p.2 →
      ‖f p.2 - f p.1‖ < (if s ∈ Set.Ioc p.1 p.2 then ‖Δ f s‖ else 0) + ε := by
  have hR : ∀ᶠ v in 𝓝[≥] s, ‖f v - f s‖ < ε / 2 := by
    have h := (continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous s)).tendsto
    filter_upwards [h.eventually (Metric.ball_mem_nhds (f s) (half_pos hε))] with v hv
    rwa [dist_eq_norm] at hv
  have hL : ∀ᶠ v in 𝓝[<] s, ‖f v - (f s - Δ f s)‖ < ε / 2 := by
    by_cases h_cov : ∃ p, p ⋖ s
    · obtain ⟨p, hp⟩ := h_cov
      rw [nhdsLT_eq_bot_iff.2 (.inr ⟨p, hp⟩)]
      exact eventually_bot
    push Not at h_cov
    rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
    · rw [nhdsLT_eq_bot_iff.2 (.inl hb)]
      exact eventually_bot
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT s
    rw [jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl]
    filter_upwards [hl.eventually (Metric.ball_mem_nhds l (half_pos hε))] with v hv
    rwa [dist_eq_norm] at hv
  have hR' := eventually_nhdsWithin_iff.1 hR
  have hL' := eventually_nhdsWithin_iff.1 hL
  rw [nhds_prod_eq]
  filter_upwards [(hR'.and hL').prod_mk (hR'.and hL')] with p ⟨⟨hRa, hLa⟩, hRb, hLb⟩ hab
  rcases le_or_gt s p.1 with hsa | has
  · rw [ite_eq_right (fun h ↦ (not_lt.2 hsa) h.1 : s ∉ Set.Ioc p.1 p.2), zero_add]
    calc ‖f p.2 - f p.1‖ = ‖(f p.2 - f s) - (f p.1 - f s)‖ := by congr 1; abel
      _ ≤ ‖f p.2 - f s‖ + ‖f p.1 - f s‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hRb (hsa.trans hab.le)) (hRa hsa)
      _ = ε := add_halves ε
  rcases lt_or_ge p.2 s with hbs | hsb
  · rw [ite_eq_right (fun h ↦ (not_le.2 hbs) h.2 : s ∉ Set.Ioc p.1 p.2), zero_add]
    calc ‖f p.2 - f p.1‖ = ‖(f p.2 - (f s - Δ f s)) - (f p.1 - (f s - Δ f s))‖ := by
          congr 1; abel
      _ ≤ ‖f p.2 - (f s - Δ f s)‖ + ‖f p.1 - (f s - Δ f s)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hLb hbs) (hLa has)
      _ = ε := add_halves ε
  · rw [ite_eq_left (Set.mem_Ioc.2 ⟨has, hsb⟩)]
    calc ‖f p.2 - f p.1‖ = ‖(f p.2 - f s) + Δ f s - (f p.1 - (f s - Δ f s))‖ := by
          congr 1; abel
      _ ≤ ‖f p.2 - f s‖ + ‖Δ f s‖ + ‖f p.1 - (f s - Δ f s)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε / 2 + ‖Δ f s‖ + ε / 2 := by
          gcongr
          exacts [hRb hsb, hLa has]
      _ = ‖Δ f s‖ + ε := by ring

end LocalEstimate

section TotallyBounded

variable {X E : Type*} [LinearOrder X] [TopologicalSpace X] [PseudoMetricSpace E] {f : X → E}

/-- **A càdlàg function maps compact sets to totally bounded sets.** -/
lemma IsCadlag.totallyBounded_image (hf : IsCadlag f) {s : Set X} (hs : IsCompact s) :
    TotallyBounded (f '' s) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  choose l hl using hf.tendsto_nhdsLT
  set U : X → Set X := fun x ↦ {v | (v < x → dist (f v) (l x) < ε) ∧ (x ≤ v → dist (f v) (f x) < ε)}
  have hU (x : X) (_ : x ∈ s) : U x ∈ 𝓝 x := by
    have hL := eventually_nhdsWithin_iff.1 ((hl x).eventually (Metric.ball_mem_nhds _ hε))
    have hR := eventually_nhdsWithin_iff.1
      ((continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous x)).tendsto.eventually
        (Metric.ball_mem_nhds _ hε))
    filter_upwards [hL, hR] with v hvL hvR using ⟨hvL, hvR⟩
  obtain ⟨T, -, hsT⟩ := hs.elim_nhds_subcover U hU
  refine ⟨(T.image l ∪ T.image f : Finset E), Finset.finite_toSet _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨x, hxT, hvx⟩ := Set.mem_iUnion₂.1 (hsT hv)
  rcases lt_or_ge v x with h | h
  · exact Set.mem_iUnion₂.2 ⟨l x, Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_image_of_mem l hxT)), hvx.1 h⟩
  · exact Set.mem_iUnion₂.2 ⟨f x, Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem f hxT)), hvx.2 h⟩

end TotallyBounded

section Variation

/-- A function whose increments are dominated by those of another function has a smaller
variation. -/
lemma eVariationOn_le_of_edist_le {α E E' : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    [PseudoEMetricSpace E'] {f : α → E} {g : α → E'} {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) ≤ edist (g x) (g y)) :
    eVariationOn f s ≤ eVariationOn g s := by
  unfold eVariationOn
  refine iSup_le fun p ↦ le_trans ?_ (le_iSup _ p)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [edist_comm, edist_comm (g _)]
  exact h _ (p.2.property.2 i) _ (p.2.property.2 (i + 1)) (p.2.property.1 (Nat.le_succ i))

/-- The variation of a function on `[a, b]` is bounded by `h b - h a` if its increments are bounded
by those of a monotone function `h`. -/
lemma eVariationOn_Icc_le_of_norm_sub_le {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    {g : α → E} {h : α → ℝ} (hh : Monotone h) (hgh : ∀ s t, s ≤ t → ‖g t - g s‖ ≤ h t - h s)
    (a b : α) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal (h b - h a) := by
  rcases le_or_gt a b with hab | hab
  · calc eVariationOn g (Set.Icc a b) ≤ eVariationOn h (Set.Icc a b) :=
          eVariationOn_le_of_edist_le fun x _ y _ hxy ↦ by
            rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, norm_sub_rev, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.2 (hh hxy))]
            exact ENNReal.ofReal_le_ofReal (hgh x y hxy)
      _ = ENNReal.ofReal (h b - h a) := by
          rw [← Set.univ_inter (Set.Icc a b),
            (hh.monotoneOn _).eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b)]
  · rw [eVariationOn.subsingleton g (by simp [Set.Icc_eq_empty_of_lt hab])]
    exact zero_le

/-- A function whose increments are dominated by those of a monotone real function has locally
bounded variation. -/
lemma locallyBoundedVariationOn_of_norm_sub_le {α E : Type*} [LinearOrder α]
    [SeminormedAddCommGroup E] {g : α → E} {h : α → ℝ} (hh : Monotone h)
    (hgh : ∀ s t, s ≤ t → ‖g t - g s‖ ≤ h t - h s) :
    LocallyBoundedVariationOn g Set.univ := fun a b _ _ ↦ by
  rw [Set.univ_inter]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_Icc_le_of_norm_sub_le hh hgh a b)

/-- A function whose increments are dominated by those of a right-continuous real function is
right-continuous. -/
lemma isRightContinuous_of_norm_sub_le {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [SeminormedAddCommGroup E] {g : α → E} {h : α → ℝ} (hh : IsRightContinuous h)
    (hgh : ∀ s t, s ≤ t → ‖g t - g s‖ ≤ h t - h s) :
    IsRightContinuous g := by
  intro t
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun u hu ↦ hgh t u (le_of_lt hu)) ?_
  simpa using (hh t).tendsto.sub_const (h t)

end Variation

namespace ProbabilityTheory

section LeftStep

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

lemma leftStep_le_self (G : Finset ι) (s : ι) : leftStep G s ≤ s := by
  rcases eq_or_ne s ⊥ with rfl | hs
  · rw [leftStep_bot]
  · exact (leftStep_lt hs).le

/-- On the interval `(d⁻, d]` of a finite set `G`, the left step is constant. -/
lemma leftStep_eq_of_mem_Ioc {G : Finset ι} {d s : ι} (hs : s ∈ Set.Ioc (leftStep G d) d) :
    leftStep G s = leftStep G d := by
  simp only [leftStep]
  congr 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_filter]
  refine or_congr_right ⟨fun ⟨hx, hxs⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxd⟩ ↦ ⟨hx, ?_⟩⟩
  · rcases hs.2.lt_or_eq with h | h
    · exact hxs.trans h
    · exact h ▸ hxs
  · exact (le_leftStep hx hxd).trans_lt hs.1

/-- The intervals `(d⁻, d]` for `d` in a finite set are pairwise disjoint. -/
lemma pairwise_disjoint_Ioc_leftStep (G : Finset ι) :
    Set.Pairwise (↑G) (Disjoint on fun d ↦ Set.Ioc (leftStep G d) d) := by
  intro d hd d' hd' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (le_leftStep hd h)
  · exact (Set.Ioc_disjoint_Ioc_of_le (le_leftStep hd' h)).symm

/-- The intervals `(d⁻, d]` for `d` in a finite set containing `t` cover `(⊥, t]`, if all the points
of the set are below `t`. -/
lemma iUnion_Ioc_leftStep {G : Finset ι} {t : ι} (ht : t ∈ G) (hle : ∀ d ∈ G, d ≤ t) :
    ⋃ d ∈ G, Set.Ioc (leftStep G d) d = Set.Ioc ⊥ t := by
  classical
  ext s
  simp only [Set.mem_iUnion, Set.mem_Ioc, exists_prop]
  constructor
  · rintro ⟨d, hd, hds, hsd⟩
    exact ⟨bot_le.trans_lt hds, hsd.trans (hle d hd)⟩
  · rintro ⟨hs, hst⟩
    have hne : ({d ∈ G | s ≤ d}).Nonempty := ⟨t, Finset.mem_filter.2 ⟨ht, hst⟩⟩
    set d := ({d ∈ G | s ≤ d}).min' hne
    have hd := Finset.mem_filter.1 (({d ∈ G | s ≤ d}).min'_mem hne)
    refine ⟨d, hd.1, ?_, hd.2⟩
    refine (Finset.max'_lt_iff _ _).2 fun j hj ↦ ?_
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hs
    · obtain ⟨hjG, hjd⟩ := Finset.mem_filter.1 hj
      by_contra h
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨hjG, not_lt.1 h⟩)) (not_le.2 hjd)

/-- Removing from a finite set the points above `s` does not change the left steps of the points
`d ≤ s`. -/
lemma leftStep_filter_le {G : Finset ι} {d s : ι} (hds : d ≤ s) :
    leftStep (G.filter (· ≤ s)) d = leftStep G d := by
  simp only [leftStep]
  congr 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_filter]
  exact or_congr_right ⟨fun ⟨⟨hx, _⟩, hxd⟩ ↦ ⟨hx, hxd⟩,
    fun ⟨hx, hxd⟩ ↦ ⟨⟨hx, hxd.le.trans hds⟩, hxd⟩⟩

end LeftStep

section SumSqIncrement

variable {ι E : Type*} [ConditionallyCompleteLinearOrderBot ι] [NormedAddCommGroup E]

lemma toReal_sumSqIncrement (f : ι → E) (D : Finset ι) :
    (sumSqIncrement f D).toReal = ∑ d ∈ D, ‖f d - f (leftStep D d)‖ ^ 2 := by
  rw [sumSqIncrement, ENNReal.toReal_sum fun d _ ↦ by finiteness]
  simp_rw [ENNReal.toReal_pow, toReal_eNorm]

lemma sumSqIncrement_eq_ofReal (f : ι → E) (D : Finset ι) :
    sumSqIncrement f D = ENNReal.ofReal (∑ d ∈ D, ‖f d - f (leftStep D d)‖ ^ 2) := by
  rw [← toReal_sumSqIncrement, ENNReal.ofReal_toReal]
  exact ENNReal.sum_ne_top.2 fun _ _ ↦ by finiteness

end SumSqIncrement

section Pathwise

variable {ι E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [NormedAddCommGroup E] {f : ι → E}

/-- In the partition `partitionIic n t`, a point `s ≤ t` belongs to the cell `(d⁻, d]` if and only
if `d` is the right step of `s`. -/
lemma rightStep_eq_of_mem_Ioc {n : ℕ} {s t d : ι} (hst : s ≤ t) (hd : d ∈ partitionIic n t)
    (hs : s ∈ Set.Ioc (leftStep (partitionIic n t) d) d) :
    rightStep n t s = d := by
  obtain ⟨h_mem, hs_le, h_min⟩ := rightStep_spec (n := n) hst
  refine le_antisymm (h_min d hd hs.2) (not_lt.1 fun h ↦ ?_)
  exact absurd ((le_leftStep h_mem h).trans_lt hs.1) (not_lt.2 hs_le)

/-- **Small increments away from the large jumps**: for a càdlàg function `f`, if a set `T`
contains all the times `s ≤ t` at which `f` jumps by more than `δ / 3`, then for `n` large enough,
the increments of `f` over the cells `(d⁻, d]` of the partition `partitionIic n t` which do not
meet `T` are at most `δ`. -/
lemma _root_.IsCadlag.eventually_norm_sub_leftStep_le (hf : IsCadlag f) (t : ι) {δ : ℝ}
    (hδ : 0 < δ) {T : Set ι} (hT : ∀ s ≤ t, δ / 3 < ‖Δ f s‖ → s ∈ T) :
    ∀ᶠ n in atTop, ∀ d ∈ partitionIic n t,
      (∀ s ∈ T, s ∉ Set.Ioc (leftStep (partitionIic n t) d) d) →
        ‖f d - f (leftStep (partitionIic n t) d)‖ ≤ δ := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop h
  have hbad (k : ℕ) : ∃ b ∈ partitionIic (φ k) t, ∃ a, a = leftStep (partitionIic (φ k) t) b ∧
      (∀ s ∈ T, s ∉ Set.Ioc a b) ∧ δ < ‖f b - f a‖ := by
    have h := hφP k
    push Not at h
    obtain ⟨b, hb, hbT, hb_lt⟩ := h
    exact ⟨b, hb, _, rfl, hbT, hb_lt⟩
  choose b hb_mem a ha_eq hb_T hb_lt using hbad
  have hb_le (k : ℕ) : b k ≤ t := le_of_mem_partitionIic (hb_mem k)
  have hab (k : ℕ) : a k < b k := by
    rw [ha_eq]
    refine leftStep_lt fun h ↦ ?_
    have := hb_lt k
    rw [ha_eq, h, leftStep_bot, sub_self, norm_zero] at this
    exact absurd this (not_lt.2 hδ.le)
  -- extract converging subsequences of the endpoints of the cells
  have hKt : IsCompact (Set.Iic t) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  obtain ⟨⟨a₀, b₀⟩, -, ψ, hψ, hlim⟩ := (hKt.prod hKt).tendsto_subseq
    (x := fun k ↦ (a k, b k)) fun k ↦ ⟨((hab k).le.trans (hb_le k) : a k ≤ t), hb_le k⟩
  have ha : Tendsto (fun k ↦ a (ψ k)) atTop (𝓝 a₀) := (continuous_fst.tendsto _).comp hlim
  have hb : Tendsto (fun k ↦ b (ψ k)) atTop (𝓝 b₀) := (continuous_snd.tendsto _).comp hlim
  have hb₀t : b₀ ≤ t := le_of_tendsto' hb fun k ↦ hb_le _
  have hφψ : Tendsto (fun k ↦ φ (ψ k)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  rcases (le_of_tendsto_of_tendsto' ha hb fun k ↦ (hab (ψ k)).le).eq_or_lt with h_eq | h_lt
  · -- the cells shrink to a point: use the local estimate at that point
    subst h_eq
    obtain ⟨k, hk⟩ := ((ha.prodMk_nhds hb).eventually
      (hf.eventually_norm_sub_lt a₀ (ε := δ / 3) (by positivity))).exists
    have h := hk (hab (ψ k))
    dsimp only at h
    split_ifs at h with hmem
    · have hjump : ‖Δ f a₀‖ ≤ δ / 3 :=
        not_lt.1 fun hj ↦ hb_T (ψ k) a₀ (hT a₀ hb₀t hj) hmem
      linarith [hb_lt (ψ k)]
    · linarith [hb_lt (ψ k)]
  · -- the open interval `(a₀, b₀)` is empty
    have h_empty (c : ι) (hac : a₀ < c) (hcb : c < b₀) : False := by
      obtain ⟨c', hc'_mem, hc'⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo ⟨c, hac, hcb⟩
      obtain ⟨k, hk1, hk2, hk3⟩ := ((hφψ.eventually (eventually_mem_partitionIic hc'_mem
        (hc'.2.le.trans hb₀t))).and ((ha.eventually (gt_mem_nhds hc'.1)).and
        (hb.eventually (lt_mem_nhds hc'.2)))).exists
      have := le_leftStep hk1 hk3
      rw [← ha_eq] at this
      exact absurd this (not_le.2 hk2)
    have hcov : a₀ ⋖ b₀ := ⟨h_lt, fun c hac hcb ↦ h_empty c hac hcb⟩
    have ha₀_mem : a₀ ∈ denseSet ι :=
      mem_denseSet_of_nhdsGT_eq_bot (nhdsGT_eq_bot_iff.2 (.inr ⟨b₀, hcov⟩))
    have hb₀_mem : b₀ ∈ denseSet ι :=
      mem_denseSet_of_nhdsLT_eq_bot (nhdsLT_eq_bot_iff.2 (.inr ⟨a₀, hcov⟩))
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ((hφψ.eventually (eventually_mem_partitionIic ha₀_mem
      (h_lt.le.trans hb₀t))).and ((hφψ.eventually (eventually_mem_partitionIic hb₀_mem hb₀t)).and
      ((ha.eventually (gt_mem_nhds h_lt)).and (hb.eventually (lt_mem_nhds h_lt))))).exists
    -- the cell is `(a₀, b₀]`
    have hak : a (ψ k) = a₀ := by
      refine le_antisymm (hcov.le_of_lt hk3) ?_
      rw [ha_eq]
      exact le_leftStep hk1 hk4
    have hbk : b (ψ k) = b₀ := by
      refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hcov.ge_of_gt hk4)
      have := le_leftStep hk2 hlt
      rw [← ha_eq, hak] at this
      exact absurd this (not_le.2 h_lt)
    have hmem : b₀ ∈ T := by
      refine hT b₀ hb₀t ?_
      rw [jump_of_covBy hcov, ← hbk, ← hak]
      linarith [hb_lt (ψ k)]
    exact hb_T (ψ k) b₀ hmem ⟨hak ▸ h_lt, hbk.ge⟩

/-- The values of a càdlàg function on `[⊥, T]` and its left values there lie in the closure of
its image of `[⊥, T]`. -/
lemma _root_.IsCadlag.sub_jump_mem_closure_image (hf : IsCadlag f) {s T : ι} (hs : s ≤ T) :
    f s - Δ f s ∈ closure (f '' Set.Iic T) :=
  isClosed_closure.mem_of_tendsto (hf.tendsto_leftStep_partitionIic hs)
    (Eventually.of_forall fun _ ↦ subset_closure ⟨_, (leftStep_le_self _ _).trans hs, rfl⟩)

omit [SecondCountableTopology ι] in
/-- A càdlàg function with values in a complete space maps `[⊥, T]` to a relatively compact set. -/
lemma _root_.IsCadlag.isCompact_closure_image_Iic [CompleteSpace E] (hf : IsCadlag f) (T : ι) :
    IsCompact (closure (f '' Set.Iic T)) := by
  have hKT : IsCompact (Set.Iic T) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  exact TotallyBounded.isCompact_of_isClosed
    (totallyBounded_closure.2 (hf.totallyBounded_image hKT)) isClosed_closure

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- If the sum of the squared jumps of `f` on `[⊥, T]` is finite, the squared norms of the jumps are
summable. -/
lemma summable_norm_jump_sq {T : ι} (h : ∑' s : Set.Iic T, ‖Δ f s‖ₑ ^ 2 ≠ ∞) :
    Summable fun s : Set.Iic T ↦ ‖Δ f s‖ ^ 2 := by
  have := ENNReal.summable_toReal h
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using this

variable {G : Type*} [NormedAddCommGroup G]

/-- If the squared jumps of a càdlàg function `f` on `[⊥, T]` are summable and `r a b = o(‖b - a‖²)`
uniformly on compact sets, the values of `r` on the jumps of `f` are absolutely summable. -/
lemma _root_.IsCadlag.summable_norm_of_isLittleO [CompleteSpace E] (hf : IsCadlag f) (T : ι)
    {r : E → E → G}
    (hr : ∀ K : Set E, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ δ →
      ‖r a b‖ ≤ ε * ‖b - a‖ ^ 2)
    (h_sq : Summable fun s : Set.Iic T ↦ ‖Δ f s‖ ^ 2) :
    Summable fun s : Set.Iic T ↦ ‖r (f s - Δ f s) (f s)‖ := by
  obtain ⟨δ₁, hδ₁, hr₁⟩ := hr _ (hf.isCompact_closure_image_Iic T) 1 one_pos
  have h_small : {s : Set.Iic T | δ₁ < ‖Δ f s‖}.Finite := by
    refine (Filter.eventually_cofinite.1 (h_sq.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (pow_pos hδ₁ 2)))).subset fun s hs ↦ ?_
    exact not_lt.2 (pow_le_pow_left₀ hδ₁.le (le_of_lt hs) 2)
  refine Summable.of_norm_bounded_eventually h_sq ?_
  filter_upwards [h_small.compl_mem_cofinite] with s hs
  have := hr₁ _ (hf.sub_jump_mem_closure_image s.prop) _ (subset_closure ⟨s, s.prop, rfl⟩)
    (by rw [sub_sub_cancel]; exact not_lt.1 hs)
  rw [sub_sub_cancel, one_mul] at this
  rwa [norm_norm]

variable [CompleteSpace E] [CompleteSpace G]

/-- **Pathwise convergence of the sums of a remainder** (Métivier, 27.1): let `f` be a càdlàg
function and let `r` be a continuous function such that `r a b = o(‖b - a‖²)` uniformly on compact
sets. Along any sequence of partitions `partitionIic n t` along which the sums of the squared
increments of `f` stay bounded, the sums `∑_{d} r (f d⁻) (f d)` converge to the sum of `r` over the
jumps of `f` in `[⊥, t]`. -/
theorem _root_.IsCadlag.tendsto_sum_partitionIic_of_isLittleO (hf : IsCadlag f) (t : ι)
    {r : E → E → G} (hr_cont : Continuous (uncurry r))
    (hr : ∀ K : Set E, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ δ →
      ‖r a b‖ ≤ ε * ‖b - a‖ ^ 2)
    {l : Filter ℕ} (hl : l ≤ atTop) {B : ℝ}
    (hB : ∀ᶠ n in l, ∑ d ∈ partitionIic n t, ‖f d - f (leftStep (partitionIic n t) d)‖ ^ 2 ≤ B) :
    Tendsto (fun n ↦ ∑ d ∈ partitionIic n t, r (f (leftStep (partitionIic n t) d)) (f d)) l
      (𝓝 (∑' s : Set.Iic t, r (f s - Δ f s) (f s))) := by
  classical
  rcases l.eq_or_neBot with rfl | hl_ne
  · exact tendsto_bot
  -- the compact set of the values of `f` and of its left limits on `[⊥, t]`
  set K := closure (f '' Set.Iic t)
  have hK : IsCompact K := hf.isCompact_closure_image_Iic t
  have hfK (s : ι) (hs : s ≤ t) : f s ∈ K := subset_closure ⟨s, hs, rfl⟩
  -- the jumps are square summable
  have hB0 : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hB.exists
    exact (Finset.sum_nonneg fun _ _ ↦ by positivity).trans hn
  have h_sq : Summable (fun s : Set.Iic t ↦ ‖Δ f s‖ ^ 2) := by
    have h1 := hf.tsum_enorm_jump_sq_le_liminf t
    have h2 : liminf (fun n ↦ sumSqIncrement f (partitionIic n t)) atTop ≤ ENNReal.ofReal B := by
      refine liminf_le_of_frequently_le' ((hB.mono fun n hn ↦ ?_).frequently.filter_mono hl)
      rw [sumSqIncrement_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal hn
    exact summable_norm_jump_sq ((h1.trans h2).trans_lt ENNReal.ofReal_lt_top).ne
  have h_small (δ : ℝ) (hδ : 0 < δ) : {s : Set.Iic t | δ < ‖Δ f s‖}.Finite := by
    refine (Filter.eventually_cofinite.1 (h_sq.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (pow_pos hδ 2)))).subset fun s hs ↦ ?_
    exact not_lt.2 (pow_le_pow_left₀ hδ.le (le_of_lt hs) 2)
  -- the values of `r` on the jumps are summable
  have h_sum : Summable (fun s : Set.Iic t ↦ r (f s - Δ f s) (f s)) :=
    (hf.summable_norm_of_isLittleO t hr h_sq).of_norm
  -- the main estimate
  set J := ∑' s : Set.Iic t, r (f s - Δ f s) (f s)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (3 + B)
  have hη : 0 < η := div_pos hε (by linarith)
  have hηε : η * (2 + B) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δ, hδ, hrδ⟩ := hr K hK η hη
  -- a finite set of jump times containing the large jumps, outside of which the sum is small
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨T, hT_sub, hT_tail⟩ : ∃ T : Finset (Set.Iic t), (h_small _ hδ3).toFinset ⊆ T ∧
      ‖∑ s ∈ T, r (f s - Δ f s) (f s) - J‖ < η := by
    have h_tendsto : Tendsto (fun T : Finset (Set.Iic t) ↦ ∑ s ∈ T, r (f s - Δ f s) (f s)) atTop
        (𝓝 J) := h_sum.hasSum
    obtain ⟨T, hT1, hT2⟩ := ((h_tendsto.eventually (Metric.ball_mem_nhds J hη)).and
      (eventually_ge_atTop (h_small _ hδ3).toFinset)).exists
    exact ⟨T, hT2, by rwa [dist_eq_norm] at hT1⟩
  set S : Finset ι := T.map (Embedding.subtype _) with hS
  have hS_le (s : ι) (hs : s ∈ S) : s ≤ t := by
    obtain ⟨⟨s', hs'⟩, -, rfl⟩ := Finset.mem_map.1 hs
    exact hs'
  have hS_sum : ∑ s ∈ S, r (f s - Δ f s) (f s) = ∑ s ∈ T, r (f s - Δ f s) (f s) := by
    rw [hS, Finset.sum_map]
    rfl
  have hS_big (s : ι) (hs : s ≤ t) (hjump : δ / 3 < ‖Δ f s‖) : s ∈ (S : Set ι) := by
    refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨s, hs⟩, hT_sub ?_, rfl⟩)
    exact (Set.Finite.mem_toFinset _).2 hjump
  -- the cells containing the points of `S`
  have h_lim : Tendsto (fun n ↦ ∑ s ∈ S, r (f (leftStep (partitionIic n t) s))
      (f (rightStep n t s))) atTop (𝓝 (∑ s ∈ S, r (f s - Δ f s) (f s))) := by
    refine tendsto_finsetSum _ fun s hs ↦ ?_
    exact (hr_cont.tendsto _).comp ((hf.tendsto_leftStep_partitionIic (hS_le s hs)).prodMk_nhds
      (hf.tendsto_rightStep (hS_le s hs)))
  have h_inj : ∀ᶠ n in atTop, Set.InjOn (rightStep n t) S := by
    have h_pairs : ∀ p ∈ S ×ˢ S, ∀ᶠ n in atTop, p.1 < p.2 → rightStep n t p.1 < p.2 :=
      fun p hp ↦ by
        by_cases h : p.1 < p.2
        · filter_upwards [eventually_rightStep_lt (hS_le _ (Finset.mem_product.1 hp).1) h]
            with n hn _ using hn
        · exact .of_forall fun n h' ↦ absurd h' h
    filter_upwards [(eventually_all_finset _).2 h_pairs] with n hn
    intro s hs s' hs' h_eq
    by_contra h_ne
    rcases lt_or_gt_of_ne h_ne with h | h
    · have := hn (s, s') (Finset.mem_product.2 ⟨hs, hs'⟩) h
      exact absurd (h_eq ▸ this) (not_lt.2 (rightStep_spec (hS_le s' hs')).2.1)
    · have := hn (s', s) (Finset.mem_product.2 ⟨hs', hs⟩) h
      exact absurd (h_eq.symm ▸ this) (not_lt.2 (rightStep_spec (hS_le s hs)).2.1)
  filter_upwards [hB, hl (h_lim.eventually (Metric.ball_mem_nhds _ hη)), hl h_inj,
    hl (hf.eventually_norm_sub_leftStep_le t hδ hS_big)] with n hn hn_lim hn_inj hn_small
  set P := partitionIic n t
  set Q := S.image (rightStep n t)
  have hQP : Q ⊆ P := fun d hd ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
    exact (rightStep_spec (hS_le s hs)).1
  -- the sum over the cells containing a point of `S`
  have hQ_sum : ∑ d ∈ Q, r (f (leftStep P d)) (f d)
      = ∑ s ∈ S, r (f (leftStep P s)) (f (rightStep n t s)) := by
    rw [Finset.sum_image hn_inj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [leftStep_rightStep (hS_le s hs)]
  -- the sum over the other cells
  have h_rest : ‖∑ d ∈ P \ Q, r (f (leftStep P d)) (f d)‖ ≤ η * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ P \ Q, ‖r (f (leftStep P d)) (f d)‖
        ≤ ∑ d ∈ P \ Q, η * ‖f d - f (leftStep P d)‖ ^ 2 := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          obtain ⟨hdP, hdQ⟩ := Finset.mem_sdiff.1 hd
          have hd_le : d ≤ t := le_of_mem_partitionIic hdP
          refine hrδ _ (hfK _ ((leftStep_le_self _ _).trans hd_le)) _ (hfK _ hd_le)
            (hn_small d hdP fun s hs hs_mem ↦ hdQ ?_)
          exact Finset.mem_image.2 ⟨s, hs, rightStep_eq_of_mem_Ioc (hS_le s hs) hdP hs_mem⟩
      _ ≤ η * ∑ d ∈ P, ‖f d - f (leftStep P d)‖ ^ 2 := by
          rw [← Finset.mul_sum]
          gcongr
          exact Finset.sdiff_subset
      _ ≤ η * B := by gcongr
  rw [dist_eq_norm, ← Finset.sum_sdiff hQP, hQ_sum]
  rw [dist_eq_norm, hS_sum] at hn_lim
  calc ‖∑ d ∈ P \ Q, r (f (leftStep P d)) (f d)
        + ∑ s ∈ S, r (f (leftStep P s)) (f (rightStep n t s)) - J‖
      = ‖∑ d ∈ P \ Q, r (f (leftStep P d)) (f d)
        + (∑ s ∈ S, r (f (leftStep P s)) (f (rightStep n t s))
          - ∑ s ∈ T, r (f s - Δ f s) (f s))
        + (∑ s ∈ T, r (f s - Δ f s) (f s) - J)‖ := by congr 1; abel
    _ ≤ η * B + η + η := (norm_add₃_le).trans (by gcongr)
    _ = η * (2 + B) := by ring
    _ < ε := hηε

end Pathwise

section Order

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- A neighbourhood of `u` at its right, when `u` is not isolated from the right, contains points
of the countable dense set `denseSet ι` strictly above `u`. -/
lemma exists_mem_denseSet_of_mem_nhdsGT {u : ι} {S : Set ι} (hS : S ∈ 𝓝[>] u)
    [hne : (𝓝[>] u).NeBot] :
    ∃ s ∈ denseSet ι, s ∈ S ∧ u < s := by
  obtain ⟨U, hU, huU, hUS⟩ := mem_nhdsWithin.1 hS
  have h_ne : (U ∩ Set.Ioi u).Nonempty :=
    Filter.nonempty_of_mem (Set.inter_comm _ _ ▸ inter_mem_nhdsWithin _ (hU.mem_nhds huU))
  obtain ⟨s, hsU, hs⟩ := (denseSet_dense ι).inter_open_nonempty _ (hU.inter isOpen_Ioi) h_ne
  exact ⟨s, hs, hUS hsU, hsU.2⟩

/-- Every point lies below a point of the countable dense set. -/
lemma exists_mem_denseSet_le (t : ι) : ∃ T ∈ denseSet ι, t ≤ T := by
  rcases (𝓝[>] t).eq_or_neBot with h | h
  · exact ⟨t, mem_denseSet_of_nhdsGT_eq_bot h, le_rfl⟩
  · obtain ⟨s, hs, -, hts⟩ := exists_mem_denseSet_of_mem_nhdsGT (u := t) (S := Set.univ) univ_mem
    exact ⟨s, hs, hts.le⟩

/-- A right-continuous real function which is monotone on the countable dense set `denseSet ι` is
monotone. -/
lemma monotone_of_isRightContinuous_of_denseSet {f : ι → ℝ} (hf : IsRightContinuous f)
    (h : ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t → f s ≤ f t) :
    Monotone f := by
  intro u v huv
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  -- a point of the dense set in `[u, v)` at which `f` is close to `f u`
  obtain ⟨s, hs, hsv, hfs⟩ : ∃ s ∈ denseSet ι, s ≤ v ∧ f u < f s + ε / 2 := by
    rcases (𝓝[>] u).eq_or_neBot with h_bot | h_ne
    · exact ⟨u, mem_denseSet_of_nhdsGT_eq_bot h_bot, huv.le, by linarith⟩
    have h1 : {w | f u - ε / 2 < f w} ∈ 𝓝[>] u :=
      (hf u).eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨s, hs, ⟨hfs, hsv⟩, -⟩ :=
      exists_mem_denseSet_of_mem_nhdsGT (inter_mem h1 (Ioo_mem_nhdsGT huv))
    exact ⟨s, hs, hsv.2.le, by simp only [Set.mem_ofPred_eq] at hfs; linarith⟩
  -- a point of the dense set in `[v, ∞)` at which `f` is close to `f v`
  obtain ⟨t, ht, hvt, hft⟩ : ∃ t ∈ denseSet ι, v ≤ t ∧ f t < f v + ε / 2 := by
    rcases (𝓝[>] v).eq_or_neBot with h_bot | h_ne
    · exact ⟨v, mem_denseSet_of_nhdsGT_eq_bot h_bot, le_rfl, by linarith⟩
    have h1 : {w | f w < f v + ε / 2} ∈ 𝓝[>] v :=
      (hf v).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨t, ht, hft, hvt⟩ := exists_mem_denseSet_of_mem_nhdsGT h1
    exact ⟨t, ht, hvt.le, hft⟩
  linarith [h s hs t ht (hsv.trans hvt)]

end Order

section RightContinuity

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι]

/-- At a point which is not isolated from the right, the points of the dense set at its right
accumulate. -/
lemma neBot_nhdsGT_inf_principal_denseSet {t : ι} [(𝓝[>] t).NeBot] :
    (𝓝[>] t ⊓ 𝓟 (denseSet ι)).NeBot := by
  refine inf_principal_neBot_iff.2 fun S hS ↦ ?_
  obtain ⟨s, hs, hsS, -⟩ := exists_mem_denseSet_of_mem_nhdsGT hS
  exact ⟨s, hsS, hs⟩

/-- **A right-continuous function takes values in the closure of its values on the dense set.** -/
lemma mem_closure_image_denseSet {M : Type*} [TopologicalSpace M] {f : ι → M}
    (hf : ∀ t, ContinuousWithinAt f (Set.Ioi t) t) (t : ι) :
    f t ∈ closure (f '' denseSet ι) := by
  rcases (𝓝[>] t).eq_or_neBot with h_bot | h_ne
  · exact subset_closure ⟨t, mem_denseSet_of_nhdsGT_eq_bot h_bot, rfl⟩
  have := neBot_nhdsGT_inf_principal_denseSet (t := t)
  exact mem_closure_of_tendsto ((hf t).tendsto.mono_left inf_le_left)
    (eventually_inf_principal.2 (Eventually.of_forall fun d hd ↦ ⟨d, hd, rfl⟩))

/-- **Two right-continuous functions which agree on the dense set `denseSet ι` agree.** -/
lemma eq_of_forall_mem_denseSet {M : Type*} [TopologicalSpace M] [T2Space M] {f g : ι → M}
    (hf : ∀ t, ContinuousWithinAt f (Set.Ioi t) t) (hg : ∀ t, ContinuousWithinAt g (Set.Ioi t) t)
    (h : ∀ d ∈ denseSet ι, f d = g d) (t : ι) :
    f t = g t := by
  rcases (𝓝[>] t).eq_or_neBot with h_bot | h_ne
  · exact h t (mem_denseSet_of_nhdsGT_eq_bot h_bot)
  have := neBot_nhdsGT_inf_principal_denseSet (t := t)
  have hfg : f =ᶠ[𝓝[>] t ⊓ 𝓟 (denseSet ι)] g :=
    eventually_inf_principal.2 (Eventually.of_forall fun d hd ↦ h d hd)
  exact tendsto_nhds_unique (((hf t).tendsto.mono_left inf_le_left).congr' hfg)
    ((hg t).tendsto.mono_left inf_le_left)

omit [SecondCountableTopology ι] in
/-- **Right-continuity of sums over `[⊥, t]`**: for a function `g` which is absolutely summable on
`[⊥, T]`, the sums `∑_{s ≤ u} g s` converge to `∑_{s ≤ t} g s` as `u` decreases to `t < T`. -/
lemma tendsto_tsum_Iic_nhdsGT {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] {g : ι → G}
    {t T : ι} (htT : t < T) (hg : Summable fun s : Set.Iic T ↦ ‖g s‖) :
    Tendsto (fun u ↦ ∑' s : Set.Iic u, g s) (𝓝[>] t) (𝓝 (∑' s : Set.Iic t, g s)) := by
  simp_rw [_root_.tsum_subtype]
  refine tendsto_tsum_of_dominated_convergence (bound := (Set.Iic T).indicator fun s ↦ ‖g s‖)
    (summable_subtype_iff_indicator.1 hg) (fun s ↦ ?_) ?_
  · by_cases hs : s ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
      rw [Set.indicator_of_mem (Set.mem_Iic.2 hs), Set.indicator_of_mem (hs.trans hu.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(gt_mem_nhds (not_le.1 hs)).filter_mono nhdsWithin_le_nhds] with u hu
      rw [Set.indicator_of_notMem (Set.notMem_Iic.2 (not_le.1 hs)),
        Set.indicator_of_notMem (Set.notMem_Iic.2 hu)]
  · filter_upwards [(gt_mem_nhds htT).filter_mono nhdsWithin_le_nhds] with u hu s
    rw [norm_indicator_eq_indicator_norm]
    exact Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.2 hu.le)
      (fun _ ↦ norm_nonneg _) s

/-- A function right-continuous at `t` and nonpositive at the points of the dense set of a set `S`
containing `t` and a right neighbourhood of `t` is nonpositive at `t`. -/
lemma le_zero_of_forall_mem_denseSet {f : ι → ℝ} {t : ι} (hf : ContinuousWithinAt f (Set.Ioi t) t)
    {S : Set ι} (htS : t ∈ S) (hS : S ∈ 𝓝[>] t) (h : ∀ d ∈ denseSet ι, d ∈ S → f d ≤ 0) :
    f t ≤ 0 := by
  rcases (𝓝[>] t).eq_or_neBot with h_bot | h_ne
  · exact h t (mem_denseSet_of_nhdsGT_eq_bot h_bot) htS
  have h_ne' : (𝓝[>] t ⊓ 𝓟 (denseSet ι ∩ S)).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU ↦ ?_
    obtain ⟨s, hs, hsU, -⟩ := exists_mem_denseSet_of_mem_nhdsGT (inter_mem hU hS)
    exact ⟨s, hsU.1, hs, hsU.2⟩
  exact le_of_tendsto (hf.tendsto.mono_left inf_le_left)
    (eventually_inf_principal.2 (Eventually.of_forall
      fun d (hd : d ∈ denseSet ι ∩ S) ↦ h d hd.1 hd.2))

/-- **Extending an increment bound from the dense set**: if `‖g t - g s‖ ≤ h t - h s` for all points
`s ≤ t` of the dense set and `g`, `h` are right-continuous, the bound holds for all `s ≤ t`. -/
lemma norm_sub_le_of_forall_mem_denseSet {E : Type*} [SeminormedAddCommGroup E] {g : ι → E}
    {h : ι → ℝ} (hg : ∀ t, ContinuousWithinAt g (Set.Ioi t) t) (hh : IsRightContinuous h)
    (hgh : ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t → ‖g t - g s‖ ≤ h t - h s) {s t : ι}
    (hst : s ≤ t) :
    ‖g t - g s‖ ≤ h t - h s := by
  -- first for `s` in the dense set
  have key (s t : ι) (hs : s ∈ denseSet ι) (hst : s ≤ t) : ‖g t - g s‖ ≤ h t - h s := by
    have := le_zero_of_forall_mem_denseSet (f := fun u ↦ ‖g u - g s‖ - (h u - h s))
      (((hg t).sub continuousWithinAt_const).norm.sub ((hh t).sub continuousWithinAt_const))
      (S := Set.Ici s) hst (mem_of_superset self_mem_nhdsWithin fun u hu ↦ hst.trans hu.le)
      fun d hd hsd ↦ by have := hgh s hs d hd hsd; linarith
    linarith
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have := le_zero_of_forall_mem_denseSet (f := fun u ↦ ‖g t - g u‖ - (h t - h u))
    ((continuousWithinAt_const.sub (hg s)).norm.sub (continuousWithinAt_const.sub (hh s)))
    (S := Set.Iio t) hlt (mem_of_superset (Ioo_mem_nhdsGT hlt) fun u hu ↦ hu.2)
    fun d hd hdt ↦ by have := key d t hd hdt.le; linarith
  linarith

variable [MeasurableSpace ι] [OpensMeasurableSpace ι]

/-- **Right-continuity of integrals over `(⊥, t]`**: for a function `h` integrable on `(⊥, T]`, the
integrals `∫_{(⊥, u]} h dμ` converge to `∫_{(⊥, t]} h dμ` as `u` decreases to `t < T`. -/
lemma tendsto_setIntegral_Ioc_nhdsGT {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure ι} {h : ι → G} {t T : ι} (htT : t < T) (hh : IntegrableOn h (Set.Ioc ⊥ T) μ) :
    Tendsto (fun u ↦ ∫ s in Set.Ioc ⊥ u, h s ∂μ) (𝓝[>] t) (𝓝 (∫ s in Set.Ioc ⊥ t, h s ∂μ)) := by
  have h_eq (u : ι) (hu : u ≤ T) : ∫ s in Set.Ioc ⊥ u, h s ∂μ
      = ∫ s in Set.Ioc ⊥ T, (Set.Ioc ⊥ u).indicator h s ∂μ := by
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_right hu)]
  have hT : ∀ᶠ u in 𝓝[>] t, u ≤ T :=
    ((gt_mem_nhds htT).filter_mono nhdsWithin_le_nhds).mono fun _ hu ↦ hu.le
  rw [h_eq t htT.le]
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun u ↦ (Set.Ioc ⊥ u).indicator h)
    (fun s ↦ ‖h s‖)
    (Eventually.of_forall fun u ↦ hh.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun u ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self _ _)
    hh.norm (ae_of_all _ fun s ↦ ?_)).congr' ?_
  · by_cases hs : s ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
      simp only [Set.indicator_apply, Set.mem_Ioc, hs, hs.trans hu.le, and_true]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(gt_mem_nhds (not_le.1 hs)).filter_mono nhdsWithin_le_nhds] with u hu
      simp only [Set.indicator_apply, Set.mem_Ioc, hs, not_le.2 hu, and_false, ite_false]
  · filter_upwards [hT] with u hu
    exact (h_eq u hu).symm

end RightContinuity

end ProbabilityTheory
