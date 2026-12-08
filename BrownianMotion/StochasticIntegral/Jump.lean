/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Jumps of functions

`Function.jump f t`, with notation `Δ f t`, is the jump of a function `f` at `t`: the difference
between `f t` and the left limit of `f` at `t` if `t` is not isolated from the left, and the
increment `f t - f s` if `t` covers some `s`.

## Main statements

* `jump_add`, `jump_sub`, `jump_finsetSum`, `ContinuousLinearMap.jump_comp`: the jump is additive
  and commutes with continuous linear maps, for functions with left limits.
* `jump_comp_min`: the jump of `s ↦ f (min a s)` at `t` is `Δ f t` if `t ≤ a` and `0` otherwise.
* `jump_eq_zero_of_tendstoUniformly`: a uniform limit of functions with left limits and no jump at
  `t` has no jump at `t`.
* `norm_jump_le`, `eNorm_jump_le`: bounds on the jumps of bounded functions.
* `tendsto_jump_of_tendstoUniformlyOn`: the jumps of uniformly convergent functions converge.
-/

@[expose] public section

open Filter Set

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Classical in
/-- The jump of a function at a point `t`, defined as the difference between the value of
the function at that point and its left limit at the least upper bound of the set of points
strictly smaller.
If the point is not isolated from the left, then it is `f t - leftLim f t`.
If the point is isolated from the left, and the l.u.b. or the strictly smaller points is `s < t`,
then the jump is `f t - f s`. It there is no such point `s` because `t` is a bottom element, then
the jump is `0` (since `f ⊥ - leftLim f ⊥ = 0`). -/
noncomputable def Function.jump [TopologicalSpace E] [AddGroup E]
    (f : T → E) (t : T) : E :=
  if h : ∃ s, s ⋖ t then f t - f h.choose else f t - Function.leftLim f t

@[inherit_doc Function.jump]
scoped[Function] notation "Δ" => Function.jump

open Function

lemma jump_of_covBy [AddGroup E] [TopologicalSpace E] {s : T} (h : s ⋖ t) : Δ f t = f t - f s := by
  have h_exists : ∃ s, s ⋖ t := ⟨s, h⟩
  rw [jump, dite_eq_left h_exists]
  congr
  exact CovBy.unique_left h_exists.choose_spec h

@[simp]
lemma leftLim_bot {T E : Type*} [ConditionallyCompleteLinearOrderBot T] [TopologicalSpace E]
    (f : T → E) :
    leftLim f ⊥ = f ⊥ := by
  let : TopologicalSpace T := Preorder.topology T
  have : OrderTopology T := ⟨rfl⟩
  simp [leftLim_eq_of_eq_bot]

lemma jump_of_not_covBy [AddGroup E] [TopologicalSpace E] (h : ∀ s, ¬ s ⋖ t) :
    Δ f t = f t - Function.leftLim f t := by
  rw [jump, dite_eq_right (by simp [h])]

lemma leftLim_add_jump_of_not_covBy {E : Type*} [AddCommGroup E] [TopologicalSpace E] {f : T → E}
    (h : ∀ s, ¬ s ⋖ t) :
    leftLim f t + Δ f t = f t := by
  rw [jump_of_not_covBy h, add_sub_assoc', add_sub_cancel_left]

section Topology

variable [TopologicalSpace T] [OrderTopology T] [AddGroup E] [TopologicalSpace E]

/-- A constant function has no jumps. -/
@[simp]
lemma jump_const [T2Space E] (c : E) (t : T) : Δ (fun _ : T ↦ c) t = 0 := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_self]
  push Not at h_cov
  rw [jump_of_not_covBy h_cov]
  by_cases h : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ h, sub_self]
  · have : (𝓝[<] t).NeBot := ⟨h⟩
    rw [leftLim_eq_of_tendsto tendsto_const_nhds, sub_self]

lemma jump_zero [T2Space E] : Δ (fun _ : T ↦ (0 : E)) t = 0 := jump_const 0 t

@[simp]
lemma jump_zero' [T2Space E] : Δ (0 : T → E) t = 0 := jump_zero

lemma leftLim_congr' {E : Type*} [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h_ne_bot : 𝓝[<] t ≠ ⊥) (h : f =ᶠ[𝓝[<] t] g) (ht : f t = g t) :
    Function.leftLim f t = Function.leftLim g t := by
  by_cases h_tendsto : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · obtain ⟨y, hy⟩ := h_tendsto
    have hy' : Tendsto g (𝓝[<] t) (𝓝 y) := by
      refine hy.congr' h
    have : (𝓝[<] t).NeBot := ⟨h_ne_bot⟩
    rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto hy']
  have hg_tendsto : ¬ ∃ y, Tendsto g (𝓝[<] t) (𝓝 y) := by
    rintro ⟨y, hy⟩
    refine h_tendsto ⟨y, hy.congr' h.symm⟩
  rw [leftLim_eq_of_not_tendsto _ h_tendsto, leftLim_eq_of_not_tendsto _ hg_tendsto, ht]

lemma leftLim_congr {E : Type*} [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h : ∀ s ≤ t, f s = g s) :
    Function.leftLim f t = Function.leftLim g t := by
  by_cases h_bot : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ h_bot, leftLim_eq_of_eq_bot _ h_bot]
    exact h t le_rfl
  refine leftLim_congr' h_bot ?_ (h t le_rfl)
  exact eventually_nhdsWithin_of_forall fun s hs ↦ h s (by simp at hs; exact hs.le)

lemma jump_congr {E : Type*} [AddGroup E] [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h : ∀ s ≤ t, f s = g s) :
    Δ f t = Δ g t := by
  unfold jump
  split_ifs with h_covBy
  · rw [h t le_rfl, h _ h_covBy.choose_spec.1.le]
  · rw [h t le_rfl, leftLim_congr h]

@[simp]
lemma jump_of_isBot (h : IsBot t) :
    Δ f t = 0 := by
  unfold jump
  have : ¬∃ s, s ⋖ t := by
    rintro ⟨s, hs1, hs2⟩
    specialize h s
    grind
  rw [dite_eq_right this, leftLim_eq_of_eq_bot, sub_self]
  exact nhdsLT_eq_bot_iff.mpr (Or.inl h)

lemma jump_bot {T : Type*} [ConditionallyCompleteLinearOrderBot T] [TopologicalSpace T]
    [OrderTopology T] {f : T → E} :
    Δ f ⊥ = 0 := by simp

lemma jump_of_nhdsLT_ne_bot (h : 𝓝[<] t ≠ ⊥) :
    Δ f t = f t - Function.leftLim f t := by
  simp only [ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists] at h
  simp [jump, h]

lemma jump_of_nhdsLT_neBot [h : (𝓝[<] t).NeBot] :
    Δ f t = f t - Function.leftLim f t := by
  rw [jump_of_nhdsLT_ne_bot h.ne]

lemma leftLim_add_jump_of_ne_bot {E : Type*} [AddCommGroup E] [TopologicalSpace E] {f : T → E}
    (h : 𝓝[<] t ≠ ⊥) :
    leftLim f t + Δ f t = f t := by
  rw [jump_of_nhdsLT_ne_bot h, add_sub_assoc', add_sub_cancel_left]

@[simp]
lemma jump_nat {f : ℕ → E} (n : ℕ) : Δ f n = f n - f (n - 1) := by
  cases n with
  | zero => rw [← Nat.bot_eq_zero, jump_bot]; simp
  | succ n => have : (n : ℕ) ⋖ n + 1 := ⟨by simp, by grind⟩; simp [jump_of_covBy this]

lemma jump_eq_zero_of_tendsto [T2Space E] (h : 𝓝[<] t ≠ ⊥) (h' : Tendsto f (𝓝[<] t) (𝓝 (f t))) :
    Δ f t = 0 := by
  have : (𝓝[<] t).NeBot := ⟨h⟩
  rw [jump_of_nhdsLT_ne_bot h, leftLim_eq_of_tendsto h', sub_self]

lemma ContinuousWithinAt.jump_eq_zero [T2Space E]
    (h' : 𝓝[<] t ≠ ⊥) (h : ContinuousWithinAt f (Set.Iic t) t) :
    Δ f t = 0 := by
  apply jump_eq_zero_of_tendsto h'
  exact h.tendsto.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)

lemma ContinuousAt.jump_eq_zero [T2Space E] (h' : 𝓝[<] t ≠ ⊥) (h : ContinuousAt f t) : Δ f t = 0 :=
  h.continuousWithinAt.jump_eq_zero h'

end Topology

section JumpAlgebra

variable {F : Type*} [TopologicalSpace T] [OrderTopology T] {g : T → E}

/-- At a time that covers no point, either `t` is the bottom element or the left neighborhoods of
`t` are nontrivial. -/
lemma isBot_or_nhdsLT_neBot_of_not_covBy (h : ∀ s, ¬ s ⋖ t) : IsBot t ∨ (𝓝[<] t).NeBot := by
  by_cases hb : IsBot t
  · exact .inl hb
  · refine .inr ⟨?_⟩
    rw [ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
    exact ⟨hb, h⟩

section AddCommGroup

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma jump_add (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) :
    Δ (f + g) t = Δ f t + Δ g t := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    simp only [jump_of_covBy hs, Pi.add_apply]
    abel
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hg
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, jump_of_not_covBy h_cov,
    leftLim_eq_of_tendsto hl, leftLim_eq_of_tendsto hl',
    leftLim_eq_of_tendsto (f := f + g) (hl.add hl'),
    Pi.add_apply]
  abel

lemma jump_neg : Δ (-f) t = -Δ f t := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    simp only [jump_of_covBy hs, Pi.neg_apply]
    abel
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  by_cases hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)
  · obtain ⟨l, hl⟩ := hf
    rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, leftLim_eq_of_tendsto hl,
      leftLim_eq_of_tendsto (f := -f) hl.neg, Pi.neg_apply]
    abel
  · have hf' : ¬ ∃ l, Tendsto (-f) (𝓝[<] t) (𝓝 l) := by
      rintro ⟨l, hl⟩
      exact hf ⟨-l, by simpa using hl.neg⟩
    rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, leftLim_eq_of_not_tendsto _ hf,
      leftLim_eq_of_not_tendsto _ hf']
    simp

lemma jump_sub (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)) :
    Δ (f - g) t = Δ f t - Δ g t := by
  obtain ⟨l', hl'⟩ := hg
  have hg' : ∃ l, Tendsto (-g) (𝓝[<] t) (𝓝 l) := ⟨-l', hl'.neg⟩
  rw [sub_eq_add_neg, jump_add hf hg', jump_neg, sub_eq_add_neg]

lemma jump_finsetSum {ι : Type*} {s : Finset ι} {f : ι → T → E}
    (hf : ∀ i ∈ s, ∃ l, Tendsto (f i) (𝓝[<] t) (𝓝 l)) :
    Δ (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, Δ (f i) t := by
  classical
  choose! l hl using hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have h_lim : ∃ l', Tendsto (fun u ↦ ∑ j ∈ s, f j u) (𝓝[<] t) (𝓝 l') :=
      ⟨_, tendsto_finsetSum _ fun j hj ↦ hl j (Finset.mem_insert_of_mem hj)⟩
    simp_rw [Finset.sum_insert his]
    rw [show (fun u ↦ f i u + ∑ j ∈ s, f j u) = f i + fun u ↦ ∑ j ∈ s, f j u from rfl,
      jump_add ⟨_, hl i (Finset.mem_insert_self i s)⟩ h_lim,
      ih fun j hj ↦ hl j (Finset.mem_insert_of_mem hj)]

lemma _root_.ContinuousLinearMap.jump_comp [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Δ (fun u ↦ L (f u)) t = L (Δ f t) := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    simp [jump_of_covBy hs]
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, leftLim_eq_of_tendsto hl,
    leftLim_eq_of_tendsto (f := fun u ↦ L (f u)) ((L.continuous.tendsto l).comp hl), map_sub]

/-- A function whose path has a left limit at `t` and no jump at `t` is continuous from the left
at `t`. -/
lemma continuousWithinAt_Iic_of_jump_eq_zero (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (h : Δ f t = 0) :
    ContinuousWithinAt f (Iic t) t := by
  rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [(nhdsLT_eq_bot_iff.2 (.inr ⟨s, hs⟩))]
    exact tendsto_bot
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rw [nhdsLT_eq_bot_iff.2 (.inl hb)]
    exact tendsto_bot
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto hl, sub_eq_zero] at h
  rwa [h]

/-- A uniform limit of functions which have left limits and no jump at `t` has no jump at `t`. -/
lemma jump_eq_zero_of_tendstoUniformly {κ : Type*} {p : Filter κ} [p.NeBot] {F : κ → T → E}
    (hF : TendstoUniformly F f p) (hF_lim : ∀ n, ∃ l, Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hF_jump : ∀ n, Δ (F n) t = 0) :
    Δ f t = 0 := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_eq_zero]
    refine tendsto_nhds_unique (hF.tendsto_at t) ?_
    refine (hF.tendsto_at s).congr fun n ↦ ?_
    have := hF_jump n
    rwa [jump_of_covBy hs, sub_eq_zero, eq_comm] at this
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · exact jump_of_isBot hb
  have hcont : ContinuousWithinAt f (Iic t) t := by
    refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Iic
      fun u hu ↦ ?_
    obtain ⟨n, hn⟩ := (hF u hu).exists
    exact ⟨univ, univ_mem, F n,
      continuousWithinAt_Iic_of_jump_eq_zero (hF_lim n) (hF_jump n), fun y _ ↦ hn y⟩
  rw [← continuousWithinAt_Iio_iff_Iic] at hcont
  exact jump_eq_zero_of_tendsto hne.ne hcont

end AddCommGroup

/-- If `f` has a left limit at `t`, so does `s ↦ f (min a s)`. -/
lemma exists_tendsto_nhdsLT_comp_min [TopologicalSpace E] (a : T)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ∃ l, Tendsto (fun s ↦ f (min a s)) (𝓝[<] t) (𝓝 l) := by
  rcases le_or_gt t a with hta | hat
  · obtain ⟨l, hl⟩ := hf
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [min_eq_right (le_of_lt (lt_of_lt_of_le hs hta))]
  · refine ⟨f a, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    rw [min_eq_left hs.1.le]

/-- The jump of `s ↦ f (min a s)` at `t` is the jump of `f` if `t ≤ a`, and `0` otherwise. -/
lemma jump_comp_min [AddGroup E] [TopologicalSpace E] [T2Space E] (a : T) :
    Δ (fun s ↦ f (min a s)) t = if t ≤ a then Δ f t else 0 := by
  split_ifs with hta
  · exact jump_congr fun s hs ↦ by rw [min_eq_right (hs.trans hta)]
  push Not at hta
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, min_eq_left hta.le, min_eq_left (hs.le_of_lt hta), sub_self]
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · exact jump_of_isBot hb
  have h_lim : Tendsto (fun s ↦ f (min a s)) (𝓝[<] t) (𝓝 (f a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hta] with s hs
    rw [min_eq_left hs.1.le]
  rw [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto h_lim, min_eq_left hta.le, sub_self]

end JumpAlgebra

section JumpBounds

/-! ### Bounds on jumps and jumps of uniform limits -/

variable [TopologicalSpace T] [OrderTopology T] [NormedAddCommGroup E] {g : T → E}

/-- A function bounded by `C` on `Iic t` has a jump at `t` of norm at most `2 C`. -/
lemma norm_jump_le {C : ℝ} (h : ∀ s ≤ t, ‖g s‖ ≤ C) : ‖Δ g t‖ ≤ 2 * C := by
  have h_left : ‖leftLim g t‖ ≤ C := by
    by_cases hne : 𝓝[<] t = ⊥
    · rw [leftLim_eq_of_eq_bot _ hne]
      exact h t le_rfl
    by_cases hlim : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l)
    · obtain ⟨l, hl⟩ := hlim
      have : (𝓝[<] t).NeBot := ⟨hne⟩
      rw [leftLim_eq_of_tendsto hl]
      refine le_of_tendsto hl.norm ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using h s (le_of_lt hs)
    · rw [leftLim_eq_of_not_tendsto _ hlim]
      exact h t le_rfl
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs]
    calc ‖g t - g s‖ ≤ ‖g t‖ + ‖g s‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (h t le_rfl) (h s hs.le)
      _ = 2 * C := by ring
  · push Not at h_cov
    rw [jump_of_not_covBy h_cov]
    calc ‖g t - leftLim g t‖ ≤ ‖g t‖ + ‖leftLim g t‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (h t le_rfl) h_left
      _ = 2 * C := by ring

/-- The jump of a function with a left limit at `t` is bounded by twice the supremum of its norm on
`Iic t`. -/
lemma eNorm_jump_le (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ‖Δ f t‖ₑ ≤ 2 * ⨆ s ≤ t, ‖f s‖ₑ := by
  set S := ⨆ s ≤ t, ‖f s‖ₑ
  have hS (s : T) (hs : s ≤ t) : ‖f s‖ₑ ≤ S := le_iSup₂ (f := fun s _ ↦ ‖f s‖ₑ) s hs
  have h_sub (a b : E) (ha : ‖a‖ₑ ≤ S) (hb : ‖b‖ₑ ≤ S) : ‖a - b‖ₑ ≤ 2 * S := by
    rw [two_mul]
    exact (eNorm_sub_le).trans (add_le_add ha hb)
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs]
    exact h_sub _ _ (hS t le_rfl) (hS s hs.le)
  push Not at h_cov
  rw [jump_of_not_covBy h_cov]
  refine h_sub _ _ (hS t le_rfl) ?_
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h]
    exact hS t le_rfl
  · exact le_of_tendsto (tendsto_leftLim_of_tendsto hf).eNorm
      (eventually_nhdsWithin_of_forall fun s (hs : s < t) ↦ hS s hs.le)

/-- The left value `f t - Δ f t` of a function with a left limit at `t` is bounded by the supremum
of the norms of the values of `f`. -/
lemma enorm_sub_jump_le_iSup (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    ‖f t - Δ f t‖ₑ ≤ ⨆ s, ‖f s‖ₑ := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_sub_cancel]
    exact le_iSup (fun s ↦ ‖f s‖ₑ) s
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rw [jump_of_isBot hb, sub_zero]
    exact le_iSup (fun s ↦ ‖f s‖ₑ) t
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl]
  exact le_of_tendsto' hl.eNorm fun s ↦ le_iSup (fun s ↦ ‖f s‖ₑ) s

/-- If functions with left limits at `t` converge to `f` uniformly on `Iic t`, and `f` has a left
limit at `t`, then their jumps at `t` converge to the jump of `f` at `t`. -/
lemma tendsto_jump_of_tendstoUniformlyOn {κ : Type*} {p : Filter κ} {F : κ → T → E}
    (hF : TendstoUniformlyOn F f p (Iic t))
    (hF_lim : ∀ᶠ n in p, ∃ l, Tendsto (F n) (𝓝[<] t) (𝓝 l))
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Tendsto (fun n ↦ Δ (F n) t) p (𝓝 (Δ f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hF (ε / 3) (by positivity), hF_lim]
    with n hn hn_lim
  rw [dist_eq_norm, ← jump_sub hn_lim hf]
  refine (norm_jump_le (C := ε / 3) fun s hs ↦ ?_).trans_lt (by linarith)
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hn s hs).le

/-- The jump of `g ∘ f` for a continuous `g` and a function `f` with a left limit at `t` is
`g (f t) - g (f t - Δ f t)`, where `f t - Δ f t` is the left value of `f` at `t`. -/
lemma jump_comp_of_continuous {G : Type*} [NormedAddCommGroup G] {g : E → G} (hg : Continuous g)
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    Δ (fun s ↦ g (f s)) t = g (f t) - g (f t - Δ f t) := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, jump_of_covBy hs, sub_sub_cancel]
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · simp [jump_of_isBot hb]
  obtain ⟨l, hl⟩ := hf
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_eq_of_tendsto hl,
    leftLim_eq_of_tendsto (f := fun s ↦ g (f s)) ((hg.tendsto l).comp hl)]

omit [TopologicalSpace T] [OrderTopology T] in
/-- The jumps of a monotone real function are nonnegative. -/
lemma jump_nonneg_of_monotone {f : T → ℝ} (hf : Monotone f) : 0 ≤ Δ f t := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_nonneg]
    exact hf hs.le
  push Not at h_cov
  rw [jump_of_not_covBy h_cov, sub_nonneg]
  exact hf.leftLim_le le_rfl

omit [TopologicalSpace T] [OrderTopology T] in
/-- For a monotone function, the left value `g a - Δ g a` at `a` dominates the values strictly
before `a`. -/
lemma le_sub_jump_of_monotone {g : T → ℝ} (hg : Monotone g) {x a : T} (hxa : x < a) :
    g x ≤ g a - Δ g a := by
  by_cases h_cov : ∃ s, s ⋖ a
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_sub_cancel]
    exact hg (hs.le_of_lt hxa)
  push Not at h_cov
  rw [jump_of_not_covBy h_cov, sub_sub_cancel]
  exact hg.le_leftLim hxa

/-- If `f b + c ≤ f a` for all `b < a` and `a ≠ ⊥`, then the jump of the monotone function `f` at
`a` is at least `c`. -/
lemma le_jump_of_forall_lt [OrderBot T] {f : T → ℝ} (hf : Monotone f) {a : T} (ha : a ≠ ⊥) {c : ℝ}
    (hc : ∀ b < a, f b + c ≤ f a) :
    c ≤ Δ f a := by
  by_cases h : ∃ b, b ⋖ a
  · obtain ⟨b, hb⟩ := h
    rw [jump_of_covBy hb]
    linarith [hc b hb.lt]
  · simp only [not_exists] at h
    have h_ne : (𝓝[<] a).NeBot :=
      (isBot_or_nhdsLT_neBot_of_not_covBy h).resolve_left fun h_bot ↦ ha h_bot.eq_bot
    rw [jump_of_not_covBy h]
    have h_le : leftLim f a ≤ f a - c :=
      le_of_tendsto (hf.tendsto_leftLim a)
        (eventually_nhdsWithin_of_forall fun b hb ↦ by linarith [hc b hb])
    linarith

/-- A function which vanishes before `t` and at `⊥`, and has no jump at `t`, vanishes at `t`. -/
lemma eq_zero_of_jump_eq_zero [OrderBot T] (h : ∀ s < t, g s = 0) (hj : Δ g t = 0)
    (hbot : g ⊥ = 0) :
    g t = 0 := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rwa [jump_of_covBy hs, h s hs.lt, sub_zero] at hj
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rwa [hb.eq_bot]
  have h_lim : Tendsto g (𝓝[<] t) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).symm
  rwa [jump_of_not_covBy h_cov, leftLim_eq_of_tendsto h_lim, sub_zero] at hj

end JumpBounds
