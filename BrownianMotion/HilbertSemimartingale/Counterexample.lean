/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Theorem
public import BrownianMotion.SemimartingaleIntegral.MartingaleControl
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

/-!
# A control for real integrands does not suffice in infinite dimension

A real process with a control process is a semimartingale (`IsControlProcess.isSemimartingale`),
and so is a process with values in a separable Hilbert space `H` with a control process for the
integrands with values in the dual of `H` (`IsControlProcess.isSemimartingale_eval`). A control
process for the real integrands, that is for the elementary integrals `∫ V dX` with `V` real, does
not suffice in infinite dimension (Métivier, 23.15 and exercise E.10).

The counterexample is the deterministic process `X_t = ∑_{n : 1/(n+1) ≤ t} (n+1)⁻¹ e_n` with values
in `ℓ²`. Its increments on disjoint intervals are orthogonal, with `‖X_b - X_a‖² = A_b - A_a` for an
increasing function `A`, which makes `1 + A` a control process for the real integrands
(`isControlProcess_lsmul_of_orthogonal`). But the elementary integrals of the simple processes
`∑_{n < N} ⟪e_n, ·⟫ 1_{(1/(n+2), 1/(n+1)]}` at time `1` are the harmonic sums `∑_{n < N} 1/(n+1)`,
so that `X` is not a good integrator for the integrands with values in the dual, hence not a
semimartingale.

## Main definitions

* `ControlCounterexample.process`: the process `X` with values in `ℓ²`.

## Main statements

* `isCadlag_of_norm_sub_sq_le`: a function whose squared increments are dominated by those of an
  increasing right-continuous function is càdlàg.
* `SimpleProcess.enorm_integral_sq_le_of_orthogonal`: for a process with orthogonal increments
  and `‖X_b - X_a‖² = A_b - A_a`, `‖(V ● X)_t‖² ≤ ∫_{(⊥, t]} V² dA` for real simple processes `V`.
* `isControlProcess_lsmul_of_orthogonal`: such a process has the control process `1 + A` for the
  real integrands.
* `exists_isControlProcess_lsmul_and_not_isSemimartingale`: the counterexample.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.15 and exercise E.10 of
  chapter 4.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

open scoped SimpleProcess

/-- A function whose squared increments are dominated by the increments of an increasing
right-continuous function is càdlàg. -/
lemma isCadlag_of_norm_sub_sq_le {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [NormedAddCommGroup E] [CompleteSpace E] {f : ι → E} {g : ι → ℝ}
    (hg : Monotone g) (hg_rc : IsRightContinuous g)
    (h : ∀ p q, p ≤ q → ‖f q - f p‖ ^ 2 ≤ g q - g p) :
    IsCadlag f where
  isRightContinuous t := by
    have hg_t : Tendsto (fun s ↦ g s - g t) (𝓝[>] t) (𝓝 0) := by
      simpa using ((hg_rc t).tendsto).sub_const (g t)
    have h_sqrt : Tendsto (fun s ↦ √(g s - g t)) (𝓝[>] t) (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hg_t
      rwa [Real.sqrt_zero] at h
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ h_sqrt)
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    simpa using Real.abs_le_sqrt (h t s hs.le)
  tendsto_nhdsLT t := by
    rcases (𝓝[<] t).eq_or_neBot with h_bot | h_ne
    · exact ⟨f t, by rw [h_bot]; exact tendsto_bot⟩
    set L := sSup (g '' Set.Iio t)
    have hg_lim : Tendsto g (𝓝[<] t) (𝓝 L) := hg.tendsto_nhdsLT t
    have hgL (q : ι) (hq : q < t) : g q ≤ L :=
      le_csSup (hg.map_bddAbove bddAbove_Iio) ⟨q, hq, rfl⟩
    have h_cauchy : Cauchy (map f (𝓝[<] t)) := by
      refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩
      have h_ev : ∀ᶠ p in 𝓝[<] t, L - ε ^ 2 < g p :=
        hg_lim.eventually (lt_mem_nhds (by linarith [pow_pos hε 2]))
      obtain ⟨U, hU, hU_lt⟩ := (h_ev.and self_mem_nhdsWithin).exists_mem
      refine ⟨f '' U, image_mem_map hU, ?_⟩
      have h_key (p q : ι) (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≤ q) : dist (f p) (f q) < ε := by
        rw [dist_eq_norm, norm_sub_rev]
        have h1 := h p q hpq
        have h2 : g q - g p < ε ^ 2 := by
          linarith [hgL q (hU_lt q hq).2, (hU_lt p hp).1]
        exact lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt h2)
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rcases le_total p q with hpq | hqp
      · exact h_key p q hp hq hpq
      · rw [dist_comm]
        exact h_key q p hq hp hqp
    exact cauchy_map_iff_exists_tendsto.1 h_cauchy

section Orthogonal

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : ι → Ω → H} {A : ι → ℝ}

/-- For a process `X` whose increments on disjoint intervals are orthogonal, with
`‖X_b - X_a‖² = A_b - A_a` for `a ≤ b`, the squared norm of the elementary integral of a real simple
process `V` at `t` is at most `∫_{(⊥, t]} V² dA`. -/
lemma SimpleProcess.enorm_integral_sq_le_of_orthogonal (V : SimpleProcess ℝ 𝓕)
    (hA_mono : Monotone A) (hA_rc : IsRightContinuous A) {ω : Ω}
    (h_orth : ∀ a b c d : ι, a ≤ b → b ≤ c → c ≤ d → ⟪X b ω - X a ω, X d ω - X c ω⟫ = 0)
    (h_norm : ∀ a b : ι, a ≤ b → ‖X b ω - X a ω‖ ^ 2 = A b - A a) (t : ι) :
    ‖(V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω‖ₑ ^ 2
      ≤ ∫⁻ s in Set.Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono A) := by
  classical
  set G : Finset ι := V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd
  have hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G := fun p hp ↦
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  set w : ι → ℝ := fun s ↦ V (gridNext G s) ω
  set Δ : ι → H := fun s ↦ X (min (gridNext G s) t) ω - X (min s t) ω
  have hle (s : ι) : min s t ≤ min (gridNext G s) t := min_le_min_right t le_gridNext
  have h_int : (V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω = ∑ s ∈ G, w s • Δ s := by
    rw [V.integral_apply_eq_sum_gridNext hG]
    rfl
  -- the terms are pairwise orthogonal
  have h_orth' (s : ι) (hs : s ∈ G) (s' : ι) (hs' : s' ∈ G) (hne : s ≠ s') :
      ⟪w s • Δ s, w s' • Δ s'⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [h_orth _ _ _ _ (hle s) (min_le_min_right t (gridNext_le hs' hlt)) (hle s'),
        mul_zero, mul_zero]
    · rw [real_inner_comm, h_orth _ _ _ _ (hle s') (min_le_min_right t (gridNext_le hs hlt))
        (hle s), mul_zero, mul_zero]
  have h_sq : ‖∑ s ∈ G, w s • Δ s‖ ^ 2
      = ∑ s ∈ G, w s ^ 2 * (A (min (gridNext G s) t) - A (min s t)) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [inner_sum, Finset.sum_eq_single s (fun s' hs' hne ↦ h_orth' s hs s' hs' hne.symm)
      (fun h ↦ absurd hs h), real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, h_norm _ _ (hle s)]
  -- each term is the integral of `V²` over a cell of the grid
  set I : ι → Set ι := fun s ↦ Set.Ioc (min s t) (min (gridNext G s) t)
  have h_cell (s : ι) : ENNReal.ofReal (w s ^ 2 * (A (min (gridNext G s) t) - A (min s t)))
      = ∫⁻ u in I s, ‖V u ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono A) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ ‖w s‖ₑ ^ 2) fun u hu ↦ ?_,
      setLIntegral_const, stieltjesMeasureOfMono_Ioc hA_mono hA_rc, ENNReal.ofReal_mul
        (sq_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      sq_abs]
    have hut : u ≤ t := hu.2.trans (min_le_right _ _)
    have hsu : s < u := by
      rcases le_total s t with hst | hts
      · exact (min_eq_left hst) ▸ hu.1
      · exact absurd ((min_eq_right hts) ▸ hu.1) (not_lt.2 hut)
    simp only [w]
    rw [V.apply_of_mem_Ioc_gridNext hG hsu (hu.2.trans (min_le_left _ _))]
  have h_disj : (G : Set ι).PairwiseDisjoint I := by
    intro s hs s' hs' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Set.Ioc_disjoint_Ioc_of_le (min_le_min_right t (gridNext_le hs' hlt))
    · exact (Set.Ioc_disjoint_Ioc_of_le (min_le_min_right t (gridNext_le hs hlt))).symm
  have h_sub : (⋃ s ∈ G, I s) ⊆ Set.Ioc ⊥ t :=
    Set.iUnion₂_subset fun s _ u hu ↦ ⟨bot_le.trans_lt hu.1, hu.2.trans (min_le_right _ _)⟩
  calc ‖(V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω‖ₑ ^ 2
      = ENNReal.ofReal (‖∑ s ∈ G, w s • Δ s‖ ^ 2) := by
        rw [h_int, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    _ = ∑ s ∈ G, ENNReal.ofReal (w s ^ 2 * (A (min (gridNext G s) t) - A (min s t))) := by
        rw [h_sq, ENNReal.ofReal_sum_of_nonneg fun s _ ↦
          mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hA_mono (hle s)))]
    _ = ∑ s ∈ G, ∫⁻ u in I s, ‖V u ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono A) :=
        Finset.sum_congr rfl fun s _ ↦ h_cell s
    _ = ∫⁻ u in ⋃ s ∈ G, I s, ‖V u ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono A) :=
        (lintegral_biUnion_finset h_disj (fun s _ ↦ measurableSet_Ioc) _).symm
    _ ≤ ∫⁻ u in Set.Ioc ⊥ t, ‖V u ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono A) := lintegral_mono_set h_sub

/-- **Processes with orthogonal increments have a control process for the real integrands**: if
the increments of `X` on disjoint intervals are orthogonal and `‖X_b - X_a‖² = A_b - A_a` for an
increasing right-continuous nonnegative function `A`, then `1 + A` is a control process for the
elementary integral of the real simple processes against `X`. -/
lemma isControlProcess_lsmul_of_orthogonal (hA_mono : Monotone A) (hA_rc : IsRightContinuous A)
    (hA_nonneg : ∀ t, 0 ≤ A t)
    (h_orth : ∀ ω, ∀ a b c d : ι, a ≤ b → b ≤ c → c ≤ d → ⟪X b ω - X a ω, X d ω - X c ω⟫ = 0)
    (h_norm : ∀ ω, ∀ a b : ι, a ≤ b → ‖X b ω - X a ω‖ ^ 2 = A b - A a) :
    IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ) X (fun t _ ↦ 1 + A t) 𝓕 P := by
  refine IsControlProcess.one_add_of_lintegral_iSup_le (A := fun t _ ↦ A t)
    (fun _ ↦ measurable_const) (fun t _ ↦ hA_nonneg t) (fun _ ↦ hA_mono) (fun _ ↦ hA_rc)
    fun V τ _ ↦ lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_
  exact (V.enorm_integral_sq_le_of_orthogonal hA_mono hA_rc (h_orth ω) (h_norm ω) t).trans
    (lintegral_mono_set fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩)

end Orthogonal

namespace ControlCounterexample

/-- The jump times `1 / (n + 1)`. -/
noncomputable def time (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

lemma coe_time (n : ℕ) : (time n : ℝ) = ((n : ℝ) + 1)⁻¹ := by
  simp [time]

lemma time_le_one (n : ℕ) : time n ≤ 1 := by
  rw [time]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

lemma time_succ_lt (n : ℕ) : time (n + 1) < time n := by
  rw [time, time]
  exact inv_strictAnti₀ (by positivity) (add_lt_add_left (Nat.cast_lt.2 (Nat.lt_succ_self n)) 1)

lemma time_anti {m n : ℕ} (h : m ≤ n) : time n ≤ time m := by
  rw [time, time]
  exact inv_anti₀ (by positivity) (by gcongr)

lemma summable_time_sq : Summable fun n ↦ (time n : ℝ) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun n ↦ ?_
  rw [coe_time, inv_pow, one_div]
  push_cast
  rfl

lemma memℓp (t : ℝ≥0) :
    Memℓp (fun n : ℕ ↦ if time n ≤ t then (time n : ℝ) else 0) 2 := by
  refine memℓp_gen (summable_time_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  split_ifs
  · exact le_rfl
  · simp

/-- The process `X_t = ∑_{n : 1/(n+1) ≤ t} (n+1)⁻¹ e_n` with values in `ℓ²`. -/
noncomputable def process (t : ℝ≥0) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ if time n ≤ t then (time n : ℝ) else 0, memℓp t⟩

/-- The increasing function `A_t = ∑_{n : 1/(n+1) ≤ t} (n+1)⁻²`, with
`‖X_b - X_a‖² = A_b - A_a`. -/
noncomputable def control (t : ℝ≥0) : ℝ := ∑' n, if time n ≤ t then (time n : ℝ) ^ 2 else 0

lemma summable_control (t : ℝ≥0) :
    Summable fun n ↦ if time n ≤ t then (time n : ℝ) ^ 2 else 0 :=
  summable_time_sq.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    fun n ↦ by split_ifs <;> simp

lemma sub_apply {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) :
    (process b - process a) n = if a < time n ∧ time n ≤ b then (time n : ℝ) else 0 := by
  rw [lp.coeFn_sub, Pi.sub_apply]
  simp only [process]
  by_cases hb : time n ≤ b <;> by_cases ha : time n ≤ a
  · have h : ¬ (a < time n ∧ time n ≤ b) := fun h ↦ absurd ha (not_le.2 h.1)
    rw [ite_eq_left hb, ite_eq_left ha, ite_eq_right h, sub_self]
  · rw [ite_eq_left hb, ite_eq_right ha, ite_eq_left ⟨not_le.1 ha, hb⟩, sub_zero]
  · exact absurd (ha.trans hab) hb
  · have h : ¬ (a < time n ∧ time n ≤ b) := fun h ↦ hb h.2
    rw [ite_eq_right hb, ite_eq_right ha, ite_eq_right h, sub_zero]

lemma inner_sub_sub {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ⟪process b - process a, process d - process c⟫ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rw [sub_apply hab, sub_apply hcd, Real.inner_apply]
  by_cases h1 : a < time n ∧ time n ≤ b
  · have h2 : ¬ (c < time n ∧ time n ≤ d) := fun h2 ↦ absurd (h1.2.trans hbc) (not_le.2 h2.1)
    rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

lemma norm_sub_sq {a b : ℝ≥0} (hab : a ≤ b) :
    ‖process b - process a‖ ^ 2 = control b - control a := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, control, control,
    ← (summable_control b).tsum_sub (summable_control a)]
  refine tsum_congr fun n ↦ ?_
  rw [sub_apply hab, Real.inner_apply]
  by_cases hb : time n ≤ b <;> by_cases ha : time n ≤ a
  · have h : ¬ (a < time n ∧ time n ≤ b) := fun h ↦ absurd ha (not_le.2 h.1)
    rw [ite_eq_right h, ite_eq_left hb, ite_eq_left ha]
    ring
  · rw [ite_eq_left ⟨not_le.1 ha, hb⟩, ite_eq_left hb, ite_eq_right ha]
    ring
  · exact absurd (ha.trans hab) hb
  · have h : ¬ (a < time n ∧ time n ≤ b) := fun h ↦ hb h.2
    rw [ite_eq_right h, ite_eq_right hb, ite_eq_right ha]
    ring

lemma control_nonneg (t : ℝ≥0) : 0 ≤ control t :=
  tsum_nonneg fun n ↦ by split_ifs <;> positivity

lemma monotone_control : Monotone control := fun a b hab ↦
  (summable_control a).tsum_le_tsum (fun n ↦ by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · positivity
    · exact le_rfl) (summable_control b)

lemma isRightContinuous_control : IsRightContinuous control := by
  intro t
  refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ (time n : ℝ) ^ 2)
    summable_time_sq (fun n ↦ ?_) (Eventually.of_forall fun s n ↦ ?_)
  · by_cases ht : time n ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      rw [ite_eq_left ht, ite_eq_left (ht.trans hs.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (not_le.1 ht)] with s hs
      rw [ite_eq_right ht, ite_eq_right (not_le.2 hs.2)]
  · split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · simp

lemma isCadlag_process : IsCadlag process :=
  isCadlag_of_norm_sub_sq_le monotone_control isRightContinuous_control
    fun _ _ hpq ↦ (norm_sub_sq hpq).le

/-- The simple process `∑_{n < N} ⟪e_n, ·⟫ 1_{(1/(n+2), 1/(n+1)]}`, with values in the unit ball of
the dual of `ℓ²`. -/
noncomputable def integrand {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ)
    (N : ℕ) : SimpleProcess (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) 𝓕 :=
  SimpleProcess.ofFamily (Finset.range N) (fun n ↦ time (n + 1)) time
    (fun n _ ↦ (time_succ_lt n).le) (fun n _ ↦ innerSL ℝ (lp.single 2 n 1))
    (fun _ _ ↦ stronglyMeasurable_const)
    ⟨1, fun n _ _ ↦ by rw [innerSL_apply_norm, lp.norm_single (by norm_num), norm_one]⟩

lemma norm_integrand_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ) (N : ℕ)
    (s : ℝ≥0) (ω : Ω) : ‖integrand 𝓕 N s ω‖ ≤ 1 := by
  rw [integrand, SimpleProcess.ofFamily_apply]
  by_cases hex : ∃ n ∈ Finset.range N, s ∈ Set.Ioc (time (n + 1)) (time n)
  · obtain ⟨n, hn, hs⟩ := hex
    rw [Finset.sum_eq_single n (fun m _ hmn ↦ Set.indicator_of_notMem (fun hsm ↦ ?_) _)
      (fun h ↦ absurd hn h), Set.indicator_of_mem hs, innerSL_apply_norm,
      lp.norm_single (by norm_num), norm_one]
    -- the intervals are disjoint
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact absurd (hs.2.trans (time_anti (Nat.succ_le_of_lt hlt))) (not_le.2 hsm.1)
    · exact absurd (hsm.2.trans (time_anti (Nat.succ_le_of_lt hlt))) (not_le.2 hs.1)
  · push Not at hex
    rw [Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (hex n hn) _, norm_zero]
    exact zero_le_one

lemma integral_integrand {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ) (N : ℕ)
    (ω : Ω) :
    (integrand 𝓕 N ●L fun t _ ↦ process t) 1 ω = ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
  simp only [integrand, SimpleProcess.integral_ofFamily_apply, ContinuousLinearMap.id_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [min_eq_left (time_le_one n), min_eq_left (time_le_one (n + 1))]
  simp only [coe_innerSL_apply]
  rw [lp.inner_single_left, sub_apply (time_succ_lt n).le,
    ite_eq_left ⟨time_succ_lt n, le_rfl⟩, Real.inner_apply, one_mul, coe_time]

end ControlCounterexample

open ControlCounterexample in
/-- **A control for real integrands does not make a Hilbert-valued process a semimartingale**
(Métivier, 23.15 and exercise E.10): the deterministic process
`X_t = ∑_{n : 1/(n+1) ≤ t} (n+1)⁻¹ e_n` with values in `ℓ²` is adapted and càdlàg, has a control
process for the real integrands, but is not a semimartingale. -/
theorem exists_isControlProcess_lsmul_and_not_isSemimartingale {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] :
    ∃ X : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 2, StronglyAdapted 𝓕 X ∧ (∀ ω, IsCadlag (X · ω)) ∧
      (∃ A, IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ) X A 𝓕 P) ∧
        ¬ IsSemimartingale X 𝓕 P := by
  refine ⟨fun t _ ↦ process t, fun _ ↦ stronglyMeasurable_const, fun _ ↦ isCadlag_process,
    ⟨_, isControlProcess_lsmul_of_orthogonal monotone_control isRightContinuous_control
      control_nonneg (fun _ _ _ _ _ hab hbc hcd ↦ inner_sub_sub hab hbc hcd)
      fun _ _ _ hab ↦ norm_sub_sq hab⟩, fun hX ↦ ?_⟩
  -- a semimartingale is a good integrator, but the integrals of `integrand 𝓕 N` diverge
  obtain ⟨C, hC⟩ := hX.isGoodIntegrator (.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)) 1 (1 / 2)
    (by norm_num)
  obtain ⟨N, hN⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop C)).exists
  have h_all (ω : Ω) : C ≤ ‖(integrand 𝓕 N ●L fun t _ ↦ process t) 1 ω‖ := by
    rw [integral_integrand]
    refine le_trans ?_ (Real.le_norm_self _)
    simpa [one_div] using hN
  have h : P Set.univ ≤ 1 / 2 :=
    (measure_mono fun ω _ ↦ h_all ω).trans (hC (integrand 𝓕 N) (norm_integrand_le 𝓕 N))
  rw [measure_univ] at h
  norm_num at h

end ProbabilityTheory
