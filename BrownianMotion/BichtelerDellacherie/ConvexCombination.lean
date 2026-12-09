/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.IsStoppingTime
public import BrownianMotion.StochasticIntegral.Komlos
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# A stopping time dominated by forward convex combinations of stopping times

Lemma 4.2 of Beiglböck and Siorpaes: given stopping times `ρ n` which exceed `T` with high
probability, there are forward convex weights `μ n` (supported in `[n, ∞)`) and a stopping time `ρ`
which exceeds `T` with high probability and satisfies `1_{s < ρ} ≤ 2 ∑_k μ n k 1_{s < ρ k}` at the
points `s` of prescribed countable sets. The weights come from Komlós's lemma in `L²`, applied to
the indicators of the events `{T < ρ n}`.

## Main statements

* `exists_convexWeights_forall_gt_half`: for sets `A n` of measure at least `P(Ω) - ε`, forward
  convex combinations of their indicators exceed `1/2` on a common set of measure at least
  `P(Ω) - 6ε`.
* `exists_isStoppingTime_one_le_two_mul_sum`: the stopping time of Lemma 4.2.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

@[expose] public section

open MeasureTheory Filter Finset Convexity
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : ℕ → Set Ω} {ε : ℝ≥0∞}

/-- The convex combination `∑_k w_k 1_{A k}` of indicators. -/
noncomputable def convexIndicator (w : StdSimplex ℝ ℕ) (A : ℕ → Set Ω) (ω : Ω) : ℝ :=
  w.weights.sum fun k c ↦ c * (A k).indicator 1 ω

lemma measurable_convexIndicator (w : StdSimplex ℝ ℕ) (hA : ∀ n, MeasurableSet (A n)) :
    Measurable (convexIndicator w A) :=
  Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul (measurable_one.indicator (hA k))

lemma convexIndicator_nonneg (w : StdSimplex ℝ ℕ) (ω : Ω) : 0 ≤ convexIndicator w A ω :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (w.nonneg k)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

lemma convexIndicator_le_one (w : StdSimplex ℝ ℕ) (ω : Ω) : convexIndicator w A ω ≤ 1 := by
  calc convexIndicator w A ω ≤ w.weights.sum fun _ c ↦ c := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine mul_le_of_le_one_right (w.nonneg k) ?_
        by_cases h : ω ∈ A k <;> simp [h]
    _ = 1 := w.total

lemma convexIndicator_mono {B : ℕ → Set Ω} (w : StdSimplex ℝ ℕ) (hAB : ∀ k, A k ⊆ B k)
    (ω : Ω) : convexIndicator w A ω ≤ convexIndicator w B ω := by
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (w.nonneg k)
  exact Set.indicator_le_indicator_of_subset (hAB k) (fun _ ↦ zero_le_one) ω

/-- **Markov's inequality for a convex combination of indicators**: if the complements of the
`A k` have measure at most `ε`, then `∑_k w_k 1_{A k} ≤ 3/4` on a set of measure at most `4ε`. -/
lemma measure_convexIndicator_le (hA : ∀ n, MeasurableSet (A n)) (hAε : ∀ n, P (A n)ᶜ ≤ ε)
    (w : StdSimplex ℝ ℕ) :
    P {ω | convexIndicator w A ω ≤ 3 / 4} ≤ 4 * ε := by
  set F : Ω → ℝ≥0∞ := fun ω ↦
    ∑ k ∈ w.weights.support, ENNReal.ofReal (w.weights k) * (A k)ᶜ.indicator 1 ω
  have hF_meas : Measurable F :=
    Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul
      (measurable_one.indicator (hA k).compl)
  have hF_eq (ω : Ω) : F ω = ENNReal.ofReal (1 - convexIndicator w A ω) := by
    have h_sum : 1 - convexIndicator w A ω
        = ∑ k ∈ w.weights.support, w.weights k * (A k)ᶜ.indicator 1 ω := by
      rw [← w.total, convexIndicator, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : ω ∈ A k <;> simp [h]
    rw [h_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : ω ∈ A k
      · simp [h]
      · simp [h]
    · exact fun k _ ↦ mul_nonneg (w.nonneg k) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h_sub : {ω | convexIndicator w A ω ≤ 3 / 4} ⊆ {ω | 4⁻¹ ≤ F ω} := by
    intro ω (hω : convexIndicator w A ω ≤ 3 / 4)
    change 4⁻¹ ≤ F ω
    rw [hF_eq, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h_int : ∫⁻ ω, F ω ∂P ≤ ε := by
    simp only [F]
    rw [lintegral_finsetSum]
    swap
    · exact fun k _ ↦ measurable_const.mul (measurable_one.indicator (hA k).compl)
    simp_rw [lintegral_const_mul _ (measurable_one.indicator (hA _).compl),
      lintegral_indicator_one (hA _).compl]
    calc ∑ k ∈ w.weights.support, ENNReal.ofReal (w.weights k) * P (A k)ᶜ
        ≤ ∑ k ∈ w.weights.support, ENNReal.ofReal (w.weights k) * ε :=
          Finset.sum_le_sum fun k _ ↦ by gcongr; exact hAε k
      _ = ENNReal.ofReal (w.weights.sum fun _ c ↦ c) * ε := by
          rw [← Finset.sum_mul, Finsupp.sum,
            ENNReal.ofReal_sum_of_nonneg fun k _ ↦ w.nonneg k]
      _ = ε := by rw [w.total, ENNReal.ofReal_one, one_mul]
  calc P {ω | convexIndicator w A ω ≤ 3 / 4} ≤ P {ω | 4⁻¹ ≤ F ω} := measure_mono h_sub
    _ ≤ (∫⁻ ω, F ω ∂P) / 4⁻¹ :=
        meas_ge_le_lintegral_div hF_meas.aemeasurable (by simp) (by simp)
    _ ≤ ε / 4⁻¹ := by gcongr
    _ = 4 * ε := by rw [div_eq_mul_inv, inv_inv, mul_comm]

/-- The sum of `ε / 2^(j+1)` over `j` is `ε`. -/
lemma tsum_mul_inv_two_pow_succ (ε : ℝ≥0∞) : ∑' j : ℕ, ε * 2⁻¹ ^ (j + 1) = ε := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    mul_one]

/-- **Lemma 4.2 of Beiglböck–Siorpaes, measure-theoretic part.** For measurable sets `A n` whose
complements have measure at most `ε`, there are forward convex weights `μ n` (supported in
`[n, ∞)`) such that the convex combinations `∑_k μ n k 1_{A k}` all exceed `1/2` outside a set of
measure at most `6ε`. -/
theorem exists_convexWeights_forall_gt_half [IsFiniteMeasure P] (hA : ∀ n, MeasurableSet (A n))
    (hε : 0 < ε) (hAε : ∀ n, P (A n)ᶜ ≤ ε) :
    ∃ μ : ℕ → StdSimplex ℝ ℕ, (∀ n k, k < n → (μ n).weights k = 0) ∧
      ∃ B : Set Ω, P Bᶜ ≤ 6 * ε ∧ ∀ ω ∈ B, ∀ n, 1 / 2 < convexIndicator (μ n) A ω := by
  -- Komlós's lemma for the indicators of the `A n`
  set f : ℕ → Ω → ℝ := fun n ↦ (A n).indicator 1
  have hf_meas (n : ℕ) : AEStronglyMeasurable (f n) P :=
    (measurable_one.indicator (hA n)).aestronglyMeasurable
  obtain ⟨η, hη0, hηlim⟩ := komlos_convergence_L2 hf_meas
  obtain ⟨L, hL_mem, hL⟩ := hηlim 1
  -- the truncation at level `1` does not change the indicators
  have h_trunc (n : ℕ) : (η n).weights.sum (fun m c ↦ c • {ω | ‖f m ω‖ ≤ ((1 : ℕ) : ℝ)}.indicator
      (f m)) = convexIndicator (η n) A := by
    ext ω
    simp only [convexIndicator, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : ‖f k ω‖ ≤ ((1 : ℕ) : ℝ) := by
      by_cases h : ω ∈ A k <;> simp [f, h]
    rw [Set.indicator_of_mem (show ω ∈ {ω | ‖f k ω‖ ≤ ((1 : ℕ) : ℝ)} from this)]
  simp_rw [h_trunc] at hL
  have h_meas : TendstoInMeasure P (fun n ↦ convexIndicator (η n) A) atTop L :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL
  -- a sequence `n j ≥ j` along which the convex combinations are close to `L` in measure
  have h_ev (j : ℕ) : ∀ᶠ n in atTop,
      P {ω | ENNReal.ofReal (1 / 12) ≤ edist (convexIndicator (η n) A ω) (L ω)}
        ≤ ε * 2⁻¹ ^ (j + 1) :=
    (ENNReal.tendsto_nhds_zero.1 (h_meas _ (by norm_num))) _
      (ENNReal.mul_pos hε.ne' (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)))
  choose N hN using fun j ↦ eventually_atTop.1 (h_ev j)
  set n : ℕ → ℕ := fun j ↦ max (N j) j
  have hn (j : ℕ) := hN j (n j) (le_max_left _ _)
  refine ⟨fun j ↦ η (n j), fun j k hk ↦ hη0 (n j) k (hk.trans_le (le_max_right _ _)), ?_⟩
  -- the bad set
  set E : ℕ → Set Ω := fun j ↦
    {ω | ENNReal.ofReal (1 / 12) ≤ edist (convexIndicator (η (n j)) A ω) (L ω)}
  set B : Set Ω := {ω | 2 / 3 < L ω} ∩ ⋂ j, (E j)ᶜ
  have hL_le : P {ω | L ω ≤ 2 / 3} ≤ 4 * ε + ε * 2⁻¹ ^ (0 + 1) := by
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add (measure_convexIndicator_le hA hAε (η (n 0))) (hn 0)))
    intro ω (hω : L ω ≤ 2 / 3)
    by_cases h : ω ∈ E 0
    · exact Or.inr h
    · left
      change convexIndicator (η (n 0)) A ω ≤ 3 / 4
      simp only [E, Set.mem_ofPred_eq, not_le, edist_lt_ofReal, Real.dist_eq] at h
      linarith [abs_lt.1 h]
  refine ⟨B, ?_, fun ω hω j ↦ ?_⟩
  · have h_compl : Bᶜ ⊆ {ω | L ω ≤ 2 / 3} ∪ ⋃ j, E j := by
      intro ω hω
      simp only [B, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        not_and, not_forall, not_not] at hω
      by_cases h : 2 / 3 < L ω
      · obtain ⟨j, hj⟩ := hω h
        exact Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩)
      · exact Or.inl (not_lt.1 h)
    calc P Bᶜ ≤ P {ω | L ω ≤ 2 / 3} + ∑' j, P (E j) :=
          (measure_mono h_compl).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_iUnion_le _)))
      _ ≤ (4 * ε + ε * 2⁻¹ ^ (0 + 1)) + ∑' j, ε * 2⁻¹ ^ (j + 1) :=
          add_le_add hL_le (tsum_le_tsum hn)
      _ ≤ 4 * ε + ε + ε := by
          rw [tsum_mul_inv_two_pow_succ]
          gcongr
          calc ε * 2⁻¹ ^ (0 + 1) ≤ ε * 1 := by
                gcongr
                simp
            _ = ε := mul_one ε
      _ = 6 * ε := by ring
  · obtain ⟨h1, h2⟩ := hω
    have hj : ω ∉ E j := Set.mem_iInter.1 h2 j
    simp only [E, Set.mem_ofPred_eq, not_le, edist_lt_ofReal, Real.dist_eq] at hj
    simp only [Set.mem_ofPred_eq] at h1
    linarith [abs_lt.1 hj]

section StoppingTime

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [FirstCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- **Lemma 4.2 of Beiglböck–Siorpaes.** Let `ρ n` be stopping times with `ρ n ≤ T` with
probability at most `ε`, and let `D n` be finite sets of times before `T`. There are forward convex
weights `μ n` (supported in `[n, ∞)`) and a stopping time `ρ`, with `ρ ≤ T` with probability at
most `6ε`, such that `1_{s < ρ} ≤ 2 ∑_k μ n k 1_{s < ρ k}` for all `n` and `s ∈ D n`. -/
theorem exists_isStoppingTime_one_le_two_mul_convexIndicator [IsFiniteMeasure P]
    [𝓕.IsRightContinuous] {ρs : ℕ → Ω → WithTop ι} (hρs : ∀ n, IsStoppingTime 𝓕 (ρs n))
    {T : ι} (hε : 0 < ε) (hP : ∀ n, P {ω | ρs n ω ≤ T} ≤ ε) (D : ℕ → Finset ι)
    (hDT : ∀ n, ∀ s ∈ D n, s ≤ T) :
    ∃ μ : ℕ → StdSimplex ℝ ℕ, (∀ n k, k < n → (μ n).weights k = 0) ∧
      ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≤ T} ≤ 6 * ε ∧
        ∀ n, ∀ s ∈ D n, ∀ ω, (s : WithTop ι) < ρ ω →
          1 ≤ 2 * convexIndicator (μ n) (fun k ↦ {ω | (s : WithTop ι) < ρs k ω}) ω := by
  set A : ℕ → Set Ω := fun k ↦ {ω | (T : WithTop ι) < ρs k ω}
  have hA (k : ℕ) : MeasurableSet (A k) := 𝓕.le T _ ((hρs k).measurableSet_gt T)
  have hAε (k : ℕ) : P (A k)ᶜ ≤ ε := by
    convert hP k using 2
    ext ω
    simp [A, not_lt]
  obtain ⟨μ, hμ0, B, hB, hBμ⟩ := exists_convexWeights_forall_gt_half hA hε hAε
  refine ⟨μ, hμ0, ?_⟩
  -- the time `s` if the convex combination at `s` is at most `1/2`, and `⊤` otherwise
  set c : ℕ × ι → Ω → ℝ := fun p ω ↦
    convexIndicator (μ p.1) (fun k ↦ {ω | (p.2 : WithTop ι) < ρs k ω}) ω
  have hc_meas (p : ℕ × ι) : Measurable[𝓕 p.2] (c p) :=
    measurable_convexIndicator (mΩ := 𝓕 p.2) (μ p.1) fun k ↦ (hρs k).measurableSet_gt p.2
  set σ : ℕ × ι → Ω → WithTop ι := fun p ω ↦ if c p ω ≤ 2⁻¹ then (p.2 : WithTop ι) else ⊤
  have hσ (p : ℕ × ι) : IsStoppingTime 𝓕 (σ p) := by
    intro t
    by_cases hpt : p.2 ≤ t
    · have h_eq : {ω | σ p ω ≤ t} = {ω | c p ω ≤ 2⁻¹} := by
        ext ω
        simp only [σ, Set.mem_ofPred_eq]
        split_ifs with h
        · simp [h, hpt]
        · simp [h]
      rw [h_eq]
      have hmeas : MeasurableSet[𝓕 p.2] {ω | c p ω ≤ 2⁻¹} :=
        measurableSet_le (hc_meas p) measurable_const
      exact 𝓕.mono hpt _ hmeas
    · have h_eq : {ω | σ p ω ≤ t} = ∅ := by
        ext ω
        simp only [σ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> simp [hpt]
      rw [h_eq]
      exact @MeasurableSet.empty _ (𝓕 t)
  set S : Set (ℕ × ι) := {p | p.2 ∈ D p.1}
  have hS : S.Countable := by
    have : S = ⋃ n, (fun s ↦ (n, s)) '' (D n : Set ι) := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      constructor
      · intro h
        exact ⟨p.1, p.2, h, rfl⟩
      · rintro ⟨n, s, hs, rfl⟩
        exact hs
    rw [this]
    exact Set.countable_iUnion fun n ↦ ((D n).finite_toSet.image _).countable
  set ρ : Ω → WithTop ι := fun ω ↦ ⨅ p ∈ S, σ p ω
  refine ⟨ρ, IsStoppingTime.biInf' hS fun p _ ↦ hσ p, ?_, ?_⟩
  · -- on `B`, `ρ = ⊤`
    refine le_trans (measure_mono ?_) hB
    intro ω (hω : ρ ω ≤ T) hωB
    have h_top : ρ ω = ⊤ := by
      refine iInf₂_eq_top.2 fun p hp ↦ ?_
      have h_sub : ∀ k, A k ⊆ {ω | (p.2 : WithTop ι) < ρs k ω} := fun k ω' h ↦
        (WithTop.coe_le_coe.2 (hDT p.1 p.2 hp)).trans_lt h
      have : 2⁻¹ < c p ω := by
        rw [← one_div]
        exact (hBμ ω hωB p.1).trans_le (convexIndicator_mono (μ p.1) h_sub ω)
      simp [σ, not_le.2 this]
    rw [h_top] at hω
    exact absurd hω (by simp)
  · intro n s hs ω hsρ
    have h_le : ρ ω ≤ σ (n, s) ω := iInf₂_le (n, s) hs
    by_contra h
    have h' : c (n, s) ω ≤ 2⁻¹ := by
      push Not at h
      linarith
    have h_eq : σ (n, s) ω = s := by simp [σ, h']
    rw [h_eq] at h_le
    exact absurd (hsρ.trans_le h_le) (lt_irrefl _)

end StoppingTime

end ProbabilityTheory
