/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Approximation
public import BrownianMotion.BichtelerDellacherie.ConvexCombination
public import BrownianMotion.BichtelerDellacherie.GoodIntegrator
public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification
public import BrownianMotion.HilbertSemimartingale.Quasimartingale

/-!
# The Bichteler–Dellacherie theorem: local quasimartingales

An adapted càdlàg process with values in a separable Hilbert space `H` is a semimartingale if and
only if it is a good integrator: the elementary integrals at each time of the simple processes with
values in the unit ball of the dual of `H` are bounded in probability. For real processes, these
are the simple processes bounded by `1`.

The proof follows Beiglböck and Siorpaes. For a bounded good integrator `Y` and a time `T`, the
first step (`exists_isStoppingTime_isQuasimartingale`) builds, for every `ε > 0`, a stopping time
`ρ` with `ρ ≤ T` with probability at most `6ε`, such that `Y` stopped at `ρ ∧ T` is a
quasimartingale, from the discrete estimates of Lemmas 4.1 and 4.2 along finite grids exhausting a
countable dense set, and the approximation of simple processes by simple processes with endpoints
on the grids. For `H` a Hilbert space, the signs of the conditional increments of the real case are
replaced by their directions.

## Main statements

* `exists_isStoppingTime_isQuasimartingale`: a bounded right-continuous good integrator is locally
  a quasimartingale.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

@[expose] public section

open MeasureTheory Filter Finset Convexity
open scoped ENNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Y : ι → Ω → H} {K : ℝ}

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- Finite grids in `Iic T` containing `T`, increasing, whose union contains `T` and the times of
`regularityTimes ι` before `T`. -/
lemma exists_grids (T : ι) :
    ∃ D : ℕ → Finset ι, Monotone D ∧ (∀ n, ∀ s ∈ D n, s ≤ T) ∧ (∀ n, T ∈ D n) ∧
      ∀ t ≤ T, Tendsto (fun n ↦ ((D n).ceil t).untopA) atTop (𝓝 t) := by
  classical
  set D' : Set ι := insert T (regularityTimes ι ∩ Set.Iic T)
  have hD'_count : D'.Countable := (countable_regularityTimes.mono Set.inter_subset_left).insert T
  obtain ⟨d, hd⟩ := hD'_count.exists_eq_range (Set.insert_nonempty _ _)
  have hdT (k : ℕ) : d k ≤ T := by
    have : d k ∈ D' := hd ▸ Set.mem_range_self k
    rcases this with h | h
    · exact h.le
    · exact h.2
  refine ⟨fun n ↦ insert T ((Finset.range n).image d), fun m n hmn ↦ ?_, fun n s hs ↦ ?_,
    fun n ↦ Finset.mem_insert_self _ _, fun t ht ↦ ?_⟩
  · exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hmn))
  · rcases Finset.mem_insert.1 hs with rfl | hs
    · exact le_rfl
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      exact hdT k
  -- the least point of the grid above `t` converges to `t`
  refine tendsto_order.2 ⟨fun a hat ↦ Eventually.of_forall fun n ↦
    hat.trans_le (Finset.le_untopA_ceil (Finset.mem_insert_self _ _) ht), fun b htb ↦ ?_⟩
  obtain ⟨d₀, hd₀, htd₀, hd₀b⟩ : ∃ d₀ ∈ D', t ≤ d₀ ∧ d₀ < b := by
    rcases ht.eq_or_lt with rfl | htT
    · exact ⟨t, Set.mem_insert _ _, le_rfl, htb⟩
    rcases (𝓝[>] t).eq_or_neBot with h_bot | h_ne
    · exact ⟨t, Set.mem_insert_of_mem _ ⟨mem_regularityTimes_of_nhdsGT_eq_bot h_bot, ht⟩, le_rfl,
        htb⟩
    · obtain ⟨c, hc, ⟨htc, hcb⟩, -⟩ :=
        dense_regularityTimes.exists_mem_of_mem_nhdsGT (Ioo_mem_nhdsGT (lt_min htb htT))
      exact ⟨c, Set.mem_insert_of_mem _ ⟨hc, (hcb.trans_le (min_le_right _ _)).le⟩, htc.le,
        hcb.trans_le (min_le_left _ _)⟩
  obtain ⟨k, rfl⟩ : d₀ ∈ Set.range d := hd ▸ hd₀
  filter_upwards [eventually_gt_atTop k] with n hn
  exact (Finset.untopA_ceil_le (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d
    (Finset.mem_range.2 hn))) htd₀).trans_lt hd₀b

variable [𝓕.IsRightContinuous]

/-- **Bounded good integrators are locally quasimartingales** (Beiglböck–Siorpaes, Theorem 2.1): for
a good integrator `Y` with values in a Hilbert space, bounded by `K` and with right-continuous
paths, a time `T` and `ε > 0`, there is a stopping time `ρ`, with `ρ ≤ T` with probability at most
`6ε`, such that `Y` stopped at `ρ ∧ T` is a quasimartingale. -/
theorem exists_isStoppingTime_isQuasimartingale (hY : StronglyAdapted 𝓕 Y)
    (hY_bdd : ∀ t ω, ‖Y t ω‖ ≤ K) (hY_rc : ∀ ω, IsRightContinuous (Y · ω))
    (hY_good : IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) Y 𝓕 P) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧ P {ω | ρ ω ≤ T} ≤ 6 * ε ∧
      IsQuasimartingale 𝓕 (fun t ω ↦ stoppedProcess Y ρ (min t T) ω) P := by
  obtain ⟨D, hD_mono, hDT, hTD, hD⟩ := exists_grids T
  obtain ⟨C₀, hC₀, hC₀_good⟩ := hY_good.exists_nonneg T hε
  -- Lemma 4.1 on each grid
  choose ρs hρs hρs_P hρs_mv using fun n ↦
    exists_isStoppingTime_stoppedMeanVariation_le (P := P) hY hY_bdd hC₀ hC₀_good (hDT n) (hTD n)
  have hρs_P' (n : ℕ) : P {ω | ρs n ω ≤ T} ≤ ε := by
    refine le_trans (measure_mono ?_) (hρs_P n)
    intro ω (h : ρs n ω ≤ T)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top h
  -- Lemma 4.2
  obtain ⟨μ, hμ0, ρ, hρ, hρP, hρμ⟩ :=
    exists_isStoppingTime_one_le_two_mul_convexIndicator hρs hε hρs_P' D hDT
  refine ⟨ρ, hρ, hρP, ?_⟩
  -- the stopped processes are adapted
  have hY_prog := hY.isStronglyProgressive_of_rightContinuous hY_rc
  have hstop (σ : Ω → WithTop ι) (hσ : IsStoppingTime 𝓕 σ) :
      StronglyAdapted 𝓕 (stoppedProcess Y σ) :=
    hY_prog.stronglyAdapted_stoppedProcess hσ
  -- the mean variation before `ρ` along each grid is bounded
  set M : ℝ := 2 * ((C₀ + 6 * K) * P.real Set.univ)
  have h_mv (n : ℕ) : stoppedMeanVariation Y 𝓕 P (D n) ρ ≤ M := by
    refine (stoppedMeanVariation_le_sum (G := D n) (μ n).weights.support (μ n).weights
      (fun k _ ↦ (μ n).nonneg k) ρs (fun s ↦ 𝓕.le s _ (hρ.measurableSet_gt s))
      (fun k s ↦ 𝓕.le s _ ((hρs k).measurableSet_gt s))
      (fun s hs ω hsω ↦ hρμ n s hs ω hsω)).trans ?_
    have h_term (k : ℕ) (hk : k ∈ (μ n).weights.support) :
        stoppedMeanVariation Y 𝓕 P (D n) (ρs k) ≤ (C₀ + 6 * K) * P.real Set.univ := by
      have hnk : n ≤ k := by
        by_contra h
        exact (Finsupp.mem_support_iff.1 hk) (hμ0 n k (not_le.1 h))
      calc stoppedMeanVariation Y 𝓕 P (D n) (ρs k)
          ≤ stoppedMeanVariation Y 𝓕 P (D k) (ρs k) + 4 * K * P.real Set.univ :=
            stoppedMeanVariation_le_of_subset hY hY_bdd (hρs k)
              (fun t ↦ ((hstop _ (hρs k) t).mono (𝓕.le t)).aestronglyMeasurable) (hD_mono hnk)
              (hDT k)
        _ ≤ (C₀ + 2 * K) * P.real Set.univ + 4 * K * P.real Set.univ := by
            gcongr
            exact hρs_mv k
        _ = (C₀ + 6 * K) * P.real Set.univ := by ring
    calc 2 * ∑ k ∈ (μ n).weights.support, (μ n).weights k * stoppedMeanVariation Y 𝓕 P (D n) (ρs k)
        ≤ 2 * ∑ k ∈ (μ n).weights.support, (μ n).weights k * ((C₀ + 6 * K) * P.real Set.univ) := by
          gcongr with k hk
          exact h_term k hk
      _ = M := by
          rw [← Finset.sum_mul]
          have h_total : ∑ k ∈ (μ n).weights.support, (μ n).weights k = 1 := (μ n).total
          rw [h_total, one_mul]
  -- the quasimartingale property
  set Z : ι → Ω → H := fun t ω ↦ stoppedProcess Y ρ (min t T) ω
  have hZ_adapted : StronglyAdapted 𝓕 Z :=
    fun t ↦ (hstop ρ hρ (min t T)).mono (𝓕.mono (min_le_left _ _))
  refine ⟨hZ_adapted, fun t ↦ ?_, fun t ↦ ⟨M + 2 * K * P.real Set.univ, fun V hV ↦ ?_⟩⟩
  · exact Integrable.of_bound ((hZ_adapted t).mono (𝓕.le t)).aestronglyMeasurable K
      (ae_of_all _ fun ω ↦ hY_bdd _ _)
  -- reduce to time `T`, with `ρ` replaced by `ρ ∧ t ∧ T`
  set ρ' : Ω → WithTop ι := fun ω ↦ min (ρ ω) ((min t T : ι) : WithTop ι)
  have hρ' : IsStoppingTime 𝓕 ρ' := hρ.min_const (min t T)
  have hZ_eq (x : ι) (ω : Ω) : Z (min x t) ω = stoppedProcess Y ρ' (min x T) ω := by
    simp only [Z, ρ', stoppedProcess, WithTop.coe_min]
    congr 2
    exact le_antisymm (by simp [le_min_iff, min_le_iff]) (by simp [le_min_iff, min_le_iff])
  have h_eq : (V ●L Z) t = (V ●L stoppedProcess Y ρ') T := by
    ext ω
    simp only [SimpleProcess.integral_apply_eq_sum, hZ_eq]
  rw [h_eq]
  refine integral_integral_le_of_forall_grid
    (fun s ↦ (hstop ρ' hρ' s).mono (𝓕.le s)) (fun s ω ↦ hY_bdd _ _)
    (fun ω ↦ (hY_rc ω).stoppedProcess ρ') hTD hD (fun n W hW hW1 ↦ ?_) V hV
  calc P[(W ●L stoppedProcess Y ρ') T]
      ≤ stoppedMeanVariation Y 𝓕 P (D n) ρ' + 2 * K * P.real Set.univ :=
        integral_integral_stoppedProcess_le hY hY_bdd hρ' W hW hW1 (hDT n)
    _ ≤ stoppedMeanVariation Y 𝓕 P (D n) ρ + 2 * K * P.real Set.univ := by
        gcongr
        exact stoppedMeanVariation_mono (fun ω ↦ min_le_left _ _)
          (fun s ↦ 𝓕.le s _ (hρ'.measurableSet_gt s)) (fun s ↦ 𝓕.le s _ (hρ.measurableSet_gt s))
    _ ≤ M + 2 * K * P.real Set.univ := by
        gcongr
        exact h_mv n

end ProbabilityTheory
