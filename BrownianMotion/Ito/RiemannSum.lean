/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Grid
public import BrownianMotion.Integral.Lenglart
public import BrownianMotion.Integral.Linearity
public import BrownianMotion.Integral.Stopping
public import BrownianMotion.MartingaleStructure.QuadraticVariation
public import BrownianMotion.StochasticIntegral.LeftLimitProcess

/-!
# Riemann sums of the stochastic integral

For an adapted process `Y` and a finite set of times `D`, the step process `s ↦ Y (leftStep D s)`
takes on each interval `(d, d⁺]` of the grid `D` the value of `Y` at its left endpoint. Its
stochastic integral against `X` at a time `t` is the Riemann sum
`∑_{d} B (Y_d) (X_{d⁺} - X_d)` along the grid `{⊥, t} ∪ (D ∩ [⊥, t))`
(`ae_stochIntegral_comp_leftStep`), with no boundedness assumption on `Y`.

## Main statements

* `ae_stochIntegral_comp_leftStep`: the stochastic integral of a step process is a Riemann sum.
* `tendstoUcp_stochIntegral_comp_leftStep`,
  `exists_subseq_tendstoUniformlyOn_stochIntegral_comp_leftStep`: along the finite sets `Dₙ`
  increasing to a countable dense set, the integrals of the step processes `Y (leftStep Dₙ ·)`
  converge to the integral of the left-limit process `Y₋`, uniformly on compacts in probability,
  and almost surely along a subsequence.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section LeftStep

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] {D : Finset ι} {s t : ι}

/-- For `⊥ < s ≤ t`, the left step `leftStep D s` belongs to the grid
`{⊥, t} ∪ (D ∩ [⊥, t))` and `s` lies in the interval of the grid starting at it. -/
lemma leftStep_mem_Ioc_gridNext (hs : s ≠ ⊥) (hst : s ≤ t) :
    leftStep D s ∈ insert ⊥ (insert t (D.filter (· < t))) ∧ leftStep D s < s ∧
      s ≤ gridNext (insert ⊥ (insert t (D.filter (· < t)))) (leftStep D s) := by
  classical
  set Gr := insert ⊥ (insert t (D.filter (· < t)))
  set d := leftStep D s
  have hds : d < s := leftStep_lt hs
  have hdG : d ∈ Gr := by
    have h := Finset.max'_mem (insert ⊥ {j ∈ D | j < s}) (by simp)
    rcases Finset.mem_insert.1 h with h | h
    · rw [show d = ⊥ from h]
      exact Finset.mem_insert_self _ _
    · have hj := Finset.mem_filter.1 h
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hj.1, hj.2.trans_le hst⟩))
  refine ⟨hdG, hds, not_lt.1 fun h ↦ ?_⟩
  -- otherwise the next point of the grid would be a point of `D` strictly between `d` and `s`
  have htG : t ∈ Gr := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hdt : d < t := hds.trans_le hst
  have h_lt : d < gridNext Gr d := lt_gridNext htG hdt
  have h_mem : gridNext Gr d ∈ Gr := gridNext_mem h_lt
  rcases Finset.mem_insert.1 h_mem with h_bot | h_mem
  · exact absurd (h_bot ▸ h_lt) not_lt_bot
  rcases Finset.mem_insert.1 h_mem with h_t | h_mem
  · exact absurd (h_t ▸ h) (not_lt.2 hst)
  · exact absurd (le_leftStep (Finset.mem_filter.1 h_mem).1 h) (not_le.2 h_lt)

omit [ConditionallyCompleteLinearOrderBot ι] in
/-- The left step of a point of a finite set containing `⊥` belongs to the set. -/
lemma leftStep_mem {ι : Type*} [LinearOrder ι] [OrderBot ι] {G : Finset ι} (hbot : ⊥ ∈ G)
    (s : ι) : leftStep G s ∈ G := by
  have h := Finset.max'_mem (insert ⊥ {j ∈ G | j < s}) (by simp)
  rcases Finset.mem_insert.1 h with h | h
  · rw [show leftStep G s = ⊥ from h]
    exact hbot
  · exact (Finset.mem_filter.1 h).1

omit [ConditionallyCompleteLinearOrderBot ι] in
/-- The next point of a finite set `G` after its left step at a point `e ≠ ⊥` of `G` is `e`. -/
lemma gridNext_leftStep {ι : Type*} [LinearOrder ι] [OrderBot ι] {G : Finset ι} {e : ι}
    (he : e ∈ G) (he_bot : e ≠ ⊥) :
    gridNext G (leftStep G e) = e := by
  have h_lt : leftStep G e < e := leftStep_lt he_bot
  refine le_antisymm (gridNext_le he h_lt) (not_lt.1 fun h ↦ ?_)
  have h_lt' : leftStep G e < gridNext G (leftStep G e) := lt_gridNext he h_lt
  exact absurd (le_leftStep (gridNext_mem h_lt') h) (not_le.2 h_lt')

omit [ConditionallyCompleteLinearOrderBot ι] in
/-- The left step at the next point of a finite set `G` after a point `d` of `G` is `d`. -/
lemma leftStep_gridNext {ι : Type*} [LinearOrder ι] [OrderBot ι] {G : Finset ι} {d : ι}
    (hd : d ∈ G) (h : d < gridNext G d) :
    leftStep G (gridNext G d) = d := by
  refine le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ ?_) (le_leftStep hd h)
  rcases Finset.mem_insert.1 hj with rfl | hj
  · exact bot_le
  · obtain ⟨hjG, hj⟩ := Finset.mem_filter.1 hj
    exact le_of_lt_gridNext hjG hj

omit [ConditionallyCompleteLinearOrderBot ι] in
/-- **Forward and backward increments along a finite set**: for a finite set `G` containing `⊥`,
`∑_{d ∈ G} g d d⁺ = ∑_{d ∈ G} g d⁻ d`, where `d⁺` is the next point and `d⁻` the left step, if `g`
vanishes on the diagonal. -/
lemma sum_gridNext_eq_sum_leftStep {ι M : Type*} [LinearOrder ι] [OrderBot ι] [AddCommMonoid M]
    {G : Finset ι} (hbot : ⊥ ∈ G) (g : ι → ι → M) (hg : ∀ x, g x x = 0) :
    ∑ d ∈ G, g d (gridNext G d) = ∑ d ∈ G, g (leftStep G d) d := by
  classical
  have h1 : ∑ d ∈ G, g d (gridNext G d) = ∑ d ∈ G with d < gridNext G d, g d (gridNext G d) := by
    refine (Finset.sum_filter_of_ne fun d _ h ↦ ?_).symm
    by_contra h'
    exact h (by rw [le_antisymm (not_lt.1 h') le_gridNext, hg])
  have h2 : ∑ d ∈ G, g (leftStep G d) d = ∑ d ∈ G with d ≠ ⊥, g (leftStep G d) d := by
    refine (Finset.sum_filter_of_ne fun d _ h ↦ ?_).symm
    by_contra h'
    exact h (by rw [h', leftStep_bot, hg])
  rw [h1, h2]
  refine Finset.sum_nbij' (fun d ↦ gridNext G d) (fun e ↦ leftStep G e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdG, hd⟩ := Finset.mem_filter.1 hd
    exact Finset.mem_filter.2 ⟨gridNext_mem hd, (bot_le.trans_lt hd).ne'⟩
  · intro e he
    obtain ⟨heG, he⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨leftStep_mem hbot e, ?_⟩
    rw [gridNext_leftStep heG he]
    exact leftStep_lt he
  · intro d hd
    obtain ⟨hdG, hd⟩ := Finset.mem_filter.1 hd
    exact leftStep_gridNext hdG hd
  · intro e he
    obtain ⟨heG, he⟩ := Finset.mem_filter.1 he
    exact gridNext_leftStep heG he
  · intro d hd
    obtain ⟨hdG, hd⟩ := Finset.mem_filter.1 hd
    rw [leftStep_gridNext hdG hd]

end LeftStep

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ}

/-- **The stochastic integral of a step process is a Riemann sum**: for an adapted process `Y`, a
finite set of times `D` and a time `t`, almost surely,
`∫_{(⊥, t]} B (Y_{leftStep D s}, dX_s) = ∑_{d ∈ Gr} B (Y_d) (X_{d⁺} - X_d)`, where `Gr` is the grid
`{⊥, t} ∪ (D ∩ [⊥, t))` and `d⁺ = gridNext Gr d`. -/
theorem ae_stochIntegral_comp_leftStep [IsFiniteMeasure P] (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P) {Y : ι → Ω → E}
    (hY : StronglyAdapted 𝓕 Y) (D : Finset ι) (t : ι) :
    ∀ᵐ ω ∂P, stochIntegral B (fun s ω ↦ Y (leftStep D s) ω) X 𝓕 P t ω
      = ∑ d ∈ insert ⊥ (insert t (D.filter (· < t))),
          B (Y d ω) (X (gridNext (insert ⊥ (insert t (D.filter (· < t)))) d) ω - X d ω) := by
  classical
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  set Gr := insert ⊥ (insert t (D.filter (· < t)))
  have hGr_le (d : ι) (hd : d ∈ Gr) : d ≤ t := by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact bot_le
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact le_rfl
    · exact (Finset.mem_filter.1 hd).2.le
  have hGr_next (d : ι) (hd : d ∈ Gr) : gridNext Gr d ≤ t := by
    rcases (le_gridNext (G := Gr) (s := d)).lt_or_eq with h | h
    · exact hGr_le _ (gridNext_mem h)
    · rw [← h]
      exact hGr_le d hd
  -- the step process and its stopped version at `t`
  set V : ι → Ω → E := fun s ω ↦ Y (leftStep D s) ω
  have hV_pred : IsStronglyPredictable 𝓕 V := hY.isStronglyPredictable_comp_leftStep D
  have hV_le (s : ι) (ω : Ω) : ‖V s ω‖ ≤ ∑ d ∈ insert ⊥ D, ‖Y d ω‖ := by
    refine Finset.single_le_sum (f := fun d ↦ ‖Y d ω‖) (fun _ _ ↦ norm_nonneg _) ?_
    have h := Finset.max'_mem (insert ⊥ {j ∈ D | j < s}) (by simp)
    rcases Finset.mem_insert.1 h with h | h
    · rw [show leftStep D s = ⊥ from h]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 h).1
  have hV : IsControlIntegrable 𝓕 A V :=
    IsControlIntegrable.of_bddAbove hV_pred fun ω _ ↦
      ⟨∑ d ∈ insert ⊥ D, ‖Y d ω‖, by rintro _ ⟨s, -, rfl⟩; exact hV_le s ω⟩
  have hτ : IsStoppingTime 𝓕 (fun _ : Ω ↦ (t : WithTop ι)) := isStoppingTime_const 𝓕 _
  set Vt : ι → Ω → E := fun s ω ↦ if (s : WithTop ι) ≤ (t : WithTop ι) then V s ω else 0
  have hVt : IsControlIntegrable 𝓕 A Vt := hV.ite_le hτ
  -- the truncated coefficients and the approximating simple processes
  set c : ℕ → ι → Ω → E := fun k d ω ↦ {ω | ‖Y d ω‖ ≤ k}.indicator (Y d) ω
  have hc (k : ℕ) : ∀ d ∈ Gr, StronglyMeasurable[𝓕 d] (c k d) := fun d _ ↦
    (hY d).indicator (measurableSet_le (hY d).norm.measurable measurable_const)
  have hc_le (k : ℕ) (d : ι) (ω : Ω) : ‖c k d ω‖ ≤ k := by
    simp only [c, Set.indicator]
    split_ifs with h
    · exact h
    · simp
  have hc_bdd (k : ℕ) : ∃ C, ∀ d ∈ Gr, ∀ ω, ‖c k d ω‖ ≤ C := ⟨k, fun d _ ω ↦ hc_le k d ω⟩
  set W : ℕ → SimpleProcess E 𝓕 := fun k ↦ SimpleProcess.ofGrid Gr (c k) (hc k) (hc_bdd k)
  set Ylim : ι → Ω → G := fun u ω ↦
    ∑ d ∈ Gr, B (Y d ω) (X (min (gridNext Gr d) u) ω - X (min d u) ω)
  have hc_ev (d : ι) (ω : Ω) : ∀ᶠ k in atTop, c k d ω = Y d ω := by
    filter_upwards [eventually_ge_atTop ⌈‖Y d ω‖⌉₊] with k hk
    exact Set.indicator_of_mem (show ω ∈ {ω | ‖Y d ω‖ ≤ k} from
      (Nat.le_ceil _).trans (Nat.cast_le.2 hk)) _
  have hW_lim : ∀ᵐ ω ∂P, ∀ u, Tendsto (fun k ↦ (W k ●[B] X) u ω) atTop (𝓝 (Ylim u ω)) :=
    ae_of_all _ fun ω u ↦ by
      simp only [W, SimpleProcess.integral_ofGrid_apply]
      refine tendsto_finsetSum _ fun d _ ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [hc_ev d ω] with k hk
      rw [hk]
  -- the values of the approximating processes
  have hW_apply (k : ℕ) (s : ι) (ω : Ω) (hs : s ≠ ⊥) (hst : s ≤ t) :
      W k s ω = c k (leftStep D s) ω := by
    obtain ⟨hdG, hds, hsd⟩ := leftStep_mem_Ioc_gridNext (D := D) hs hst
    exact SimpleProcess.ofGrid_apply_of_mem_Ioc _ _ _ hdG hds hsd ω
  have hW_gt (k : ℕ) (s : ι) (ω : Ω) (hts : t < s) : W k s ω = 0 :=
    SimpleProcess.ofGrid_apply_eq_zero _ _ _
      (fun d hd _ ↦ (hGr_next d hd).trans_lt hts) ω
  -- the control seminorms of `W k - Vt` vanish in the limit
  set ρ : ℕ → Ω → WithTop ι := controlTime A Vt
  have hρ (j : ℕ) : IsStoppingTime 𝓕 (ρ j) := hVt.isStoppingTime_controlTime hA j
  have hρ_lt (ω : Ω) (u : ι) : ∃ j, (u : WithTop ι) < ρ j ω :=
    exists_lt_controlTime hA.monotone hA.isRightContinuous hVt.lintegral_ne_top ω u
  set U : ℕ → ι → Ω → E := fun k s ω ↦ if ⊥ < s then W k s ω - Vt s ω else 0
  have hU_le (k : ℕ) (s : ι) (ω : Ω) : ‖U k s ω‖ ≤ ‖Vt s ω‖ := by
    simp only [U, Vt]
    split_ifs with h1 h2
    · rw [hW_apply k s ω h1.ne' (WithTop.coe_le_coe.1 h2)]
      simp only [c, V, Set.indicator]
      split_ifs
      · simp
      · simp
    · rw [hW_gt k s ω (not_le.1 (WithTop.coe_le_coe.not.1 h2)), sub_zero, norm_zero]
    · simp
    · simp
  have hU_lim (s : ι) (ω : Ω) : Tendsto (fun k ↦ U k s ω) atTop (𝓝 0) := by
    simp only [U, Vt]
    split_ifs with h1 h2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc_ev (leftStep D s) ω] with k hk
      rw [hW_apply k s ω h1.ne' (WithTop.coe_le_coe.1 h2), hk, sub_self]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      simp [hW_gt k s ω (not_le.1 (WithTop.coe_le_coe.not.1 h2))]
    · exact tendsto_const_nhds
  have hW_cns (j : ℕ) : Tendsto (fun k ↦ controlNormSq P A (ρ j)
      (fun s ω ↦ W k s ω - Vt s ω)) atTop (𝓝 0) := by
    set ν := controlMeasure P A hA.adapted hA.isRightContinuous hA.monotone (ρ j)
    have hVt_meas : Measurable fun p : ι × Ω ↦ ‖Vt p.1 p.2‖ₑ ^ 2 :=
      ((hVt.isStronglyPredictable.mono 𝓕.predictable_le_prod).eNorm).pow_const 2
    have hU_meas (k : ℕ) : Measurable fun p : ι × Ω ↦ ‖U k p.1 p.2‖ₑ ^ 2 := by
      have h1 := ((W k).isStronglyPredictable.mono 𝓕.predictable_le_prod).sub
        (hVt.isStronglyPredictable.mono 𝓕.predictable_le_prod)
      have h2 : MeasurableSet {p : ι × Ω | ⊥ < p.1} :=
        measurableSet_lt measurable_const measurable_fst
      exact ((h1.ite h2 stronglyMeasurable_const).eNorm).pow_const 2
    have h_eq (k : ℕ) : controlNormSq P A (ρ j) (fun s ω ↦ W k s ω - Vt s ω)
        = ∫⁻ p, ‖U k p.1 p.2‖ₑ ^ 2 ∂ν := by
      rw [lintegral_controlMeasure_eq_controlNormSq hA.adapted hA.isRightContinuous hA.monotone
        (hρ j) (hU_meas k)]
      refine lintegral_congr fun ω ↦ ?_
      congr 1
      refine setLIntegral_congr_fun (measurable_prodMk_right
        (hρ j).measurableSet_setOf_bot_lt_coe_lt) fun s hs ↦ ?_
      simp only [U, ite_eq_left hs.1]
    simp_rw [h_eq]
    have h_dct := tendsto_lintegral_of_dominated_convergence (μ := ν) (f := fun _ ↦ 0)
      (fun p ↦ ‖Vt p.1 p.2‖ₑ ^ 2) hU_meas (fun k ↦ ae_of_all _ fun p ↦ ?_) ?_
      (ae_of_all _ fun p ↦ ?_)
    · simpa using h_dct
    · dsimp only
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hU_le k p.1 p.2)
    · rw [lintegral_controlMeasure_eq_controlNormSq hA.adapted hA.isRightContinuous hA.monotone
        (hρ j) hVt_meas]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
        (ENNReal.natCast_ne_top j)) (measure_ne_top P _)) controlNormSq_controlTime_le
    · have := ((ENNReal.continuous_pow 2).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp (hU_lim p.1 p.2))
      simpa [Function.comp_def] using this
  have h_eq := ae_eq_stochIntegral_of_tendsto hX_rc hX hA hVt hW_lim hρ hρ_lt hW_cns
  have h_stop := ae_stoppedProcess_stochIntegral hX_cadlag hX hA hV hτ
  filter_upwards [h_eq, h_stop] with ω h1 h2
  have h3 := h2 t
  rw [MeasureTheory.stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (t : WithTop ι)) (ω := ω) le_rfl]
    at h3
  rw [h3, ← h1 t]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [min_eq_left (hGr_next d hd), min_eq_left (hGr_le d hd)]

section Convergence

variable {Y : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [NormedSpace ℝ E] in
/-- The step processes `Y (leftStep Dₙ ·)` along the finite sets `Dₙ` increasing to the countable
dense set `denseSet ι` converge to the left-limit process `Y₋`, for paths with left limits. -/
lemma tendsto_comp_leftStep_denseFinset
    (hY_lim : ∀ ω t, ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) (t : ι) (ω : Ω) :
    Tendsto (fun n ↦ Y (leftStep (denseFinset ι n) t) ω) atTop (𝓝 (leftLimProcess Y t ω)) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp [leftStep_bot, leftLimProcess_bot]
  by_cases h_cov : ∃ s, s ⋖ t
  · -- `t` covers `s`, which is isolated from the right: eventually `leftStep Dₙ t = s`
    obtain ⟨s, hs⟩ := h_cov
    have hs_mem := eventually_mem_denseFinset
      (mem_denseSet_of_nhdsGT_eq_bot (nhdsGT_eq_bot_iff.2 (.inr ⟨t, hs⟩)))
    rw [leftLimProcess_of_covBy hs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs_mem] with n hn
    rw [le_antisymm (hs.le_of_lt (leftStep_lt ht)) (le_leftStep hn hs.lt)]
  · -- otherwise `leftStep Dₙ t` increases to `t` strictly from the left
    simp only [not_exists] at h_cov
    obtain ⟨l, hl⟩ := hY_lim ω t
    rw [tendsto_leftLimProcess_of_not_covBy ht h_cov hl]
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ leftStep_lt ht⟩)
    refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun u hu ↦ .of_forall fun n ↦ (leftStep_lt ht).trans hu⟩
    obtain ⟨c, huc, hct⟩ : ∃ c, u < c ∧ c < t := by
      by_contra! h
      exact h_cov u ⟨hu, fun c huc hct ↦ (h c huc).not_gt hct⟩
    obtain ⟨d, hd_mem, hd⟩ := (denseSet_dense ι).exists_mem_open isOpen_Ioo ⟨c, huc, hct⟩
    filter_upwards [eventually_mem_denseFinset hd_mem] with n hn
    exact hd.1.trans_le (le_leftStep hn hd.2)

omit [MeasurableSpace ι] [BorelSpace ι] [NormedSpace ℝ E] in
/-- The step processes `Y (leftStep Dₙ ·)` of an adapted process with càdlàg paths are dominated by
the predictable process `s ↦ supₙ ‖Y (leftStep Dₙ s)‖`, whose paths are bounded on the intervals
`Iic t`. -/
lemma exists_isStronglyPredictable_norm_comp_leftStep_le (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    ∃ Φ : ι → Ω → ℝ, IsStronglyPredictable 𝓕 Φ ∧
      (∀ ω t, BddAbove ((fun s ↦ ‖Φ s ω‖) '' Set.Iic t)) ∧
      (∀ n s ω, ‖Y (leftStep (denseFinset ι n) s) ω‖ ≤ Φ s ω) ∧
      ∀ s ω, ‖leftLimProcess Y s ω‖ ≤ Φ s ω := by
  -- the paths of `Y` are bounded on the intervals `Iic t`
  have h_bdd (ω : Ω) (t : ι) : ∃ C, 0 ≤ C ∧ ∀ u ≤ t, ‖Y u ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact (hY_cadlag ω)
      (Set.Icc_bot (a := t) ▸ isCompact_Icc)).exists_norm_le
    exact ⟨max C 0, le_max_right _ _,
      fun u hu ↦ (hC _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  have h_leftStep_le (D : Finset ι) (s : ι) : leftStep D s ≤ s := by
    rcases eq_or_ne s ⊥ with rfl | hs
    · rw [leftStep_bot]
    · exact (leftStep_lt hs).le
  set Φ : ι → Ω → ℝ := fun s ω ↦ (⨆ n, ‖Y (leftStep (denseFinset ι n) s) ω‖ₑ).toReal
  have h_le_C (ω : Ω) (s t : ι) (hst : s ≤ t) {C : ℝ} (hC : ∀ u ≤ t, ‖Y u ω‖ ≤ C) :
      ⨆ n, ‖Y (leftStep (denseFinset ι n) s) ω‖ₑ ≤ ENNReal.ofReal C :=
    iSup_le fun n ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC _ ((h_leftStep_le (denseFinset ι n) s).trans hst))
  have h_ne_top (ω : Ω) (s : ι) : ⨆ n, ‖Y (leftStep (denseFinset ι n) s) ω‖ₑ ≠ ⊤ := by
    obtain ⟨C, -, hC⟩ := h_bdd ω s
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_le_C ω s s le_rfl hC)
  have h_step (n : ℕ) (s : ι) (ω : Ω) : ‖Y (leftStep (denseFinset ι n) s) ω‖ ≤ Φ s ω := by
    rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono (h_ne_top ω s)
      (le_iSup (fun n ↦ ‖Y (leftStep (denseFinset ι n) s) ω‖ₑ) n)
  refine ⟨Φ, ?_, fun ω t ↦ ?_, h_step, fun s ω ↦ ?_⟩
  · refine (Measurable.ennreal_toReal (Measurable.iSup fun n ↦ ?_)).stronglyMeasurable
    exact (hY.isStronglyPredictable_comp_leftStep (denseFinset ι n)).eNorm
  · obtain ⟨C, hC0, hC⟩ := h_bdd ω t
    refine ⟨C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hC0 (h_le_C ω s t hs hC)
  · exact le_of_tendsto' ((continuous_norm.tendsto _).comp (tendsto_comp_leftStep_denseFinset
      (fun ω t ↦ (hY_cadlag ω).tendsto_nhdsLT t) s ω)) fun n ↦ h_step n s ω

/-- **Riemann sums converge to the stochastic integral**: for an adapted process `Y` with càdlàg
paths, the stochastic integrals of the step processes `Y (leftStep Dₙ ·)` converge uniformly on
compacts in probability to the stochastic integral `∫ B (Y₋, dX)` of the left-limit process. -/
theorem tendstoUcp_stochIntegral_comp_leftStep [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    TendstoUcp P (fun n ↦ stochIntegral B (fun s ω ↦ Y (leftStep (denseFinset ι n) s) ω) X 𝓕 P)
      (stochIntegral B (leftLimProcess Y) X 𝓕 P) := by
  obtain ⟨Φ, hΦ, hΦ_bdd, hΦ_le, -⟩ :=
    exists_isStronglyPredictable_norm_comp_leftStep_le hY hY_cadlag
  exact tendstoUcp_stochIntegral hX_rc hX hA
    (fun n ↦ hY.isStronglyPredictable_comp_leftStep (denseFinset ι n))
    (IsControlIntegrable.of_bddAbove hΦ hΦ_bdd) hΦ_le
    (tendsto_comp_leftStep_denseFinset fun ω t ↦ (hY_cadlag ω).tendsto_nhdsLT t)

/-- **Riemann sums converge to the stochastic integral, almost surely along a subsequence**: for an
adapted process `Y` with càdlàg paths, a subsequence of the stochastic integrals of the step
processes `Y (leftStep Dₙ ·)` converges almost surely, uniformly on the intervals `Iic T`, to
`∫ B (Y₋, dX)`. -/
theorem exists_subseq_tendstoUniformlyOn_stochIntegral_comp_leftStep [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ι,
      TendstoUniformlyOn (fun n t ↦ stochIntegral B
          (fun s ω ↦ Y (leftStep (denseFinset ι (φ n)) s) ω) X 𝓕 P t ω)
        (stochIntegral B (leftLimProcess Y) X 𝓕 P · ω) atTop (Set.Iic T) := by
  obtain ⟨Φ, hΦ, hΦ_bdd, hΦ_le, -⟩ :=
    exists_isStronglyPredictable_norm_comp_leftStep_le hY hY_cadlag
  exact (exists_subseq_tendstoUniformlyOn_stochIntegral hX_rc hX hA
    (fun n ↦ hY.isStronglyPredictable_comp_leftStep (denseFinset ι n))
    (IsControlIntegrable.of_bddAbove hΦ hΦ_bdd) hΦ_le
    (tendsto_comp_leftStep_denseFinset fun ω t ↦ (hY_cadlag ω).tendsto_nhdsLT t)).2.2

end Convergence

end ProbabilityTheory
