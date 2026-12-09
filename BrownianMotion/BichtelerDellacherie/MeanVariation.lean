/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Grid
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Notation

/-!
# Mean variation along a grid, before a stopping time

For a bounded adapted process `Y` with values in a Banach space `E`, a finite grid `G` and a
stopping time `ρ`, the *stopped mean variation* `∑_{s ∈ G} E[1_{s < ρ} ‖E[Y_{s⁺} - Y_s | 𝓕_s]‖]`
(where `s⁺` is the successor of `s` in `G`) controls the expectations of the elementary integrals
against `Y^ρ` of the simple processes with values in the unit ball of the dual of `E` and with
endpoints in `G` (`integral_integral_stoppedProcess_le`), up to `2K P(Ω)` for `‖Y‖ ≤ K`.

For `Y` with values in a Hilbert space, the stopped mean variation is attained by the integral of
the directions of the conditional increments (`integral_integral_condIncrDirProcess`), and it
increases, up to `4K P(Ω)`, when the grid is refined (`stoppedMeanVariation_le_of_subset`).

These are the estimates of Lemma 3.2 of Beiglböck and Siorpaes, in the form needed for a general
index set and for processes with values in a Hilbert space. For real processes, the directions are
the signs of the conditional increments.

## Main definitions

* `stoppedMeanVariation Y 𝓕 P G ρ`: the mean variation of `Y` along `G` before `ρ`.
* `condIncrDir Y 𝓕 P G s`: the functional `⟪u, ·⟫`, for `u` the direction of
  `E[Y_{s⁺} - Y_s | 𝓕_s]`.
* `condIncrDirProcess`: the simple process equal to `1_{s < ρ} condIncrDir Y 𝓕 P G s` on
  `(s, s⁺]`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

open scoped SimpleProcess

/-- `ω ↦ v ω (x ω)` is integrable for a measurable `v` with values in the unit ball of `F*` and an
integrable `x`. -/
lemma integrable_apply_of_norm_le_one {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : Measure Ω} {v : Ω → F →L[ℝ] ℝ} (hv : StronglyMeasurable v)
    (hv_le : ∀ ω, ‖v ω‖ ≤ 1) {x : Ω → F} (hx : Integrable x P) :
    Integrable (fun ω ↦ v ω (x ω)) P := by
  refine hx.norm.mono' ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (hv.aestronglyMeasurable.prodMk hx.aestronglyMeasurable)) (ae_of_all _ fun ω ↦ ?_)
  exact ((v ω).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv_le ω))

lemma norm_indicator_one_smul_le {Ω F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set Ω} {x : F} (hx : ‖x‖ ≤ 1) (ω : Ω) : ‖A.indicator (1 : Ω → ℝ) ω • x‖ ≤ 1 := by
  by_cases h : ω ∈ A <;> simp [h, hx]

lemma stronglyMeasurable_indicator_one_smul {Ω F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet[m] A) {f : Ω → F}
    (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ A.indicator (1 : Ω → ℝ) ω • f ω) :=
  (stronglyMeasurable_one.indicator hA).smul hf

section Banach

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Y : ι → Ω → E} {K : ℝ} {G G' : Finset ι} {ρ : Ω → WithTop ι} {T : ι}

/-- The mean variation of `Y` along the finite grid `G` before the random time `ρ`:
`∑_{s ∈ G} E[1_{s < ρ} ‖E[Y_{s⁺} - Y_s | 𝓕_s]‖]`, where `s⁺ = gridNext G s`. -/
noncomputable def stoppedMeanVariation (Y : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    (G : Finset ι) (ρ : Ω → WithTop ι) : ℝ :=
  ∑ s ∈ G, ∫ ω, {ω | (s : WithTop ι) < ρ ω}.indicator
    (fun ω ↦ ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖) ω ∂P

omit [CompleteSpace E] in
lemma stoppedMeanVariation_nonneg : 0 ≤ stoppedMeanVariation Y 𝓕 P G ρ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _

/-- The stopped mean variation is monotone in the stopping time. -/
lemma stoppedMeanVariation_mono {ρ' : Ω → WithTop ι} (hρ : ∀ ω, ρ ω ≤ ρ' ω)
    (hρ_meas : ∀ s : ι, MeasurableSet {ω | (s : WithTop ι) < ρ ω})
    (hρ'_meas : ∀ s : ι, MeasurableSet {ω | (s : WithTop ι) < ρ' ω}) :
    stoppedMeanVariation Y 𝓕 P G ρ ≤ stoppedMeanVariation Y 𝓕 P G ρ' := by
  refine Finset.sum_le_sum fun s _ ↦ integral_mono ((integrable_condExp.norm).indicator
    (hρ_meas s)) ((integrable_condExp.norm).indicator (hρ'_meas s)) fun ω ↦ ?_
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ ↦ norm_nonneg _) ω
  intro ω' h
  exact (show (s : WithTop ι) < ρ ω' from h).trans_le (hρ ω')

/-- If `1_{s < ρ} ≤ 2 ∑_k μ_k 1_{s < ρ_k}` at the points of the grid, the stopped mean variation
before `ρ` is at most `2 ∑_k μ_k` times the stopped mean variations before the `ρ_k`. -/
lemma stoppedMeanVariation_le_sum {κ : Type*} (I : Finset κ) (μ : κ → ℝ)
    (hμ : ∀ k ∈ I, 0 ≤ μ k) (ρs : κ → Ω → WithTop ι)
    (hρ_meas : ∀ s : ι, MeasurableSet {ω | (s : WithTop ι) < ρ ω})
    (hρs_meas : ∀ k (s : ι), MeasurableSet {ω | (s : WithTop ι) < ρs k ω})
    (h : ∀ s ∈ G, ∀ ω, (s : WithTop ι) < ρ ω →
      1 ≤ 2 * ∑ k ∈ I, μ k * {ω | (s : WithTop ι) < ρs k ω}.indicator 1 ω) :
    stoppedMeanVariation Y 𝓕 P G ρ ≤ 2 * ∑ k ∈ I, μ k * stoppedMeanVariation Y 𝓕 P G (ρs k) := by
  have h_int (k : κ) (s : ι) : Integrable ({ω | (s : WithTop ι) < ρs k ω}.indicator
      (fun ω ↦ ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖)) P :=
    (integrable_condExp.norm).indicator (hρs_meas k s)
  have h_rhs : 2 * ∑ k ∈ I, μ k * stoppedMeanVariation Y 𝓕 P G (ρs k)
      = ∑ s ∈ G, ∫ ω, ∑ k ∈ I, 2 * (μ k * {ω | (s : WithTop ι) < ρs k ω}.indicator
        (fun ω ↦ ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖) ω) ∂P := by
    simp_rw [stoppedMeanVariation, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ ((h_int k s).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
  rw [h_rhs, stoppedMeanVariation]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  refine integral_mono ((integrable_condExp.norm).indicator (hρ_meas s))
    (integrable_finsetSum _ fun k _ ↦ ((h_int k s).const_mul _).const_mul _) fun ω ↦ ?_
  by_cases hω : (s : WithTop ι) < ρ ω
  · rw [Set.indicator_of_mem hω]
    calc ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖
        ≤ (2 * ∑ k ∈ I, μ k * {ω | (s : WithTop ι) < ρs k ω}.indicator 1 ω)
          * ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (h s hs ω hω)
      _ = ∑ k ∈ I, 2 * (μ k * {ω | (s : WithTop ι) < ρs k ω}.indicator
          (fun ω ↦ ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖) ω) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : (s : WithTop ι) < ρs k ω
        · simp [Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ι) < ρs k ω} from hk)]
          ring
        · simp [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ι) < ρs k ω} from hk)]
  · rw [Set.indicator_of_notMem hω]
    refine Finset.sum_nonneg fun k hk ↦ mul_nonneg zero_le_two (mul_nonneg (hμ k hk) ?_)
    exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _

/-- `E[W (Y_u - Y_s)] = E[W E[Y_u - Y_s | 𝓕 s]]` for an `𝓕 s`-measurable `W` with values in the
unit ball of the dual of `E`. -/
lemma integral_apply_sub_eq_integral_apply_condExp [IsFiniteMeasure P]
    (hY_int : ∀ t, Integrable (Y t) P) {s u : ι} {W : Ω → E →L[ℝ] ℝ}
    (hW : StronglyMeasurable[𝓕 s] W) (hW_bdd : ∀ ω, ‖W ω‖ ≤ 1) :
    ∫ ω, W ω (Y u ω - Y s ω) ∂P = ∫ ω, W ω (P[Y u - Y s | 𝓕 s] ω) ∂P := by
  have h_int : Integrable (Y u - Y s) P := (hY_int u).sub (hY_int s)
  calc ∫ ω, W ω (Y u ω - Y s ω) ∂P
      = ∫ ω, P[fun ω ↦ W ω ((Y u - Y s) ω) | 𝓕 s] ω ∂P := (integral_condExp (𝓕.le s)).symm
    _ = ∫ ω, W ω (P[Y u - Y s | 𝓕 s] ω) ∂P :=
        integral_congr_ae (condExp_bilin_of_stronglyMeasurable_left (.id ℝ (E →L[ℝ] ℝ)) hW
          (integrable_apply_of_norm_le_one (hW.mono (𝓕.le s)) hW_bdd h_int) h_int)

/-- The basic estimate: for an `𝓕 s`-measurable `W` with values in the dual of `E` and with
`‖W‖ ≤ 1_A`, `E[W (Y_u - Y_s)] ≤ E[1_A ‖E[Y_u - Y_s | 𝓕 s]‖]`. -/
lemma integral_apply_sub_le_integral_indicator_norm_condExp [IsFiniteMeasure P]
    (hY_int : ∀ t, Integrable (Y t) P) {s u : ι} {W : Ω → E →L[ℝ] ℝ}
    (hW : StronglyMeasurable[𝓕 s] W) {A : Set Ω} (hA : MeasurableSet A)
    (hWA : ∀ ω, ‖W ω‖ ≤ A.indicator 1 ω) :
    ∫ ω, W ω (Y u ω - Y s ω) ∂P
      ≤ ∫ ω, A.indicator (fun ω ↦ ‖P[Y u - Y s | 𝓕 s] ω‖) ω ∂P := by
  have hW_bdd : ∀ ω, ‖W ω‖ ≤ 1 := fun ω ↦ (hWA ω).trans (Set.indicator_le_self' (by simp) ω)
  rw [integral_apply_sub_eq_integral_apply_condExp hY_int hW hW_bdd]
  refine integral_mono (integrable_apply_of_norm_le_one (hW.mono (𝓕.le s)) hW_bdd
    integrable_condExp) ((integrable_condExp.norm).indicator hA) fun ω ↦ ?_
  calc W ω (P[Y u - Y s | 𝓕 s] ω) ≤ ‖W ω‖ * ‖P[Y u - Y s | 𝓕 s] ω‖ :=
        (Real.le_norm_self _).trans ((W ω).le_opNorm _)
    _ ≤ A.indicator 1 ω * ‖P[Y u - Y s | 𝓕 s] ω‖ :=
        mul_le_mul_of_nonneg_right (hWA ω) (norm_nonneg _)
    _ = A.indicator (fun ω ↦ ‖P[Y u - Y s | 𝓕 s] ω‖) ω := by
        by_cases hω : ω ∈ A <;> simp [hω]

lemma gridNext_le_of_forall_le (hGT : ∀ s ∈ G, s ≤ T) {s : ι} (hs : s ∈ G) :
    gridNext G s ≤ T := by
  rcases (le_gridNext (G := G) (s := s)).lt_or_eq with h | h
  · exact hGT _ (gridNext_mem h)
  · rw [← h]
    exact hGT s hs

variable [OrderBot ι]

omit [CompleteSpace E] in
/-- Before `ρ`, the increments of `Y` and of `Y^ρ` along the grid, paired with functionals of norm
at most `1`, differ by at most `2K` in total. -/
lemma abs_sum_indicator_apply_sub_stoppedProcess_le (hY_bdd : ∀ t ω, ‖Y t ω‖ ≤ K)
    (w : ι → Ω → E →L[ℝ] ℝ) (hw : ∀ s ω, ‖w s ω‖ ≤ 1) (ω : Ω) :
    |∑ s ∈ G, {ω | (s : WithTop ι) < ρ ω}.indicator 1 ω
        * w s ω (Y (gridNext G s) ω - stoppedProcess Y ρ (gridNext G s) ω)| ≤ 2 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hY_bdd ⊥ ω)
  set g : ι → ℝ := fun s ↦ {ω | (s : WithTop ι) < ρ ω}.indicator 1 ω
        * w s ω (Y (gridNext G s) ω - stoppedProcess Y ρ (gridNext G s) ω)
  have hg_bdd (s : ι) : |g s| ≤ 2 * K := by
    simp only [g, abs_mul]
    have h1 : |{ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω| ≤ 1 := by
      by_cases h : ω ∈ {ω | (s : WithTop ι) < ρ ω} <;> simp [h]
    have h2 : ‖Y (gridNext G s) ω - stoppedProcess Y ρ (gridNext G s) ω‖ ≤ 2 * K := by
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖stoppedProcess Y ρ (gridNext G s) ω‖ ≤ K := by
        simp only [stoppedProcess]
        exact hY_bdd _ _
      linarith [hY_bdd (gridNext G s) ω]
    have h4 : |w s ω (Y (gridNext G s) ω - stoppedProcess Y ρ (gridNext G s) ω)| ≤ 2 * K := by
      rw [← Real.norm_eq_abs]
      exact ((w s ω).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hw s ω)).trans h2)
    calc |{ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω|
          * |w s ω (Y (gridNext G s) ω - stoppedProcess Y ρ (gridNext G s) ω)|
        ≤ 1 * (2 * K) := by gcongr
      _ = 2 * K := one_mul _
  -- a term vanishes unless `s < ρ < s⁺`, which holds for at most one `s ∈ G`
  have hg_zero (s : ι) (h : ¬ ((s : WithTop ι) < ρ ω ∧ ρ ω < gridNext G s)) : g s = 0 := by
    simp only [g]
    by_cases hs : (s : WithTop ι) < ρ ω
    · have h' : ((gridNext G s : ι) : WithTop ι) ≤ ρ ω := not_lt.1 fun h' ↦ h ⟨hs, h'⟩
      rw [stoppedProcess_eq_of_le h', sub_self, map_zero, mul_zero]
    · simp [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ι) < ρ ω} from hs)]
  by_cases h : ∃ s₀ ∈ G, (s₀ : WithTop ι) < ρ ω ∧ ρ ω < gridNext G s₀
  · obtain ⟨s₀, hs₀G, hs₀, hs₀'⟩ := h
    rw [Finset.sum_eq_single s₀ (fun s hsG hss₀ ↦ hg_zero s fun ⟨h1, h2⟩ ↦ ?_)
      (fun h ↦ absurd hs₀G h)]
    · exact hg_bdd s₀
    rcases lt_or_gt_of_ne hss₀ with hlt | hlt
    · exact absurd ((WithTop.coe_le_coe.2 (gridNext_le hs₀G hlt)).trans_lt hs₀) (not_lt.2 h2.le)
    · exact absurd ((hs₀'.trans_le (WithTop.coe_le_coe.2 (gridNext_le hsG hlt))).trans h1)
        (lt_irrefl _)
  · push Not at h
    rw [Finset.sum_eq_zero fun s hs ↦ hg_zero s fun ⟨h1, h2⟩ ↦ absurd h2 (not_lt.2 (h s hs h1))]
    simp only [abs_zero]
    linarith

variable [IsFiniteMeasure P]

/-- **The mean variation bound** (Beiglböck–Siorpaes, Lemma 3.2): for `‖Y‖ ≤ K` and a simple
process `V` with values in the unit ball of the dual of `E`, whose intervals have their endpoints
in the grid `G ⊆ Iic T`, `E[(V ●L Y^ρ)_T]` is at most the stopped mean variation of `Y` along `G`
before `ρ`, plus `2K P(Ω)`. -/
theorem integral_integral_stoppedProcess_le (hY : StronglyAdapted 𝓕 Y)
    (hY_bdd : ∀ t ω, ‖Y t ω‖ ≤ K) (hρ : IsStoppingTime 𝓕 ρ) (V : SimpleProcess (E →L[ℝ] ℝ) 𝓕)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) (hV : ∀ t ω, ‖V t ω‖ ≤ 1)
    (hGT : ∀ s ∈ G, s ≤ T) :
    P[(V ●L stoppedProcess Y ρ) T]
      ≤ stoppedMeanVariation Y 𝓕 P G ρ + 2 * K * P.real Set.univ := by
  have hY_int (t : ι) : Integrable (Y t) P :=
    Integrable.of_bound ((hY t).mono (𝓕.le t)).aestronglyMeasurable K (ae_of_all _ (hY_bdd t))
  by_cases h_int : Integrable ((V ●L stoppedProcess Y ρ) T) P
  swap
  · rw [integral_undef h_int]
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
    · simp [Measure.eq_zero_of_isEmpty P, stoppedMeanVariation]
    · have hK : 0 ≤ K := (norm_nonneg _).trans (hY_bdd ⊥ ω)
      exact add_nonneg stoppedMeanVariation_nonneg (by positivity)
  set W : ι → Ω → E →L[ℝ] ℝ := fun s ω ↦
    {ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω • V (gridNext G s) ω
  have hW (s : ι) : StronglyMeasurable[𝓕 s] (W s) :=
    stronglyMeasurable_indicator_one_smul (hρ.measurableSet_gt _)
      (V.stronglyMeasurable_apply_gridNext hG)
  have hWA (s : ι) (ω : Ω) : ‖W s ω‖ ≤ {ω | (s : WithTop ι) < ρ ω}.indicator 1 ω := by
    simp only [W]
    by_cases h : ω ∈ {ω | (s : WithTop ι) < ρ ω}
    · simp only [Set.indicator_of_mem h, Pi.one_apply, one_smul]
      exact hV _ ω
    · simp [Set.indicator_of_notMem h]
  have hW_bdd (s : ι) (ω : Ω) : ‖W s ω‖ ≤ 1 :=
    norm_indicator_one_smul_le (hV _ ω) ω
  -- the remainder `R`, the difference between the increments of `Y` and of `Y^ρ` before `ρ`
  set R : Ω → ℝ := fun ω ↦ ∑ s ∈ G, W s ω (Y (gridNext G s) ω - Y s ω)
    - (V ●L stoppedProcess Y ρ) T ω
  have hR_eq (ω : Ω) : R ω = ∑ s ∈ G, {ω | (s : WithTop ι) < ρ ω}.indicator 1 ω
      * V (gridNext G s) ω (Y (gridNext G s) ω - stoppedProcess Y ρ (gridNext G s) ω) := by
    simp only [R, V.integral_apply_eq_sum_gridNext hG, ContinuousLinearMap.id_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [min_eq_left (gridNext_le_of_forall_le hGT hs), min_eq_left (hGT s hs)]
    simp only [W, smul_apply, smul_eq_mul]
    by_cases h : (s : WithTop ι) < ρ ω
    · have hmem : ω ∈ {ω | (s : WithTop ι) < ρ ω} := h
      rw [stoppedProcess_eq_of_le h.le, Set.indicator_of_mem hmem, Pi.one_apply, one_mul,
        one_mul, ← map_sub]
      congr 1
      abel
    · have h1 : ρ ω ≤ (s : WithTop ι) := not_lt.1 h
      have h2 : ρ ω ≤ ((gridNext G s : ι) : WithTop ι) :=
        h1.trans (WithTop.coe_le_coe.2 le_gridNext)
      simp [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ι) < ρ ω} from h),
        stoppedProcess_eq_of_ge h1, stoppedProcess_eq_of_ge h2]
  have hR_bdd (ω : Ω) : -R ω ≤ 2 * K := by
    refine (neg_le_abs _).trans ?_
    rw [hR_eq]
    exact abs_sum_indicator_apply_sub_stoppedProcess_le hY_bdd (fun s ω ↦ V (gridNext G s) ω)
      (fun s ω ↦ hV _ ω) ω
  have h_int_W (s : ι) : Integrable (fun ω ↦ W s ω (Y (gridNext G s) ω - Y s ω)) P :=
    integrable_apply_of_norm_le_one ((hW s).mono (𝓕.le s)) (hW_bdd s)
      ((hY_int _).sub (hY_int s))
  have h_int_sum : Integrable (fun ω ↦ ∑ s ∈ G, W s ω (Y (gridNext G s) ω - Y s ω)) P :=
    integrable_finsetSum _ fun s _ ↦ h_int_W s
  have hR_int : Integrable R P := h_int_sum.sub h_int
  have h_eq : ∫ ω, (V ●L stoppedProcess Y ρ) T ω ∂P
      = ∫ ω, (∑ s ∈ G, W s ω (Y (gridNext G s) ω - Y s ω) + (-R) ω) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [R, Pi.neg_apply]; ring)
  rw [h_eq, integral_add h_int_sum hR_int.neg, integral_finsetSum _ fun s _ ↦ h_int_W s]
  refine add_le_add (Finset.sum_le_sum fun s _ ↦
    integral_apply_sub_le_integral_indicator_norm_condExp hY_int (hW s)
      (𝓕.le s _ (hρ.measurableSet_gt s)) (hWA s)) ?_
  calc ∫ ω, -R ω ∂P ≤ ∫ _, 2 * K ∂P := integral_mono hR_int.neg (integrable_const _) hR_bdd
    _ = 2 * K * P.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

end Banach

section Hilbert

variable {ι Ω H : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : ι → Ω → H} {K : ℝ} {G G' : Finset ι} {ρ : Ω → WithTop ι} {T : ι}

/-- The functional `⟪u, ·⟫`, for `u` the direction of the conditional increment
`E[Y_{s⁺} - Y_s | 𝓕_s]` (and `u = 0` if the conditional increment vanishes). Its value at the
conditional increment is the norm of the conditional increment. -/
noncomputable def condIncrDir (Y : ι → Ω → H) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    (G : Finset ι) (s : ι) (ω : Ω) : H →L[ℝ] ℝ :=
  innerSL ℝ (‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖⁻¹ • P[Y (gridNext G s) - Y s | 𝓕 s] ω)

omit [CompleteSpace H] in
lemma stronglyMeasurable_condIncrDir {s : ι} :
    StronglyMeasurable[𝓕 s] (condIncrDir Y 𝓕 P G s) :=
  (innerSL ℝ).continuous.comp_stronglyMeasurable
    ((stronglyMeasurable_condExp.norm.measurable.inv.stronglyMeasurable).smul
      stronglyMeasurable_condExp)

omit [CompleteSpace H] in
lemma norm_condIncrDir_le {s : ι} (ω : Ω) : ‖condIncrDir Y 𝓕 P G s ω‖ ≤ 1 := by
  rw [condIncrDir, innerSL_apply_norm, norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

omit [CompleteSpace H] in
lemma condIncrDir_apply_condExp {s : ι} (ω : Ω) :
    condIncrDir Y 𝓕 P G s ω (P[Y (gridNext G s) - Y s | 𝓕 s] ω)
      = ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖ := by
  rw [condIncrDir, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖P[Y (gridNext G s) - Y s | 𝓕 s] ω‖ 0 with h | h
  · simp [h]
  · field_simp

variable [OrderBot ι]

/-- The simple process equal to `1_{s < ρ}` times the direction functional of
`E[Y_{s⁺} - Y_s | 𝓕_s]` on `(s, s⁺]`, for `s ∈ G`. Its integral against `Y` attains the stopped mean
variation. -/
noncomputable def condIncrDirProcess (Y : ι → Ω → H) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    (G : Finset ι) (hρ : IsStoppingTime 𝓕 ρ) : SimpleProcess (H →L[ℝ] ℝ) 𝓕 :=
  SimpleProcess.ofGrid G
    (fun s ω ↦ {ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω • condIncrDir Y 𝓕 P G s ω)
    (fun _ _ ↦ stronglyMeasurable_indicator_one_smul (hρ.measurableSet_gt _)
      stronglyMeasurable_condIncrDir)
    ⟨1, fun _ _ ω ↦ norm_indicator_one_smul_le (norm_condIncrDir_le ω) ω⟩

omit [CompleteSpace H] in
lemma norm_condIncrDirProcess_apply_le (hρ : IsStoppingTime 𝓕 ρ) (t : ι) (ω : Ω) :
    ‖condIncrDirProcess Y 𝓕 P G hρ t ω‖ ≤ 1 :=
  SimpleProcess.norm_ofGrid_apply_le _ _ _ zero_le_one
    (fun _ _ ω ↦ norm_indicator_one_smul_le (norm_condIncrDir_le ω) ω) t ω

omit [CompleteSpace H] in
lemma mem_of_mem_support_condIncrDirProcess (hρ : IsStoppingTime 𝓕 ρ) {p : ι × ι}
    (hp : p ∈ (condIncrDirProcess Y 𝓕 P G hρ).value.support) : p.1 ∈ G ∧ p.2 ∈ G :=
  SimpleProcess.mem_of_mem_support_ofGrid _ _ _ hp

omit [CompleteSpace H] in
/-- The integral of the direction process against `X` is the sum of its increments on the grid. -/
lemma integral_condIncrDirProcess_apply (hρ : IsStoppingTime 𝓕 ρ) (hGT : ∀ s ∈ G, s ≤ T)
    (X : ι → Ω → H) (ω : Ω) :
    (condIncrDirProcess Y 𝓕 P G hρ ●L X) T ω = ∑ s ∈ G, {ω | (s : WithTop ι) < ρ ω}.indicator 1 ω
      * condIncrDir Y 𝓕 P G s ω (X (gridNext G s) ω - X s ω) := by
  unfold condIncrDirProcess
  simp only [SimpleProcess.integral_ofGrid_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [min_eq_left (gridNext_le_of_forall_le hGT hs), min_eq_left (hGT s hs)]

variable [IsFiniteMeasure P]

/-- **The direction process attains the stopped mean variation.** -/
theorem integral_integral_condIncrDirProcess (hY_int : ∀ t, Integrable (Y t) P)
    (hρ : IsStoppingTime 𝓕 ρ) (hGT : ∀ s ∈ G, s ≤ T) :
    P[(condIncrDirProcess Y 𝓕 P G hρ ●L Y) T] = stoppedMeanVariation Y 𝓕 P G ρ := by
  set W : ι → Ω → H →L[ℝ] ℝ := fun s ω ↦
    {ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω • condIncrDir Y 𝓕 P G s ω
  have hW (s : ι) : StronglyMeasurable[𝓕 s] (W s) :=
    stronglyMeasurable_indicator_one_smul (hρ.measurableSet_gt _) stronglyMeasurable_condIncrDir
  have hW_bdd (s : ι) (ω : Ω) : ‖W s ω‖ ≤ 1 :=
    norm_indicator_one_smul_le (norm_condIncrDir_le ω) ω
  have h_eq (ω : Ω) : (condIncrDirProcess Y 𝓕 P G hρ ●L Y) T ω
      = ∑ s ∈ G, W s ω (Y (gridNext G s) ω - Y s ω) := by
    rw [integral_condIncrDirProcess_apply hρ hGT]
    simp [W, smul_apply, smul_eq_mul]
  have h_int (s : ι) : Integrable (fun ω ↦ W s ω (Y (gridNext G s) ω - Y s ω)) P :=
    integrable_apply_of_norm_le_one ((hW s).mono (𝓕.le s)) (hW_bdd s) ((hY_int _).sub (hY_int s))
  simp_rw [h_eq]
  rw [integral_finsetSum _ fun s _ ↦ h_int s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_apply_sub_eq_integral_apply_condExp hY_int (hW s) (hW_bdd s)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [W, smul_apply, smul_eq_mul, condIncrDir_apply_condExp]
  by_cases h : (s : WithTop ι) < ρ ω
  · simp [Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ι) < ρ ω} from h)]
  · simp [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ι) < ρ ω} from h)]

/-- **Refining the grid**: for grids `G ⊆ G' ⊆ Iic T`, the stopped mean variation along `G` is at
most that along `G'`, plus `4K P(Ω)`. -/
theorem stoppedMeanVariation_le_of_subset (hY : StronglyAdapted 𝓕 Y)
    (hY_bdd : ∀ t ω, ‖Y t ω‖ ≤ K) (hρ : IsStoppingTime 𝓕 ρ)
    (hYρ : ∀ t, AEStronglyMeasurable (stoppedProcess Y ρ t) P) (hGG' : G ⊆ G')
    (hG'T : ∀ s ∈ G', s ≤ T) :
    stoppedMeanVariation Y 𝓕 P G ρ
      ≤ stoppedMeanVariation Y 𝓕 P G' ρ + 4 * K * P.real Set.univ := by
  have hY_int (t : ι) : Integrable (Y t) P :=
    Integrable.of_bound ((hY t).mono (𝓕.le t)).aestronglyMeasurable K (ae_of_all _ (hY_bdd t))
  have hYρ_int (t : ι) : Integrable (stoppedProcess Y ρ t) P :=
    Integrable.of_bound (hYρ t) K (ae_of_all _ fun ω ↦ by
      rw [stoppedProcess]
      exact hY_bdd _ _)
  have hGT : ∀ s ∈ G, s ≤ T := fun s hs ↦ hG'T s (hGG' hs)
  set D := condIncrDirProcess Y 𝓕 P G hρ
  have hD_int (X : ι → Ω → H) (hX : ∀ t, Integrable (X t) P) : Integrable ((D ●L X) T) P := by
    have : (D ●L X) T = fun ω ↦ ∑ s ∈ G, ({ω | (s : WithTop ι) < ρ ω}.indicator (1 : Ω → ℝ) ω
        • condIncrDir Y 𝓕 P G s ω) (X (gridNext G s) ω - X s ω) := by
      ext ω
      rw [integral_condIncrDirProcess_apply hρ hGT X ω]
      simp [smul_apply, smul_eq_mul]
    rw [this]
    exact integrable_finsetSum _ fun s _ ↦ integrable_apply_of_norm_le_one
      ((stronglyMeasurable_indicator_one_smul (hρ.measurableSet_gt _)
        stronglyMeasurable_condIncrDir).mono (𝓕.le s))
      (fun ω ↦ norm_indicator_one_smul_le (norm_condIncrDir_le ω) ω) ((hX _).sub (hX s))
  -- the difference between the integrals against `Y` and against `Y^ρ`
  have h_diff (ω : Ω) : (D ●L Y) T ω - (D ●L stoppedProcess Y ρ) T ω ≤ 2 * K := by
    rw [integral_condIncrDirProcess_apply hρ hGT, integral_condIncrDirProcess_apply hρ hGT,
      ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans (le_of_eq_of_le ?_ (abs_sum_indicator_apply_sub_stoppedProcess_le
      (G := G) (ρ := ρ) hY_bdd (condIncrDir Y 𝓕 P G) (fun s ω ↦ norm_condIncrDir_le ω) ω))
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (s : WithTop ι) < ρ ω
    · rw [stoppedProcess_eq_of_le h.le, ← mul_sub, ← map_sub]
      congr 2
      abel
    · simp [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ι) < ρ ω} from h)]
  rw [← integral_integral_condIncrDirProcess hY_int hρ hGT]
  have h_split : P[(D ●L Y) T]
      = P[(D ●L stoppedProcess Y ρ) T] + P[(D ●L Y) T - (D ●L stoppedProcess Y ρ) T] := by
    rw [← integral_add (hD_int _ hYρ_int) ((hD_int _ hY_int).sub (hD_int _ hYρ_int))]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp)
  calc P[(D ●L Y) T]
      = P[(D ●L stoppedProcess Y ρ) T] + P[(D ●L Y) T - (D ●L stoppedProcess Y ρ) T] := h_split
    _ ≤ (stoppedMeanVariation Y 𝓕 P G' ρ + 2 * K * P.real Set.univ)
          + 2 * K * P.real Set.univ := by
        refine add_le_add (integral_integral_stoppedProcess_le hY hY_bdd hρ D
          (fun p hp ↦ (mem_of_mem_support_condIncrDirProcess hρ hp).imp (@hGG' _) (@hGG' _))
          (norm_condIncrDirProcess_apply_le hρ) hG'T) ?_
        calc P[(D ●L Y) T - (D ●L stoppedProcess Y ρ) T]
            ≤ ∫ _, 2 * K ∂P :=
              integral_mono ((hD_int _ hY_int).sub (hD_int _ hYρ_int)) (integrable_const _) h_diff
          _ = 2 * K * P.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ = stoppedMeanVariation Y 𝓕 P G' ρ + 4 * K * P.real Set.univ := by ring

end Hilbert

end ProbabilityTheory
