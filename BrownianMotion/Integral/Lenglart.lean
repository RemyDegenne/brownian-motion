/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Linearity
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # A Lenglart inequality for the stochastic integral and convergence in ucp

Let `A` be a control process of `X` and `V` an integrable process. Stopping at the first time `ρ`
at which `C_t = A_t ∫_{(⊥, t]} ‖V‖² dA` reaches a level `η`, the control inequality gives
`E[sup_{t < ρ} ‖(∫ B (V, dX))_t‖²] ≤ η P(Ω)`, and we obtain the inequality of Lenglart type
`P(sup_{t ≤ T} ‖(∫ B (V, dX))_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(C_T ≥ η)`.

As a consequence, the stochastic integral is continuous for the convergence uniformly on compacts
in probability (ucp): if `Vₙ → V` pointwise with `‖Vₙ‖ ≤ Φ` for an integrable `Φ`, then
`∫ B (Vₙ, dX) → ∫ B (V, dX)` in ucp, for the whole sequence (the almost sure version of
`exists_subseq_tendstoUniformlyOn_stochIntegral` holds only along a subsequence).

## Main definitions

* `ProbabilityTheory.TendstoUcp P Y Y'`: the processes `Y n` converge to `Y'` uniformly on
  compacts in probability.

## Main statements

* `ProbabilityTheory.isStoppingTime_hittingAfter_Ici`: the first time at which an adapted process
  with monotone right-continuous paths reaches a level is a stopping time.
* `ProbabilityTheory.measure_le_iSup_stochIntegral_le`: the inequality of Lenglart type.
* `ProbabilityTheory.tendstoUcp_stochIntegral`: dominated convergence theorem in ucp.
* `ProbabilityTheory.TendstoUcp.continuousLinearMap_comp`: convergence in ucp is preserved by
  continuous linear maps.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IX, §4.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §24.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section HittingTime

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- The first time at which an adapted process with monotone right-continuous paths reaches the
level `c` is a stopping time. -/
lemma isStoppingTime_hittingAfter_Ici {Y : ι → Ω → ℝ≥0∞} (hY : ∀ t, Measurable[𝓕 t] (Y t))
    (hY_mono : ∀ ω, Monotone (Y · ω)) (hY_rc : ∀ ω, IsRightContinuous (Y · ω)) (c : ℝ≥0∞) :
    IsStoppingTime 𝓕 (fun ω ↦ Function.hittingAfter (Y · ω) (Ici c) ⊥) := by
  intro t
  simp_rw [hittingAfter_Ici_le_iff (hY_mono _) (hY_rc _)]
  exact hY t measurableSet_Ici

end HittingTime

section Ucp

variable {ι Ω G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup G]

/-- The processes `Y n` converge to `Y'` **uniformly on compacts in probability** (ucp): for every
`T` and `ε > 0`, `P(sup_{t ≤ T} ‖Y n t - Y' t‖ ≥ ε) → 0`. -/
def TendstoUcp (P : Measure Ω) (Y : ℕ → ι → Ω → G) (Y' : ι → Ω → G) : Prop :=
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun n ↦ P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Y' t ω‖ₑ}) atTop (𝓝 0)

/-- Convergence uniformly on compacts in probability implies convergence in measure at each
time. -/
lemma TendstoUcp.tendstoInMeasure {P : Measure Ω} {Y : ℕ → ι → Ω → G} {Y' : ι → Ω → G}
    (h : TendstoUcp P Y Y') (t : ι) :
    TendstoInMeasure P (fun n ↦ Y n t) atTop (Y' t) := by
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h t ε hε)
    (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω (hω : ε ≤ ‖Y n t ω - Y' t ω‖ₑ) ↦ ?_
  exact hω.trans (le_iSup₂ (f := fun (s : ι) (_ : s ≤ t) ↦ ‖Y n s ω - Y' s ω‖ₑ) t le_rfl)

end Ucp

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

section Lenglart

omit [NormedSpace ℝ E] in
/-- The process `C_t = A_t ∫_{(⊥, t]} ‖V‖² dA` stays below `η` before its hitting time of
`[η, ∞)`, so that the squared control seminorm at that time is at most `η P(Ω)`. -/
lemma controlNormSq_hittingAfter_le (hA_mono : ∀ ω, Monotone (A · ω)) (η : ℝ≥0∞) :
    controlNormSq P A (fun ω ↦ Function.hittingAfter (fun t ↦ ENNReal.ofReal (A t ω) *
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))) (Ici η) ⊥) V ≤
      η * P univ := by
  rw [← lintegral_const]
  refine lintegral_mono fun ω ↦ ?_
  simp only [leftValue]
  set μ := stieltjesMeasureOfMono (A · ω)
  set ρ : WithTop ι := Function.hittingAfter (fun t ↦ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂μ) (Ici η) ⊥
  have h_lt (t : ι) (ht : (t : WithTop ι) < ρ) :
      ENNReal.ofReal (A t ω) * ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂μ < η :=
    not_le.1 (Function.notMem_of_lt_hittingAfter (f := fun t ↦ ENNReal.ofReal (A t ω) *
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂μ) bot_le ht)
  simp_rw [ENNReal.iSup_mul]
  refine iSup₂_le fun t ht ↦ ?_
  -- the measure `A_t ‖V‖² dA` gives mass at most `η` to every `(⊥, u]` with `u < ρ`
  rw [← withDensity_apply' _ _]
  have h_smul (S : Set ι) : ENNReal.ofReal (A t ω) * (μ.withDensity fun s ↦ ‖V s ω‖ₑ ^ 2) S =
      (ENNReal.ofReal (A t ω) • μ.withDensity fun s ↦ ‖V s ω‖ₑ ^ 2) S := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [h_smul]
  refine measure_setOf_bot_lt_coe_lt_le fun u hu ↦ ?_
  rw [← h_smul, withDensity_apply' _ _]
  refine le_of_lt (lt_of_le_of_lt ?_ (h_lt (max t u) (max_lt ht hu)))
  gcongr
  · exact hA_mono ω (le_max_left t u)
  · exact le_max_right t u

/-- **An inequality of Lenglart type for the stochastic integral**: for `ε > 0`, `η` and `T`,
`P(sup_{t ≤ T} ‖(∫ B (V, dX))_t‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)`. -/
theorem measure_le_iSup_stochIntegral_le [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (T : ι) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral B V X 𝓕 P t ω‖ₑ} ≤
      η * P univ / ε ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
        ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} := by
  set C : ι → Ω → ℝ≥0∞ := fun t ω ↦ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
  set I := stochIntegral B V X 𝓕 P
  have hC_mono (ω : Ω) : Monotone (C · ω) := fun s t hst ↦
    mul_le_mul' (ENNReal.ofReal_le_ofReal (hA.monotone ω hst))
      (lintegral_mono_set (Ioc_subset_Ioc_right hst))
  have hC_rc (ω : Ω) : IsRightContinuous (C · ω) := fun t ↦
    ENNReal.Tendsto.mul (((hA.isRightContinuous ω).continuous_comp ENNReal.continuous_ofReal) t)
      (Or.inr (hV.lintegral_ne_top ω t))
      (isRightContinuous_lintegral_Ioc (hV.lintegral_ne_top ω) t) (Or.inr ENNReal.ofReal_ne_top)
  have hC_adapted (t : ι) : Measurable[𝓕 t] (C t) :=
    (hA.adapted t).ennreal_ofReal.mul (measurable_lintegral_Ioc_stieltjesMeasureOfMono hA.adapted
      hA.monotone hA.isRightContinuous hV.isStronglyPredictable.isStronglyProgressive t)
  set ρ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (C · ω) (Ici η) ⊥
  have hρ : IsStoppingTime 𝓕 ρ := isStoppingTime_hittingAfter_Ici hC_adapted hC_mono hC_rc η
  -- the expectation of the supremum before `ρ`
  have h_sup : ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < ρ ω), ‖I t ω‖ₑ ^ 2 ∂P ≤ η * P univ :=
    (lintegral_iSup_stochIntegral_le hX_rc hX hA hV hρ).trans
      (controlNormSq_hittingAfter_le hA.monotone η)
  have h_meas : AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < ρ ω), ‖I t ω‖ₑ ^ 2) P := by
    refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖I t ω‖ₑ ^ 2) ?_
      (fun t ↦ (stronglyMeasurable_stochIntegral hX t).eNorm.pow_const 2) hρ
    filter_upwards [ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, hV⟩] with ω hω
    exact hω.continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm)
  -- the event is contained in the union of the two events
  have h_sub : {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖I t ω‖ₑ} ⊆
      {ω | ε ^ 2 ≤ ⨆ (t : ι) (_ : (t : WithTop ι) < ρ ω), ‖I t ω‖ₑ ^ 2} ∪ {ω | η ≤ C T ω} := by
    intro ω hω
    by_cases hρT : ρ ω ≤ T
    · exact Or.inr ((hittingAfter_Ici_le_iff (hC_mono ω) (hC_rc ω)).1 hρT)
    · refine Or.inl ?_
      simp only [mem_ofPred_eq] at hω ⊢
      simp_rw [← ENNReal.iSup_pow_of_ne_zero two_ne_zero]
      gcongr
      refine hω.trans (iSup₂_le fun t ht ↦ ?_)
      exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < ρ ω) ↦ ‖I t ω‖ₑ) t
        ((WithTop.coe_le_coe.2 ht).trans_lt (not_le.1 hρT))
  calc P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖I t ω‖ₑ}
      ≤ P {ω | ε ^ 2 ≤ ⨆ (t : ι) (_ : (t : WithTop ι) < ρ ω), ‖I t ω‖ₑ ^ 2} +
        P {ω | η ≤ C T ω} := (measure_mono h_sub).trans (measure_union_le _ _)
    _ ≤ η * P univ / ε ^ 2 + P {ω | η ≤ C T ω} := by
        gcongr
        exact (meas_ge_le_lintegral_div h_meas (pow_ne_zero 2 hε)
          (ENNReal.pow_ne_top hε_top)).trans (by gcongr)

end Lenglart

section Ucp

/-- **Dominated convergence theorem in ucp**: let `A` be a control process of `X`, `Vₙ`
predictable processes converging pointwise to `V`, with `‖Vₙ‖ ≤ Φ` for a process `Φ` integrable
with respect to `A`. Then the stochastic integrals of the `Vₙ` converge to the stochastic integral
of `V` uniformly on compacts in probability. -/
theorem tendstoUcp_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    TendstoUcp P (fun n ↦ stochIntegral B (V' n) X 𝓕 P) (stochIntegral B V X 𝓕 P) := by
  intro T ε hε
  -- it suffices to consider `ε < ∞`
  wlog hε_top : ε ≠ ∞ generalizing ε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (this 1 one_pos ENNReal.one_ne_top) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    rw [not_not] at hε_top
    simp only [mem_ofPred_eq, hε_top] at hω ⊢
    exact le_top.trans hω
  obtain ⟨hV_int, hV'_int, -⟩ :=
    exists_subseq_tendstoUniformlyOn_stochIntegral (B := B) hX_rc hX hA hV' hΦ h_le h_lim
  set D : ℕ → ι → Ω → E := fun n ↦ V' n - V
  have hD (n : ℕ) : IsControlIntegrable 𝓕 A (D n) := (hV'_int n).sub hV_int
  have hV_le (t : ι) (ω : Ω) : ‖V t ω‖ ≤ Φ t ω :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp (h_lim t ω)) fun n ↦ h_le n t ω
  -- the processes `C n = A_T ∫_{(⊥, T]} ‖Dₙ‖² dA` converge pointwise to `0`
  set C : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (A T ω) *
    ∫⁻ s in Ioc ⊥ T, ‖D n s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
  have hC_lim (ω : Ω) : Tendsto (fun n ↦ C n ω) atTop (𝓝 0) := by
    have h_meas (n : ℕ) : Measurable fun s ↦ ‖D n s ω‖ₑ ^ 2 :=
      (((hD n).isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable
        measurable_prodMk_right).eNorm.pow_const 2
    have h_int : Tendsto (fun n ↦ ∫⁻ s in Ioc ⊥ T, ‖D n s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (A · ω))) atTop (𝓝 0) := by
      have h_dct := tendsto_lintegral_of_dominated_convergence
        (μ := (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T)) (f := fun _ ↦ 0)
        (fun s ↦ 4 * ‖Φ s ω‖ₑ ^ 2) h_meas (fun n ↦ ae_of_all _ fun s ↦ ?_) ?_
        (ae_of_all _ fun s ↦ ?_)
      · simpa using h_dct
      · have h1 : ‖V' n s ω‖ₑ ≤ ‖Φ s ω‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((h_le n s ω).trans (Real.le_norm_self _))
        have h2 : ‖V s ω‖ₑ ≤ ‖Φ s ω‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hV_le s ω).trans (Real.le_norm_self _))
        calc ‖D n s ω‖ₑ ^ 2 ≤ (‖Φ s ω‖ₑ + ‖Φ s ω‖ₑ) ^ 2 := by
              gcongr
              exact eNorm_sub_le.trans (add_le_add h1 h2)
          _ = 4 * ‖Φ s ω‖ₑ ^ 2 := by ring
      · rw [lintegral_const_mul' _ _ (by norm_num)]
        exact ENNReal.mul_ne_top (by norm_num) (by simpa using hΦ.lintegral_ne_top ω T)
      · have := ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp
          ((h_lim s ω).sub (tendsto_const_nhds (x := V s ω))))
        simpa [D, Function.comp_def] using this
    have := ENNReal.Tendsto.const_mul h_int (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (A T ω))
    simpa using this
  have hC_meas (n : ℕ) : Measurable (C n) :=
    ((hA.adapted T).mono (𝓕.le T) le_rfl).ennreal_ofReal.mul
      ((measurable_lintegral_Ioc_stieltjesMeasureOfMono hA.adapted hA.monotone hA.isRightContinuous
        (hD n).isStronglyPredictable.isStronglyProgressive T).mono (𝓕.le T) le_rfl)
  -- hence `P(η ≤ C n) → 0` for `η > 0`
  have hP {η : ℝ≥0∞} (hη : 0 < η) : Tendsto (fun n ↦ P {ω | η ≤ C n ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (L := atTop)
      (A := ∅) (As := fun n ↦ {ω | η ≤ C n ω}) MeasurableSet.empty
      (fun n ↦ measurableSet_le measurable_const (hC_meas n)) (ae_of_all _ fun ω ↦ ?_)
    · simpa using h
    · filter_upwards [(hC_lim ω).eventually (gt_mem_nhds hη)] with n hn
      simp [not_le.2 hn]
  -- choice of the level `η`
  have h_tend : Tendsto (fun k : ℕ ↦ (k : ℝ≥0∞)⁻¹ * P univ / ε ^ 2) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (measure_ne_top P univ)) (b := P univ)
    rw [zero_mul] at h1
    have h2 := ENNReal.Tendsto.div_const h1 (Or.inr (pow_ne_zero 2 hε.ne')) (b := ε ^ 2)
    rwa [ENNReal.zero_div] at h2
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨k, hk⟩ := (h_tend.eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
  have hη : 0 < (k : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  filter_upwards [(hP hη).eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne'))] with n hn
  calc P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral B (V' n) X 𝓕 P t ω - stochIntegral B V X 𝓕 P t ω‖ₑ}
      ≤ P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral B (D n) X 𝓕 P t ω‖ₑ} := by
        refine measure_mono_ae ?_
        filter_upwards [stochIntegral_sub hX_rc hX hA (hV'_int n) hV_int] with ω hω
        exact fun h ↦ by simpa [D, hω] using h
    _ ≤ (k : ℝ≥0∞)⁻¹ * P univ / ε ^ 2 + P {ω | (k : ℝ≥0∞)⁻¹ ≤ C n ω} :=
        measure_le_iSup_stochIntegral_le hX_rc hX hA (hD n) T hε.ne' hε_top _
    _ ≤ δ / 2 + δ / 2 := add_le_add hk.le hn.le
    _ = δ := ENNReal.add_halves δ

end Ucp

section ContinuousLinearMap

variable {ι Ω E E' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- For a continuous linear map `L` and processes with `g = L ∘ f` up to indistinguishability,
`P(ε ≤ sup_{t ≤ T} ‖g_t‖) ≤ P(ε / (‖L‖ + 1) ≤ sup_{t ≤ T} ‖f_t‖)`. -/
lemma measure_le_iSup_enorm_le_of_ae_eq_comp [Preorder ι] (L : E →L[ℝ] E') {f : ι → Ω → E}
    {g : ι → Ω → E'} (h : ∀ᵐ ω ∂P, ∀ t, g t ω = L (f t ω)) (T : ι) (ε : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖g t ω‖ₑ}
      ≤ P {ω | ε / (‖L‖ₑ + 1) ≤ ⨆ (t : ι) (_ : t ≤ T), ‖f t ω‖ₑ} := by
  refine measure_mono_ae ?_
  filter_upwards [h] with ω hω hmem
  refine ENNReal.div_le_of_le_mul' ((show ε ≤ _ from hmem).trans ?_)
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun t ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun _ ↦ ?_
  rw [hω t]
  exact (L.le_opENorm _).trans (mul_le_mul_left le_self_add _)

/-- The image of a sequence converging uniformly on compacts in probability by a continuous linear
map converges uniformly on compacts in probability. -/
lemma TendstoUcp.continuousLinearMap_comp [Preorder ι] {Y : ℕ → ι → Ω → E} {Y' : ι → Ω → E}
    (h : TendstoUcp P Y Y') (L : E →L[ℝ] E') :
    TendstoUcp P (fun n t ω ↦ L (Y n t ω)) (fun t ω ↦ L (Y' t ω)) := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h T (ε / (‖L‖ₑ + 1)) (ENNReal.div_pos hε.ne' (by finiteness))) (fun _ ↦ zero_le) fun n ↦ ?_
  exact measure_le_iSup_enorm_le_of_ae_eq_comp (f := fun t ω ↦ Y n t ω - Y' t ω)
    (g := fun t ω ↦ L (Y n t ω) - L (Y' t ω)) L
    (ae_of_all _ fun ω t ↦ (map_sub L _ _).symm) T ε

end ContinuousLinearMap

end ProbabilityTheory

section Examples

open ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {A : ℕ → Ω → ℝ} {V : ℕ → Ω → E}
    {V' : ℕ → ℕ → Ω → E} (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ℕ → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    TendstoUcp P (fun n ↦ stochIntegral B (V' n) X 𝓕 P) (stochIntegral B V X 𝓕 P) :=
  tendstoUcp_stochIntegral (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX hA hV'
    hΦ h_le h_lim

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ (t : ℝ≥0) (_ : t ≤ T), ‖stochIntegral B V X 𝓕 P t ω‖ₑ} ≤
      η * P Set.univ / ε ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
        ∫⁻ s in Set.Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} :=
  measure_le_iSup_stochIntegral_le hX_rc hX hA hV T hε hε_top η

end Examples
