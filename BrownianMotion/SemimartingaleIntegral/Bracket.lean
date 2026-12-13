/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.TraceQuadVariation
public import BrownianMotion.SemimartingaleIntegral.IntegralProperties

/-!
# The covariation of stochastic integrals

For a semimartingale `X` with values in a Hilbert space `F`, continuous bilinear maps
`B : E →L[ℝ] F →L[ℝ] G` and `B' : E' →L[ℝ] F →L[ℝ] G` with values in a Hilbert space `G`, and
locally bounded predictable processes `V` and `V'`, the covariation of the integrals
`∫ B (V, dX)` and `∫ B' (V', dX)` is

`[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} ⟨β(V_s, V'_s), d[[X]]_s⟩`,

where `β(v, v')` is the continuous bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F` and `[[X]]` is
the trace-class tensor quadratic variation of `X` (Métivier, 26.11). In particular the quadratic
variation of `∫ B (V, dX)` is `∫ ⟨β(V, V), d[[X]]⟩`.

For a real integrand `V` and semimartingales `X` and `Y` with values in `F`, the covariation of
`V ● X` with `Y` is the classical `[V ● X, Y] = ∫ V d[X, Y]`.

## Main statements

* `ProbabilityTheory.IsSemimartingale.semimartCovariation_semimartIntegral_indistinguishable`,
  `ProbabilityTheory.IsSemimartingale.ae_semimartCovariation_semimartIntegral`: the covariation of
  two integrals, up to indistinguishability and at a fixed time.
* `ProbabilityTheory.IsSemimartingale.semimartQuadVariation_semimartIntegral_indistinguishable`:
  the quadratic variation of an integral.
* `ProbabilityTheory.IsSemimartingale.semimartCovariation_semimartIntegral_left_indistinguishable`:
  `[V ● X, Y] = ∫ V d[X, Y]` for a locally bounded predictable real process `V`.
* `ProbabilityTheory.IsSemimartingale.ae_semimartCovariation_leftLimProcess_of_norm_le`: the case
  of the left-limit processes of bounded adapted processes with càdlàg paths.
* `ProbabilityTheory.IsSemimartingale.ae_abs_semimartCovariation_sub_le`: a Kunita–Watanabe
  inequality, `|[Y, Z]_t - [Y₁, Z]_t| ≤ √[Y - Y₁]_t √[Z]_t`.
* `ProbabilityTheory.IsSemimartingale.measure_le_semimartQuadVariation_le`: a Lenglart bound for
  the quadratic variation of an integral against a control process,
  `P([Y]_t ≥ 2ε) ≤ η P(Ω) / ε + P(A_t ∫_{(⊥, t]} ‖V‖² dA ≥ η)`.
* `ProbabilityTheory.IsSemimartingale.tendstoInMeasure_semimartCovariation_semimartIntegral`:
  the covariation of integrals is continuous under bounded convergence of the integrands.

## Implementation notes

For left-continuous integrands `U₋`, both sides are limits in probability of Riemann sums along
the partitions `partitionIic n t`: the covariation is the limit of `∑ ⟪ΔI_d, ΔI'_d⟫`
(`IsSemimartingale.tendstoInMeasure_sum_inner`), the right-hand side the limit of
`∑ ⟪B (U_{d⁻}) ΔX_d, B' (U'_{d⁻}) ΔX_d⟫`
(`IsSemimartingale.tendstoInMeasure_sum_apply_semimartTraceQuadVariation`), and the Riemann errors
`ΔI_d - B (U_{d⁻}) ΔX_d` vanish in quadratic mean, by the control inequality applied to the
integrals of `1_{(d⁻, d]} (U₋ - U_{d⁻})`.

A simple process is the left-limit process of a bounded adapted process with càdlàg paths, away
from `⊥` (`SimpleProcess.exists_leftLimProcess_eq`). The identity extends to the bounded
predictable integrands by the monotone class principle
`IsControlIntegrable.induction_of_norm_le`, first in `V`, then in `V'`: the covariation is
additive, and continuous under bounded convergence by the Kunita–Watanabe inequality and the
Lenglart bound. It extends to the locally bounded integrands by truncation.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §26.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- The increment of the stochastic integral on `(a, b]` is the integral of `1_{(a, b]} V`. -/
lemma ae_stochIntegral_sub_eq_stochIntegral_indicator [IsFiniteMeasure P]
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) {a b : ι} (hab : a ≤ b) :
    ∀ᵐ ω ∂P, stochIntegral B V X 𝓕 P b ω - stochIntegral B V X 𝓕 P a ω
      = stochIntegral B (fun s ω ↦ if a < s ∧ s ≤ b then V s ω else 0) X 𝓕 P b ω := by
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  have hb : IsStoppingTime 𝓕 (fun _ ↦ (b : WithTop ι)) := isStoppingTime_const' 𝓕 b
  have ha : IsStoppingTime 𝓕 (fun _ ↦ (a : WithTop ι)) := isStoppingTime_const' 𝓕 a
  have hVb := hV.ite_le hb
  have hVa := hV.ite_le ha
  have h_eq : (fun s ω ↦ if a < s ∧ s ≤ b then V s ω else 0)
      = (fun (s : ι) ω ↦ if (s : WithTop ι) ≤ (b : WithTop ι) then V s ω else 0)
        - fun (s : ι) ω ↦ if (s : WithTop ι) ≤ (a : WithTop ι) then V s ω else 0 := by
    ext s ω
    simp only [Pi.sub_apply, WithTop.coe_le_coe]
    by_cases hsa : s ≤ a
    · simp [hsa, hsa.trans hab, not_lt.2 hsa]
    · by_cases hsb : s ≤ b <;> simp [hsa, hsb, not_le.1 hsa]
  filter_upwards [ae_stoppedProcess_stochIntegral hX_cadlag hX hA hV hb,
    ae_stoppedProcess_stochIntegral hX_cadlag hX hA hV ha,
    stochIntegral_sub hX_rc hX hA hVb hVa] with ω h₁ h₂ h₃
  rw [h_eq, h₃ b, ← h₁ b, ← h₂ b]
  simp only [MeasureTheory.stoppedProcess, min_self, WithTop.untopA_coe]
  rw [min_eq_right (WithTop.coe_le_coe.2 hab), WithTop.untopA_coe]

/-- The `ℝ≥0∞`-norm of a sum of squared norms is the sum of the squared `ℝ≥0∞`-norms. -/
lemma eNorm_sum_norm_sq {κ G : Type*} [NormedAddCommGroup G] (s : Finset κ) (x : κ → G) :
    ‖∑ d ∈ s, ‖x d‖ ^ 2‖ₑ = ∑ d ∈ s, ‖x d‖ₑ ^ 2 := by
  rw [Real.eNorm_of_nonneg (Finset.sum_nonneg fun d _ ↦ by positivity),
    ENNReal.ofReal_sum_of_nonneg fun d _ ↦ by positivity]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The sum over `d ∈ G` of `c` on `(leftStep G d, d]` is at most `c`. -/
lemma sum_ite_mem_Ioc_leftStep_le {ι : Type*} [LinearOrder ι] [OrderBot ι] (G : Finset ι) (s : ι)
    (c : ℝ≥0∞) :
    ∑ d ∈ G, (if leftStep G d < s ∧ s ≤ d then c else 0) ≤ c := by
  classical
  by_cases h : ∃ d ∈ G, leftStep G d < s ∧ s ≤ d
  · obtain ⟨d, hd, hds⟩ := h
    rw [Finset.sum_eq_single d (fun d' hd' hdd' ↦ ?_) (fun h ↦ absurd hd h)]
    · simp [hds]
    · have h' : ¬ (leftStep G d' < s ∧ s ≤ d') := fun hs' ↦
        Set.disjoint_left.1 (pairwise_disjoint_Ioc_leftStep G hd' hd hdd') hs' hds
      simp [h']
  · push Not at h
    rw [Finset.sum_eq_zero fun d hd ↦ by
      simp only [ite_eq_right_iff]
      exact fun h' ↦ absurd h'.2 (not_le.2 (h d hd h'.1))]
    exact bot_le

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] [NormedSpace ℝ E] in
/-- The process `1_{(a, b]} V` is the difference of `1_{[[⊥, b]]} V` and `1_{[[⊥, a]]} V`. -/
lemma ite_Ioc_eq_sub {a b : ι} (hab : a ≤ b) (V : ι → Ω → E) :
    (fun s ω ↦ if a < s ∧ s ≤ b then V s ω else 0)
      = (fun (s : ι) ω ↦ if (s : WithTop ι) ≤ (b : WithTop ι) then V s ω else 0)
        - fun (s : ι) ω ↦ if (s : WithTop ι) ≤ (a : WithTop ι) then V s ω else 0 := by
  ext s ω
  simp only [Pi.sub_apply, WithTop.coe_le_coe]
  by_cases hsa : s ≤ a
  · simp [hsa, hsa.trans hab, not_lt.2 hsa]
  · by_cases hsb : s ≤ b <;> simp [hsa, hsb, not_le.1 hsa]

/-- The process `1_{(a, b]} V` is integrable with respect to `A` if `V` is. -/
lemma IsControlIntegrable.ite_Ioc (hV : IsControlIntegrable 𝓕 A V) {a b : ι} (hab : a ≤ b) :
    IsControlIntegrable 𝓕 A (fun s ω ↦ if a < s ∧ s ≤ b then V s ω else 0) := by
  rw [ite_Ioc_eq_sub hab]
  exact (hV.ite_le (isStoppingTime_const' 𝓕 b)).sub (hV.ite_le (isStoppingTime_const' 𝓕 a))

/-- **An inequality of Lenglart type for the sums of squared increments of the stochastic
integral**: for a finite set `G` of times bounded by `T`, `0 < ε < ∞` and `η`,
`P(∑_{d ∈ G} ‖I_d - I_{d⁻}‖² ≥ ε) ≤ η P(Ω) / ε + P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)`, where
`I = ∫ B (V, dX)` and `d⁻ = leftStep G d`. Before the first time `ρ` at which
`A_t ∫_{(⊥, t]} ‖V‖² dA` reaches `η`, the increment on `(d⁻, d]` is the integral of
`1_{(d⁻, d]} V`, and the control inequality bounds the sum of the expectations by the squared
control seminorm of `V` at `ρ`, which is at most `η P(Ω)`. -/
theorem measure_le_sum_sq_stochIntegral_le [IsFiniteMeasure P]
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (G : Finset ι) {T : ι}
    (hG : ∀ d ∈ G, d ≤ T) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ∑ d ∈ G,
      ‖stochIntegral B V X 𝓕 P d ω - stochIntegral B V X 𝓕 P (leftStep G d) ω‖ₑ ^ 2} ≤
      η * P univ / ε + P {ω | η ≤ ENNReal.ofReal (A T ω) *
        ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} := by
  classical
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  set C : ι → Ω → ℝ≥0∞ := fun t ω ↦ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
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
  -- the integrands `1_{(d⁻, d]} V`
  set W : ι → ι → Ω → E := fun d s ω ↦ if leftStep G d < s ∧ s ≤ d then V s ω else 0 with hW_def
  have hW (d : ι) : IsControlIntegrable 𝓕 A (W d) := hV.ite_Ioc (leftStep_le_self G d)
  set S : ι → Ω → ℝ≥0∞ := fun d ω ↦
    ⨆ (t : ι) (_ : (t : WithTop ι) < ρ ω), ‖stochIntegral B (W d) X 𝓕 P t ω‖ₑ ^ 2 with hS_def
  have hS_meas (d : ι) : AEMeasurable (S d) P := by
    refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖stochIntegral B (W d) X 𝓕 P t ω‖ₑ ^ 2) ?_
      (fun t ↦ (stronglyMeasurable_stochIntegral hX t).eNorm.pow_const 2) hρ
    filter_upwards [ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, hW d⟩] with ω hω
    exact hω.continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm)
  -- the sum of the squared control seminorms
  have h_ctrl : ∑ d ∈ G, controlNormSq P A ρ (W d) ≤ controlNormSq P A ρ V := by
    unfold controlNormSq
    refine (sum_lintegral_le_lintegral_sum P G _).trans (lintegral_mono fun ω ↦ ?_)
    rw [← Finset.mul_sum]
    gcongr
    refine (sum_lintegral_le_lintegral_sum _ G _).trans (lintegral_mono fun s ↦ ?_)
    have h_eq (d : ι) : ‖W d s ω‖ₑ ^ 2
        = if leftStep G d < s ∧ s ≤ d then ‖V s ω‖ₑ ^ 2 else 0 := by
      simp only [hW_def]
      split_ifs <;> simp
    simp_rw [h_eq]
    exact sum_ite_mem_Ioc_leftStep_le G s _
  have h_int : ∫⁻ ω, ∑ d ∈ G, S d ω ∂P ≤ η * P univ := by
    rw [lintegral_finsetSum' _ fun d _ ↦ hS_meas d]
    exact (Finset.sum_le_sum fun d _ ↦ lintegral_iSup_stochIntegral_le hX_rc hX hA (hW d) hρ).trans
      (h_ctrl.trans (controlNormSq_hittingAfter_le hA.monotone η))
  -- the event is contained in the union of the two events, up to a null set
  have h_incr : ∀ᵐ ω ∂P, ∀ d ∈ G,
      stochIntegral B V X 𝓕 P d ω - stochIntegral B V X 𝓕 P (leftStep G d) ω
        = stochIntegral B (W d) X 𝓕 P d ω := by
    refine (eventually_all_finset G).2 fun d _ ↦ ?_
    exact ae_stochIntegral_sub_eq_stochIntegral_indicator hX_cadlag hX hA hV
      (leftStep_le_self G d)
  have h_sub : {ω | ε ≤ ∑ d ∈ G,
      ‖stochIntegral B V X 𝓕 P d ω - stochIntegral B V X 𝓕 P (leftStep G d) ω‖ₑ ^ 2}
      ≤ᵐ[P] ({ω | ε ≤ ∑ d ∈ G, S d ω} ∪ {ω | η ≤ C T ω} : Set Ω) := by
    filter_upwards [h_incr] with ω hω hmem
    by_cases hρT : ρ ω ≤ T
    · exact Or.inr ((hittingAfter_Ici_le_iff (hC_mono ω) (hC_rc ω)).1 hρT)
    · refine Or.inl (le_trans hmem (Finset.sum_le_sum fun d hd ↦ ?_))
      rw [hω d hd]
      exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < ρ ω) ↦
        ‖stochIntegral B (W d) X 𝓕 P t ω‖ₑ ^ 2) d
        ((WithTop.coe_le_coe.2 (hG d hd)).trans_lt (not_le.1 hρT))
  calc _ ≤ P {ω | ε ≤ ∑ d ∈ G, S d ω} + P {ω | η ≤ C T ω} :=
        (measure_mono_ae h_sub).trans (measure_union_le _ _)
    _ ≤ η * P univ / ε + P {ω | η ≤ C T ω} := by
        gcongr
        have h_meas : AEMeasurable (fun ω ↦ ∑ d ∈ G, S d ω) P :=
          Finset.aemeasurable_fun_sum _ fun d _ ↦ hS_meas d
        exact (meas_ge_le_lintegral_div h_meas hε hε_top).trans (ENNReal.div_le_div_right h_int _)

/-- **The integral of an `𝓕_a`-measurable random vector on `(a, b]`**: for a bounded
`𝓕_a`-measurable `ξ`, the integral of `ξ 1_{(a, b]}` at time `b` is `B ξ (X_b - X_a)`. The process
`ξ 1_{(a, b]}` is the simple process `SimpleProcess.ofGrid {a, b}`. -/
lemma ae_stochIntegral_ite_Ioc_const [IsFiniteMeasure P] (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P) {a b : ι}
    (hab : a ≤ b) {ξ : Ω → E} (hξ : StronglyMeasurable[𝓕 a] ξ) {C : ℝ}
    (hξC : ∀ ω, ‖ξ ω‖ ≤ C) :
    ∀ᵐ ω ∂P, stochIntegral B (fun s ω ↦ if a < s ∧ s ≤ b then ξ ω else 0) X 𝓕 P b ω
      = B (ξ ω) (X b ω - X a ω) := by
  classical
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  set G : Finset ι := {a, b} with hG_def
  set c : ι → Ω → E := fun s ↦ if s = a then ξ else 0 with hc_def
  have hc (s : ι) (hs : s ∈ G) : StronglyMeasurable[𝓕 s] (c s) := by
    simp only [hc_def]
    split_ifs with h
    · exact h ▸ hξ
    · exact stronglyMeasurable_const
  have hc_bdd : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C := ⟨max C 0, fun s _ ω ↦ by
    simp only [hc_def]
    split_ifs
    · exact (hξC ω).trans (le_max_left _ _)
    · simp⟩
  set W := SimpleProcess.ofGrid G c hc hc_bdd with hW_def
  have haG : a ∈ G := by simp [hG_def]
  have hbG : b ∈ G := by simp [hG_def]
  have hb_next : gridNext G b = b := gridNext_eq_self fun u hu ↦ by
    simp only [hG_def, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hab
    · exact le_rfl
  have ha_next : gridNext G a = b := by
    rcases hab.eq_or_lt with rfl | hab'
    · exact hb_next
    · have h := gridNext_mem (lt_gridNext hbG hab')
      simp only [hG_def, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact absurd h (lt_gridNext hbG hab').ne'
      · exact h
  -- the process `ξ 1_{(a, b]}` is the simple process `W`
  have hW_eq : (fun s ω ↦ if a < s ∧ s ≤ b then ξ ω else 0) = ⇑W := by
    ext u ω
    split_ifs with hu
    · rw [hW_def, SimpleProcess.ofGrid_apply_of_mem_Ioc c hc hc_bdd haG hu.1 (ha_next ▸ hu.2)]
      simp [hc_def]
    · rw [hW_def, SimpleProcess.ofGrid_apply_eq_zero c hc hc_bdd fun s hs hsu ↦ ?_]
      simp only [hG_def, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [ha_next]
        exact not_le.1 fun h ↦ hu ⟨hsu, h⟩
      · rwa [hb_next]
  rw [hW_eq]
  filter_upwards [stochIntegral_simpleProcess hX_rc hX hA W] with ω hω
  rw [hω b, hW_def, SimpleProcess.integral_ofGrid_apply]
  rcases hab.eq_or_lt with rfl | hab'
  · have hG : G = {a} := by simp [hG_def]
    rw [hG, Finset.sum_singleton, ← hG, ha_next, min_self, sub_self, map_zero, map_zero]
  · rw [hG_def, Finset.sum_pair hab'.ne, ha_next, hb_next]
    simp [hc_def, hab'.ne', min_eq_left hab'.le]

section Semimartingale

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **The error of the Riemann sums of the stochastic integral vanishes in quadratic mean**: for a
bounded adapted process `U` with càdlàg paths and `I = ∫ B (U₋, dX)`, along the partitions
`partitionIic n t`, `∑_d ‖I_d - I_{d⁻} - B (U_{d⁻}) (X_d - X_{d⁻})‖² → 0` in probability. The
errors are the increments of `∫ B (1_{(⊥, t]} (U₋ - U_{leftStep ·}), dX)` on the partition, and
the integrands converge to `0`. -/
theorem IsSemimartingale.tendsto_measure_le_sum_sq_riemann (hX : IsSemimartingale X 𝓕 P)
    {U : ι → Ω → E} (hU : StronglyAdapted 𝓕 U) (hU_cadlag : ∀ ω, IsCadlag (U · ω)) {C : ℝ}
    (hU_le : ∀ t ω, ‖U t ω‖ ≤ C) (t : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) :
    Tendsto (fun n ↦ P {ω | ε ≤ ∑ d ∈ partitionIic n t,
      ‖stochIntegral B (leftLimProcess U) X 𝓕 P d ω
        - stochIntegral B (leftLimProcess U) X 𝓕 P (leftStep (partitionIic n t) d) ω
        - B (U (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)‖ₑ ^ 2}) atTop (𝓝 0) := by
  classical
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  have hUl := hU.isStronglyPredictable_leftLimProcess_of_isCadlag hU_cadlag
  have hUl_le (s : ι) (ω : Ω) : ‖leftLimProcess U s ω‖ ≤ C :=
    (hU_cadlag ω).norm_sub_jump_le (t := s) (fun u _ ↦ hU_le u ω) le_rfl
  have hUl_int : IsControlIntegrable 𝓕 A (leftLimProcess U) := .of_bound hUl hUl_le
  set Gr : ℕ → Finset ι := fun n ↦ partitionIic n t with hGr_def
  -- the integrands `H n = 1_{(⊥, t]} (U₋ - U_{leftStep ·})`
  set H : ℕ → ι → Ω → E := fun n (s : ι) ω ↦ if (s : WithTop ι) ≤ (t : WithTop ι)
    then leftLimProcess U s ω - U (leftStep (Gr n) s) ω else 0 with hH_def
  have hH (n : ℕ) : IsStronglyPredictable 𝓕 (H n) :=
    (hUl.sub (hU.isStronglyPredictable_comp_leftStep (Gr n))).ite_le (isStoppingTime_const' 𝓕 t)
  have hH_le (n : ℕ) (s : ι) (ω : Ω) : ‖H n s ω‖ ≤ 2 * C := by
    simp only [hH_def]
    split_ifs
    · have h₁ := hUl_le s ω
      have h₂ := hU_le (leftStep (Gr n) s) ω
      exact (norm_sub_le _ _).trans (by linarith)
    · have := (norm_nonneg _).trans (hU_le s ω)
      rw [norm_zero]
      linarith
  have hH_int (n : ℕ) : IsControlIntegrable 𝓕 A (H n) := .of_bound (hH n) (hH_le n)
  -- the errors are the increments of `∫ B (H n, dX)`
  have h_incr (n : ℕ) : ∀ᵐ ω ∂P, ∀ d ∈ Gr n,
      stochIntegral B (H n) X 𝓕 P d ω - stochIntegral B (H n) X 𝓕 P (leftStep (Gr n) d) ω
        = stochIntegral B (leftLimProcess U) X 𝓕 P d ω
          - stochIntegral B (leftLimProcess U) X 𝓕 P (leftStep (Gr n) d) ω
          - B (U (leftStep (Gr n) d) ω) (X d ω - X (leftStep (Gr n) d) ω) := by
    refine (eventually_all_finset (Gr n)).2 fun d hd ↦ ?_
    have hdd := leftStep_le_self (Gr n) d
    have hdt : d ≤ t := le_of_mem_partitionIic hd
    have hstep := hU.isStronglyPredictable_comp_leftStep (Gr n)
    have hstep_int : IsControlIntegrable 𝓕 A (fun s ω ↦ U (leftStep (Gr n) s) ω) :=
      .of_bound hstep fun s ω ↦ hU_le _ ω
    have h_eq : (fun s ω ↦ if leftStep (Gr n) d < s ∧ s ≤ d then H n s ω else 0)
        = (fun s ω ↦ if leftStep (Gr n) d < s ∧ s ≤ d then leftLimProcess U s ω else 0)
          - fun s ω ↦ if leftStep (Gr n) d < s ∧ s ≤ d then U (leftStep (Gr n) s) ω else 0 := by
      ext s ω
      simp only [Pi.sub_apply, hH_def]
      split_ifs with h₁ h₂
      · rfl
      · exact absurd (WithTop.coe_le_coe.2 (h₁.2.trans hdt)) h₂
      · simp
    have h_const : (fun s ω ↦ if leftStep (Gr n) d < s ∧ s ≤ d then U (leftStep (Gr n) s) ω else 0)
        = fun s ω ↦ if leftStep (Gr n) d < s ∧ s ≤ d then U (leftStep (Gr n) d) ω else 0 := by
      ext s ω
      split_ifs with h₁
      · rw [leftStep_eq_of_mem_Ioc h₁]
      · rfl
    have h₄ := stochIntegral_sub hX.isRightContinuous hX.stronglyMeasurable hA
      (hUl_int.ite_Ioc hdd) (hstep_int.ite_Ioc hdd)
    rw [← h_eq, h_const] at h₄
    filter_upwards [ae_stochIntegral_sub_eq_stochIntegral_indicator hX.isCadlag
        hX.stronglyMeasurable hA (hH_int n) hdd,
      ae_stochIntegral_sub_eq_stochIntegral_indicator hX.isCadlag hX.stronglyMeasurable hA
        hUl_int hdd,
      ae_stochIntegral_ite_Ioc_const hX.isCadlag hX.stronglyMeasurable hA hdd
        (hU (leftStep (Gr n) d)) (hU_le _), h₄] with ω h₁ h₂ h₃ h₄
    rw [h₁, h₄ d, ← h₂, h₃]
  -- the Lenglart bound, uniformly in `n`, with `C n = A_t ∫_{(⊥, t]} ‖H n‖² dA → 0`
  set Cn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖H n s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) with hCn_def
  refine tendsto_of_forall_le_mul_add_measure (μ := P)
    (ENNReal.div_ne_top (measure_ne_top P univ) hε) (C := Cn) (fun n η ↦ ?_) (fun n ↦ ?_)
    (ae_of_all _ fun ω ↦ ?_)
  · refine (measure_mono_ae ?_).trans ((measure_le_sum_sq_stochIntegral_le hX.isCadlag
      hX.stronglyMeasurable hA (hH_int n) (Gr n) (T := t) (fun d hd ↦ le_of_mem_partitionIic hd)
      hε hε_top η).trans_eq (by rw [mul_div_assoc, mul_comm η]))
    filter_upwards [h_incr n] with ω hω hmem
    refine le_trans hmem (le_of_eq (Finset.sum_congr rfl fun d hd ↦ ?_))
    rw [hω d hd]
  · exact ((hA.adapted t).ennreal_ofReal.mul (measurable_lintegral_Ioc_stieltjesMeasureOfMono
      hA.adapted hA.monotone hA.isRightContinuous (hH n).isStronglyProgressive t)).mono
      (𝓕.le t) le_rfl
  · have h_path (n : ℕ) : StronglyMeasurable (H n · ω) :=
      ((hH n).mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
    have h_int : Tendsto (fun n ↦ ∫⁻ s in Ioc ⊥ t, ‖H n s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (A · ω))) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence
        (μ := (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ t))
        (fun _ ↦ ENNReal.ofReal ((2 * C) ^ 2)) (F := fun n s ↦ ‖H n s ω‖ₑ ^ 2) (f := 0)
        (fun n ↦ (h_path n).eNorm.pow_const 2)
        (fun n ↦ ae_of_all _ fun s ↦ ?_) ?_ ?_
      · simpa using h
      · beta_reduce
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hH_le n s ω) 2)
      · rw [lintegral_const, Measure.restrict_apply_univ,
          stieltjesMeasureOfMono_Ioc (hA.monotone ω) (hA.isRightContinuous ω)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hst : (s : WithTop ι) ≤ (t : WithTop ι) := WithTop.coe_le_coe.2 hs.2
        have hlim := (hU_cadlag ω).tendsto_leftStep_partitionIic hs.2
        have h0 : Tendsto (fun n ↦ H n s ω) atTop (𝓝 0) := by
          simp only [hH_def, hst, ite_true]
          rw [← sub_self (leftLimProcess U s ω)]
          exact tendsto_const_nhds.sub hlim
        have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp h0.eNorm
        simp only [eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
        exact h2
    simpa using ENNReal.Tendsto.const_mul h_int (Or.inr ENNReal.ofReal_ne_top)

/-- **The error of the Riemann sums of the stochastic integral vanishes in quadratic mean**, in the
form of a convergence in measure. -/
theorem IsSemimartingale.tendstoInMeasure_sum_sq_riemann (hX : IsSemimartingale X 𝓕 P)
    {U : ι → Ω → E} (hU : StronglyAdapted 𝓕 U) (hU_cadlag : ∀ ω, IsCadlag (U · ω)) {C : ℝ}
    (hU_le : ∀ t ω, ‖U t ω‖ ≤ C) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
      ‖stochIntegral B (leftLimProcess U) X 𝓕 P d ω
        - stochIntegral B (leftLimProcess U) X 𝓕 P (leftStep (partitionIic n t) d) ω
        - B (U (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)‖ ^ 2) atTop 0 := by
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε hε_top
  refine (hX.tendsto_measure_le_sum_sq_riemann (B := B) hU hU_cadlag hU_le t hε.ne'
    hε_top).congr
    fun n ↦ ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, eNorm_sum_norm_sq]

end Semimartingale

/-- **Perturbation of a sum of inner products**: `|∑ ⟪a + r, a' + r'⟫ - ∑ ⟪a, a'⟫|` is at most
`√(∑ ‖a‖²) √(∑ ‖r'‖²) + √(∑ ‖r‖²) √(∑ ‖a'‖²) + √(∑ ‖r‖²) √(∑ ‖r'‖²)`. -/
lemma abs_sum_inner_add_sub_le {G κ : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (s : Finset κ) (a r a' r' : κ → G) :
    |∑ d ∈ s, inner ℝ (a d + r d) (a' d + r' d) - ∑ d ∈ s, inner ℝ (a d) (a' d)|
      ≤ √(∑ d ∈ s, ‖a d‖ ^ 2) * √(∑ d ∈ s, ‖r' d‖ ^ 2)
        + √(∑ d ∈ s, ‖r d‖ ^ 2) * √(∑ d ∈ s, ‖a' d‖ ^ 2)
        + √(∑ d ∈ s, ‖r d‖ ^ 2) * √(∑ d ∈ s, ‖r' d‖ ^ 2) := by
  have hCS (x y : κ → G) : |∑ d ∈ s, inner ℝ (x d) (y d)|
      ≤ √(∑ d ∈ s, ‖x d‖ ^ 2) * √(∑ d ∈ s, ‖y d‖ ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ ↦
      abs_real_inner_le_norm (x d) (y d)).trans (Real.sum_mul_le_sqrt_mul_sqrt s _ _))
  have h_eq : ∑ d ∈ s, inner ℝ (a d + r d) (a' d + r' d) - ∑ d ∈ s, inner ℝ (a d) (a' d)
      = ∑ d ∈ s, inner ℝ (a d) (r' d) + ∑ d ∈ s, inner ℝ (r d) (a' d)
        + ∑ d ∈ s, inner ℝ (r d) (r' d) := by
    simp only [inner_add_left, inner_add_right, Finset.sum_add_distrib]
    ring
  rw [h_eq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hCS a r')
    (hCS r a'))) (hCS r r'))

/-- **Perturbation of sums of inner products in measure**: if `∑ ‖a n‖²` and `∑ ‖a' n‖²` converge
in measure and `∑ ‖r n‖²`, `∑ ‖r' n‖²` converge to `0` in measure, then
`∑ ⟪a n + r n, a' n + r' n⟫ - ∑ ⟪a n, a' n⟫ → 0` in measure. -/
lemma tendstoInMeasure_sum_inner_add_sub {Ω κ G : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (s : ℕ → Finset κ) {a r a' r' : ℕ → κ → Ω → G} {L L' : Ω → ℝ}
    (hA : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ s n, ‖a n d ω‖ ^ 2) atTop L)
    (hA' : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ s n, ‖a' n d ω‖ ^ 2) atTop L')
    (hR : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ s n, ‖r n d ω‖ ^ 2) atTop 0)
    (hR' : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ s n, ‖r' n d ω‖ ^ 2) atTop 0)
    (hAm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s n, ‖a n d ω‖ ^ 2) P)
    (hA'm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s n, ‖a' n d ω‖ ^ 2) P)
    (hRm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s n, ‖r n d ω‖ ^ 2) P)
    (hR'm : ∀ n, AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s n, ‖r' n d ω‖ ^ 2) P) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ s n, inner ℝ (a n d ω + r n d ω) (a' n d ω + r' n d ω)
      - ∑ d ∈ s n, inner ℝ (a n d ω) (a' n d ω)) atTop 0 := by
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have h₁ := hA.comp₂ hR' hAm hR'm (h := fun x y ↦ √x * √y) hφ
  have h₂ := hR.comp₂ hA' hRm hA'm (h := fun x y ↦ √x * √y) hφ
  have h₃ := hR.comp₂ hR' hRm hR'm (h := fun x y ↦ √x * √y) hφ
  have hm {f g : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P)
      (hg : ∀ n, AEStronglyMeasurable (g n) P) (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ √(f n ω) * √(g n ω)) P :=
    hφ.comp_aestronglyMeasurable ((hf n).prodMk (hg n))
  have h := (h₁.add' h₂ (hm hAm hR'm) (hm hRm hA'm)).add' h₃
    (fun n ↦ (hm hAm hR'm n).add (hm hRm hA'm n)) (hm hRm hR'm)
  refine tendstoInMeasure_zero_of_abs_le (h.congr_right (ae_of_all _ fun ω ↦ ?_)) fun n ↦
    ae_of_all _ fun ω ↦ abs_sum_inner_add_sub_le (s n) (a n · ω) (r n · ω) (a' n · ω) (r' n · ω)
  simp

section RiemannMeasurability

variable {ι Ω E E' F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] (s : Finset ι) {U : ι → Ω → E} {U' : ι → Ω → E'} {X : ι → Ω → F}
  {I I' : ι → Ω → G}

/-- Measurability of `ω ↦ B (u ω) (x ω - y ω)`. -/
lemma stronglyMeasurable_apply_sub (B : E →L[ℝ] F →L[ℝ] G) {u : Ω → E} {x y : Ω → F}
    (hu : StronglyMeasurable u) (hx : StronglyMeasurable x) (hy : StronglyMeasurable y) :
    StronglyMeasurable fun ω ↦ B (u ω) (x ω - y ω) :=
  B.continuous₂.comp_stronglyMeasurable (hu.prodMk (hx.sub hy))

/-- Measurability of the sums `∑_d ‖B (U_{d⁻}) (X_d - X_{d⁻})‖²`. -/
lemma aestronglyMeasurable_sum_norm_sq_apply_sub (B : E →L[ℝ] F →L[ℝ] G)
    (hU : ∀ d, StronglyMeasurable (U d)) (hX : ∀ d, StronglyMeasurable (X d)) :
    AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s,
      ‖B (U (leftStep s d) ω) (X d ω - X (leftStep s d) ω)‖ ^ 2) P :=
  (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
    (stronglyMeasurable_apply_sub B (hU _) (hX d) (hX _)).norm.pow 2).aestronglyMeasurable

/-- Measurability of the sums `∑_d ‖I_d - I_{d⁻} - B (U_{d⁻}) (X_d - X_{d⁻})‖²`. -/
lemma aestronglyMeasurable_sum_norm_sq_sub_apply_sub (B : E →L[ℝ] F →L[ℝ] G)
    (hI : ∀ d, StronglyMeasurable (I d)) (hU : ∀ d, StronglyMeasurable (U d))
    (hX : ∀ d, StronglyMeasurable (X d)) :
    AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s,
      ‖I d ω - I (leftStep s d) ω - B (U (leftStep s d) ω) (X d ω - X (leftStep s d) ω)‖ ^ 2) P :=
  (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (((hI d).sub (hI _)).sub
    (stronglyMeasurable_apply_sub B (hU _) (hX d) (hX _))).norm.pow 2).aestronglyMeasurable

/-- Measurability of the sums `∑_d ⟪I_d - I_{d⁻}, I'_d - I'_{d⁻}⟫`. -/
lemma aestronglyMeasurable_sum_inner_sub (hI : ∀ d, StronglyMeasurable (I d))
    (hI' : ∀ d, StronglyMeasurable (I' d)) :
    AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s,
      inner ℝ (I d ω - I (leftStep s d) ω) (I' d ω - I' (leftStep s d) ω)) P :=
  (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
    ((hI d).sub (hI _)).inner ((hI' d).sub (hI' _))).aestronglyMeasurable

/-- Measurability of the sums `∑_d ⟪B (U_{d⁻}) ΔX_d, B' (U'_{d⁻}) ΔX_d⟫`. -/
lemma aestronglyMeasurable_sum_inner_apply_sub (B : E →L[ℝ] F →L[ℝ] G)
    (B' : E' →L[ℝ] F →L[ℝ] G) (hU : ∀ d, StronglyMeasurable (U d))
    (hU' : ∀ d, StronglyMeasurable (U' d)) (hX : ∀ d, StronglyMeasurable (X d)) :
    AEStronglyMeasurable (fun ω ↦ ∑ d ∈ s,
      inner ℝ (B (U (leftStep s d) ω) (X d ω - X (leftStep s d) ω))
        (B' (U' (leftStep s d) ω) (X d ω - X (leftStep s d) ω))) P :=
  (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
    (stronglyMeasurable_apply_sub B (hU _) (hX d) (hX _)).inner
      (stronglyMeasurable_apply_sub B' (hU' _) (hX d) (hX _))).aestronglyMeasurable

end RiemannMeasurability

section Bracket

variable {ι Ω E E' F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {B' : E' →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

omit [CompleteSpace F] [CompleteSpace G] in
/-- The bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F` depends continuously on `(v, v')`. -/
lemma continuous_bilinearComp_innerSL :
    Continuous fun p : E × E' ↦
      BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := by
  have h : (fun p : E × E' ↦ (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2))
      = fun p ↦ ((ContinuousLinearMap.compL ℝ F G ℝ).flip (B' p.2)).comp
        ((ContinuousLinearMap.compL ℝ F G (G →L[ℝ] ℝ) (innerSL ℝ)) (B p.1)) := by
    ext p x y
    rfl
  refine (BilinFormSpace.of F).continuous.comp ?_
  rw [h]
  exact (((ContinuousLinearMap.compL ℝ F G ℝ).flip).continuous.comp
    (B'.continuous.comp continuous_snd)).clm_comp
    ((ContinuousLinearMap.compL ℝ F G (G →L[ℝ] ℝ) (innerSL ℝ)).continuous.comp
      (B.continuous.comp continuous_fst))

omit [CompleteSpace G] in
/-- **Riemann sums against the tensor quadratic variation**: for adapted processes `U` and `U'`
with càdlàg paths, along the partitions `partitionIic n t`, the sums
`∑_d ⟪B (U_{d⁻}) (X_d - X_{d⁻}), B' (U'_{d⁻}) (X_d - X_{d⁻})⟫` converge in probability to
`∫_{(⊥, t]} ⟨β(U₋, U'₋), d[[X]]⟩`, where `β(v, v')` is the bilinear form
`(x, y) ↦ ⟪B v x, B' v' y⟫`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_inner_apply_sub (hX : IsSemimartingale X 𝓕 P)
    {U : ι → Ω → E} (hU : StronglyAdapted 𝓕 U) (hU_cadlag : ∀ ω, IsCadlag (U · ω))
    {U' : ι → Ω → E'} (hU' : StronglyAdapted 𝓕 U') (hU'_cadlag : ∀ ω, IsCadlag (U' · ω))
    (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        inner ℝ (B (U (leftStep (partitionIic n t) d) ω)
            (X d ω - X (leftStep (partitionIic n t) d) ω))
          (B' (U' (leftStep (partitionIic n t) d) ω)
            (X d ω - X (leftStep (partitionIic n t) d) ω))) atTop
      (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (leftLimProcess U s ω))
            (B' (leftLimProcess U' s ω)))) (semimartTraceQuadVariation X 𝓕 P · ω) t) := by
  set Φ : E × E' → BilinFormSpace F := fun p ↦ BilinFormSpace.of F
    ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) with hΦ_def
  have hΦ : Continuous Φ := continuous_bilinearComp_innerSL
  set Y : ι → Ω → BilinFormSpace F := fun s ω ↦ Φ (U s ω, U' s ω) with hY_def
  have hY : StronglyAdapted 𝓕 Y := fun s ↦ hΦ.comp_stronglyMeasurable ((hU s).prodMk (hU' s))
  have hY_cadlag (ω : Ω) : IsCadlag (Y · ω) :=
    (hU_cadlag ω).continuous_comp₂ (hU'_cadlag ω) (φ := fun e e' ↦ Φ (e, e')) hΦ
  have h := hX.tendstoInMeasure_sum_apply_semimartTraceQuadVariation hY hY_cadlag t
  refine (h.congr_left fun n ↦ ae_of_all _ fun ω ↦ ?_).congr_right (ae_of_all _ fun ω ↦ ?_)
  · rfl
  · congr 1
    ext s
    exact leftLimProcess_comp₂_apply (φ := fun e e' ↦ Φ (e, e')) hΦ
      ((hU_cadlag ω).tendsto_nhdsLT s) ((hU'_cadlag ω).tendsto_nhdsLT s)

/-- **The covariation of two integrals of left-continuous processes** (bounded case): for bounded
adapted processes `U` and `U'` with càdlàg paths,
`[∫ B (U₋, dX), ∫ B' (U'₋, dX)]_t = ∫_{(⊥, t]} ⟨β(U₋, U'₋), d[[X]]⟩`, where `β(v, v')` is the
bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` and `[[X]]` the tensor quadratic variation. Both sides
are the limits of Riemann sums along the partitions `partitionIic n t`:
`∑ ⟪ΔI_d, ΔI'_d⟫` and `∑ ⟪B (U_{d⁻}) ΔX_d, B' (U'_{d⁻}) ΔX_d⟫`, whose difference vanishes since
the Riemann errors `ΔI_d - B (U_{d⁻}) ΔX_d` vanish in quadratic mean. -/
theorem IsSemimartingale.ae_semimartCovariation_leftLimProcess_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) {U : ι → Ω → E} (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) {C : ℝ} (hU_le : ∀ t ω, ‖U t ω‖ ≤ C)
    {U' : ι → Ω → E'} (hU' : StronglyAdapted 𝓕 U') (hU'_cadlag : ∀ ω, IsCadlag (U' · ω))
    {C' : ℝ} (hU'_le : ∀ t ω, ‖U' t ω‖ ≤ C') (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (leftLimProcess U ●[B; 𝓕, P] X)
        (leftLimProcess U' ●[B'; 𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (leftLimProcess U s ω))
            (B' (leftLimProcess U' s ω)))) (semimartTraceQuadVariation X 𝓕 P · ω) t := by
  classical
  have hI := isSemimartingale_semimartIntegral (B := B) (V := leftLimProcess U) (X := X) (𝓕 := 𝓕)
    (P := P)
  have hI' := isSemimartingale_semimartIntegral (B := B') (V := leftLimProcess U') (X := X)
    (𝓕 := 𝓕) (P := P)
  have hUl := hU.isStronglyPredictable_leftLimProcess_of_isCadlag hU_cadlag
  have hUl_le (s : ι) (ω : Ω) : ‖leftLimProcess U s ω‖ ≤ C :=
    (hU_cadlag ω).norm_sub_jump_le (t := s) (fun u _ ↦ hU_le u ω) le_rfl
  have hU'l := hU'.isStronglyPredictable_leftLimProcess_of_isCadlag hU'_cadlag
  have hU'l_le (s : ι) (ω : Ω) : ‖leftLimProcess U' s ω‖ ≤ C' :=
    (hU'_cadlag ω).norm_sub_jump_le (t := s) (fun u _ ↦ hU'_le u ω) le_rfl
  have hI_eq := hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hUl
    fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hUl_le s ω⟩
  have hI'_eq := hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B') hU'l
    fun ω t ↦ ⟨C', fun _ ⟨s, _, hs⟩ ↦ hs ▸ hU'l_le s ω⟩
  -- measurability
  have hXm (d : ι) : StronglyMeasurable (X d) := hX.stronglyMeasurable d
  have hIm (d : ι) : StronglyMeasurable ((leftLimProcess U ●[B; 𝓕, P] X) d) :=
    (hI.stronglyAdapted d).mono (𝓕.le d)
  have hI'm (d : ι) : StronglyMeasurable ((leftLimProcess U' ●[B'; 𝓕, P] X) d) :=
    (hI'.stronglyAdapted d).mono (𝓕.le d)
  have hUm (d : ι) : StronglyMeasurable (U d) := (hU d).mono (𝓕.le d)
  have hU'm (d : ι) : StronglyMeasurable (U' d) := (hU' d).mono (𝓕.le d)
  -- the four sums of squares
  have hA : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
      ‖B (U (leftStep (partitionIic n t) d) ω)
        (X d ω - X (leftStep (partitionIic n t) d) ω)‖ ^ 2) atTop _ :=
    (hX.tendstoInMeasure_sum_inner_apply_sub (B := B) (B' := B) hU hU_cadlag hU hU_cadlag
      t).congr_left fun n ↦ ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun d _ ↦
        real_inner_self_eq_norm_sq _
  have hA' : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
      ‖B' (U' (leftStep (partitionIic n t) d) ω)
        (X d ω - X (leftStep (partitionIic n t) d) ω)‖ ^ 2) atTop _ :=
    (hX.tendstoInMeasure_sum_inner_apply_sub (B := B') (B' := B') hU' hU'_cadlag hU'
      hU'_cadlag t).congr_left fun n ↦ ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun d _ ↦
        real_inner_self_eq_norm_sq _
  have hR : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
      ‖(leftLimProcess U ●[B; 𝓕, P] X) d ω
        - (leftLimProcess U ●[B; 𝓕, P] X) (leftStep (partitionIic n t) d) ω
        - B (U (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)‖ ^ 2) atTop 0 := by
    refine (hX.tendstoInMeasure_sum_sq_riemann (B := B) hU hU_cadlag hU_le t).congr_left
      fun n ↦ ?_
    filter_upwards [hI_eq] with ω hω
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hω d, hω (leftStep (partitionIic n t) d)]
  have hR' : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
      ‖(leftLimProcess U' ●[B'; 𝓕, P] X) d ω
        - (leftLimProcess U' ●[B'; 𝓕, P] X) (leftStep (partitionIic n t) d) ω
        - B' (U' (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)‖ ^ 2) atTop 0 := by
    refine (hX.tendstoInMeasure_sum_sq_riemann (B := B') hU' hU'_cadlag hU'_le t).congr_left
      fun n ↦ ?_
    filter_upwards [hI'_eq] with ω hω
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hω d, hω (leftStep (partitionIic n t) d)]
  have hD := tendstoInMeasure_sum_inner_add_sub (fun n ↦ partitionIic n t) hA hA' hR hR'
    (fun n ↦ aestronglyMeasurable_sum_norm_sq_apply_sub _ B hUm hXm)
    (fun n ↦ aestronglyMeasurable_sum_norm_sq_apply_sub _ B' hU'm hXm)
    (fun n ↦ aestronglyMeasurable_sum_norm_sq_sub_apply_sub _ B hIm hUm hXm)
    (fun n ↦ aestronglyMeasurable_sum_norm_sq_sub_apply_sub _ B' hI'm hU'm hXm)
  simp only [add_sub_cancel] at hD
  -- the Riemann sums of the right-hand side converge to the covariation
  have hSm (n : ℕ) := aestronglyMeasurable_sum_inner_sub (P := P) (partitionIic n t) hIm hI'm
  have hTm (n : ℕ) := aestronglyMeasurable_sum_inner_apply_sub (P := P) (partitionIic n t) B B'
    hUm hU'm hXm
  have hT := (hI.tendstoInMeasure_sum_inner hI' t).sub' hD hSm fun n ↦ (hSm n).sub (hTm n)
  simp only [sub_sub_cancel, Pi.zero_apply, sub_zero] at hT
  exact tendstoInMeasure_ae_unique hT
    (hX.tendstoInMeasure_sum_inner_apply_sub (B := B) (B' := B') hU hU_cadlag hU' hU'_cadlag t)

end Bracket

section SimpleLeftLim

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The indicator of `[a, b)` is right-continuous with left limits. -/
lemma isCadlag_indicator_Ico (a b : ι) (c : E) :
    IsCadlag ((Ico a b).indicator fun _ ↦ c) where
  isRightContinuous x := by
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    rcases lt_or_ge x a with hxa | hax
    · filter_upwards [Ioo_mem_nhdsGT hxa] with s hs
      rw [indicator_of_notMem (show s ∉ Ico a b from fun h ↦ not_le.2 hs.2 h.1),
        indicator_of_notMem (show x ∉ Ico a b from fun h ↦ not_le.2 hxa h.1)]
    · rcases lt_or_ge x b with hxb | hbx
      · filter_upwards [Ioo_mem_nhdsGT hxb] with s hs
        rw [indicator_of_mem (show s ∈ Ico a b from ⟨hax.trans hs.1.le, hs.2⟩),
          indicator_of_mem (show x ∈ Ico a b from ⟨hax, hxb⟩)]
      · filter_upwards [self_mem_nhdsWithin] with s (hs : x < s)
        rw [indicator_of_notMem (show s ∉ Ico a b from fun h ↦ not_le.2 h.2 (hbx.trans hs.le)),
          indicator_of_notMem (show x ∉ Ico a b from fun h ↦ not_le.2 h.2 hbx)]
  tendsto_nhdsLT x := by
    rcases le_or_gt x a with hxa | hax
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < x)
      rw [indicator_of_notMem (show s ∉ Ico a b from fun h ↦ not_le.2 (hs.trans_le hxa) h.1)]
    · rcases le_or_gt x b with hxb | hbx
      · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hax] with s hs
        rw [indicator_of_mem (show s ∈ Ico a b from ⟨hs.1.le, hs.2.trans_le hxb⟩)]
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hbx] with s hs
        rw [indicator_of_notMem (show s ∉ Ico a b from fun h ↦ not_le.2 h.2 hs.1.le)]

omit [NormedSpace ℝ E] in
/-- The left values of the indicator of `[a, b)` are the indicator of `(a, b]`, away from `⊥`. -/
lemma sub_jump_indicator_Ico {a b t : ι} (ht : t ≠ ⊥) (c : E) :
    (Ico a b).indicator (fun _ ↦ c) t - Δ ((Ico a b).indicator fun _ ↦ c) t
      = (Ioc a b).indicator (fun _ ↦ c) t := by
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_sub_cancel]
    have h_iff : s ∈ Ico a b ↔ t ∈ Ioc a b :=
      ⟨fun h ↦ ⟨h.1.trans_lt hs.lt, hs.ge_of_gt h.2⟩, fun h ↦ ⟨hs.le_of_lt h.1, hs.lt.trans_le h.2⟩⟩
    by_cases hst : t ∈ Ioc a b
    · rw [indicator_of_mem hst, indicator_of_mem (h_iff.2 hst)]
    · rw [indicator_of_notMem hst, indicator_of_notMem (fun h ↦ hst (h_iff.1 h))]
  · push Not at h_cov
    have h_ne : (𝓝[<] t).NeBot := by
      rw [neBot_iff, ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
      exact ⟨fun h_bot ↦ ht h_bot.eq_bot, fun s hs ↦ h_cov s hs⟩
    rw [jump_of_not_covBy h_cov, sub_sub_cancel]
    refine leftLim_eq_of_tendsto ?_
    rcases le_or_gt t a with hta | hat
    · rw [indicator_of_notMem (show t ∉ Ioc a b from fun h ↦ not_le.2 h.1 hta)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      rw [indicator_of_notMem (show s ∉ Ico a b from fun h ↦ not_le.2 (hs.trans_le hta) h.1)]
    · rcases le_or_gt t b with htb | hbt
      · rw [indicator_of_mem (show t ∈ Ioc a b from ⟨hat, htb⟩)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hat] with s hs
        rw [indicator_of_mem (show s ∈ Ico a b from ⟨hs.1.le, hs.2.trans_le htb⟩)]
      · rw [indicator_of_notMem (show t ∉ Ioc a b from fun h ↦ not_le.2 hbt h.2)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hbt] with s hs
        rw [indicator_of_notMem (show s ∉ Ico a b from fun h ↦ not_le.2 h.2 hs.1.le)]

variable {𝓕 : Filtration ι mΩ}

/-- **A simple process is the left-limit process of a bounded adapted process with càdlàg paths**,
away from `⊥`: for `W = ∑_p v_p 1_{(a_p, b_p]}` (and its value at `⊥`), take
`U = ∑_p v_p 1_{[a_p, b_p)}`. -/
lemma SimpleProcess.exists_leftLimProcess_eq (W : SimpleProcess E 𝓕) :
    ∃ U : ι → Ω → E, StronglyAdapted 𝓕 U ∧ (∀ ω, IsCadlag (U · ω)) ∧
      (∃ C, ∀ t ω, ‖U t ω‖ ≤ C) ∧ ∀ t, t ≠ ⊥ → ∀ ω, leftLimProcess U t ω = W t ω := by
  classical
  refine ⟨fun t ω ↦ ∑ p ∈ W.value.support, (Ico p.1 p.2).indicator (fun _ ↦ W.value p ω) t,
    fun t ↦ ?_, fun ω ↦ ?_, ⟨W.value.support.card * W.valueBound, fun t ω ↦ ?_⟩, fun t ht ω ↦ ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum _ fun p _ ↦ ?_
    by_cases h : t ∈ Ico p.1 p.2
    · simp only [indicator_of_mem h]
      exact (W.stronglyMeasurable_value p).mono (𝓕.mono h.1)
    · simp only [indicator_of_notMem h]
      exact stronglyMeasurable_const
  · exact IsCadlag.finsetSum _ fun p _ ↦ isCadlag_indicator_Ico p.1 p.2 (W.value p ω)
  · calc ‖∑ p ∈ W.value.support, (Ico p.1 p.2).indicator (fun _ ↦ W.value p ω) t‖
        ≤ ∑ p ∈ W.value.support, W.valueBound := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          exact (norm_indicator_le_norm_self (fun _ ↦ W.value p ω) t).trans
            (W.value_le_valueBound p ω)
      _ = W.value.support.card * W.valueBound := by rw [Finset.sum_const, nsmul_eq_mul]
  · have h_jump := jump_finsetSum (t := t) (s := W.value.support)
      (f := fun p u ↦ (Ico p.1 p.2).indicator (fun _ ↦ W.value p ω) u)
      fun p _ ↦ (isCadlag_indicator_Ico p.1 p.2 (W.value p ω)).tendsto_nhdsLT t
    rw [leftLimProcess_apply, h_jump, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun p _ ↦ sub_jump_indicator_Ico ht (W.value p ω),
      SimpleProcess.apply_eq, indicator_of_notMem (by simpa using ht), zero_add, Finsupp.sum]

end SimpleLeftLim


section CovariationAPI

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y Y₁ Y₂ Z : ι → Ω → H}

/-- The covariation of indistinguishable semimartingales: if `Y` and `Y₁` are indistinguishable,
then almost surely `[Y, Z]_t = [Y₁, Z]_t`. -/
theorem IsSemimartingale.semimartCovariation_ae_eq_of_ae_eq (hY : IsSemimartingale Y 𝓕 P)
    (hY₁ : IsSemimartingale Y₁ 𝓕 P) (hZ : IsSemimartingale Z 𝓕 P)
    (h : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y₁ t ω) (t : ι) :
    semimartCovariation Y Z 𝓕 P t =ᵐ[P] semimartCovariation Y₁ Z 𝓕 P t := by
  refine tendstoInMeasure_ae_unique (hY.tendstoInMeasure_sum_inner hZ t)
    ((hY₁.tendstoInMeasure_sum_inner hZ t).congr_left fun n ↦ ?_)
  filter_upwards [h] with ω hω
  simp only [hω]

/-- The covariation is additive in its first argument, up to indistinguishability: if `Y` is
indistinguishable from `Y₁ + Y₂`, then almost surely `[Y, Z]_t = [Y₁, Z]_t + [Y₂, Z]_t`. -/
theorem IsSemimartingale.semimartCovariation_ae_eq_add (hY : IsSemimartingale Y 𝓕 P)
    (hY₁ : IsSemimartingale Y₁ 𝓕 P) (hY₂ : IsSemimartingale Y₂ 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (h : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y₁ t ω + Y₂ t ω) (t : ι) :
    semimartCovariation Y Z 𝓕 P t
      =ᵐ[P] semimartCovariation Y₁ Z 𝓕 P t + semimartCovariation Y₂ Z 𝓕 P t := by
  have h_sum := (hY₁.tendstoInMeasure_sum_inner hZ t).add' (hY₂.tendstoInMeasure_sum_inner hZ t)
    (fun n ↦ aestronglyMeasurable_sum_inner_sub (partitionIic n t) hY₁.stronglyMeasurable
      hZ.stronglyMeasurable)
    (fun n ↦ aestronglyMeasurable_sum_inner_sub (partitionIic n t) hY₂.stronglyMeasurable
      hZ.stronglyMeasurable)
  refine tendstoInMeasure_ae_unique (hY.tendstoInMeasure_sum_inner hZ t)
    (h_sum.congr_left fun n ↦ ?_)
  filter_upwards [h] with ω hω
  simp only [hω, ← Finset.sum_add_distrib, ← inner_add_left]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (fun x ↦ inner ℝ x _) ?_
  abel

omit [CompleteSpace H] in
/-- **Cauchy–Schwarz inequality for differences of sums of inner products**. -/
lemma abs_sum_inner_sub_sum_inner_le {κ : Type*} (s : Finset κ) {a a' c x : κ → H}
    (hx : ∀ d ∈ s, x d = a d - a' d) :
    |∑ d ∈ s, inner ℝ (a d) (c d) - ∑ d ∈ s, inner ℝ (a' d) (c d)|
      ≤ √(∑ d ∈ s, inner ℝ (x d) (x d)) * √(∑ d ∈ s, inner ℝ (c d) (c d)) := by
  have h : ∑ d ∈ s, (inner ℝ (a d) (c d) - inner ℝ (a' d) (c d))
      = ∑ d ∈ s, inner ℝ (x d) (c d) :=
    Finset.sum_congr rfl fun d hd ↦ by rw [← inner_sub_left, ← hx d hd]
  rw [← Finset.sum_sub_distrib, h]
  simp only [real_inner_self_eq_norm_sq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ ↦
    abs_real_inner_le_norm _ _).trans (Real.sum_mul_le_sqrt_mul_sqrt s _ _))

/-- **Kunita–Watanabe inequality for differences**: almost surely,
`|[Y, Z]_t - [Y₁, Z]_t| ≤ √[Y - Y₁]_t √[Z]_t`. Both sides are limits of Riemann sums, for which
this is the Cauchy–Schwarz inequality. -/
theorem IsSemimartingale.ae_abs_semimartCovariation_sub_le (hY : IsSemimartingale Y 𝓕 P)
    (hY₁ : IsSemimartingale Y₁ 𝓕 P) (hZ : IsSemimartingale Z 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, |semimartCovariation Y Z 𝓕 P t ω - semimartCovariation Y₁ Z 𝓕 P t ω|
      ≤ √(semimartQuadVariation (Y - Y₁) 𝓕 P t ω) * √(semimartQuadVariation Z 𝓕 P t ω) := by
  have hm {Y' Z' : ι → Ω → H} (hY' : IsSemimartingale Y' 𝓕 P) (hZ' : IsSemimartingale Z' 𝓕 P)
      (n : ℕ) := aestronglyMeasurable_sum_inner_sub (P := P) (partitionIic n t)
    hY'.stronglyMeasurable hZ'.stronglyMeasurable
  have hYY₁ := hY.sub hY₁
  have hQ := hYY₁.tendstoInMeasure_sum_inner hYY₁ t
  have hR := hZ.tendstoInMeasure_sum_inner hZ t
  rw [semimartCovariation_self] at hQ hR
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have hQR := hQ.comp₂ hR (hm hYY₁ hYY₁) (hm hZ hZ) (h := fun x y ↦ √x * √y) hφ
  have hQRm (n : ℕ) :=
    hφ.comp_aestronglyMeasurable ((hm hYY₁ hYY₁ n).prodMk (hm hZ hZ n))
  have key (n : ℕ) (ω : Ω) := abs_sum_inner_sub_sum_inner_le (partitionIic n t)
    (a := fun d ↦ Y d ω - Y (leftStep (partitionIic n t) d) ω)
    (a' := fun d ↦ Y₁ d ω - Y₁ (leftStep (partitionIic n t) d) ω)
    (c := fun d ↦ Z d ω - Z (leftStep (partitionIic n t) d) ω)
    (x := fun d ↦ (Y - Y₁) d ω - (Y - Y₁) (leftStep (partitionIic n t) d) ω)
    fun d _ ↦ by simp only [Pi.sub_apply]; abel
  have h₁ := ((hY.tendstoInMeasure_sum_inner hZ t).sub' (hY₁.tendstoInMeasure_sum_inner hZ t)
    (hm hY hZ) (hm hY₁ hZ)).ae_le_of_eventually_le hQR
    (fun n ↦ (hm hY hZ n).sub (hm hY₁ hZ n)) hQRm
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ (le_abs_self _).trans (key n ω))
  have h₂ := ((hY₁.tendstoInMeasure_sum_inner hZ t).sub' (hY.tendstoInMeasure_sum_inner hZ t)
    (hm hY₁ hZ) (hm hY hZ)).ae_le_of_eventually_le hQR
    (fun n ↦ (hm hY₁ hZ n).sub (hm hY hZ n)) hQRm
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ (le_abs_self _).trans
      ((abs_sub_comm _ _).trans_le (key n ω)))
  filter_upwards [h₁, h₂] with ω h₁ h₂
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

end CovariationAPI

section QuadVariationBound

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- `ofReal b ≤ ofReal a + ‖a - b‖ₑ` for real numbers `a` and `b`. -/
lemma ofReal_le_ofReal_add_eNorm_sub (a b : ℝ) :
    ENNReal.ofReal b ≤ ENNReal.ofReal a + ‖a - b‖ₑ :=
  calc ENNReal.ofReal b = ENNReal.ofReal (a + (b - a)) := by rw [add_sub_cancel]
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal (b - a) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal a + ‖a - b‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]
        gcongr
        exact le_abs_self _

/-- **Lenglart bound for the quadratic variation of a stochastic integral**: if `Y` is
indistinguishable from `∫ B (V, dX)`, then
`P([Y]_t ≥ 2ε) ≤ η P(Ω) / ε + P(A_t ∫_{(⊥, t]} ‖V‖² dA ≥ η)`. The quadratic variation is the limit
in probability of the sums of squared increments, which satisfy the bound
`measure_le_sum_sq_stochIntegral_le`. -/
theorem IsSemimartingale.measure_le_semimartQuadVariation_le {Y : ι → Ω → G}
    (hY : IsSemimartingale Y 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) (hYV : ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V X 𝓕 P t ω)
    (t : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε + ε ≤ ENNReal.ofReal (semimartQuadVariation Y 𝓕 P t ω)} ≤
      η * P univ / ε + P {ω | η ≤ ENNReal.ofReal (A t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Ω → ℝ, S = fun n ω ↦ ∑ d ∈ partitionIic n t,
      inner ℝ (Y d ω - Y (leftStep (partitionIic n t) d) ω)
        (Y d ω - Y (leftStep (partitionIic n t) d) ω) := ⟨_, rfl⟩
  have hQ : TendstoInMeasure P S atTop (semimartQuadVariation Y 𝓕 P t) := by
    rw [hS, ← semimartCovariation_self]
    exact hY.tendstoInMeasure_sum_inner hY t
  rw [tendstoInMeasure_iff_eNorm] at hQ
  have h_le (n : ℕ) : P {ω | ε + ε ≤ ENNReal.ofReal (semimartQuadVariation Y 𝓕 P t ω)} ≤
      (η * P univ / ε + P {ω | η ≤ ENNReal.ofReal (A t ω) *
        ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))})
      + P {ω | ε ≤ ‖S n ω - semimartQuadVariation Y 𝓕 P t ω‖ₑ} := by
    calc P {ω | ε + ε ≤ ENNReal.ofReal (semimartQuadVariation Y 𝓕 P t ω)}
        ≤ P ({ω | ε ≤ ENNReal.ofReal (S n ω)}
          ∪ {ω | ε ≤ ‖S n ω - semimartQuadVariation Y 𝓕 P t ω‖ₑ}) := by
          refine measure_mono fun ω hω ↦ ?_
          by_contra h
          simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h hω
          exact absurd hω (not_le.2 ((ofReal_le_ofReal_add_eNorm_sub _ _).trans_lt
            (ENNReal.add_lt_add h.1 h.2)))
      _ ≤ P {ω | ε ≤ ENNReal.ofReal (S n ω)}
          + P {ω | ε ≤ ‖S n ω - semimartQuadVariation Y 𝓕 P t ω‖ₑ} := measure_union_le _ _
      _ ≤ _ := by
          refine add_le_add_left ((measure_mono_ae ?_).trans (measure_le_sum_sq_stochIntegral_le
            hX_cadlag hX hA hV (partitionIic n t) (T := t) (fun d hd ↦ le_of_mem_partitionIic hd)
            hε hε_top η)) _
          filter_upwards [hYV] with ω hω hmem
          simp only [hS, real_inner_self_eq_norm_sq] at hmem ⊢
          rw [← Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            eNorm_sum_norm_sq] at hmem
          simpa only [hω] using hmem
  have h_lim := (tendsto_const_nhds (x := η * P univ / ε + P {ω | η ≤ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))})).add
    (hQ ε (pos_iff_ne_zero.2 hε) hε_top)
  rw [add_zero] at h_lim
  exact ge_of_tendsto' h_lim h_le

end QuadVariationBound

section BracketGeneral

variable {ι Ω E E' F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {B' : E' →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **Bounded convergence for the control integrals**: if `vₙ → w` pointwise on `(⊥, t]` with a
uniform bound, then `∫_{(⊥, t]} ‖vₙ - w‖² dA → 0`. -/
lemma tendsto_lintegral_Ioc_eNorm_sub_sq {E : Type*} [NormedAddCommGroup E] {A : ι → ℝ}
    {v : ℕ → ι → E} {w : ι → E} (hv : ∀ n, StronglyMeasurable (v n)) (hw : StronglyMeasurable w)
    {t : ι} {K : ℝ} (hK : ∀ n, ∀ s ∈ Ioc ⊥ t, ‖v n s‖ ≤ K) (hKw : ∀ s ∈ Ioc ⊥ t, ‖w s‖ ≤ K)
    (h_lim : ∀ s ∈ Ioc ⊥ t, Tendsto (fun n ↦ v n s) atTop (𝓝 (w s))) :
    Tendsto (fun n ↦ ∫⁻ s in Ioc ⊥ t, ‖v n s - w s‖ₑ ^ 2 ∂(stieltjesMeasureOfMono A)) atTop
      (𝓝 0) := by
  have h_dct := tendsto_lintegral_of_dominated_convergence
    (μ := (stieltjesMeasureOfMono A).restrict (Ioc ⊥ t)) (f := fun _ ↦ 0)
    (F := fun n s ↦ ‖v n s - w s‖ₑ ^ 2) (fun _ ↦ (ENNReal.ofReal K + ENNReal.ofReal K) ^ 2)
    (fun n ↦ ((hv n).sub hw).eNorm.pow_const 2)
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)) ?_
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
  · simpa using h_dct
  · change ‖v n s - w s‖ₑ ^ 2 ≤ (ENNReal.ofReal K + ENNReal.ofReal K) ^ 2
    gcongr
    refine eNorm_sub_le.trans (add_le_add ?_ ?_)
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hK n s hs)
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hKw s hs)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)) measure_Ioc_lt_top.ne
  · have := ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp
      ((h_lim s hs).sub (tendsto_const_nhds (x := w s))))
    simpa [Function.comp_def] using this

/-- **Continuity of the covariation of integrals**: if `Vₙ → W` pointwise, with a bound on the
`Vₙ` uniform in `n` on every interval `Iic t`, then `[Vₙ ● X, J]_t → [W ● X, J]_t` in probability.
By the Kunita–Watanabe inequality, it suffices that `[Vₙ ● X - W ● X]_t → 0`, which follows from
the Lenglart bound `IsSemimartingale.measure_le_semimartQuadVariation_le` and the dominated
convergence `A_t ∫_{(⊥, t]} ‖Vₙ - W‖² dA → 0`. -/
theorem IsSemimartingale.tendstoInMeasure_semimartCovariation_semimartIntegral
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → E} {W : ι → Ω → E}
    (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    (hV_bdd : ∀ ω t, ∃ K, ∀ n, ∀ s ≤ t, ‖V n s ω‖ ≤ K)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V n t ω) atTop (𝓝 (W t ω)))
    {J : ι → Ω → G} (hJ : IsSemimartingale J 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n ↦ semimartCovariation (V n ●[B; 𝓕, P] X) J 𝓕 P t) atTop
      (semimartCovariation (W ●[B; 𝓕, P] X) J 𝓕 P t) := by
  have hW : IsStronglyPredictable 𝓕 W :=
    stronglyMeasurable_of_tendsto atTop hV (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
  have hW_le (ω : Ω) (t : ι) {K : ℝ} (hK : ∀ n, ∀ s ≤ t, ‖V n s ω‖ ≤ K) :
      ∀ s ≤ t, ‖W s ω‖ ≤ K := fun s hs ↦
    le_of_tendsto' ((continuous_norm.tendsto _).comp (h_lim s ω)) fun n ↦ hK n s hs
  have hVn_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖V n s ω‖) '' Iic t) := by
    obtain ⟨K, hK⟩ := hV_bdd ω t
    exact ⟨K, by rintro _ ⟨s, hs, rfl⟩; exact hK n s hs⟩
  have hW_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖W s ω‖) '' Iic t) := by
    obtain ⟨K, hK⟩ := hV_bdd ω t
    exact ⟨K, by rintro _ ⟨s, hs, rfl⟩; exact hW_le ω t hK s hs⟩
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  have hVn_int (n : ℕ) : IsControlIntegrable 𝓕 A (V n) :=
    IsControlIntegrable.of_bddAbove (hV n) (hVn_bdd n)
  have hW_int : IsControlIntegrable 𝓕 A W := IsControlIntegrable.of_bddAbove hW hW_bdd
  have hIs (U : ι → Ω → E) : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hD (n : ℕ) := (hIs (V n)).sub (hIs W)
  have hD_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ s, ((V n ●[B; 𝓕, P] X) - (W ●[B; 𝓕, P] X)) s ω
      = stochIntegral B (V n - W) X 𝓕 P s ω := by
    filter_upwards [hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) (hV n) (hVn_bdd n),
      hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hW hW_bdd,
      _root_.ProbabilityTheory.stochIntegral_sub hX.isRightContinuous hX.stronglyMeasurable hA
        (hVn_int n) hW_int] with ω h₁ h₂ h₃ s
    rw [Pi.sub_apply, Pi.sub_apply, h₁ s, h₂ s, h₃ s]
  -- `[Vₙ ● X - W ● X]_t → 0` in probability
  set Cn : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (A t ω) *
    ∫⁻ s in Ioc ⊥ t, ‖(V n - W) s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) with hCn_def
  have hCn_meas (n : ℕ) : Measurable (Cn n) :=
    ((hA.adapted t).ennreal_ofReal.mul (measurable_lintegral_Ioc_stieltjesMeasureOfMono
      hA.adapted hA.monotone hA.isRightContinuous
      ((hVn_int n).sub hW_int).isStronglyPredictable.isStronglyProgressive t)).mono
      (𝓕.le t) le_rfl
  have hCn (ω : Ω) : Tendsto (Cn · ω) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := hV_bdd ω t
    simpa [hCn_def] using ENNReal.Tendsto.const_mul
      (tendsto_lintegral_Ioc_eNorm_sub_sq (A := (A · ω))
        (fun n ↦ (hV n).stronglyMeasurable_apply_right ω) (hW.stronglyMeasurable_apply_right ω)
        (fun n s hs ↦ hK n s hs.2)
        (fun s hs ↦ hW_le ω t hK s hs.2) fun s _ ↦ h_lim s ω)
      (Or.inr ENNReal.ofReal_ne_top)
  have hQ (n : ℕ) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :=
    (hD n).measure_le_semimartQuadVariation_le hX.isCadlag hX.stronglyMeasurable hA
      ((hVn_int n).sub hW_int) (hD_eq n) t hε hε_top η
  have hQ_lim : TendstoInMeasure P
      (fun n ↦ semimartQuadVariation ((V n ●[B; 𝓕, P] X) - (W ●[B; 𝓕, P] X)) 𝓕 P t) atTop 0 := by
    rw [tendstoInMeasure_iff_eNorm]
    intro ε hε hε_top
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    have hx := tendsto_of_forall_le_mul_add_measure (μ := P)
      (x := fun n ↦ P {ω | ε / 2 + ε / 2 ≤ ENNReal.ofReal
        (semimartQuadVariation ((V n ●[B; 𝓕, P] X) - (W ●[B; 𝓕, P] X)) 𝓕 P t ω)})
      (ENNReal.div_ne_top (measure_ne_top P univ) hε2) (C := Cn)
      (fun n η ↦ (hQ n hε2 (ENNReal.div_ne_top hε_top two_ne_zero) η).trans_eq
        (by rw [mul_div_assoc, mul_comm η])) hCn_meas (ae_of_all _ hCn)
    rw [ENNReal.add_halves] at hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ ↦ zero_le)
      fun n ↦ measure_mono_ae ?_
    filter_upwards [(hD n).ae_semimartQuadVariation_nonneg] with ω hω h
    simp only [Pi.zero_apply, sub_zero] at h ⊢
    rwa [Real.eNorm_of_nonneg (hω t)] at h
  -- the Kunita–Watanabe inequality
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have hQm (n : ℕ) : AEStronglyMeasurable
      (semimartQuadVariation ((V n ●[B; 𝓕, P] X) - (W ●[B; 𝓕, P] X)) 𝓕 P t) P :=
    (((hD n).stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  have hJm : AEStronglyMeasurable (semimartQuadVariation J 𝓕 P t) P :=
    ((hJ.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  have hQJ := hQ_lim.comp₂ (tendstoInMeasure_of_tendsto_ae (fun _ ↦ hJm)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)) hQm (fun _ ↦ hJm) (h := fun x y ↦ √x * √y) hφ
  refine tendstoInMeasure_iff_tendstoInMeasure_sub.2 (tendstoInMeasure_zero_of_abs_le
    (hQJ.congr_right (ae_of_all _ fun ω ↦ by simp)) fun n ↦ ?_)
  exact (hIs (V n)).ae_abs_semimartCovariation_sub_le (hIs W) hJ t

/-- **Closure of the covariation identities under bounded convergence**: if `Vₙ → W` pointwise,
with a bound on the `Vₙ` uniform in `n` on every interval `Iic t`, if `[Vₙ ● X, J]_t = Rₙ` almost
surely and `Rₙ → R` almost surely, then `[W ● X, J]_t = R` almost surely. -/
theorem IsSemimartingale.semimartCovariation_semimartIntegral_ae_eq_of_tendsto
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → E} {W : ι → Ω → E}
    (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    (hV_bdd : ∀ ω t, ∃ K, ∀ n, ∀ s ≤ t, ‖V n s ω‖ ≤ K)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V n t ω) atTop (𝓝 (W t ω)))
    {J : ι → Ω → G} (hJ : IsSemimartingale J 𝓕 P) (t : ι) {R : ℕ → Ω → ℝ} {R' : Ω → ℝ}
    (hR : ∀ n, semimartCovariation (V n ●[B; 𝓕, P] X) J 𝓕 P t =ᵐ[P] R n)
    (hR_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ R n ω) atTop (𝓝 (R' ω))) :
    semimartCovariation (W ●[B; 𝓕, P] X) J 𝓕 P t =ᵐ[P] R' := by
  obtain ⟨ns, hns, h⟩ := (hX.tendstoInMeasure_semimartCovariation_semimartIntegral hV hV_bdd
    h_lim hJ t).exists_seq_tendsto_ae
  filter_upwards [h, hR_lim, ae_all_iff.2 hR] with ω h₁ h₂ h₃
  refine tendsto_nhds_unique h₁ ?_
  simp only [h₃]
  exact h₂.comp hns.tendsto_atTop

/-- **Monotone class principle for the covariation of integrals**: let `R` assign a random variable
to each process. If `[U₋ ● X, J]_t = R U₋` almost surely for every bounded adapted process `U`
with càdlàg paths, and `R` only depends on the values on `(⊥, ∞)`, is additive and continuous
under bounded convergence, then `[V ● X, J]_t = R V` almost surely for every bounded predictable
process `V`. -/
theorem IsSemimartingale.semimartCovariation_ae_eq_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) {J : ι → Ω → G} (hJ : IsSemimartingale J 𝓕 P) (t : ι)
    (R : (ι → Ω → E) → Ω → ℝ)
    (h_cadlag : ∀ U : ι → Ω → E, StronglyAdapted 𝓕 U → (∀ ω, IsCadlag (U · ω)) →
      ∀ C, (∀ s ω, ‖U s ω‖ ≤ C) →
      semimartCovariation (leftLimProcess U ●[B; 𝓕, P] X) J 𝓕 P t =ᵐ[P] R (leftLimProcess U))
    (h_congr : ∀ V₁ V₂ : ι → Ω → E, (∀ s, ⊥ < s → ∀ ω, V₁ s ω = V₂ s ω) → R V₁ = R V₂)
    (h_add : ∀ V₁ V₂ : ι → Ω → E, IsStronglyPredictable 𝓕 V₁ → IsStronglyPredictable 𝓕 V₂ →
      ∀ C₁ C₂, (∀ s ω, ‖V₁ s ω‖ ≤ C₁) → (∀ s ω, ‖V₂ s ω‖ ≤ C₂) →
      R (V₁ + V₂) =ᵐ[P] R V₁ + R V₂)
    (h_lim : ∀ (V : ℕ → ι → Ω → E) (W : ι → Ω → E) (C : ℝ),
      (∀ n, IsStronglyPredictable 𝓕 (V n)) → (∀ n s ω, ‖V n s ω‖ ≤ C) →
      (∀ s ω, Tendsto (fun n ↦ V n s ω) atTop (𝓝 (W s ω))) →
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ R (V n) ω) atTop (𝓝 (R W ω)))
    {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hV_le : ∀ s ω, ‖V s ω‖ ≤ C) :
    semimartCovariation (V ●[B; 𝓕, P] X) J 𝓕 P t =ᵐ[P] R V := by
  have hIs (U : ι → Ω → E) : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have h_int {U : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U) {C : ℝ}
      (hC : ∀ s ω, ‖U s ω‖ ≤ C) : IsSemimartIntegrable B U X 𝓕 P :=
    hX.isSemimartIntegrable_of_bddAbove hU fun ω t ↦ ⟨C, by rintro _ ⟨s, -, rfl⟩; exact hC s ω⟩
  refine IsControlIntegrable.induction_of_norm_le
    (p := fun V ↦ semimartCovariation (V ●[B; 𝓕, P] X) J 𝓕 P t =ᵐ[P] R V)
    (fun W ↦ ?_) (fun V₁ V₂ h₁ h₂ hb₁ hb₂ hp₁ hp₂ ↦ ?_) (fun V W C hV hC h_lim' hp ↦ ?_) hV hV_le
  · -- simple processes are left-limit processes
    obtain ⟨U, hU, hU_cadlag, ⟨C, hC⟩, hUW⟩ := W.exists_leftLimProcess_eq
    have hUl := hU.isStronglyPredictable_leftLimProcess_of_isCadlag hU_cadlag
    have hUl_le (s : ι) (ω : Ω) : ‖leftLimProcess U s ω‖ ≤ C :=
      (hU_cadlag ω).norm_sub_jump_le (t := s) (fun u _ ↦ hC u ω) le_rfl
    have h_eq := ((h_int hUl hUl_le).congr_of_bot_lt hX W.isStronglyPredictable
      fun s hs ω ↦ (hUW s hs.ne' ω).symm).2
    rw [h_congr W (leftLimProcess U) fun s hs ω ↦ (hUW s hs.ne' ω).symm]
    exact ((hIs _).semimartCovariation_ae_eq_of_ae_eq (hIs _) hJ h_eq t).trans
      (h_cadlag U hU hU_cadlag C hC)
  · obtain ⟨C₁, hC₁⟩ := hb₁
    obtain ⟨C₂, hC₂⟩ := hb₂
    have h_eq := ((h_int h₁ hC₁).add hX (h_int h₂ hC₂)).2
    filter_upwards [(hIs _).semimartCovariation_ae_eq_add (hIs _) (hIs _) hJ h_eq t, hp₁, hp₂,
      h_add V₁ V₂ h₁ h₂ C₁ C₂ hC₁ hC₂] with ω h h₁ h₂ h₃
    simp only [Pi.add_apply] at h h₃
    rw [h, h₁, h₂, h₃]
  · exact hX.semimartCovariation_semimartIntegral_ae_eq_of_tendsto hV
      (fun ω t ↦ ⟨C, fun n s _ ↦ hC n s ω⟩) h_lim' hJ t hp (h_lim V W C hV hC h_lim')

omit [CompleteSpace F] [CompleteSpace G] in
/-- The norm of the bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫`. -/
lemma norm_bilinFormSpace_of_bilinearComp_le (v : E) (v' : E') :
    ‖BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v) (B' v'))‖
      ≤ ‖B‖ * ‖v‖ * (‖B'‖ * ‖v'‖) := by
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y ↦ ?_
  calc ‖inner ℝ (B v x) (B' v' y)‖ ≤ ‖B v x‖ * ‖B' v' y‖ := by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
    _ ≤ (‖B v‖ * ‖x‖) * (‖B' v'‖ * ‖y‖) := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖B‖ * ‖v‖ * ‖x‖) * (‖B'‖ * ‖v'‖ * ‖y‖) := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖B‖ * ‖v‖ * (‖B'‖ * ‖v'‖) * ‖x‖ * ‖y‖ := by ring

omit [CompleteSpace F] [CompleteSpace G] in
/-- A bound on the norm of the bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` for bounded `v`, `v'`. -/
lemma norm_bilinFormSpace_of_bilinearComp_le_of_le {v : E} {v' : E'} {c c' : ℝ} (hv : ‖v‖ ≤ c)
    (hv' : ‖v'‖ ≤ c') :
    ‖BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v) (B' v'))‖
      ≤ ‖B‖ * |c| * (‖B'‖ * |c'|) :=
  (norm_bilinFormSpace_of_bilinearComp_le v v').trans (by
    gcongr
    exacts [hv.trans (le_abs_self _), hv'.trans (le_abs_self _)])

omit [CompleteSpace F] [CompleteSpace G] in
/-- The bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` is additive in `v`. -/
lemma bilinFormSpace_of_bilinearComp_add_left (v₁ v₂ : E) (v' : E') :
    BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (v₁ + v₂)) (B' v'))
      = BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v₁) (B' v'))
        + BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v₂) (B' v')) := by
  rw [← map_add]
  congr 1
  ext x y
  simp

omit [CompleteSpace F] [CompleteSpace G] in
/-- The bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` is additive in `v'`. -/
lemma bilinFormSpace_of_bilinearComp_add_right (v : E) (v₁ v₂ : E') :
    BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v) (B' (v₁ + v₂)))
      = BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v) (B' v₁))
        + BilinFormSpace.of F ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v) (B' v₂)) := by
  rw [← map_add]
  congr 1
  ext x y
  simp [inner_add_right]

/-- The covariation of the integral of a bounded predictable process with the integral of a
left-continuous process: for `V` bounded predictable and `U'` bounded adapted with càdlàg paths,
`[V ● X, U'₋ ● X]_t = ∫_{(⊥, t]} ⟨β(V, U'₋), d[[X]]⟩`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_leftLimProcess_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (hV_le : ∀ t ω, ‖V t ω‖ ≤ C) {U' : ι → Ω → E'} (hU' : StronglyAdapted 𝓕 U')
    (hU'_cadlag : ∀ ω, IsCadlag (U' · ω)) {C' : ℝ} (hU'_le : ∀ t ω, ‖U' t ω‖ ≤ C') (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (V ●[B; 𝓕, P] X) (leftLimProcess U' ●[B'; 𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω))
            (B' (leftLimProcess U' s ω)))) (semimartTraceQuadVariation X 𝓕 P · ω) t := by
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : E × E' → BilinFormSpace F, Φ = fun p ↦ BilinFormSpace.of F
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := ⟨_, rfl⟩
  have hΦ : Continuous Φ := by
    rw [hΦ_def]
    exact continuous_bilinearComp_innerSL
  have hΦ_le {v : E} {v' : E'} {c c' : ℝ} (hv : ‖v‖ ≤ c) (hv' : ‖v'‖ ≤ c') :
      ‖Φ (v, v')‖ ≤ ‖B‖ * |c| * (‖B'‖ * |c'|) := by
    rw [hΦ_def]
    exact norm_bilinFormSpace_of_bilinearComp_le_of_le hv hv'
  have hΦ_add (v₁ v₂ : E) (v' : E') : Φ (v₁ + v₂, v') = Φ (v₁, v') + Φ (v₂, v') := by
    rw [hΦ_def]
    exact bilinFormSpace_of_bilinearComp_add_left v₁ v₂ v'
  have hU'l := hU'.isStronglyPredictable_leftLimProcess_of_isCadlag hU'_cadlag
  have hU'l_le (s : ι) (ω : Ω) : ‖leftLimProcess U' s ω‖ ≤ C' :=
    (hU'_cadlag ω).norm_sub_jump_le (t := s) (fun u _ ↦ hU'_le u ω) le_rfl
  have h_meas {U : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U) (ω : Ω) :
      StronglyMeasurable fun s ↦ Φ (U s ω, leftLimProcess U' s ω) :=
    hΦ.comp_stronglyMeasurable
      ((hU.stronglyMeasurable_apply_right ω).prodMk (hU'l.stronglyMeasurable_apply_right ω))
  have key := hX.semimartCovariation_ae_eq_of_norm_le (B := B)
    (J := leftLimProcess U' ●[B'; 𝓕, P] X) isSemimartingale_semimartIntegral t
    (fun V ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
      (fun s ↦ Φ (V s ω, leftLimProcess U' s ω)) (semimartTraceQuadVariation X 𝓕 P · ω) t)
    (fun U hU hU_cadlag C hC ↦ by
      have h := hX.ae_semimartCovariation_leftLimProcess_of_norm_le (B := B) (B' := B') hU
        hU_cadlag hC hU' hU'_cadlag hU'_le t
      subst hΦ_def
      exact h)
    (fun V₁ V₂ h ↦ by
      ext ω
      exact stieltjesIntegral_congr fun s hs ↦ by simp only [h s hs.1 ω])
    (fun V₁ V₂ h₁ h₂ C₁ C₂ hC₁ hC₂ ↦ by
      filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, hbv⟩
      simp only [Pi.add_apply, hΦ_add]
      exact stieltjesIntegral_add
        (integrable_stieltjesMeasureIic_of_norm_le hbv hrc (h_meas h₁ ω)
          fun s _ ↦ hΦ_le (hC₁ s ω) (hU'l_le s ω))
        (integrable_stieltjesMeasureIic_of_norm_le hbv hrc (h_meas h₂ ω)
          fun s _ ↦ hΦ_le (hC₂ s ω) (hU'l_le s ω)))
    (fun V W C hV hC h_lim ↦ by
      filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, hbv⟩
      exact tendsto_stieltjesIntegral_of_norm_le hbv hrc (fun n ↦ h_meas (hV n) ω)
        (fun n s _ ↦ hΦ_le (hC n s ω) (hU'l_le s ω))
        fun s _ ↦ (hΦ.tendsto _).comp ((h_lim s ω).prodMk_nhds tendsto_const_nhds))
    hV hV_le
  subst hΦ_def
  exact key

/-- **The covariation of two integrals** (bounded case): for bounded predictable processes `V`
and `V'`, `[V ● X, V' ● X]_t = ∫_{(⊥, t]} ⟨β(V, V'), d[[X]]⟩`, where `β(v, v')` is the bilinear
form `(x, y) ↦ ⟪B v x, B' v' y⟫`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (hV_le : ∀ t ω, ‖V t ω‖ ≤ C) {V' : ι → Ω → E'} (hV' : IsStronglyPredictable 𝓕 V') {C' : ℝ}
    (hV'_le : ∀ t ω, ‖V' t ω‖ ≤ C') (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω)) (B' (V' s ω))))
          (semimartTraceQuadVariation X 𝓕 P · ω) t := by
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : E × E' → BilinFormSpace F, Φ = fun p ↦ BilinFormSpace.of F
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := ⟨_, rfl⟩
  have hΦ : Continuous Φ := by
    rw [hΦ_def]
    exact continuous_bilinearComp_innerSL
  have hΦ_le {v : E} {v' : E'} {c c' : ℝ} (hv : ‖v‖ ≤ c) (hv' : ‖v'‖ ≤ c') :
      ‖Φ (v, v')‖ ≤ ‖B‖ * |c| * (‖B'‖ * |c'|) := by
    rw [hΦ_def]
    exact norm_bilinFormSpace_of_bilinearComp_le_of_le hv hv'
  have hΦ_add (v : E) (v₁ v₂ : E') : Φ (v, v₁ + v₂) = Φ (v, v₁) + Φ (v, v₂) := by
    rw [hΦ_def]
    exact bilinFormSpace_of_bilinearComp_add_right v v₁ v₂
  have h_meas {U : ι → Ω → E'} (hU : IsStronglyPredictable 𝓕 U) (ω : Ω) :
      StronglyMeasurable fun s ↦ Φ (V s ω, U s ω) :=
    hΦ.comp_stronglyMeasurable
      ((hV.stronglyMeasurable_apply_right ω).prodMk (hU.stronglyMeasurable_apply_right ω))
  have key := hX.semimartCovariation_ae_eq_of_norm_le (B := B')
    (J := V ●[B; 𝓕, P] X) isSemimartingale_semimartIntegral t
    (fun V' ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
      (fun s ↦ Φ (V s ω, V' s ω)) (semimartTraceQuadVariation X 𝓕 P · ω) t)
    (fun U' hU' hU'_cadlag C' hC' ↦ by
      have h := hX.ae_semimartCovariation_semimartIntegral_leftLimProcess_of_norm_le (B := B)
        (B' := B') hV hV_le hU' hU'_cadlag hC' t
      rw [semimartCovariation_comm]
      subst hΦ_def
      exact h)
    (fun V₁ V₂ h ↦ by
      ext ω
      exact stieltjesIntegral_congr fun s hs ↦ by simp only [h s hs.1 ω])
    (fun V₁ V₂ h₁ h₂ C₁ C₂ hC₁ hC₂ ↦ by
      filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, hbv⟩
      simp only [Pi.add_apply, hΦ_add]
      exact stieltjesIntegral_add
        (integrable_stieltjesMeasureIic_of_norm_le hbv hrc (h_meas h₁ ω)
          fun s _ ↦ hΦ_le (hV_le s ω) (hC₁ s ω))
        (integrable_stieltjesMeasureIic_of_norm_le hbv hrc (h_meas h₂ ω)
          fun s _ ↦ hΦ_le (hV_le s ω) (hC₂ s ω)))
    (fun V' W C' hV' hC' h_lim ↦ by
      filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, hbv⟩
      exact tendsto_stieltjesIntegral_of_norm_le hbv hrc (fun n ↦ h_meas (hV' n) ω)
        (fun n s _ ↦ hΦ_le (hV_le s ω) (hC' n s ω))
        fun s _ ↦ (hΦ.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (h_lim s ω)))
    hV' hV'_le
  rw [semimartCovariation_comm]
  subst hΦ_def
  exact key

/-- **The covariation of two integrals**: for predictable processes `V` and `V'` whose paths are
bounded on the intervals `Iic t` (locally bounded predictable processes),
`[V ● X, V' ● X]_t = ∫_{(⊥, t]} ⟨β(V, V'), d[[X]]⟩` almost surely, where `β(v, v')` is the
bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F` and `[[X]]` is the tensor quadratic variation of
`X`. The bounded case extends by truncation. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral
    (hX : IsSemimartingale X 𝓕 P) {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) {V' : ι → Ω → E'}
    (hV' : IsStronglyPredictable 𝓕 V') (hV'_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V' s ω‖) '' Iic t))
    (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω)) (B' (V' s ω))))
          (semimartTraceQuadVariation X 𝓕 P · ω) t := by
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : E × E' → BilinFormSpace F, Φ = fun p ↦ BilinFormSpace.of F
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := ⟨_, rfl⟩
  have hΦ : Continuous Φ := by
    rw [hΦ_def]
    exact continuous_bilinearComp_innerSL
  have hΦ_le {v : E} {v' : E'} {c c' : ℝ} (hv : ‖v‖ ≤ c) (hv' : ‖v'‖ ≤ c') :
      ‖Φ (v, v')‖ ≤ ‖B‖ * |c| * (‖B'‖ * |c'|) := by
    rw [hΦ_def]
    exact norm_bilinFormSpace_of_bilinearComp_le_of_le hv hv'
  -- the truncations of `V` and `V'`
  have hT_pred (n : ℕ) := hV.ite_norm_le n
  have hT_bdd (ω : Ω) (t : ι) : ∃ K, ∀ n : ℕ, ∀ s ≤ t,
      ‖if ‖V s ω‖ ≤ n then V s ω else 0‖ ≤ K := by
    obtain ⟨K, hK⟩ := hV_bdd ω t
    exact ⟨K, fun n s hs ↦ norm_ite_norm_le_self.trans (hK ⟨s, hs, rfl⟩)⟩
  have hT_lim (s : ι) (ω : Ω) :
      Tendsto (fun n : ℕ ↦ if ‖V s ω‖ ≤ n then V s ω else 0) atTop (𝓝 (V s ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V s ω‖⌉₊] with n hn
    simp [(Nat.le_ceil _).trans (Nat.cast_le.2 hn)]
  have hT'_pred (n : ℕ) := hV'.ite_norm_le n
  have hT'_bdd (ω : Ω) (t : ι) : ∃ K, ∀ n : ℕ, ∀ s ≤ t,
      ‖if ‖V' s ω‖ ≤ n then V' s ω else 0‖ ≤ K := by
    obtain ⟨K, hK⟩ := hV'_bdd ω t
    exact ⟨K, fun n s hs ↦ norm_ite_norm_le_self.trans (hK ⟨s, hs, rfl⟩)⟩
  have hT'_lim (s : ι) (ω : Ω) :
      Tendsto (fun n : ℕ ↦ if ‖V' s ω‖ ≤ n then V' s ω else 0) atTop (𝓝 (V' s ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V' s ω‖⌉₊] with n hn
    simp [(Nat.le_ceil _).trans (Nat.cast_le.2 hn)]
  -- the case of a bounded `V''`
  have h_bdd {V'' : ι → Ω → E'} (hV'' : IsStronglyPredictable 𝓕 V'') {C'' : ℝ}
      (hC'' : ∀ s ω, ‖V'' s ω‖ ≤ C'') :
      semimartCovariation (V ●[B; 𝓕, P] X) (V'' ●[B'; 𝓕, P] X) 𝓕 P t =ᵐ[P] fun ω ↦
        stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Φ (V s ω, V'' s ω))
          (semimartTraceQuadVariation X 𝓕 P · ω) t := by
    refine hX.semimartCovariation_semimartIntegral_ae_eq_of_tendsto hT_pred hT_bdd hT_lim
      isSemimartingale_semimartIntegral t
      (R := fun n ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
        (fun s ↦ Φ (if ‖V s ω‖ ≤ n then V s ω else 0, V'' s ω))
        (semimartTraceQuadVariation X 𝓕 P · ω) t) (fun n ↦ ?_) ?_
    · have h := hX.ae_semimartCovariation_semimartIntegral_of_norm_le (B := B) (B' := B')
        (hT_pred n) (fun s ω ↦ norm_ite_norm_le_le (Nat.cast_nonneg _)) hV'' hC'' t
      subst hΦ_def
      exact h
    · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, hbv⟩
      obtain ⟨K, hK⟩ := hT_bdd ω t
      exact tendsto_stieltjesIntegral_of_norm_le hbv hrc
        (fun n ↦ hΦ.comp_stronglyMeasurable
          (((hT_pred n).stronglyMeasurable_apply_right ω).prodMk
            (hV''.stronglyMeasurable_apply_right ω)))
        (fun n s hs ↦ hΦ_le (hK n s hs.2) (hC'' s ω))
        fun s _ ↦ (hΦ.tendsto _).comp ((hT_lim s ω).prodMk_nhds tendsto_const_nhds)
  -- the general case
  have key : semimartCovariation (V' ●[B'; 𝓕, P] X) (V ●[B; 𝓕, P] X) 𝓕 P t =ᵐ[P] fun ω ↦
      stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Φ (V s ω, V' s ω))
        (semimartTraceQuadVariation X 𝓕 P · ω) t := by
    refine hX.semimartCovariation_semimartIntegral_ae_eq_of_tendsto (B := B') hT'_pred hT'_bdd
      hT'_lim isSemimartingale_semimartIntegral t
      (R := fun n ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
        (fun s ↦ Φ (V s ω, if ‖V' s ω‖ ≤ n then V' s ω else 0))
        (semimartTraceQuadVariation X 𝓕 P · ω) t) (fun n ↦ ?_) ?_
    · rw [semimartCovariation_comm]
      exact h_bdd (hT'_pred n) fun s ω ↦ norm_ite_norm_le_le (Nat.cast_nonneg _)
    · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, hbv⟩
      obtain ⟨K, hK⟩ := hV_bdd ω t
      obtain ⟨K', hK'⟩ := hT'_bdd ω t
      exact tendsto_stieltjesIntegral_of_norm_le hbv hrc
        (fun n ↦ hΦ.comp_stronglyMeasurable
          ((hV.stronglyMeasurable_apply_right ω).prodMk
            ((hT'_pred n).stronglyMeasurable_apply_right ω)))
        (fun n s hs ↦ hΦ_le (hK ⟨s, hs.2, rfl⟩) (hK' n s hs.2))
        fun s _ ↦ (hΦ.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hT'_lim s ω))
  rw [semimartCovariation_comm]
  subst hΦ_def
  exact key

/-- **The covariation of two integrals**, up to indistinguishability: for locally bounded
predictable processes `V` and `V'`, `[V ● X, V' ● X] = ∫ ⟨β(V, V'), d[[X]]⟩`, where `β(v, v')` is
the bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F` and `[[X]]` is the tensor quadratic variation
of `X`. -/
theorem IsSemimartingale.semimartCovariation_semimartIntegral_indistinguishable
    (hX : IsSemimartingale X 𝓕 P) {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) {V' : ι → Ω → E'}
    (hV' : IsStronglyPredictable 𝓕 V')
    (hV'_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V' s ω‖) '' Iic t)) :
    semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P ≡ᵐ[P] fun t ω ↦
      stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω)) (B' (V' s ω))))
          (semimartTraceQuadVariation X 𝓕 P · ω) t := by
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : E × E' → BilinFormSpace F, Φ = fun p ↦ BilinFormSpace.of F
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := ⟨_, rfl⟩
  have hΦ : Continuous Φ := by
    rw [hΦ_def]
    exact continuous_bilinearComp_innerSL
  have hΦ_le {v : E} {v' : E'} {c c' : ℝ} (hv : ‖v‖ ≤ c) (hv' : ‖v'‖ ≤ c') :
      ‖Φ (v, v')‖ ≤ ‖B‖ * |c| * (‖B'‖ * |c'|) := by
    rw [hΦ_def]
    exact norm_bilinFormSpace_of_bilinearComp_le_of_le hv hv'
  have key : semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P ≡ᵐ[P] fun t ω ↦
      stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Φ (V s ω, V' s ω))
        (semimartTraceQuadVariation X 𝓕 P · ω) t := by
    refine indistinguishable_of_modification' ?_ ?_ fun t ↦ ?_
    · filter_upwards [(isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕)
        (P := P)).ae_locallyBoundedVariationOn_semimartCovariation
        (isSemimartingale_semimartIntegral (B := B') (V := V') (X := X) (𝓕 := 𝓕) (P := P))]
        with ω h using h.1
    · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, hbv⟩
      refine isRightContinuous_stieltjesIntegral hbv hrc fun t ↦ ?_
      obtain ⟨K, hK⟩ := hV_bdd ω t
      obtain ⟨K', hK'⟩ := hV'_bdd ω t
      exact integrable_stieltjesMeasureIic_of_norm_le hbv hrc (hΦ.comp_stronglyMeasurable
        ((hV.stronglyMeasurable_apply_right ω).prodMk (hV'.stronglyMeasurable_apply_right ω)))
        fun s hs ↦ hΦ_le (hK ⟨s, hs.2, rfl⟩) (hK' ⟨s, hs.2, rfl⟩)
    · have h := hX.ae_semimartCovariation_semimartIntegral (B := B) (B' := B') hV hV_bdd hV'
        hV'_bdd t
      subst hΦ_def
      exact h
  subst hΦ_def
  exact key

/-- **The quadratic variation of an integral**: for a locally bounded predictable process `V`,
`[V ● X] = ∫ ⟨β(V, V), d[[X]]⟩` up to indistinguishability, where `β(v, v)` is the bilinear form
`(x, y) ↦ ⟪B v x, B v y⟫` on `F` and `[[X]]` is the tensor quadratic variation of `X`. -/
theorem IsSemimartingale.semimartQuadVariation_semimartIntegral_indistinguishable
    (hX : IsSemimartingale X 𝓕 P) {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    semimartQuadVariation (V ●[B; 𝓕, P] X) 𝓕 P ≡ᵐ[P] fun t ω ↦
      stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace.of F
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω)) (B (V s ω))))
          (semimartTraceQuadVariation X 𝓕 P · ω) t := by
  rw [← semimartCovariation_self]
  exact hX.semimartCovariation_semimartIntegral_indistinguishable hV hV_bdd hV hV_bdd

end BracketGeneral


section BracketReal

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X Y : ι → Ω → F}

/-- The covariation of the integral of a left-continuous real process with a semimartingale: for a
bounded adapted real process `U` with càdlàg paths, `[U₋ ● X, Y]_t = ∫_{(⊥, t]} U₋ d[X, Y]`. -/
theorem IsSemimartingale.ae_semimartCovariation_leftLimProcess_left_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {U : ι → Ω → ℝ}
    (hU : StronglyAdapted 𝓕 U) (hU_cadlag : ∀ ω, IsCadlag (U · ω)) {C : ℝ}
    (hU_le : ∀ t ω, ‖U t ω‖ ≤ C) (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (leftLimProcess U ●[𝓕, P] X) Y 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (leftLimProcess U · ω)
          (semimartCovariation X Y 𝓕 P · ω) t := by
  have hI := isSemimartingale_semimartIntegral
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (V := leftLimProcess U) (X := X)
    (𝓕 := 𝓕) (P := P)
  have hUl := hU.isStronglyPredictable_leftLimProcess_of_isCadlag hU_cadlag
  have hUl_le (s : ι) (ω : Ω) : ‖leftLimProcess U s ω‖ ≤ C :=
    (hU_cadlag ω).norm_sub_jump_le (t := s) (fun u _ ↦ hU_le u ω) le_rfl
  have hI_eq := hX.semimartIntegral_eq_stochIntegral_of_bddAbove
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) hUl
    fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hUl_le s ω⟩
  have hm {Y' Z' : ι → Ω → F} (hY' : IsSemimartingale Y' 𝓕 P) (hZ' : IsSemimartingale Z' 𝓕 P)
      (n : ℕ) := aestronglyMeasurable_sum_inner_sub (P := P) (partitionIic n t)
    hY'.stronglyMeasurable hZ'.stronglyMeasurable
  have hUm (d : ι) : StronglyMeasurable (U d) := (hU d).mono (𝓕.le d)
  have hdX (n : ℕ) (d : ι) : StronglyMeasurable fun ω ↦
      U (leftStep (partitionIic n t) d) ω • (X d ω - X (leftStep (partitionIic n t) d) ω) :=
    (hUm _).smul ((hX.stronglyMeasurable d).sub (hX.stronglyMeasurable _))
  -- the Riemann errors vanish in quadratic mean
  have hR : TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
      ‖(leftLimProcess U ●[𝓕, P] X) d ω
        - (leftLimProcess U ●[𝓕, P] X) (leftStep (partitionIic n t) d) ω
        - U (leftStep (partitionIic n t) d) ω • (X d ω - X (leftStep (partitionIic n t) d) ω)‖
          ^ 2) atTop 0 := by
    refine (hX.tendstoInMeasure_sum_sq_riemann
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) hU hU_cadlag hU_le t).congr_left
      fun n ↦ ?_
    filter_upwards [hI_eq] with ω hω
    simp only [hω, ContinuousLinearMap.lsmul_apply]
  have hRm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ ∑ d ∈ partitionIic n t,
      ‖(leftLimProcess U ●[𝓕, P] X) d ω
        - (leftLimProcess U ●[𝓕, P] X) (leftStep (partitionIic n t) d) ω
        - U (leftStep (partitionIic n t) d) ω • (X d ω - X (leftStep (partitionIic n t) d) ω)‖
          ^ 2) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (((hI.stronglyMeasurable d).sub
      (hI.stronglyMeasurable _)).sub (hdX n d)).norm.pow 2).aestronglyMeasurable
  have hSm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ ∑ d ∈ partitionIic n t,
      inner ℝ (U (leftStep (partitionIic n t) d) ω • (X d ω - X (leftStep (partitionIic n t) d) ω))
        (Y d ω - Y (leftStep (partitionIic n t) d) ω)) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ (hdX n d).inner
      ((hY.stronglyMeasurable d).sub (hY.stronglyMeasurable _))).aestronglyMeasurable
  have hφ : Continuous fun p : ℝ × ℝ ↦ √p.1 * √p.2 := by fun_prop
  have hRY := hR.comp₂ (hY.tendstoInMeasure_sum_inner hY t) hRm (hm hY hY)
    (h := fun x y ↦ √x * √y) hφ
  have hD := tendstoInMeasure_zero_of_abs_le (hRY.congr_right (ae_of_all _ fun ω ↦ by simp))
    fun n ↦ ae_of_all _ fun ω ↦ (abs_sum_inner_sub_sum_inner_le (partitionIic n t)
      (a := fun d ↦ (leftLimProcess U ●[𝓕, P] X) d ω
        - (leftLimProcess U ●[𝓕, P] X) (leftStep (partitionIic n t) d) ω)
      (a' := fun d ↦ U (leftStep (partitionIic n t) d) ω
        • (X d ω - X (leftStep (partitionIic n t) d) ω))
      (c := fun d ↦ Y d ω - Y (leftStep (partitionIic n t) d) ω) fun d _ ↦ rfl).trans_eq
      (by simp only [real_inner_self_eq_norm_sq])
  have hT := (hI.tendstoInMeasure_sum_inner hY t).sub' hD (hm hI hY)
    fun n ↦ (hm hI hY n).sub (hSm n)
  simp only [sub_sub_cancel, Pi.zero_apply, sub_zero] at hT
  exact tendstoInMeasure_ae_unique hT ((hX.tendstoInMeasure_sum_mul_inner hY hU hU_cadlag
    t).congr_left fun n ↦ ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun d _ ↦
      (real_inner_smul_left _ _ _).symm)

/-- **The covariation of an integral with a semimartingale** (bounded case): for a bounded
predictable real process `V`, `[V ● X, Y]_t = ∫_{(⊥, t]} V d[X, Y]`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_left_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {V : ι → Ω → ℝ}
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hV_le : ∀ t ω, ‖V t ω‖ ≤ C) (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (V ●[𝓕, P] X) Y 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (V · ω)
          (semimartCovariation X Y 𝓕 P · ω) t :=
  hX.semimartCovariation_ae_eq_of_norm_le hY t
    (fun V ω ↦ stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (V · ω)
      (semimartCovariation X Y 𝓕 P · ω) t)
    (fun U hU hU_cadlag C hC ↦
      hX.ae_semimartCovariation_leftLimProcess_left_of_norm_le hY hU hU_cadlag hC t)
    (fun V₁ V₂ h ↦ by
      ext ω
      exact stieltjesIntegral_congr fun s hs ↦ h s hs.1 ω)
    (fun V₁ V₂ h₁ h₂ C₁ C₂ hC₁ hC₂ ↦ by
      filter_upwards [hX.ae_locallyBoundedVariationOn_semimartCovariation hY]
        with ω ⟨hrc, hbv⟩
      exact stieltjesIntegral_add
        (integrable_stieltjesMeasureIic_of_norm_le hbv hrc (h₁.stronglyMeasurable_apply_right ω)
          fun s _ ↦ hC₁ s ω)
        (integrable_stieltjesMeasureIic_of_norm_le hbv hrc (h₂.stronglyMeasurable_apply_right ω)
          fun s _ ↦ hC₂ s ω))
    (fun V W C hV hC h_lim ↦ by
      filter_upwards [hX.ae_locallyBoundedVariationOn_semimartCovariation hY]
        with ω ⟨hrc, hbv⟩
      exact tendsto_stieltjesIntegral_of_norm_le hbv hrc
        (fun n ↦ (hV n).stronglyMeasurable_apply_right ω) (fun n s _ ↦ hC n s ω)
        fun s _ ↦ h_lim s ω)
    hV hV_le

/-- **The covariation of an integral with a semimartingale**: for a locally bounded predictable
real process `V`, `[V ● X, Y] = ∫ V d[X, Y]` up to indistinguishability. -/
theorem IsSemimartingale.semimartCovariation_semimartIntegral_left_indistinguishable
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {V : ι → Ω → ℝ}
    (hV : IsStronglyPredictable 𝓕 V) (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    semimartCovariation (V ●[𝓕, P] X) Y 𝓕 P ≡ᵐ[P] fun t ω ↦
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (V · ω)
        (semimartCovariation X Y 𝓕 P · ω) t := by
  have hT_bdd (ω : Ω) (t : ι) : ∃ K, ∀ n : ℕ, ∀ s ≤ t,
      ‖if ‖V s ω‖ ≤ n then V s ω else 0‖ ≤ K := by
    obtain ⟨K, hK⟩ := hV_bdd ω t
    exact ⟨K, fun n s hs ↦ norm_ite_norm_le_self.trans (hK ⟨s, hs, rfl⟩)⟩
  have hT_lim (s : ι) (ω : Ω) :
      Tendsto (fun n : ℕ ↦ if ‖V s ω‖ ≤ n then V s ω else 0) atTop (𝓝 (V s ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V s ω‖⌉₊] with n hn
    simp only [(Nat.le_ceil _).trans (Nat.cast_le.2 hn), ↓reduceIte]
  refine indistinguishable_of_modification' ?_ ?_ fun t ↦ ?_
  · filter_upwards [(isSemimartingale_semimartIntegral
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (V := V) (X := X) (𝓕 := 𝓕)
      (P := P)).ae_locallyBoundedVariationOn_semimartCovariation hY] with ω h using h.1
  · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartCovariation hY]
      with ω ⟨hrc, hbv⟩
    refine isRightContinuous_stieltjesIntegral hbv hrc fun t ↦ ?_
    obtain ⟨K, hK⟩ := hV_bdd ω t
    exact integrable_stieltjesMeasureIic_of_norm_le hbv hrc (hV.stronglyMeasurable_apply_right ω)
      fun s hs ↦ hK ⟨s, hs.2, rfl⟩
  · refine hX.semimartCovariation_semimartIntegral_ae_eq_of_tendsto (fun n ↦ hV.ite_norm_le n)
      hT_bdd hT_lim hY t
      (R := fun n ω ↦ stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
        (fun s ↦ if ‖V s ω‖ ≤ n then V s ω else 0) (semimartCovariation X Y 𝓕 P · ω) t)
      (fun n ↦ hX.ae_semimartCovariation_semimartIntegral_left_of_norm_le hY (hV.ite_norm_le n)
        (fun s ω ↦ norm_ite_norm_le_le (Nat.cast_nonneg _)) t) ?_
    filter_upwards [hX.ae_locallyBoundedVariationOn_semimartCovariation hY]
      with ω ⟨hrc, hbv⟩
    obtain ⟨K, hK⟩ := hV_bdd ω t
    exact tendsto_stieltjesIntegral_of_norm_le hbv hrc
      (fun n ↦ (hV.ite_norm_le n).stronglyMeasurable_apply_right ω)
      (fun n s hs ↦ norm_ite_norm_le_self.trans (hK ⟨s, hs.2, rfl⟩)) fun s _ ↦ hT_lim s ω

end BracketReal

end ProbabilityTheory
