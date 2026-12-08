/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.StoppedProcess
public import BrownianMotion.GeneralTheory.Optional
public import BrownianMotion.Integral.Jump

/-! # Stopping the stochastic integral

Let `X` be a process with càdlàg paths, `A` a control process of `X`, `V` an `X`-integrable process
and `τ` a stopping time. We prove (Métivier, 24.3 and 24.4) that, up to indistinguishability,
`(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX) = ∫ B (V, dX^τ)`,
and that `A` is still a control process for the stopped process `X^τ`.

## Main statements

* `ProbabilityTheory.ae_stochIntegral_eq_zero_of_eq_zero`: if `V` vanishes on `[[⊥, τ]]`, its
  stochastic integral vanishes on `[[⊥, τ]]`.
* `ProbabilityTheory.ae_stoppedProcess_stochIntegral_of_eq_zero`: if `V` vanishes on `]]τ, ∞[[`,
  its stochastic integral is constant after `τ`.
* `ProbabilityTheory.ae_stoppedProcess_stochIntegral`: `(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX)`.
* `ProbabilityTheory.IsControlProcess.stoppedProcess`: a control process of `X` is a control
  process of `X^τ`.
* `ProbabilityTheory.ae_stochIntegral_stoppedProcess`: `∫ B (V, dX^τ) = (∫ B (V, dX))^τ`.

## Implementation notes

The control inequality only bounds the integrals on the open stochastic interval `[[⊥, σ[[`, so the
value of the integral at `τ` is obtained from its jump (`ae_jump_stochIntegral`). The constancy
after `τ` is first proved for deterministic times `s`, on events of `𝓕 s`, using the simple
processes `1_{(s, ∞) × F} W` (`ProbabilityTheory.SimpleProcess.restrictIoi`), and then extended to
`τ` through the times `s` of the countable dense set `denseSet ι`, by right-continuity.

The control process `A` of `X` is a control process of `X^τ` because the elementary integral
against `X^τ` of a simple process `W` is the stochastic integral of `1_{[[⊥, τ]]} W` against `X`.
The process `A^τ` is not a control process of `X^τ` in general: the supremum in the control
inequality for `X^τ` at a stopping time `σ` includes the value at `τ` when `τ < σ`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 24.3 and 24.4.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section Predictable

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  [TopologicalSpace E] [Zero E] {V : ι → Ω → E} {τ : Ω → WithTop ι}

/-- The process `1_{[[⊥, τ]]} V` is predictable if `V` is predictable and `τ` is a stopping
time. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.ite_le (hV : IsStronglyPredictable 𝓕 V)
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕 (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) :=
  StronglyMeasurable.ite hτ.measurableSet_predictable_setOf_le hV stronglyMeasurable_const

end Predictable

section Locality

/-! ### Locality of the stochastic integral -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {U V : ι → Ω → E}
  {τ : Ω → WithTop ι}

/-- If `V` vanishes on the stochastic interval `[[⊥, τ]]`, then its stochastic integral vanishes
on `[[⊥, τ]]`, almost surely. -/
theorem ae_stochIntegral_eq_zero_of_eq_zero [IsFiniteMeasure P]
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V)
    (hτ : IsStoppingTime 𝓕 τ) (hV0 : ∀ (t : ι) ω, (t : WithTop ι) ≤ τ ω → V t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ τ ω → stochIntegral B V X 𝓕 P t ω = 0 := by
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  -- the integral vanishes on `[[⊥, τ[[` by the control inequality
  have h_zero : controlNormSq P A τ V = 0 := by
    have h_inner (ω : Ω) : ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (A · ω)) = 0 := by
      have hJ : MeasurableSet {s : ι | ⊥ < s ∧ (s : WithTop ι) < τ ω} :=
        measurable_prodMk_right hτ.measurableSet_setOf_bot_lt_coe_lt
      rw [setLIntegral_congr_fun hJ (g := fun _ ↦ 0) fun s hs ↦ by simp [hV0 s ω hs.2.le]]
      simp
    simp [controlNormSq, h_inner]
  have h_le := lintegral_iSup_stochIntegral_le hX_rc hX hA hV hτ
  rw [h_zero, nonpos_iff_eq_zero] at h_le
  have h_meas : AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
      ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) P := by
    refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) ?_
      (fun t ↦ (stronglyMeasurable_stochIntegral hX t).eNorm.pow_const 2) hτ
    filter_upwards [ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, hV⟩] with ω hω
    exact hω.continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm)
  filter_upwards [(lintegral_eq_zero_iff' h_meas).1 h_le,
    ae_jump_stochIntegral hX_cadlag hX ⟨A, hA, hV⟩] with ω hω hj
  have h_lt (t : ι) (ht : (t : WithTop ι) < τ ω) : stochIntegral B V X 𝓕 P t ω = 0 := by
    have h := le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦
      ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) t ht
    rwa [hω, Pi.zero_apply, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at h
  intro t ht
  rcases ht.lt_or_eq with ht | ht
  · exact h_lt t ht
  · refine eq_zero_of_jump_eq_zero (g := (stochIntegral B V X 𝓕 P · ω))
      (fun s hs ↦ h_lt s ((WithTop.coe_lt_coe.2 hs).trans_le ht.le)) ?_ (by simp)
    rw [hj t, hV0 t ω ht.le, map_zero]
    rfl

/-- If `U` vanishes on `(s, ∞) × S` for an event `S ∈ 𝓕 s`, then on `S` the stochastic integral of
`U` is constant after `s`, almost surely. -/
lemma ae_stochIntegral_eq_min_of_eq_zero [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hU : IsControlIntegrable 𝓕 A U) (s : ι) {S : Set Ω}
    (hS : MeasurableSet[𝓕 s] S) (hU0 : ∀ t ω, ω ∈ S → s < t → U t ω = 0) :
    ∀ᵐ ω ∂P, ω ∈ S → ∀ t, stochIntegral B U X 𝓕 P t ω = stochIntegral B U X 𝓕 P (min t s) ω := by
  obtain ⟨W, h⟩ := exists_isApproxSeq hA hU
  have hI := h.ae_tendsto_stochIntegral hX_rc hX
  set I := stochIntegral B U X 𝓕 P
  have h_k (k : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < controlTime A U k ω →
      S.indicator (fun ω ↦ I t ω - I (min t s) ω) ω = (0 : ι → Ω → G) t ω := by
    refine ae_eq_of_tendsto_controlNormSq hX_rc hX hA (hU.isStoppingTime_controlTime hA k)
      (W := fun n ↦ (W n).restrictIoi s hS) (W' := fun _ ↦ 0)
      (Y := fun t ω ↦ S.indicator (fun ω ↦ I t ω - I (min t s) ω) ω) (Y' := 0) ?_ ?_ ?_
    · filter_upwards [hI] with ω hω t _
      simp_rw [SimpleProcess.integral_restrictIoi]
      by_cases hωS : ω ∈ S
      · simp only [indicator_of_mem hωS]
        exact (hω t).sub (hω (min t s))
      · simp only [indicator_of_notMem hωS]
        exact tendsto_const_nhds
    · refine ae_of_all _ fun ω t _ ↦ ?_
      simp only [SimpleProcess.integral_zero_left, Pi.zero_apply]
      exact tendsto_const_nhds
    · obtain ⟨C, hC, hWC⟩ := h.exists_controlNormSq_le k
      have h4 : Tendsto (fun n : ℕ ↦ C * (4 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
        rw [← mul_zero C]
        exact ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hC)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
        fun n ↦ (controlNormSq_mono_process fun t ω ↦ ?_).trans (hWC n)
      rw [SimpleProcess.coe_zero, Pi.zero_apply, Pi.zero_apply, sub_zero,
        SimpleProcess.restrictIoi_apply]
      split_ifs with h'
      · rw [hU0 t ω h'.1 h'.2, sub_zero]
      · simp
  filter_upwards [ae_all_iff.2 h_k] with ω hω hωS t
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous hU.lintegral_ne_top ω t
  have := hω k t hk
  rwa [indicator_of_mem hωS, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at this

/-- If `U` vanishes on the stochastic interval `]]τ, ∞[[`, then its stochastic integral is constant
after `τ`: it is equal to its stopped process at `τ`, almost surely. -/
theorem ae_stoppedProcess_stochIntegral_of_eq_zero [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hU : IsControlIntegrable 𝓕 A U)
    (hτ : IsStoppingTime 𝓕 τ) (hU0 : ∀ (t : ι) ω, τ ω < t → U t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t,
      stoppedProcess (stochIntegral B U X 𝓕 P) τ t ω = stochIntegral B U X 𝓕 P t ω := by
  set I := stochIntegral B U X 𝓕 P
  -- the integral is constant after the times `d ∈ denseSet ι` with `τ ≤ d`
  have h_d : ∀ᵐ ω ∂P, ∀ d ∈ denseSet ι, τ ω ≤ d → ∀ t, I t ω = I (min t d) ω := by
    rw [ae_ball_iff (denseSet_countable ι)]
    intro d _
    exact ae_stochIntegral_eq_min_of_eq_zero hX_rc hX hA hU d (hτ.measurableSet_le d)
      fun t ω hω hdt ↦ hU0 t ω (hω.trans_lt (WithTop.coe_lt_coe.2 hdt))
  filter_upwards [h_d, ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, hU⟩] with ω hω hrc t
  rcases le_or_gt (t : WithTop ι) (τ ω) with htτ | hτt
  · rw [stoppedProcess_eq_of_le htτ]
  obtain ⟨s, hs⟩ : ∃ s : ι, τ ω = s := ⟨(τ ω).untop hτt.ne_top, (WithTop.coe_untop _ _).symm⟩
  have hst : s < t := by
    rw [hs] at hτt
    exact WithTop.coe_lt_coe.1 hτt
  rw [stoppedProcess_of_eq_coe t hs, min_eq_right hst.le]
  have h_eq (d : ι) (hd : d ∈ denseSet ι) (hsd : s ≤ d) (hdt : d < t) : I d ω = I t ω := by
    rw [hω d hd (hs ▸ WithTop.coe_le_coe.2 hsd) t, min_eq_right hdt.le]
  by_cases hs_mem : s ∈ denseSet ι
  · exact h_eq s hs_mem le_rfl hst
  -- `s` is not isolated from the right: use the right-continuity of the integral at `s`
  have h_ne : (𝓝[>] s).NeBot := by
    rcases eq_or_neBot (𝓝[>] s) with h | h
    · exact absurd (mem_denseSet_of_nhdsGT_eq_bot h) hs_mem
    · exact h
  have h_cl : s ∈ closure (denseSet ι ∩ Ioo s t) := by
    rw [mem_closure_iff]
    intro o ho hso
    have hW : o ∩ Ioo s t ∈ 𝓝[>] s :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hso)) (Ioo_mem_nhdsGT hst)
    obtain ⟨d, hd_mem, hdo, hd⟩ :=
      (denseSet_dense ι).exists_mem_open (ho.inter isOpen_Ioo) (Filter.nonempty_of_mem hW)
    exact ⟨d, hdo, hd_mem, hd⟩
  have h_img := ((hrc s).mono fun d (hd : d ∈ denseSet ι ∩ Ioo s t) ↦ hd.2.1).mem_closure_image
    h_cl
  have h_sub : (I · ω) '' (denseSet ι ∩ Ioo s t) ⊆ {I t ω} := by
    rintro _ ⟨d, ⟨hd, hsd, hdt⟩, rfl⟩
    exact h_eq d hd hsd.le hdt
  have := closure_mono h_sub h_img
  rwa [closure_singleton, mem_singleton_iff] at this

end Locality

section Stopping

/-! ### Stopping the stochastic integral -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}
  {τ : Ω → WithTop ι}

omit [NormedSpace ℝ E]
  [CompleteSpace G] in
/-- The process `1_{[[⊥, τ]]} V` is integrable with respect to `A` if `V` is. -/
lemma IsControlIntegrable.ite_le (hV : IsControlIntegrable 𝓕 A V) (hτ : IsStoppingTime 𝓕 τ) :
    IsControlIntegrable 𝓕 A (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) :=
  hV.norm.of_norm_le (hV.isStronglyPredictable.ite_le hτ) fun t ω ↦ by split_ifs <;> simp

/-- **Stopping the stochastic integral** (Métivier, 24.3): for a stopping time `τ`,
`(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX)`, up to indistinguishability. -/
theorem ae_stoppedProcess_stochIntegral [IsFiniteMeasure P]
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V)
    (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess (stochIntegral B V X 𝓕 P) τ t ω =
      stochIntegral B (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) X 𝓕 P t ω := by
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  set U : ι → Ω → E := fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0 with hU_def
  have hU : IsControlIntegrable 𝓕 A U := hV.ite_le hτ
  -- `V - U` vanishes on `[[⊥, τ]]` and `U` vanishes on `]]τ, ∞[[`
  have h1 := ae_stochIntegral_eq_zero_of_eq_zero hX_cadlag hX hA (hV.sub hU) hτ
    fun t ω ht ↦ by simp [hU_def, ht]
  have h2 := ae_stoppedProcess_stochIntegral_of_eq_zero hX_rc hX hA hU hτ
    fun t ω ht ↦ by simp [hU_def, not_le.2 ht]
  filter_upwards [h1, h2, stochIntegral_sub hX_rc hX hA hV hU] with ω h1 h2 hsub t
  rw [← h2 t]
  have h_le (s : ι) (hs : (s : WithTop ι) ≤ τ ω) :
      stochIntegral B V X 𝓕 P s ω = stochIntegral B U X 𝓕 P s ω := by
    have := h1 s hs
    rwa [hsub s, sub_eq_zero] at this
  rcases le_or_gt (t : WithTop ι) (τ ω) with htτ | hτt
  · rw [stoppedProcess_eq_of_le htτ, stoppedProcess_eq_of_le htτ, h_le t htτ]
  · obtain ⟨s, hs⟩ : ∃ s : ι, τ ω = s := ⟨(τ ω).untop hτt.ne_top, (WithTop.coe_untop _ _).symm⟩
    rw [stoppedProcess_of_eq_coe t hs, stoppedProcess_of_eq_coe t hs]
    exact h_le _ (by rw [hs]; exact WithTop.coe_le_coe.2 (min_le_right t s))

/-- A control process of `X` is a control process of the stopped process `X^τ`. -/
theorem IsControlProcess.stoppedProcess [IsFiniteMeasure P]
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsControlProcess B (MeasureTheory.stoppedProcess X τ) A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le W σ hσ := by
    have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
    set U : ι → Ω → E := fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then W t ω else 0 with hU_def
    have hU : IsControlIntegrable 𝓕 A U := W.isControlIntegrable.ite_le hτ
    have h_eq : ∀ᵐ ω ∂P, ∀ t, (W ●[B] MeasureTheory.stoppedProcess X τ) t ω =
        stochIntegral B U X 𝓕 P t ω := by
      filter_upwards [ae_stoppedProcess_stochIntegral hX_cadlag hX hA W.isControlIntegrable hτ,
        stochIntegral_simpleProcess hX_rc hX hA W] with ω h1 h2 t
      rw [← SimpleProcess.stoppedProcess_integral, ← h1 t]
      simp only [MeasureTheory.stoppedProcess, h2]
    calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < σ ω),
          ‖(W ●[B] MeasureTheory.stoppedProcess X τ) t ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < σ ω), ‖stochIntegral B U X 𝓕 P t ω‖ₑ ^ 2 ∂P :=
          lintegral_congr_ae (by filter_upwards [h_eq] with ω hω; simp_rw [hω])
      _ ≤ controlNormSq P A σ U := lintegral_iSup_stochIntegral_le hX_rc hX hA hU hσ
      _ ≤ controlNormSq P A σ W :=
          controlNormSq_mono_process fun t ω ↦ by simp only [hU_def]; split_ifs <;> simp

/-- **Integral against a stopped process** (Métivier, 24.3): an `X`-integrable process `V` is
`X^τ`-integrable and `∫ B (V, dX^τ) = (∫ B (V, dX))^τ`, up to indistinguishability. -/
theorem ae_stochIntegral_stoppedProcess [IsFiniteMeasure P]
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX_adapted : StronglyAdapted 𝓕 X)
    (hV : IsStochIntegrable B V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsStochIntegrable B V (stoppedProcess X τ) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (stoppedProcess X τ) 𝓕 P t ω =
        stoppedProcess (stochIntegral B V X 𝓕 P) τ t ω := by
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  have hX : ∀ t, StronglyMeasurable (X t) := fun t ↦ (hX_adapted t).mono (𝓕.le t)
  obtain ⟨A, hA, hV⟩ := hV
  have hA' := hA.stoppedProcess hX_cadlag hX hτ
  refine ⟨⟨A, hA', hV⟩, ?_⟩
  obtain ⟨W, h⟩ := exists_isApproxSeq hA hV
  have h' : IsApproxSeq B (stoppedProcess X τ) A V W P := { h with isControlProcess := hA' }
  have hXτ_rc : ∀ ω, IsRightContinuous (stoppedProcess X τ · ω) :=
    fun ω ↦ (hX_rc ω).stoppedProcess τ
  have hXτ : ∀ t, StronglyMeasurable (stoppedProcess X τ t) :=
    (hX_adapted.isStronglyProgressive_of_rightContinuous hX_rc).stronglyMeasurable_stoppedProcess
      hτ
  filter_upwards [h.ae_tendsto_stochIntegral hX_rc hX, h'.ae_tendsto_stochIntegral hXτ_rc hXτ]
    with ω h1 h2 t
  refine tendsto_nhds_unique (h2 t) ?_
  simp_rw [← SimpleProcess.stoppedProcess_integral]
  exact h1 _

end Stopping

end ProbabilityTheory

section Examples

open ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {V : ℕ → Ω → E} {τ : Ω → ℕ∞}
    (hX_adapted : StronglyAdapted 𝓕 X) (hV : IsStochIntegrable B V X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (stoppedProcess X τ) 𝓕 P t ω =
      stoppedProcess (stochIntegral B V X 𝓕 P) τ t ω :=
  (ae_stochIntegral_stoppedProcess (fun _ ↦ continuous_of_discreteTopology.isCadlag) hX_adapted
    hV hτ).2

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E}
    {τ : Ω → WithTop ℝ≥0} (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ t, stoppedProcess (stochIntegral B V X 𝓕 P) τ t ω =
      stochIntegral B (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then V t ω else 0) X 𝓕 P t ω :=
  ae_stoppedProcess_stochIntegral hX_cadlag hX hA hV hτ

end Examples
