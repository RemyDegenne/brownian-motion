/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Semimartingale.Quasimartingale
public import BrownianMotion.Semimartingale.Special
public import BrownianMotion.Semimartingale.Stability
public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification

/-!
# Càdlàg quasimartingales are semimartingales

The right limits of a submartingale along the countable dense set `regularityTimes ι` form a
submartingale (`Submartingale.submartingale_rightContModifReal`), even when the expectation is not
right-continuous, so that the right limits are not a modification. Applied to the two
supermartingales of Rao's decomposition (`IsRealQuasimartingale.exists_supermartingale_sub`), this
regularizes the decomposition: a càdlàg quasimartingale stopped at a time `T` is indistinguishable
from the difference of two càdlàg submartingales, hence a semimartingale, and so is the
quasimartingale itself, by localization.

## Main statements

* `Submartingale.submartingale_rightContModifReal`, `Submartingale.submartingale_cadlagModifReal`:
  the right limits of a submartingale form a submartingale.
* `indistinguishable_rightContModifReal_sub`: a right-continuous process which agrees with
  `S₁ - S₂` at the times of `regularityTimes ι` is indistinguishable from the difference of the
  right limits of `S₁` and `S₂`.
* `IsRealQuasimartingale.isSemimartingale`: a càdlàg real quasimartingale is a semimartingale.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §2.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §9–10 and 23.11.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

section RightLimit

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ}

-- TODO: move this section to `StochasticIntegral/Quasimartingale/CadlagModification.lean`

/-- The right limit of a submartingale at any time is integrable. -/
lemma _root_.MeasureTheory.Submartingale.integrable_rightContModifReal (hX : Submartingale X 𝓕 μ)
    (t : ι) :
    Integrable (rightContModifReal X t) μ := by
  have hXq := hX.isRealQuasimartingale
  rcases (𝓝[>] t).eq_or_neBot with ht | ht
  · exact (hX.integrable t).congr (rightContModifReal_ae_eq_of_nhdsGT_eq_bot hXq ht).symm
  obtain ⟨u, htu⟩ := not_isMax_iff.1 (not_isMax_of_nhdsGT_neBot (a := t))
  obtain ⟨w, htw, hwu, -, h_tendsto⟩ := exists_seq_tendsto_rightContModifReal hXq htu
  refine memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ?_)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (hX.integrable (w n)).aestronglyMeasurable) _
    (measurable_rightContModifReal hXq t).aestronglyMeasurable h_tendsto).trans_lt ?_
  have h_le n : eLpNorm (X (w n)) 1 μ
      ≤ ENNReal.ofReal (2 * ∫ ω, X u ω ⊔ 0 ∂μ - ∫ ω, X t ω ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hX.integrable _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hX.integrable _)]
    exact ENNReal.ofReal_le_ofReal (hX.integral_abs_le (htw n).le (hwu n))
  refine (liminf_le_liminf (.of_forall h_le)).trans_lt ?_
  simp

/-- For a submartingale `X` and times `t ≤ u`, with `t < u` unless `t` is isolated on the right,
there are times `w n ∈ [t, u]` along which the integrals of the truncations `X ⊔ c` over any set
converge to those of the right limit of `X` at `t`. -/
lemma _root_.MeasureTheory.Submartingale.exists_seq_tendsto_setIntegral_sup_rightContModifReal
    (hX : Submartingale X 𝓕 μ) {t u : ι} (htu : t ≤ u) (h : t = u → 𝓝[>] t = ⊥) :
    ∃ w : ℕ → ι, (∀ n, t ≤ w n ∧ w n ≤ u) ∧ ∀ (c : ℝ) (A : Set Ω),
      Tendsto (fun n ↦ ∫ ω in A, X (w n) ω ⊔ c ∂μ) atTop
        (𝓝 (∫ ω in A, rightContModifReal X t ω ⊔ c ∂μ)) := by
  have hXq := hX.isRealQuasimartingale
  rcases (𝓝[>] t).eq_or_neBot with ht | ht
  · refine ⟨fun _ ↦ t, fun _ ↦ ⟨le_rfl, htu⟩, fun c A ↦ ?_⟩
    have h_eq : ∫ ω in A, rightContModifReal X t ω ⊔ c ∂μ = ∫ ω in A, X t ω ⊔ c ∂μ := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [rightContModifReal_ae_eq_of_nhdsGT_eq_bot hXq ht] with ω hω
      rw [hω]
    rw [h_eq]
    exact tendsto_const_nhds
  have htu' : t < u := lt_of_le_of_ne htu fun h' ↦ ht.ne (h h')
  obtain ⟨w, htw, hwu, -, h_tendsto⟩ := exists_seq_tendsto_rightContModifReal hXq htu'
  refine ⟨w, fun n ↦ ⟨(htw n).le, hwu n⟩, fun c A ↦ ?_⟩
  have hZ : Submartingale (fun s ω ↦ X s ω ⊔ c) 𝓕 μ :=
    hX.sup (martingale_const 𝓕 μ c).submartingale
  have hZ_UI : UniformIntegrable (fun n ω ↦ X (w n) ω ⊔ c) 1 μ :=
    uniformIntegrable_of_le_condExp (fun n ↦ 𝓕.le (w n)) (hZ.integrable u)
      (fun n ↦ (hZ.integrable (w n)).aestronglyMeasurable)
      (fun n ↦ .of_forall fun ω ↦ le_sup_right) (fun n ↦ hZ.2.1 (w n) u (hwu n))
  refine hZ_UI.tendsto_setIntegral ?_ A
  filter_upwards [h_tendsto] with ω hω using hω.sup_nhds tendsto_const_nhds

/-- The right limits of a submartingale along `regularityTimes ι` form a submartingale, for a
right-continuous filtration. They need not be a modification of the submartingale. -/
theorem _root_.MeasureTheory.Submartingale.submartingale_rightContModifReal
    [𝓕.IsRightContinuous] (hX : Submartingale X 𝓕 μ) :
    Submartingale (rightContModifReal X) 𝓕 μ := by
  have hXq := hX.isRealQuasimartingale
  refine submartingale_of_setIntegral_le (stronglyAdapted_rightContModifReal hXq)
    hX.integrable_rightContModifReal fun s t hst A hA ↦ ?_
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  refine le_of_tendsto_of_tendsto'
    ((hX.integrable_rightContModifReal s).tendsto_setIntegral_sup_neg_natCast A)
    ((hX.integrable_rightContModifReal t).tendsto_setIntegral_sup_neg_natCast A) fun k ↦ ?_
  -- times `v m ∈ [s, t]` approximating `s`, and times `w n ≥ t` approximating `t`
  obtain ⟨v, hv, hv_lim⟩ := hX.exists_seq_tendsto_setIntegral_sup_rightContModifReal hst.le
    fun h ↦ absurd h hst.ne
  obtain ⟨w, hw, hw_lim⟩ : ∃ w : ℕ → ι, (∀ n, t ≤ w n) ∧ ∀ (c : ℝ) (A : Set Ω),
      Tendsto (fun n ↦ ∫ ω in A, X (w n) ω ⊔ c ∂μ) atTop
        (𝓝 (∫ ω in A, rightContModifReal X t ω ⊔ c ∂μ)) := by
    rcases (𝓝[>] t).eq_or_neBot with ht | ht
    · obtain ⟨w, hw, hw_lim⟩ :=
        hX.exists_seq_tendsto_setIntegral_sup_rightContModifReal le_rfl fun _ ↦ ht
      exact ⟨w, fun n ↦ (hw n).1, hw_lim⟩
    · obtain ⟨u, htu⟩ := not_isMax_iff.1 (not_isMax_of_nhdsGT_neBot (a := t))
      obtain ⟨w, hw, hw_lim⟩ :=
        hX.exists_seq_tendsto_setIntegral_sup_rightContModifReal htu.le fun h ↦ absurd h htu.ne
      exact ⟨w, fun n ↦ (hw n).1, hw_lim⟩
  have hZ : Submartingale (fun s ω ↦ X s ω ⊔ (-(k : ℝ))) 𝓕 μ :=
    hX.sup (martingale_const 𝓕 μ _).submartingale
  refine ge_of_tendsto' (hw_lim _ A) fun n ↦ le_of_tendsto' (hv_lim _ A) fun m ↦ ?_
  exact hZ.setIntegral_le ((hv m).2.trans (hw n)) (𝓕.mono (hv m).1 _ hA)

/-- The càdlàg modification of a submartingale along `regularityTimes ι` is a submartingale, for a
filtration satisfying the usual conditions. It need not be a modification of the submartingale. -/
theorem _root_.MeasureTheory.Submartingale.submartingale_cadlagModifReal [𝓕.IsRightContinuous]
    [𝓕.IsComplete μ] (hX : Submartingale X 𝓕 μ) :
    Submartingale (cadlagModifReal X) 𝓕 μ := by
  have hXq := hX.isRealQuasimartingale
  have h_eq := cadlagModifReal_ae_eq_rightContModifReal hXq
  have h_eq' (t : ι) : cadlagModifReal X t =ᵐ[μ] rightContModifReal X t := by
    filter_upwards [h_eq] with ω hω using hω t
  refine submartingale_of_setIntegral_le (stronglyAdapted_cadlagModifReal hXq)
    (fun t ↦ (hX.integrable_rightContModifReal t).congr (h_eq' t).symm) fun s t hst A hA ↦ ?_
  rw [integral_congr_ae (ae_restrict_of_ae (h_eq' s)),
    integral_congr_ae (ae_restrict_of_ae (h_eq' t))]
  exact hX.submartingale_rightContModifReal.setIntegral_le hst hA

/-- A right-continuous process which agrees almost surely with `S₁ - S₂` at the times of
`regularityTimes ι`, for real quasimartingales `S₁` and `S₂`, is indistinguishable from the
difference of their right limits along `regularityTimes ι`. -/
lemma indistinguishable_rightContModifReal_sub {S₁ S₂ : ι → Ω → ℝ}
    (h₁ : IsRealQuasimartingale 𝓕 S₁ μ) (h₂ : IsRealQuasimartingale 𝓕 S₂ μ)
    (hX : ∀ ω, IsRightContinuous (X · ω))
    (h : ∀ t ∈ regularityTimes ι, X t =ᵐ[μ] S₁ t - S₂ t) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = rightContModifReal S₁ t ω - rightContModifReal S₂ t ω := by
  have h_all : ∀ᵐ ω ∂μ, ∀ t ∈ regularityTimes ι, X t ω = S₁ t ω - S₂ t ω :=
    (ae_ball_iff countable_regularityTimes).2 h
  filter_upwards [h_all, h₁.ae_mem_regularitySetRight_regularityTimes,
    h₂.ae_mem_regularitySetRight_regularityTimes] with ω hω hω₁ hω₂ t
  simp only [rightContModifReal, rightContModifOf, hω₁ t, hω₂ t, ite_true]
  rcases (𝓝[Ioi t ∩ regularityTimes ι] t).eq_or_neBot with ht | ht
  · rw [rightLimWithin_eq_of_eq_bot _ ht, rightLimWithin_eq_of_eq_bot _ ht]
    -- `t` is isolated on the right, since `regularityTimes ι` is dense, so it is in that set
    have ht' : 𝓝[>] t = ⊥ := by
      by_contra h_ne
      have : (𝓝[>] t).NeBot := ⟨h_ne⟩
      have h_mem : t ∈ closure (Ioi t ∩ regularityTimes ι) :=
        closure_minimal (dense_regularityTimes.open_subset_closure_inter isOpen_Ioi)
          isClosed_closure (mem_closure_iff_nhdsWithin_neBot.2 this)
      exact (mem_closure_iff_nhdsWithin_neBot.1 h_mem).ne ht
    exact hω t (mem_regularityTimes_of_nhdsGT_eq_bot ht')
  · obtain ⟨l₁, hl₁⟩ := isRegularityFamily_regularitySet.right_limit_of_mem_regularitySetRight
      (hω₁ t) le_rfl
    obtain ⟨l₂, hl₂⟩ := isRegularityFamily_regularitySet.right_limit_of_mem_regularitySetRight
      (hω₂ t) le_rfl
    rw [inter_comm] at hl₁ hl₂
    rw [rightLimWithin_eq_of_tendsto hl₁, rightLimWithin_eq_of_tendsto hl₂]
    refine tendsto_nhds_unique ((hX ω t).tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
      ((hl₁.sub hl₂).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu using (hω u hu.2).symm

end RightLimit

section Quasimartingale

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- An adapted process with càdlàg paths which is indistinguishable from a semimartingale is a
semimartingale. -/
lemma IsSemimartingale.of_indistinguishable {X Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    IsSemimartingale X 𝓕 P := by
  obtain ⟨M, A, hMA⟩ := hY.exists_isSemimartingaleDecomposition
  refine .of_ae_eq hX hX_cadlag hMA.isLocalMartingale hMA.stronglyAdapted hMA.hasFiniteVariation ?_
  filter_upwards [h] with ω hω t
  rw [hω t, hω ⊥, hMA.eq_add t ω]

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → ℝ}

/-- A càdlàg real quasimartingale stopped at a time `T` is a semimartingale: by Rao's decomposition
it is indistinguishable from the difference of the càdlàg regularizations of two submartingales. -/
lemma IsRealQuasimartingale.isSemimartingale_min (hX : IsRealQuasimartingale 𝓕 X P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (T : ι) :
    IsSemimartingale (fun t ω ↦ X (min t T) ω) 𝓕 P := by
  obtain ⟨Y, Z, hY, hZ, -, -, hXYZ⟩ := hX.exists_supermartingale_sub T
  have hS₁ : Submartingale (-Z) 𝓕 P := hZ.neg
  have hS₂ : Submartingale (-Y) 𝓕 P := hY.neg
  have hsm : IsSemimartingale (cadlagModifReal (-Z) - cadlagModifReal (-Y)) 𝓕 P :=
    (hS₁.submartingale_cadlagModifReal.isSpecialSemimartingale
      fun ω ↦ isCadlag_cadlagModifReal ω).isSemimartingale.sub
    (hS₂.submartingale_cadlagModifReal.isSpecialSemimartingale
      fun ω ↦ isCadlag_cadlagModifReal ω).isSemimartingale
  have hXT_cadlag (ω : Ω) : IsCadlag (fun t ↦ X (min t T) ω) :=
    (hX_cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
      (continuous_id.min continuous_const)
  refine hsm.of_indistinguishable
    (fun t ↦ (hX.stronglyAdapted (min t T)).mono (𝓕.mono (min_le_left _ _))) hXT_cadlag ?_
  have h_eq (t : ι) : (fun ω ↦ X (min t T) ω) =ᵐ[P] (-Z) t - (-Y) t := by
    filter_upwards [hXYZ t] with ω hω
    simp only [Pi.sub_apply, Pi.neg_apply, hω]
    ring
  filter_upwards [indistinguishable_rightContModifReal_sub hS₁.isRealQuasimartingale
      hS₂.isRealQuasimartingale (fun ω ↦ (hXT_cadlag ω).isRightContinuous) fun t _ ↦ h_eq t,
    cadlagModifReal_ae_eq_rightContModifReal hS₁.isRealQuasimartingale,
    cadlagModifReal_ae_eq_rightContModifReal hS₂.isRealQuasimartingale] with ω hω h₁ h₂ t
  simp only [Pi.sub_apply, h₁ t, h₂ t, hω t]

/-- **A càdlàg real quasimartingale is a semimartingale.** -/
theorem IsRealQuasimartingale.isSemimartingale (hX : IsRealQuasimartingale 𝓕 X P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P := by
  by_cases h_max : ∃ m : ι, IsMax m
  · -- stopping at the greatest element does not change the process
    obtain ⟨m, hm⟩ := h_max
    have h_eq : (fun t ω ↦ X (min t m) ω) = X := by
      ext t ω
      rw [min_eq_left ((le_total t m).elim id fun h ↦ hm h)]
    simpa [h_eq] using hX.isSemimartingale_min hX_cadlag m
  -- otherwise, localize along deterministic times tending to infinity
  push Not at h_max
  have : NoMaxOrder ι := ⟨fun a ↦ not_isMax_iff.1 (h_max a)⟩
  obtain ⟨T, hT_mono, hT_tendsto⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  refine isSemimartingale_of_locally hX.stronglyAdapted hX_cadlag
    ⟨fun n _ ↦ (T n : WithTop ι), ⟨⟨fun n ↦ isStoppingTime_const _ _,
      ae_of_all _ fun _ ↦ WithTop.tendsto_coe_atTop.comp hT_tendsto⟩,
      ae_of_all _ fun _ n m hnm ↦ WithTop.coe_le_coe.2 (hT_mono hnm)⟩, fun n ↦ ?_⟩
  by_cases hTn : ⊥ < T n
  · have h_eq : stoppedProcess (fun i ↦ {ω | (⊥ : WithTop ι) < (T n : WithTop ι)}.indicator (X i))
        (fun _ ↦ (T n : WithTop ι)) = fun t ω ↦ X (min t (T n)) ω := by
      have hlt : (⊥ : WithTop ι) < (T n : WithTop ι) := by
        rw [← WithTop.coe_bot]
        exact WithTop.coe_lt_coe.2 hTn
      ext t ω
      simp only [stoppedProcess, Set.indicator, Set.mem_ofPred_eq, hlt, ite_true,
        ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rw [h_eq]
    exact hX.isSemimartingale_min hX_cadlag (T n)
  · have h_eq : stoppedProcess (fun i ↦ {ω | (⊥ : WithTop ι) < (T n : WithTop ι)}.indicator (X i))
        (fun _ ↦ (T n : WithTop ι)) = 0 := by
      ext t ω
      have : ¬ (⊥ : WithTop ι) < (T n : WithTop ι) := by
        rwa [← WithTop.coe_bot, WithTop.coe_lt_coe]
      simp [stoppedProcess, this]
    rw [h_eq]
    exact isLocalMartingale_zero.isSemimartingale (stronglyAdapted_zero ℝ 𝓕)
      fun _ ↦ IsCadlag.const

end Quasimartingale

section Examples

open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : IsRealQuasimartingale 𝓕 X P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P :=
  hX.isSemimartingale hX_cadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsRealQuasimartingale 𝓕 X P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P :=
  hX.isSemimartingale hX_cadlag

end Examples

end ProbabilityTheory
