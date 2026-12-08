/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.DoubleDual
public import BrownianMotion.Compensator.Basic
public import BrownianMotion.FiniteVariation.Integral
public import BrownianMotion.Semimartingale.Basic
public import BrownianMotion.StochasticIntegral.LeftLimitProcess

/-! # Predictable processes with finite variation

The variation process of a predictable process with finite variation is predictable: it is the sum
of its left-limit process, which is predictable, and of the norm of the jumps of the process. As a
consequence, a predictable local martingale with finite variation and locally integrable variation,
vanishing at `⊥`, is evanescent, and the compensator of a process with locally integrable
variation is the unique predictable process with finite variation and locally integrable variation,
vanishing at `⊥`, such that `A - Aᵖ` is a local martingale.

## Main statements

* `ProbabilityTheory.jump_variationProcess`: the jumps of the variation process of a path of
  locally bounded variation are the norms of the jumps of the path.
* `ProbabilityTheory.HasFiniteVariation.isStronglyPredictable_variationProcess`: the variation
  process of a predictable process with finite variation is predictable.
* `ProbabilityTheory.IsLocalMartingale.ae_eq_zero_of_isStronglyPredictable`: a predictable local
  martingale with values in a Banach space, with finite variation and locally integrable
  variation, vanishing at `⊥`, is evanescent (Jacod-Shiryaev I.3.16).
* `ProbabilityTheory.IsCompensator.ae_eq`, `ProbabilityTheory.IsCompensator.compensator_ae_eq`,
  `ProbabilityTheory.IsLocalMartingale.compensator_eq_of_isStronglyPredictable`: uniqueness of the
  compensator.
* `ProbabilityTheory.compensator_eq_predictablePart`: the compensator of a càdlàg local
  submartingale is indistinguishable from the predictable part of its Doob-Meyer decomposition
  (Métivier 15.4).

## Implementation notes

The real case of `ProbabilityTheory.IsLocalMartingale.ae_eq_zero_of_isStronglyPredictable` follows
from the uniqueness of the Doob-Meyer decomposition applied to the positive and negative variation
processes, which are predictable. The Banach case is deduced by composing with a sequence of
continuous linear forms which separates the points of the (separable) range of the process.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter V, §2.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, I.3.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [CompleteSpace E]
  {X : ι → Ω → E}

/-- The jumps of the variation process of a path of locally bounded variation are the norms of the
jumps of the path. -/
lemma jump_variationProcess {ω : Ω} (hX : LocallyBoundedVariationOn (X · ω) univ) (t : ι) :
    Δ (variationProcess X ⊥ · ω) t = ‖Δ (X · ω) t‖ := by
  have h_sub {s : ι} (hst : s ≤ t) : variationProcess X ⊥ t ω - variationProcess X ⊥ s ω
      = (eVariationOn (X · ω) (Icc s t)).toReal := by
    rw [variationProcess, variationProcess, ← variationOnFromTo.add hX (mem_univ ⊥) (mem_univ s)
      (mem_univ t), add_sub_cancel_left, variationOnFromTo.eq_of_le _ _ hst, univ_inter]
  by_cases h_cov : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, jump_of_covBy hs, h_sub hs.le, hs.Icc_eq, eVariationOn.pair,
      edist_comm, edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]
  simp only [not_exists] at h_cov
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  have h_ne : (𝓝[<] t).NeBot := by
    rw [neBot_iff, ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
    exact ⟨fun h_bot ↦ ht h_bot.eq_bot, fun s hs ↦ h_cov s hs⟩
  rw [jump_of_not_covBy h_cov, jump_of_not_covBy h_cov]
  -- the variation on `Icc y t` tends to the jump as `y` tends to `t` from the left
  have hV : LocallyBoundedVariationOn (variationProcess X ⊥ · ω) univ :=
    ((monotone_variationProcess hX ⊥).monotoneOn univ).locallyBoundedVariationOn
  have h_lim₁ : Tendsto (fun y ↦ variationProcess X ⊥ t ω - variationProcess X ⊥ y ω) (𝓝[<] t)
      (𝓝 (variationProcess X ⊥ t ω - leftLim (variationProcess X ⊥ · ω) t)) :=
    tendsto_const_nhds.sub (LocallyBoundedVariationOn.tendsto_leftLim hV t)
  have h_lim₂ : Tendsto (fun y ↦ (eVariationOn (X · ω) (univ ∩ Icc y t)).toReal) (𝓝[<] t)
      (𝓝 (edist (X t ω) (leftLim (X · ω) t)).toReal) := by
    refine (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp ?_
    have h := hX.tendsto_eVariationOn_Icc_left (x := t) (l := leftLim (X · ω) t)
      (by simpa using LocallyBoundedVariationOn.tendsto_leftLim hX t) (mem_univ t)
    simpa using h
  have h_eq : (fun y ↦ variationProcess X ⊥ t ω - variationProcess X ⊥ y ω)
      =ᶠ[𝓝[<] t] fun y ↦ (eVariationOn (X · ω) (univ ∩ Icc y t)).toReal := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [h_sub (le_of_lt hy), univ_inter]
  rw [tendsto_nhds_unique (h_lim₁.congr' h_eq) h_lim₂, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]

/-- The variation process of a path of locally bounded variation is the sum of its left-limit
process and of the norms of the jumps of the path. -/
lemma variationProcess_eq_leftLimProcess_add (hX : ∀ ω, LocallyBoundedVariationOn (X · ω) univ) :
    variationProcess X ⊥ = leftLimProcess (variationProcess X ⊥) + fun t ω ↦ ‖Δ (X · ω) t‖ := by
  ext t ω
  rw [Pi.add_apply, Pi.add_apply, ← jump_variationProcess (hX ω), leftLimProcess_add_jump]

variable [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] {𝓕 : Filtration ι mΩ}

omit [CompleteSpace E] in
/-- The jump process of a predictable process with càdlàg paths is predictable. -/
lemma isStronglyPredictable_jump (hX : IsStronglyPredictable 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsStronglyPredictable 𝓕 fun t ω ↦ Δ (X · ω) t := by
  have h : (fun t ω ↦ Δ (X · ω) t) = X - leftLimProcess X := by
    ext t ω
    rw [Pi.sub_apply, Pi.sub_apply, leftLimProcess_apply, sub_sub_cancel]
  rw [h]
  exact hX.sub (hX.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hX_cadlag)


/-- The variation process of a predictable process with finite variation is predictable. -/
lemma HasFiniteVariation.isStronglyPredictable_variationProcess (hX_fv : HasFiniteVariation X)
    (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (variationProcess X ⊥) := by
  have hX_cadlag (ω : Ω) : IsCadlag (X · ω) := hX_fv.isCadlag ω
  have hV : StronglyAdapted 𝓕 (variationProcess X ⊥) :=
    hX_fv.stronglyAdapted_variationProcess hX.stronglyAdapted
  have hV_cadlag (ω : Ω) : IsCadlag (variationProcess X ⊥ · ω) :=
    hX_fv.hasFiniteVariation_variationProcess.isCadlag ω
  have h_jump : IsStronglyPredictable 𝓕 fun t ω ↦ ‖Δ (X · ω) t‖ :=
    (isStronglyPredictable_jump hX hX_cadlag).norm
  rw [variationProcess_eq_leftLimProcess_add hX_fv.locallyBoundedVariationOn]
  exact (hV.isStronglyPredictable_leftLimProcess_of_isCadlag hV_cadlag).add h_jump

/-- The Stieltjes integral of a predictable process against a predictable process with finite
variation is predictable: it is the sum of its left-limit process and of its jumps
`B (V t) (Δ A t)`. -/
lemma HasFiniteVariation.isStronglyPredictable_stieltjesIntegralProcess {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NormedSpace ℝ E] {B : F →L[ℝ] E →L[ℝ] G} {V : ι → Ω → F}
    (hX_fv : HasFiniteVariation X) (hX : IsStronglyPredictable 𝓕 X)
    (hV : IsStronglyPredictable 𝓕 V) (hVX : StieltjesIntegrable V X) :
    IsStronglyPredictable 𝓕 (stieltjesIntegralProcess B V X) := by
  have hY := stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable (B := B)
    hX.stronglyAdapted hX_fv hV hVX
  have hY_cadlag := isCadlag_stieltjesIntegralProcess (B := B) hX_fv hVX
  have h_eq : stieltjesIntegralProcess B V X
      = leftLimProcess (stieltjesIntegralProcess B V X) + fun t ω ↦ B (V t ω) (Δ (X · ω) t) := by
    ext t ω
    rw [Pi.add_apply, Pi.add_apply, ← jump_stieltjesIntegralProcess hX_fv hVX,
      leftLimProcess_add_jump]
  have h_jump : IsStronglyPredictable 𝓕 fun t ω ↦ B (V t ω) (Δ (X · ω) t) :=
    B.continuous₂.comp_stronglyMeasurable (hV.prodMk (isStronglyPredictable_jump hX hX_fv.isCadlag))
  rw [h_eq]
  exact (hY.isStronglyPredictable_leftLimProcess_of_isCadlag hY_cadlag).add h_jump

section Real

variable {A C : ι → Ω → ℝ}

/-- The positive variation process of a predictable process with finite variation is
predictable. -/
lemma HasFiniteVariation.isStronglyPredictable_posVariationProcess (hC_fv : HasFiniteVariation C)
    (hC : IsStronglyPredictable 𝓕 C) :
    IsStronglyPredictable 𝓕 (posVariationProcess C) := by
  have hV := hC_fv.isStronglyPredictable_variationProcess hC
  have hC₀ : IsStronglyPredictable 𝓕 fun _ ↦ C ⊥ :=
    isStronglyPredictable_const_bot (hC.stronglyAdapted ⊥)
  exact ((hV.measurable.add (hC.measurable.sub hC₀.measurable)).div_const 2).stronglyMeasurable

/-- The negative variation process of a predictable process with finite variation is
predictable. -/
lemma HasFiniteVariation.isStronglyPredictable_negVariationProcess (hC_fv : HasFiniteVariation C)
    (hC : IsStronglyPredictable 𝓕 C) :
    IsStronglyPredictable 𝓕 (negVariationProcess C) := by
  have hV := hC_fv.isStronglyPredictable_variationProcess hC
  have hC₀ : IsStronglyPredictable 𝓕 fun _ ↦ C ⊥ :=
    isStronglyPredictable_const_bot (hC.stronglyAdapted ⊥)
  exact ((hV.measurable.sub (hC.measurable.sub hC₀.measurable)).div_const 2).stronglyMeasurable

end Real

end ProbabilityTheory

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [Approximable 𝓕 P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A C D : ι → Ω → F}

section Uniqueness

/-- A real predictable local martingale with finite variation and locally integrable variation,
almost surely vanishing at `⊥`, is evanescent. -/
private lemma ae_eq_zero_of_isStronglyPredictable_real {C : ι → Ω → ℝ}
    (hC_mart : IsLocalMartingale C 𝓕 P) (hC : IsStronglyPredictable 𝓕 C)
    (hC_fv : HasFiniteVariation C) (hC_int : HasLocallyIntegrableVariation C 𝓕 P)
    (hC_bot : C ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, C t ω = 0 := by
  have hC_lbv := hC_fv.locallyBoundedVariationOn
  have h_mart : IsLocalMartingale (posVariationProcess C - negVariationProcess C) 𝓕 P := by
    rw [posVariationProcess_sub_negVariationProcess]
    exact hC_mart.sub (isLocalMartingale_const_of_stronglyMeasurable (hC.stronglyAdapted ⊥))
  have h := indistinguishable_of_isLocalMartingale_sub
    (hC_fv.isStronglyPredictable_posVariationProcess hC) hC_fv.isRightContinuous_posVariationProcess
    (fun ω ↦ monotone_posVariationProcess (hC_lbv ω))
    (hC_int.hasLocallyIntegrableSup_posVariationProcess hC.stronglyAdapted hC_fv)
    (hC_fv.isStronglyPredictable_negVariationProcess hC) hC_fv.isRightContinuous_negVariationProcess
    (fun ω ↦ monotone_negVariationProcess (hC_lbv ω))
    (hC_int.hasLocallyIntegrableSup_negVariationProcess hC.stronglyAdapted hC_fv)
    (by simp) h_mart
  filter_upwards [h, hC_bot] with ω hω hω₀ t
  have h_eq := congr_fun (congr_fun (posVariationProcess_sub_negVariationProcess C) t) ω
  simp only [Pi.sub_apply] at h_eq
  have h₀ : C ⊥ ω = 0 := hω₀
  linarith [hω t]

/-- **A predictable local martingale with finite variation is constant** (Jacod-Shiryaev
I.3.16): a predictable local martingale with values in a Banach space, with finite variation and
locally integrable variation, almost surely vanishing at `⊥`, is evanescent. -/
theorem IsLocalMartingale.ae_eq_zero_of_isStronglyPredictable (hC_mart : IsLocalMartingale C 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_fv : HasFiniteVariation C)
    (hC_int : HasLocallyIntegrableVariation C 𝓕 P) (hC_bot : C ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, C t ω = 0 := by
  -- the values of the predictable process `C` lie in a separable set
  obtain ⟨s, hs⟩ :=
    hC.isSeparable_range.exists_seq_strongDual_eq_zero_of_forall_apply_eq_zero ℝ
  have h (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, s n (C t ω) = 0 := by
    refine ae_eq_zero_of_isStronglyPredictable_real (hC_mart.continuousLinearMap_comp (s n))
      ((s n).continuous.comp_stronglyMeasurable hC)
      ⟨fun ω ↦ (hC_fv.isRightContinuous ω).continuous_comp (s n).continuous,
        fun ω ↦ (s n).lipschitzWith.comp_locallyBoundedVariationOn
          (hC_fv.locallyBoundedVariationOn ω)⟩
      (hC_int.continuousLinearMap_comp (s n)) ?_
    filter_upwards [hC_bot] with ω hω
    simp [hω]
  filter_upwards [ae_all_iff.2 h] with ω hω t
  exact hs _ ⟨(t, ω), rfl⟩ fun n ↦ hω n t

/-- **Uniqueness of the compensator**: two compensators of a process are indistinguishable. -/
theorem IsCompensator.ae_eq (h₁ : IsCompensator A C 𝓕 P) (h₂ : IsCompensator A D 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, C t ω = D t ω := by
  have h_eq : C - D = (A - D) - (A - C) := by abel
  have hCD := (h_eq ▸ h₂.isLocalMartingale_sub.sub h₁.isLocalMartingale_sub :
      IsLocalMartingale (C - D) 𝓕 P).ae_eq_zero_of_isStronglyPredictable
    (h₁.isStronglyPredictable.sub h₂.isStronglyPredictable)
    (h₁.hasFiniteVariation.sub h₂.hasFiniteVariation)
    (h₁.hasLocallyIntegrableVariation.sub h₂.hasLocallyIntegrableVariation
      h₁.isStronglyPredictable.stronglyAdapted h₁.hasFiniteVariation.isRightContinuous)
    (ae_of_all _ fun ω ↦ by simp [h₁.bot_eq_zero, h₂.bot_eq_zero])
  filter_upwards [hCD] with ω hω t
  exact sub_eq_zero.1 (hω t)

/-- **Uniqueness of the compensator**: any compensator of `A` is indistinguishable from
`compensator A 𝓕 P`. -/
theorem IsCompensator.compensator_ae_eq (h : IsCompensator A C 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, compensator A 𝓕 P t ω = C t ω :=
  h.isCompensator_compensator.ae_eq h

/-- The compensator of a local martingale is indistinguishable from `0`. -/
lemma IsLocalMartingale.compensator_eq_zero (hA_mart : IsLocalMartingale A 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, compensator A 𝓕 P t ω = 0 :=
  hA_mart.isCompensator_zero.compensator_ae_eq

/-- **Uniqueness of the compensator**: if `C` is a predictable process with finite variation and
locally integrable variation, almost surely vanishing at `⊥`, such that `A - C` is a local
martingale, then `C` is indistinguishable from the compensator `Aᵖ` of `A`. -/
theorem IsLocalMartingale.compensator_eq_of_isStronglyPredictable
    (hAC : IsLocalMartingale (A - C) 𝓕 P) (hC : IsStronglyPredictable 𝓕 C)
    (hC_fv : HasFiniteVariation C) (hC_int : HasLocallyIntegrableVariation C 𝓕 P)
    (hC_bot : C ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, compensator A 𝓕 P t ω = C t ω := by
  -- `C - C ⊥` is a compensator of `A`
  have hC₀ : StronglyMeasurable[𝓕 ⊥] (C ⊥) := hC.stronglyAdapted ⊥
  have h : IsCompensator A (C - fun _ ↦ C ⊥) 𝓕 P := by
    refine ⟨hC.sub (isStronglyPredictable_const_bot hC₀), hC_fv.sub_bot,
      hC_int.sub (hasLocallyIntegrableVariation_const_fun _) hC.stronglyAdapted
        hC_fv.isRightContinuous, by simp, ?_⟩
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact hAC.add (isLocalMartingale_const_of_stronglyMeasurable hC₀)
  filter_upwards [h.compensator_ae_eq, hC_bot] with ω hω hω₀ t
  have h₀ : C ⊥ ω = 0 := hω₀
  rw [hω t, Pi.sub_apply, Pi.sub_apply, h₀, sub_zero]

/-- The compensator of a predictable process with finite variation and locally integrable variation
is indistinguishable from `A - A ⊥`. -/
theorem HasLocallyIntegrableVariation.compensator_eq_sub_bot_of_isStronglyPredictable
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : IsStronglyPredictable 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    ∀ᵐ ω ∂P, ∀ t, compensator A 𝓕 P t ω = A t ω - A ⊥ ω := by
  have h := IsLocalMartingale.compensator_eq_of_isStronglyPredictable (A := A)
    (C := A - fun _ ↦ A ⊥)
    (by simpa using isLocalMartingale_const_of_stronglyMeasurable (P := P) (hA.stronglyAdapted ⊥))
    (hA.sub (isStronglyPredictable_const_bot (hA.stronglyAdapted ⊥))) hA_fv.sub_bot
    (hA_int.sub (hasLocallyIntegrableVariation_const_fun _) hA.stronglyAdapted
      hA_fv.isRightContinuous) (ae_of_all _ fun ω ↦ by simp)
  simpa using h

end Uniqueness

/-! ### Compensator of a local submartingale -/

section LocalSubmartingale

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X C₁ C₂ : ι → Ω → ℝ}

/-- The compensator of a càdlàg local submartingale is indistinguishable from the predictable part
of its Doob-Meyer decomposition (Métivier, 15.4). -/
theorem compensator_eq_predictablePart (hX : IsLocalSubmartingale X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, compensator X 𝓕 P t ω = hX.predictablePart X hX_cadlag t ω :=
  (hX.isCompensator_predictablePart hX_cadlag).compensator_ae_eq

/-- The compensator of a càdlàg local submartingale has almost surely increasing paths. -/
lemma IsLocalSubmartingale.ae_monotone_compensator (hX : IsLocalSubmartingale X 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, Monotone (compensator X 𝓕 P · ω) := by
  filter_upwards [compensator_eq_predictablePart hX hX_cadlag] with ω hω s t hst
  simp only [hω]
  exact hX.monotone_predictablePart hX_cadlag ω hst

/-- **Uniqueness of the compensator of a local submartingale**: if `X - C` is a local martingale
for a predictable process `C` with right-continuous increasing paths and locally integrable
supremum, almost surely vanishing at `⊥`, then `C` is indistinguishable from the compensator of
`X`. -/
theorem IsLocalSubmartingale.compensator_eq_of_isLocalMartingale
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {C : ι → Ω → ℝ} (hC : IsStronglyPredictable 𝓕 C) (hC_rc : ∀ ω, IsRightContinuous (C · ω))
    (hC_mono : ∀ ω, Monotone (C · ω)) (hC_int : HasLocallyIntegrableSup C 𝓕 P)
    (hC_bot : C ⊥ =ᵐ[P] 0) (hXC : IsLocalMartingale (X - C) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, compensator X 𝓕 P t ω = C t ω := by
  filter_upwards [compensator_eq_predictablePart hX hX_cadlag,
    hX.predictablePart_eq_of_isLocalMartingale hX_cadlag hXC hC hC_rc hC_mono hC_int hC_bot]
    with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- The compensator of an adapted process with right-continuous increasing paths and locally
integrable variation is indistinguishable from the predictable part of its Doob-Meyer
decomposition. -/
lemma HasLocallyIntegrableVariation.compensator_eq_predictablePart
    (hX_int : HasLocallyIntegrableVariation X 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX_mono : ∀ ω, Monotone (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, compensator X 𝓕 P t ω
      = (hX_int.isLocalSubmartingale hX hX_rc hX_mono).predictablePart X
        (fun ω ↦ (hasFiniteVariation_of_monotone hX_rc hX_mono).isCadlag ω) t ω :=
  ProbabilityTheory.compensator_eq_predictablePart _ _

/-- The compensator of an adapted process with right-continuous increasing paths and locally
integrable variation has almost surely increasing paths. -/
lemma HasLocallyIntegrableVariation.ae_monotone_compensator
    (hX_int : HasLocallyIntegrableVariation X 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX_mono : ∀ ω, Monotone (X · ω)) :
    ∀ᵐ ω ∂P, Monotone (compensator X 𝓕 P · ω) :=
  (hX_int.isLocalSubmartingale hX hX_rc hX_mono).ae_monotone_compensator
    fun ω ↦ (hasFiniteVariation_of_monotone hX_rc hX_mono).isCadlag ω

-- TODO: unused
/-- **Uniqueness of the compensator**: if `C₁` and `C₂` are predictable processes with
right-continuous increasing paths and locally integrable supremum such that
`C₁ ⊥ - C₂ ⊥ = 0` almost surely and `X - (C₁ - C₂)` is a local martingale, then `C₁ - C₂` is
indistinguishable from the compensator of `X` (Métivier, 15.5). -/
theorem IsLocalMartingale.compensator_eq_sub_of_monotone
    (hXC : IsLocalMartingale (X - (C₁ - C₂)) 𝓕 P)
    (hC₁ : IsStronglyPredictable 𝓕 C₁) (hC₁_rc : ∀ ω, IsRightContinuous (C₁ · ω))
    (hC₁_mono : ∀ ω, Monotone (C₁ · ω)) (hC₁_int : HasLocallyIntegrableSup C₁ 𝓕 P)
    (hC₂ : IsStronglyPredictable 𝓕 C₂) (hC₂_rc : ∀ ω, IsRightContinuous (C₂ · ω))
    (hC₂_mono : ∀ ω, Monotone (C₂ · ω)) (hC₂_int : HasLocallyIntegrableSup C₂ 𝓕 P)
    (h_bot : C₁ ⊥ - C₂ ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, compensator X 𝓕 P t ω = C₁ t ω - C₂ t ω := by
  -- `C₁ - C₁ ⊥` and `C₂ - C₂ ⊥` have locally integrable variation
  have hliv {B : ι → Ω → ℝ} (hB : IsStronglyPredictable 𝓕 B)
      (hB_rc : ∀ ω, IsRightContinuous (B · ω)) (hB_mono : ∀ ω, Monotone (B · ω))
      (hB_int : HasLocallyIntegrableSup B 𝓕 P) :
      HasLocallyIntegrableVariation (B - fun _ ↦ B ⊥) 𝓕 P :=
    (hB_int.sub_bot hB.stronglyAdapted hB_rc).hasLocallyIntegrableVariation_of_monotone
      (hB.stronglyAdapted.sub fun _ ↦ (hB.stronglyAdapted ⊥).mono (𝓕.mono bot_le))
      (fun ω ↦ (hB_rc ω).sub IsRightContinuous.const)
      (fun ω _ _ hst ↦ by simpa using hB_mono ω hst) (by simp)
  have hfv₁ := (hasFiniteVariation_of_monotone hC₁_rc hC₁_mono).sub_bot
  have hC_int := (hliv hC₁ hC₁_rc hC₁_mono hC₁_int).sub (hliv hC₂ hC₂_rc hC₂_mono hC₂_int)
    (hC₁.stronglyAdapted.sub fun _ ↦ (hC₁.stronglyAdapted ⊥).mono (𝓕.mono bot_le))
    hfv₁.isRightContinuous
  have h_eq : (C₁ - fun _ ↦ C₁ ⊥) - (C₂ - fun _ ↦ C₂ ⊥)
      = (C₁ - C₂) - fun _ ↦ C₁ ⊥ - C₂ ⊥ := by
    ext t ω
    simp only [Pi.sub_apply]
    ring
  rw [h_eq] at hC_int
  have h := IsLocalMartingale.compensator_eq_of_isStronglyPredictable (C := C₁ - C₂)
    hXC (hC₁.sub hC₂) ((hasFiniteVariation_of_monotone hC₁_rc hC₁_mono).sub
      (hasFiniteVariation_of_monotone hC₂_rc hC₂_mono)) ?_ h_bot
  · simpa using h
  · have h_const : HasLocallyIntegrableVariation (fun _ ↦ C₁ ⊥ - C₂ ⊥ : ι → Ω → ℝ) 𝓕 P :=
      hasLocallyIntegrableVariation_const_fun _
    have := hC_int.add h_const ((hC₁.sub hC₂).stronglyAdapted.sub fun _ ↦
      ((hC₁.sub hC₂).stronglyAdapted ⊥).mono (𝓕.mono bot_le))
      ((hasFiniteVariation_of_monotone hC₁_rc hC₁_mono).sub
        (hasFiniteVariation_of_monotone hC₂_rc hC₂_mono)).sub_bot.isRightContinuous
    simpa using this

end LocalSubmartingale

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

example {𝓕 : Filtration ℕ mΩ} {C : ℕ → Ω → ℝ} (hC_mart : IsLocalMartingale C 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_fv : HasFiniteVariation C)
    (hC_int : HasLocallyIntegrableVariation C 𝓕 P) (hC_bot : C ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, C t ω = 0 :=
  hC_mart.ae_eq_zero_of_isStronglyPredictable hC hC_fv hC_int hC_bot

example {𝓕 : Filtration ℝ≥0 mΩ} {C : ℝ≥0 → Ω → F} (hC_mart : IsLocalMartingale C 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hC_fv : HasFiniteVariation C)
    (hC_int : HasLocallyIntegrableVariation C 𝓕 P) (hC_bot : C ⊥ =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ t, C t ω = 0 :=
  hC_mart.ae_eq_zero_of_isStronglyPredictable hC hC_fv hC_int hC_bot

example {𝓕 : Filtration ℝ≥0 mΩ} {A C D : ℝ≥0 → Ω → F} (hC : IsCompensator A C 𝓕 P)
    (hD : IsCompensator A D 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, C t ω = D t ω :=
  hC.ae_eq hD

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale X 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t, compensator X 𝓕 P t ω = hX.predictablePart X hX_cadlag t ω :=
  compensator_eq_predictablePart hX hX_cadlag

end Examples
