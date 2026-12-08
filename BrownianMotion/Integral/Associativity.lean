/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Linearity

/-! # Associativity of the stochastic integral

Let `A` be a control process of `X` (for the continuous bilinear maps `B : E →L F →L G` and
`B₄ : J →L F →L I`) and `V` integrable with respect to `A`. Let `B₁ : E' →L G →L I` and
`B₃ : E' →L E →L J` be such that `B₁ w (B v x) = B₄ (B₃ w v) x`. We prove (Métivier, 24.4 (1°) and
(2°)):

* the stochastic integral `S = ∫ B (V, dX)` has the control process
  `‖B₃‖ (A + ∫_{(⊥, ·]} ‖V‖² dA)` (for `B₁`);
* for every process `W` integrable with respect to this control process,
  `∫ B₁ (W, dS) = ∫ B₄ (B₃ (W, V), dX)`, up to indistinguishability.

## Main definitions

* `ProbabilityTheory.sqNormIntegral A V`: the real process `t ↦ ∫_{(⊥, t]} ‖V‖² dA`.

## Main statements

* `ProbabilityTheory.SimpleProcess.ae_integral_stochIntegral`: associativity for a simple process
  `W`.
* `ProbabilityTheory.IsControlProcess.of_stochIntegral`: the control process of the stochastic
  integral.
* `ProbabilityTheory.ae_stochIntegral_stochIntegral`: associativity of the stochastic integral.

## Implementation notes

The construction of the stochastic integral against a process `S` requires `S` to have
right-continuous paths everywhere, while the stochastic integral `∫ B (V, dX)` is right-continuous
only almost surely. The associativity is therefore stated for any process `S` with
right-continuous paths and strongly measurable values which is indistinguishable from
`∫ B (V, dX)`.

Métivier's control process `∫_{(0, ·]} (1 + ‖V‖²) dA` is replaced by `A + ∫_{(⊥, ·]} ‖V‖² dA`, which
also accounts for the initial value `A_⊥`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 24.4.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section SqNormIntegral

/-! ### The process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` -/

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- The real process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` (Métivier's `λ^A_t (V)`). It is `0` where the
integral is infinite. -/
noncomputable def sqNormIntegral (A : ι → Ω → ℝ) (V : ι → Ω → E) (t : ι) (ω : Ω) : ℝ :=
  (∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))).toReal

/-- The process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is nonnegative. -/
lemma sqNormIntegral_nonneg (t : ι) (ω : Ω) : 0 ≤ sqNormIntegral A V t ω := ENNReal.toReal_nonneg

/-- The process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` has monotone paths. -/
lemma IsControlIntegrable.monotone_sqNormIntegral (hV : IsControlIntegrable 𝓕 A V) (ω : Ω) :
    Monotone (sqNormIntegral A V · ω) :=
  fun _ _ hst ↦ ENNReal.toReal_mono (hV.lintegral_ne_top ω _)
    (lintegral_mono_set (Ioc_subset_Ioc_right hst))

/-- The process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` has right-continuous paths. -/
lemma IsControlIntegrable.isRightContinuous_sqNormIntegral (hV : IsControlIntegrable 𝓕 A V)
    (ω : Ω) :
    IsRightContinuous (sqNormIntegral A V · ω) := fun t ↦
  (ENNReal.continuousAt_toReal (hV.lintegral_ne_top ω t)).comp_continuousWithinAt
    (f := fun t ↦ ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)))
    (isRightContinuous_lintegral_Ioc (hV.lintegral_ne_top ω) t)

/-- The process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is adapted. -/
lemma IsControlIntegrable.adapted_sqNormIntegral (hV : IsControlIntegrable 𝓕 A V)
    (hA : Adapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) :
    Adapted 𝓕 (sqNormIntegral A V) := fun t ↦
  (measurable_lintegral_Ioc_stieltjesMeasureOfMono hA hA_mono hA_rc
    hV.isStronglyPredictable.isStronglyProgressive t).ennreal_toReal

omit [SecondCountableTopology ι] in
-- TODO: move to `BrownianMotion/Integral/ControlMeasure.lean`
/-- The set of times in `(⊥, u)`, for `u : WithTop ι`, is measurable. -/
lemma measurableSet_setOf_bot_lt_coe_lt (u : WithTop ι) :
    MeasurableSet {s : ι | ⊥ < s ∧ (s : WithTop ι) < u} := by
  cases u with
  | top =>
    simp only [WithTop.coe_lt_top, and_true]
    exact measurableSet_Ioi (a := (⊥ : ι))
  | coe x =>
    simp_rw [WithTop.coe_lt_coe]
    exact measurableSet_Ioi.inter measurableSet_Iio

/-- The Stieltjes measure of the process `t ↦ ∫_{(⊥, t]} ‖V‖² dA` is `‖V‖² dA` on `(⊥, ∞)`. -/
lemma IsControlIntegrable.stieltjesMeasureOfMono_sqNormIntegral
    (hV : IsControlIntegrable 𝓕 A V) (ω : Ω) :
    stieltjesMeasureOfMono (sqNormIntegral A V · ω) =
      ((stieltjesMeasureOfMono (A · ω)).restrict (Ioi ⊥)).withDensity
        fun s ↦ ‖V s ω‖ₑ ^ 2 := by
  set μ := stieltjesMeasureOfMono (A · ω)
  rw [stieltjesMeasureOfMono_eq (hV.monotone_sqNormIntegral ω)
    (hV.isRightContinuous_sqNormIntegral ω)]
  refine (StieltjesFunction.eq_measure_of_measure_Ioc _ (fun a b hab ↦ ?_) ?_).symm
  · change _ = ENNReal.ofReal (sqNormIntegral A V b ω - sqNormIntegral A V a ω)
    rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioi, sup_eq_left.2 bot_le, sqNormIntegral, sqNormIntegral,
      ← Ioc_union_Ioc_eq_Ioc bot_le hab.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      ENNReal.toReal_add (hV.lintegral_ne_top ω a), add_sub_cancel_left,
      ENNReal.ofReal_toReal]
    · refine ne_top_of_le_ne_top (hV.lintegral_ne_top ω b) (lintegral_mono_set ?_)
      exact Ioc_subset_Ioc_left bot_le
    · refine ne_top_of_le_ne_top (hV.lintegral_ne_top ω b) (lintegral_mono_set ?_)
      exact Ioc_subset_Ioc_left bot_le
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply' measurableSet_Ioi, botSet_eq_singleton_of_isBot isBot_bot]
    simp

end SqNormIntegral

section Bilinear

/-! ### Integrability of `B₃ (W, V)` -/

variable {ι Ω E E' J : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {A : ι → Ω → ℝ} {V : ι → Ω → E} {W : ι → Ω → E'}

/-- The process `B₃ (W, V)` is integrable for a bounded predictable process `W` and an integrable
process `V`. -/
lemma IsControlIntegrable.bilin (B₃ : E' →L[ℝ] E →L[ℝ] J) (hW : IsStronglyPredictable 𝓕 W)
    {C : ℝ} (hW_le : ∀ t ω, ‖W t ω‖ ≤ C) (hV : IsControlIntegrable 𝓕 A V) :
    IsControlIntegrable 𝓕 A (fun t ω ↦ B₃ (W t ω) (V t ω)) :=
  (hV.norm.smul (‖B₃‖ * C)).of_norm_le
    (B₃.continuous₂.comp_stronglyMeasurable (hW.prodMk hV.isStronglyPredictable)) fun t ω ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ‖B₃ (W t ω) (V t ω)‖ ≤ ‖B₃‖ * ‖W t ω‖ * ‖V t ω‖ := B₃.le_opNorm₂ _ _
        _ ≤ ‖B₃‖ * C * ‖V t ω‖ := by gcongr; exact hW_le t ω

/-- `∫_T ‖B₃ (W, V)‖² dA ≤ ‖B₃‖ ∫_T ‖W‖² dA'` on every measurable set `T ⊆ (⊥, ∞)`, for the control
process `A' = ‖B₃‖ (A + ∫_{(⊥, ·]} ‖V‖² dA)`. -/
lemma IsControlIntegrable.lintegral_bilin_le (hV : IsControlIntegrable 𝓕 A V)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (B₃ : E' →L[ℝ] E →L[ℝ] J) (hW : StronglyMeasurable (uncurry W)) {T : Set ι}
    (hT : MeasurableSet T) (hT_bot : T ⊆ Ioi ⊥) (ω : Ω) :
    ∫⁻ s in T, ‖B₃ (W s ω) (V s ω)‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≤
      ‖B₃‖ₑ * ∫⁻ s in T, ‖W s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (fun t ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω))) := by
  set μ := stieltjesMeasureOfMono (A · ω)
  have hW_meas : Measurable fun s ↦ ‖W s ω‖ₑ ^ 2 :=
    (hW.comp_measurable measurable_prodMk_right).eNorm.pow_const 2
  have hV_meas : Measurable fun s ↦ ‖V s ω‖ₑ ^ 2 :=
    ((hV.isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).eNorm.pow_const 2
  have h_meas : stieltjesMeasureOfMono (fun t ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω)) =
      ENNReal.ofReal ‖B₃‖ • (μ + (μ.restrict (Ioi ⊥)).withDensity fun s ↦ ‖V s ω‖ₑ ^ 2) := by
    rw [stieltjesMeasureOfMono_const_mul_of_nonneg
      ((hA_mono ω).add (hV.monotone_sqNormIntegral ω))
      ((hA_rc ω).add (hV.isRightContinuous_sqNormIntegral ω)) (norm_nonneg B₃),
      stieltjesMeasureOfMono_add (hA_mono ω) (hA_rc ω) (hV.monotone_sqNormIntegral ω)
      (hV.isRightContinuous_sqNormIntegral ω), hV.stieltjesMeasureOfMono_sqNormIntegral ω]
  have h_int : ∫⁻ s in T, ‖W s ω‖ₑ ^ 2 * ‖V s ω‖ₑ ^ 2 ∂μ ≤
      ∫⁻ s in T, ‖W s ω‖ₑ ^ 2 ∂(μ + (μ.restrict (Ioi ⊥)).withDensity fun s ↦ ‖V s ω‖ₑ ^ 2) := by
    rw [Measure.restrict_add, lintegral_add_measure]
    refine le_add_left (le_of_eq ?_)
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hV_meas hW_meas hT,
      Measure.restrict_restrict hT, inter_eq_left.2 hT_bot]
    congr with s
    simp [mul_comm]
  have h_norm : ‖B₃‖ₑ = ENNReal.ofReal ‖B₃‖ := (ofReal_norm B₃).symm
  calc ∫⁻ s in T, ‖B₃ (W s ω) (V s ω)‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ s in T, ‖B₃‖ₑ * (‖B₃‖ₑ * (‖W s ω‖ₑ ^ 2 * ‖V s ω‖ₑ ^ 2)) ∂μ := by
        refine lintegral_mono fun s ↦ ?_
        calc ‖B₃ (W s ω) (V s ω)‖ₑ ^ 2 ≤ (‖B₃‖ₑ * ‖W s ω‖ₑ * ‖V s ω‖ₑ) ^ 2 := by
              gcongr
              exact B₃.le_opENorm₂ _ _
          _ = _ := by ring
    _ = ‖B₃‖ₑ * (‖B₃‖ₑ * ∫⁻ s in T, ‖W s ω‖ₑ ^ 2 * ‖V s ω‖ₑ ^ 2 ∂μ) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ _ := by
        rw [h_meas, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← h_norm]
        gcongr

/-- The squared control seminorm of `B₃ (W, V)` for `A` is bounded by the squared control seminorm
of `W` for the control process `‖B₃‖ (A + ∫_{(⊥, ·]} ‖V‖² dA)`. -/
lemma IsControlIntegrable.controlNormSq_bilin_le (hV : IsControlIntegrable 𝓕 A V)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (B₃ : E' →L[ℝ] E →L[ℝ] J) (hW : StronglyMeasurable (uncurry W)) (τ : Ω → WithTop ι) :
    controlNormSq P A τ (fun t ω ↦ B₃ (W t ω) (V t ω)) ≤
      controlNormSq P (fun t ω ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω)) τ W := by
  refine lintegral_mono fun ω ↦ ?_
  have h_left : ‖B₃‖ₑ * leftValue A τ ω ≤
      leftValue (fun t ω ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω)) τ ω := by
    rw [leftValue_const_mul (norm_nonneg B₃), ofReal_norm]
    gcongr
    exact leftValue_mono fun t ↦ le_add_of_nonneg_right (sqNormIntegral_nonneg t ω)
  calc leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖B₃ (W s ω) (V s ω)‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (A · ω))
      ≤ leftValue A τ ω * (‖B₃‖ₑ * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖W s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (fun t ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω)))) := by
        gcongr
        exact hV.lintegral_bilin_le hA_mono hA_rc B₃ hW (measurableSet_setOf_bot_lt_coe_lt _)
          (fun s hs ↦ hs.1) ω
    _ = (‖B₃‖ₑ * leftValue A τ ω) * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖W s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (fun t ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω))) := by ring
    _ ≤ _ := by gcongr

end Bilinear

section Fatou

variable {ι Ω G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup G]

/-- If processes `Y n` converge pointwise to `Y'` before a random time `τ` and the expectations of
`sup_{t < τ} ‖Y n t - Z t‖²` tend to `0`, then `Y' = Z` before `τ`, almost surely. -/
lemma ae_eq_of_tendsto_lintegral_iSup {Y : ℕ → ι → Ω → G} {Y' Z : ι → Ω → G}
    {τ : Ω → WithTop ι}
    (h_meas : ∀ n, AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
      ‖Y n t ω - Z t ω‖ₑ ^ 2) P)
    (hY : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (Y' t ω)))
    (h : Tendsto (fun n ↦ ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
      ‖Y n t ω - Z t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Y' t ω = Z t ω := by
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y n t ω - Z t ω‖ₑ ^ 2
  have hg : ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    refine (lintegral_liminf_le' h_meas).trans ?_
    rw [h.liminf_eq]
  filter_upwards [(lintegral_eq_zero_iff' (AEMeasurable.liminf h_meas)).1 hg, hY]
    with ω hω hY t ht
  have h_lim : Tendsto (fun n ↦ ‖Y n t ω - Z t ω‖ₑ ^ 2) atTop (𝓝 (‖Y' t ω - Z t ω‖ₑ ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp ((hY t ht).sub tendsto_const_nhds))
  have h_le : ‖Y' t ω - Z t ω‖ₑ ^ 2 ≤ liminf (fun n ↦ f n ω) atTop := by
    rw [← h_lim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ le_iSup₂ (f := fun (t : ι)
      (_ : (t : WithTop ι) < τ ω) ↦ ‖Y n t ω - Z t ω‖ₑ ^ 2) t ht)
  rwa [hω, Pi.zero_apply, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero,
    sub_eq_zero] at h_le

end Fatou

section Assoc

variable {ι Ω E E' F G I J : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B : E →L[ℝ] F →L[ℝ] G} {B₁ : E' →L[ℝ] G →L[ℝ] I} {B₃ : E' →L[ℝ] E →L[ℝ] J}
  {B₄ : J →L[ℝ] F →L[ℝ] I} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- **Associativity of the stochastic integral for a simple integrand**: for a simple process `W`,
`W ● (∫ B (V, dX)) = ∫ B₄ (B₃ (W, V), dX)`, up to indistinguishability, where
`B₁ w (B v x) = B₄ (B₃ w v) x`. The process `A` is assumed to be a control process of `X` for `B`
and for `B₄`. -/
theorem SimpleProcess.ae_integral_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hA₄ : IsControlProcess B₄ X A 𝓕 P)
    (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z) (W : SimpleProcess E' 𝓕)
    (hV : IsControlIntegrable 𝓕 A V) :
    ∀ᵐ ω ∂P, ∀ t, (W ●[B₁] stochIntegral B V X 𝓕 P) t ω =
      stochIntegral B₄ (fun s ω ↦ B₃ (W s ω) (V s ω)) X 𝓕 P t ω := by
  obtain ⟨C, hC⟩ := W.coe_bounded
  have hU {V : ι → Ω → E} (hV : IsControlIntegrable 𝓕 A V) :=
    hV.bilin B₃ W.isStronglyPredictable hC
  refine IsControlIntegrable.induction (p := fun V ↦ ∀ᵐ ω ∂P, ∀ t,
      (W ●[B₁] stochIntegral B V X 𝓕 P) t ω =
        stochIntegral B₄ (fun s ω ↦ B₃ (W s ω) (V s ω)) X 𝓕 P t ω)
    (fun V ↦ ?_) (fun V₁ V₂ h₁ h₂ hp₁ hp₂ ↦ ?_) (fun V' V Φ hV' hΦ h_le h_lim hp ↦ ?_) hV
  · -- simple processes: associativity of the elementary integral
    filter_upwards [stochIntegral_simpleProcess hX_rc hX hA V,
      stochIntegral_simpleProcess hX_rc hX hA₄ (SimpleProcess.map₂ B₃ W V)] with ω h1 h2 t
    rw [SimpleProcess.coe_map₂] at h2
    rw [W.integral_apply_congr h1, h2 t, SimpleProcess.integral_assoc hB]
  · -- sums
    filter_upwards [stochIntegral_add hX_rc hX hA h₁ h₂, hp₁, hp₂,
      stochIntegral_add hX_rc hX hA₄ (hU h₁) (hU h₂)] with ω hs h1 h2 h4 t
    have h_eq : (fun s ω ↦ B₃ (W s ω) ((V₁ + V₂) s ω)) =
        (fun s ω ↦ B₃ (W s ω) (V₁ s ω)) + fun s ω ↦ B₃ (W s ω) (V₂ s ω) := by
      ext s ω
      simp
    rw [W.integral_apply_congr (Y' := stochIntegral B V₁ X 𝓕 P + stochIntegral B V₂ X 𝓕 P) hs,
      SimpleProcess.integral_add_right, Pi.add_apply, Pi.add_apply, h1 t, h2 t, h_eq, h4 t]
  · -- dominated limits
    obtain ⟨-, -, φ, hφ, h_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_stochIntegral hX_rc hX hA hV' hΦ h_le h_lim
    have h_dom (n : ℕ) (t : ι) (ω : Ω) :
        ‖B₃ (W t ω) (V' (φ n) t ω)‖ ≤ ((‖B₃‖ * C) • Φ) t ω := by
      simp only [Pi.smul_apply, smul_eq_mul]
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ω)
      calc ‖B₃ (W t ω) (V' (φ n) t ω)‖ ≤ ‖B₃‖ * ‖W t ω‖ * ‖V' (φ n) t ω‖ := B₃.le_opNorm₂ _ _
        _ ≤ ‖B₃‖ * C * Φ t ω := by
          gcongr
          exacts [hC t ω, h_le _ t ω]
    obtain ⟨-, -, ψ, hψ, h_unif'⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral hX_rc hX hA₄
      (V' := fun n s ω ↦ B₃ (W s ω) (V' (φ n) s ω)) (V := fun s ω ↦ B₃ (W s ω) (V s ω))
      (fun n ↦ B₃.continuous₂.comp_stronglyMeasurable (W.isStronglyPredictable.prodMk (hV' _)))
      (hΦ.smul (‖B₃‖ * C)) h_dom
      (fun t ω ↦ ((B₃ (W t ω)).continuous.tendsto _).comp ((h_lim t ω).comp hφ.tendsto_atTop))
    filter_upwards [h_unif, h_unif', ae_all_iff.2 fun n ↦ hp (φ (ψ n))] with ω hu hu' hpn t
    have h1 : Tendsto (fun n ↦ (W ●[B₁] stochIntegral B (V' (φ (ψ n))) X 𝓕 P) t ω) atTop
        (𝓝 ((W ●[B₁] stochIntegral B V X 𝓕 P) t ω)) :=
      W.tendsto_integral_apply (fun s ↦ ((hu s).tendsto_at (mem_Iic.2 le_rfl)).comp
        hψ.tendsto_atTop) t
    simp_rw [hpn] at h1
    exact tendsto_nhds_unique h1 ((hu' t).tendsto_at (mem_Iic.2 le_rfl))

/-- **The stochastic integral has a control process** (Métivier, 24.4 (1°)): every process `S`
indistinguishable from `∫ B (V, dX)` has the control process `‖B₃‖ (A + ∫_{(⊥, ·]} ‖V‖² dA)` for
`B₁`, where `B₁ w (B v x) = B₄ (B₃ w v) x`. The process `A` is assumed to be a control process of
`X` for `B` and for `B₄`. -/
theorem isControlProcess_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hA₄ : IsControlProcess B₄ X A 𝓕 P)
    (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z) (hV : IsControlIntegrable 𝓕 A V)
    {S : ι → Ω → G} (hS : ∀ᵐ ω ∂P, ∀ t, S t ω = stochIntegral B V X 𝓕 P t ω) :
    IsControlProcess B₁ S (fun t ω ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω)) 𝓕 P where
  adapted t := ((hA.adapted t).add
    (hV.adapted_sqNormIntegral hA.adapted hA.monotone hA.isRightContinuous t)).const_mul _
  nonneg t ω :=
    mul_nonneg (norm_nonneg B₃) (add_nonneg (hA.nonneg t ω) (sqNormIntegral_nonneg t ω))
  monotone ω := ((hA.monotone ω).add (hV.monotone_sqNormIntegral ω)).const_mul (norm_nonneg B₃)
  isRightContinuous ω x := (continuous_const_mul _).continuousAt.comp_continuousWithinAt
    (((hA.isRightContinuous ω).add (hV.isRightContinuous_sqNormIntegral ω)) x)
  lintegral_iSup_le W σ hσ := by
    obtain ⟨C, hC⟩ := W.coe_bounded
    have hU := hV.bilin B₃ W.isStronglyPredictable hC
    calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < σ ω), ‖(W ●[B₁] S) t ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < σ ω),
            ‖stochIntegral B₄ (fun s ω ↦ B₃ (W s ω) (V s ω)) X 𝓕 P t ω‖ₑ ^ 2 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hS, W.ae_integral_stochIntegral hX_rc hX hA hA₄ hB hV] with ω h1 h2
          simp_rw [W.integral_apply_congr h1, h2]
      _ ≤ controlNormSq P A σ (fun s ω ↦ B₃ (W s ω) (V s ω)) :=
          lintegral_iSup_stochIntegral_le hX_rc hX hA₄ hU hσ
      _ ≤ _ := hV.controlNormSq_bilin_le hA.monotone hA.isRightContinuous B₃
          (W.isStronglyPredictable.mono 𝓕.predictable_le_prod) σ

/-- **Associativity of the stochastic integral** (Métivier, 24.4 (2°)): let `S` be a process with
right-continuous paths and strongly measurable values, indistinguishable from `∫ B (V, dX)`, and `W`
integrable with respect to its control process `‖B₃‖ (A + ∫_{(⊥, ·]} ‖V‖² dA)`. Then `B₃ (W, V)`
is integrable with respect to `A` and `∫ B₁ (W, dS) = ∫ B₄ (B₃ (W, V), dX)`, up to
indistinguishability, where `B₁ w (B v x) = B₄ (B₃ w v) x`. The process `A` is assumed to be a
control process of `X` for `B` and for `B₄`. -/
theorem ae_stochIntegral_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hA₄ : IsControlProcess B₄ X A 𝓕 P)
    (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z) (hV : IsControlIntegrable 𝓕 A V)
    {S : ι → Ω → G} (hS_rc : ∀ ω, IsRightContinuous (S · ω))
    (hS_meas : ∀ t, StronglyMeasurable (S t))
    (hS : ∀ᵐ ω ∂P, ∀ t, S t ω = stochIntegral B V X 𝓕 P t ω) {W : ι → Ω → E'}
    (hW : IsControlIntegrable 𝓕 (fun t ω ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω)) W) :
    IsControlIntegrable 𝓕 A (fun t ω ↦ B₃ (W t ω) (V t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B₁ W S 𝓕 P t ω =
        stochIntegral B₄ (fun s ω ↦ B₃ (W s ω) (V s ω)) X 𝓕 P t ω := by
  set A' : ι → Ω → ℝ := fun t ω ↦ ‖B₃‖ * (A t ω + sqNormIntegral A V t ω)
  have hA' : IsControlProcess B₁ S A' 𝓕 P :=
    isControlProcess_stochIntegral hX_rc hX hA hA₄ hB hV hS
  have hW_meas := hW.isStronglyPredictable.mono 𝓕.predictable_le_prod
  -- `B₃ (W, V)` is integrable with respect to `A`
  have hU : IsControlIntegrable 𝓕 A (fun t ω ↦ B₃ (W t ω) (V t ω)) := by
    refine ⟨B₃.continuous₂.comp_stronglyMeasurable
      (hW.isStronglyPredictable.prodMk hV.isStronglyPredictable), fun ω t ↦ ?_⟩
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top eNorm_ne_top (hW.lintegral_ne_top ω t))
      (hV.lintegral_bilin_le hA.monotone hA.isRightContinuous B₃ hW_meas measurableSet_Ioc
        (fun s hs ↦ hs.1) ω)
  refine ⟨hU, ?_⟩
  obtain ⟨Wn, h⟩ := exists_isApproxSeq hA' hW
  have hI := h.ae_tendsto_stochIntegral hS_rc hS_meas
  set Z := stochIntegral B₄ (fun s ω ↦ B₃ (W s ω) (V s ω)) X 𝓕 P
  have hUn (n : ℕ) : IsControlIntegrable 𝓕 A (fun s ω ↦ B₃ (Wn n s ω - W s ω) (V s ω)) := by
    obtain ⟨C, hC⟩ := (Wn n).coe_bounded
    have h_eq : (fun s ω ↦ B₃ (Wn n s ω - W s ω) (V s ω)) =
        (fun s ω ↦ B₃ (Wn n s ω) (V s ω)) - fun s ω ↦ B₃ (W s ω) (V s ω) := by
      ext s ω
      simp
    rw [h_eq]
    exact (hV.bilin B₃ (Wn n).isStronglyPredictable hC).sub hU
  -- the elementary integrals of the approximating sequence against `S`
  have h_n (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, (Wn n ●[B₁] S) t ω - Z t ω =
      stochIntegral B₄ (fun s ω ↦ B₃ (Wn n s ω - W s ω) (V s ω)) X 𝓕 P t ω := by
    obtain ⟨C, hC⟩ := (Wn n).coe_bounded
    have h_eq : (fun s ω ↦ B₃ (Wn n s ω - W s ω) (V s ω)) =
        (fun s ω ↦ B₃ (Wn n s ω) (V s ω)) - fun s ω ↦ B₃ (W s ω) (V s ω) := by
      ext s ω
      simp
    filter_upwards [hS, (Wn n).ae_integral_stochIntegral hX_rc hX hA hA₄ hB hV,
      stochIntegral_sub hX_rc hX hA₄ (hV.bilin B₃ (Wn n).isStronglyPredictable hC) hU]
      with ω h1 h2 h3 t
    rw [(Wn n).integral_apply_congr h1, h2 t, h_eq, h3 t]
  have h_k (k : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < controlTime A' W k ω →
      stochIntegral B₁ W S 𝓕 P t ω = Z t ω := by
    have hρ := hW.isStoppingTime_controlTime hA' k
    refine ae_eq_of_tendsto_lintegral_iSup (Y := fun n ↦ Wn n ●[B₁] S) (fun n ↦ ?_)
      (hI.mono fun ω hω t _ ↦ hω t) ?_
    · refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖(Wn n ●[B₁] S) t ω - Z t ω‖ₑ ^ 2) ?_
        (fun t ↦ (((Wn n).stronglyMeasurable_integral hS_meas t).sub
          (stronglyMeasurable_stochIntegral hX t)).eNorm.pow_const 2) hρ
      filter_upwards [ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA₄, hU⟩] with ω hω
      exact ((SimpleProcess.isRightContinuous_integral hS_rc (Wn n) ω).sub hω).continuous_comp
        ((ENNReal.continuous_pow 2).comp continuous_eNorm)
    · obtain ⟨C, hC, hWC⟩ := h.exists_controlNormSq_le k
      have h4 : Tendsto (fun n : ℕ ↦ C * (4 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
        rw [← mul_zero C]
        exact ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hC)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
        fun n ↦ ?_
      calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < controlTime A' W k ω),
            ‖(Wn n ●[B₁] S) t ω - Z t ω‖ₑ ^ 2 ∂P
          = ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < controlTime A' W k ω),
            ‖stochIntegral B₄ (fun s ω ↦ B₃ (Wn n s ω - W s ω) (V s ω)) X 𝓕 P t ω‖ₑ ^ 2 ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [h_n n] with ω hω
            simp_rw [hω]
        _ ≤ controlNormSq P A (controlTime A' W k) (fun s ω ↦ B₃ (Wn n s ω - W s ω) (V s ω)) :=
            lintegral_iSup_stochIntegral_le hX_rc hX hA₄ (hUn n) hρ
        _ ≤ controlNormSq P A' (controlTime A' W k) (fun s ω ↦ Wn n s ω - W s ω) :=
            hV.controlNormSq_bilin_le hA.monotone hA.isRightContinuous B₃
              (W := fun s ω ↦ Wn n s ω - W s ω)
              (((Wn n).isStronglyPredictable.mono 𝓕.predictable_le_prod).sub hW_meas) _
        _ ≤ C * 4⁻¹ ^ n := hWC n
  filter_upwards [ae_all_iff.2 h_k] with ω hω t
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA'.monotone hA'.isRightContinuous hW.lintegral_ne_top ω t
  exact hω k t hk

end Assoc

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped ProbabilityTheory.SimpleProcess

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {A : ℕ → Ω → ℝ} {V : ℕ → Ω → E}
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) (W : SimpleProcess ℝ 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, (W ●[ContinuousLinearMap.lsmul ℝ ℝ] stochIntegral B V X 𝓕 P) t ω =
      stochIntegral B (fun s ω ↦ ContinuousLinearMap.lsmul ℝ ℝ (W s ω) (V s ω)) X 𝓕 P t ω :=
  W.ae_integral_stochIntegral (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX hA hA
    (by simp [map_smul]) hV

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E}
    {S : ℝ≥0 → Ω → G} (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) (hS_rc : ∀ ω, IsRightContinuous (S · ω))
    (hS_meas : ∀ t, StronglyMeasurable (S t))
    (hS : ∀ᵐ ω ∂P, ∀ t, S t ω = stochIntegral B V X 𝓕 P t ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsControlIntegrable 𝓕 (fun t ω ↦ ‖ContinuousLinearMap.lsmul (E := E) ℝ ℝ‖ *
      (A t ω + sqNormIntegral A V t ω)) W) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) W S 𝓕 P t ω =
      stochIntegral B (fun s ω ↦ ContinuousLinearMap.lsmul ℝ ℝ (W s ω) (V s ω)) X 𝓕 P t ω :=
  (ae_stochIntegral_stochIntegral hX_rc hX hA hA (by simp [map_smul]) hV hS_rc hS_meas hS hW).2

end Examples
