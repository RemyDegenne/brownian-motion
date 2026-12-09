/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Induction

/-! # Linearity of the stochastic integral

The linearity of the stochastic integral in the integrand, for integrands which are integrable with
respect to a common control process, is proved in `BrownianMotion/Integral/Properties.lean`. Here we
prove:

* the linearity in the integrator: if `A₁` controls `X₁`, `A₂` controls `X₂` and `V` is integrable
  with respect to `A₁` and to `A₂`, then `∫ B (V, d(X₁ + X₂)) = ∫ B (V, dX₁) + ∫ B (V, dX₂)`;
* the homogeneity in the integrator: `∫ B (V, d(c • X)) = c • ∫ B (V, dX)`;
* locally bounded predictable processes are integrable with respect to every control process; in
  particular the sum of an `X`-integrable process and of a locally bounded predictable process is
  `X`-integrable, and the integral is additive.

## Main statements

* `ProbabilityTheory.IsControlIntegrable.of_bddAbove`: a predictable process with paths bounded on
  every interval `Iic t` is integrable with respect to every process.
* `ProbabilityTheory.IsStochIntegrable.add_of_bddAbove`: additivity of the integral for an
  `X`-integrable process and a locally bounded predictable process.
* `ProbabilityTheory.stochIntegral_add_right`: additivity in the integrator.
* `ProbabilityTheory.stochIntegral_smul_right`: homogeneity in the integrator.

## Implementation notes

We do not know whether the sum of two `X`-integrable processes, integrable with respect to two
different control processes `A₁` and `A₂`, is `X`-integrable: the natural common control process
`A₁ + A₂` requires the integrability of each process with respect to both control processes. This
is the reason why the linearity statements assume integrability with respect to common control
processes (or local boundedness).

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §24.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section ControlNorm

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E]
  {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- The Stieltjes measure of `c f` is `c` times the Stieltjes measure of `f`, for `c ≥ 0`. -/
lemma stieltjesMeasureOfMono_const_mul_of_nonneg {f : ι → ℝ} (hf : Monotone f)
    (hf_rc : IsRightContinuous f) {c : ℝ} (hc : 0 ≤ c) :
    stieltjesMeasureOfMono (fun t ↦ c * f t) = ENNReal.ofReal c • stieltjesMeasureOfMono f := by
  have h := stieltjesMeasureOfMono_const_mul c.toNNReal hf hf_rc
  rw [Real.coe_toNNReal c hc] at h
  rw [h]
  rfl

/-- The squared control seminorm for the control process `c A` is `c²` times the squared control
seminorm for `A`. -/
lemma controlNormSq_const_mul (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {c : ℝ} (hc : 0 ≤ c) (τ : Ω → WithTop ι)
    (V : ι → Ω → E) :
    controlNormSq P (fun t ω ↦ c * A t ω) τ V = ENNReal.ofReal c ^ 2 * controlNormSq P A τ V := by
  have h_meas (ω : Ω) := stieltjesMeasureOfMono_const_mul_of_nonneg (hA_mono ω) (hA_rc ω) hc
  simp_rw [controlNormSq, leftValue_const_mul hc, h_meas, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  congr with ω
  ring

/-- A process integrable with respect to `A` is integrable with respect to `c A`, for `c ≥ 0`. -/
lemma IsControlIntegrable.const_mul_control (hV : IsControlIntegrable 𝓕 A V)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) {c : ℝ}
    (hc : 0 ≤ c) :
    IsControlIntegrable 𝓕 (fun t ω ↦ c * A t ω) V where
  isStronglyPredictable := hV.isStronglyPredictable
  lintegral_ne_top ω t := by
    rw [stieltjesMeasureOfMono_const_mul_of_nonneg (hA_mono ω) (hA_rc ω) hc, Measure.restrict_smul,
      lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hV.lintegral_ne_top ω t)

/-- A predictable process with paths bounded on every interval `Iic t` (a locally bounded
predictable process) is integrable with respect to every process. -/
lemma IsControlIntegrable.of_bddAbove (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    IsControlIntegrable 𝓕 A V where
  isStronglyPredictable := hV
  lintegral_ne_top ω t := by
    obtain ⟨C, hC⟩ := h_bdd ω t
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc ⊥ t, ENNReal.ofReal C ^ 2
      ∂(stieltjesMeasureOfMono (A · ω))) ?_ (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_)
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (by finiteness) measure_Ioc_lt_top.ne
    · gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC ⟨s, hs.2, rfl⟩)

/-- On an index whose intervals `Iic t` are finite (such as `ℕ`), every predictable process is
integrable with respect to every process: its paths are bounded on each `Iic t`. -/
lemma IsControlIntegrable.of_locallyFiniteOrderBot [LocallyFiniteOrderBot ι]
    (hV : IsStronglyPredictable 𝓕 V) :
    IsControlIntegrable 𝓕 A V :=
  .of_bddAbove hV fun _ t ↦ ((Set.finite_Iic t).image _).bddAbove

end ControlNorm

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X X₁ X₂ : ι → Ω → F} {A A₁ A₂ : ι → Ω → ℝ} {V V₁ V₂ : ι → Ω → E}

section LocallyBounded

omit [CompleteSpace G] in
/-- A locally bounded predictable process is `X`-integrable for every process `X` which has a
control process. -/
lemma isStochIntegrable_of_bddAbove (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    IsStochIntegrable B V X 𝓕 P :=
  ⟨A, hA, .of_bddAbove hV h_bdd⟩

/-- **Additivity of the stochastic integral** for an `X`-integrable process `V₁` and a locally
bounded predictable process `V₂`: the sum is `X`-integrable and its integral is the sum of the
integrals. -/
theorem IsStochIntegrable.add_of_bddAbove [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hV₁ : IsStochIntegrable B V₁ X 𝓕 P) (hV₂ : IsStronglyPredictable 𝓕 V₂)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V₂ s ω‖) '' Iic t)) :
    IsStochIntegrable B (V₁ + V₂) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B (V₁ + V₂) X 𝓕 P t ω =
        stochIntegral B V₁ X 𝓕 P t ω + stochIntegral B V₂ X 𝓕 P t ω := by
  obtain ⟨A, hA, hV₁⟩ := hV₁
  have hV₂' : IsControlIntegrable 𝓕 A V₂ := .of_bddAbove hV₂ h_bdd
  exact ⟨⟨A, hA, hV₁.add hV₂'⟩, stochIntegral_add hX_rc hX hA hV₁ hV₂'⟩

end LocallyBounded

section Integrator

/-- **Additivity of the stochastic integral in the integrator**: if `A₁` controls `X₁`, `A₂`
controls `X₂` and `V` is integrable with respect to `A₁` and to `A₂`, then `V` is
`(X₁ + X₂)`-integrable and `∫ B (V, d(X₁ + X₂)) = ∫ B (V, dX₁) + ∫ B (V, dX₂)`, up to
indistinguishability. -/
theorem stochIntegral_add_right [IsFiniteMeasure P]
    (hX₁_rc : ∀ ω, IsRightContinuous (X₁ · ω)) (hX₁ : ∀ t, StronglyMeasurable (X₁ t))
    (hX₂_rc : ∀ ω, IsRightContinuous (X₂ · ω)) (hX₂ : ∀ t, StronglyMeasurable (X₂ t))
    (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P) (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P)
    (hV₁ : IsControlIntegrable 𝓕 A₁ V) (hV₂ : IsControlIntegrable 𝓕 A₂ V) :
    IsStochIntegrable B V (X₁ + X₂) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (X₁ + X₂) 𝓕 P t ω =
        stochIntegral B V X₁ 𝓕 P t ω + stochIntegral B V X₂ 𝓕 P t ω := by
  -- the common control process `C = A₁ + A₂` of `X₁` and `X₂`
  set C := A₁ + A₂ with hC_def
  have hC₁ : IsControlProcess B X₁ C 𝓕 P :=
    hA₁.add_right hA₂.adapted hA₂.nonneg hA₂.monotone hA₂.isRightContinuous
  have hC₂ : IsControlProcess B X₂ C 𝓕 P := by
    rw [hC_def, add_comm]
    exact hA₂.add_right hA₁.adapted hA₁.nonneg hA₁.monotone hA₁.isRightContinuous
  have hVC : IsControlIntegrable 𝓕 C V := hV₁.add_control hV₂ hA₁.monotone hA₁.isRightContinuous
    hA₂.monotone hA₂.isRightContinuous
  -- the control process `4 C` of `X₁ + X₂`
  have hD : IsControlProcess B (X₁ + X₂) (fun t ω ↦ 4 * C t ω) 𝓕 P := by
    have h := hC₁.add hX₁_rc hX₁ hC₂
    have h_eq : (fun t ω ↦ 2 * (C t ω + C t ω)) = fun t ω ↦ 4 * C t ω := by
      ext t ω
      ring
    rwa [h_eq] at h
  have hVD : IsControlIntegrable 𝓕 (fun t ω ↦ 4 * C t ω) V :=
    hVC.const_mul_control hC₁.monotone hC₁.isRightContinuous (by norm_num)
  refine ⟨⟨_, hD, hVD⟩, ?_⟩
  obtain ⟨W, h₁⟩ := exists_isApproxSeq hC₁ hVC
  have h₂ : IsApproxSeq B X₂ C V W P := { h₁ with isControlProcess := hC₂ }
  refine (ae_eq_stochIntegral_of_tendsto (X := X₁ + X₂) (fun ω ↦ (hX₁_rc ω).add (hX₂_rc ω))
    (fun t ↦ (hX₁ t).add (hX₂ t)) hD hVD (W := W)
    (Y := fun t ω ↦ stochIntegral B V X₁ 𝓕 P t ω + stochIntegral B V X₂ 𝓕 P t ω) ?_
    (hVC.isStoppingTime_controlTime hC₁)
    (exists_lt_controlTime hC₁.monotone hC₁.isRightContinuous hVC.lintegral_ne_top)
    fun k ↦ ?_).mono fun ω h t ↦ (h t).symm
  · filter_upwards [h₁.ae_tendsto_stochIntegral hX₁_rc hX₁,
      h₂.ae_tendsto_stochIntegral hX₂_rc hX₂] with ω h1 h2 t
    simp_rw [SimpleProcess.integral_add_right, Pi.add_apply]
    exact (h1 t).add (h2 t)
  · obtain ⟨C', hC', hW⟩ := h₁.exists_controlNormSq_le k
    have h_upper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal 4 ^ 2 * (C' * (4 : ℝ≥0∞)⁻¹ ^ n)) atTop
        (𝓝 0) := by
      rw [← mul_zero (ENNReal.ofReal 4 ^ 2), ← mul_zero C']
      exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hC'))
        (Or.inr (by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [controlNormSq_const_mul hC₁.monotone hC₁.isRightContinuous (by norm_num)]
    gcongr
    exact hW n

/-- **Homogeneity of the stochastic integral in the integrator**: `V` is `(c • X)`-integrable and
`∫ B (V, d(c • X)) = c • ∫ B (V, dX)`, up to indistinguishability. -/
theorem stochIntegral_smul_right [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (c : ℝ) :
    IsStochIntegrable B V (c • X) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (c • X) 𝓕 P t ω = c • stochIntegral B V X 𝓕 P t ω := by
  have hcA := hA.smul c
  have hcV : IsControlIntegrable 𝓕 (fun t ω ↦ |c| * A t ω) V :=
    hV.const_mul_control hA.monotone hA.isRightContinuous (abs_nonneg c)
  refine ⟨⟨_, hcA, hcV⟩, ?_⟩
  obtain ⟨W, h⟩ := exists_isApproxSeq hA hV
  refine (ae_eq_stochIntegral_of_tendsto (X := c • X) (fun ω ↦ (hX_rc ω).continuous_comp
    (continuous_const_smul c)) (fun t ↦ (hX t).const_smul c) hcA hcV (W := W)
    (Y := fun t ω ↦ c • stochIntegral B V X 𝓕 P t ω) ?_
    (hV.isStoppingTime_controlTime hA)
    (exists_lt_controlTime hA.monotone hA.isRightContinuous hV.lintegral_ne_top)
    fun k ↦ ?_).mono fun ω h t ↦ (h t).symm
  · filter_upwards [h.ae_tendsto_stochIntegral hX_rc hX] with ω h1 t
    simp_rw [SimpleProcess.integral_smul_right, Pi.smul_apply]
    exact (h1 t).const_smul c
  · obtain ⟨C, hC, hW⟩ := h.exists_controlNormSq_le k
    have h_upper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal |c| ^ 2 * (C * (4 : ℝ≥0∞)⁻¹ ^ n)) atTop
        (𝓝 0) := by
      rw [← mul_zero (ENNReal.ofReal |c| ^ 2), ← mul_zero C]
      exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hC))
        (Or.inr (by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [controlNormSq_const_mul hA.monotone hA.isRightContinuous (abs_nonneg c)]
    gcongr
    exact hW n

/-- The stochastic integral against `-X` is the opposite of the stochastic integral against `X`. -/
theorem stochIntegral_neg_right [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) :
    IsStochIntegrable B V (-X) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (-X) 𝓕 P t ω = -stochIntegral B V X 𝓕 P t ω := by
  have h := stochIntegral_smul_right hX_rc hX hA hV (-1)
  simp only [neg_smul, one_smul] at h
  exact h

/-- **Linearity of the stochastic integral in the integrator**: if `A₁` controls `X₁`, `A₂`
controls `X₂` and `V` is integrable with respect to `A₁` and to `A₂`, then
`∫ B (V, d(X₁ - X₂)) = ∫ B (V, dX₁) - ∫ B (V, dX₂)`, up to indistinguishability. -/
theorem stochIntegral_sub_right [IsFiniteMeasure P]
    (hX₁_rc : ∀ ω, IsRightContinuous (X₁ · ω)) (hX₁ : ∀ t, StronglyMeasurable (X₁ t))
    (hX₂_rc : ∀ ω, IsRightContinuous (X₂ · ω)) (hX₂ : ∀ t, StronglyMeasurable (X₂ t))
    (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P) (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P)
    (hV₁ : IsControlIntegrable 𝓕 A₁ V) (hV₂ : IsControlIntegrable 𝓕 A₂ V) :
    IsStochIntegrable B V (X₁ - X₂) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (X₁ - X₂) 𝓕 P t ω =
        stochIntegral B V X₁ 𝓕 P t ω - stochIntegral B V X₂ 𝓕 P t ω := by
  have h := stochIntegral_add_right (X₂ := -X₂) hX₁_rc hX₁ (fun ω ↦ (hX₂_rc ω).neg)
    (fun t ↦ (hX₂ t).neg) hA₁ hA₂.neg hV₁ hV₂
  rw [← sub_eq_add_neg] at h
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, (stochIntegral_neg_right hX₂_rc hX₂ hA₂ hV₂).2] with ω h1 h2 t
  rw [h1 t, h2 t, sub_eq_add_neg]

end Integrator

end ProbabilityTheory

section Examples

open ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X₁ X₂ : ℕ → Ω → F} {A₁ A₂ : ℕ → Ω → ℝ} {V : ℕ → Ω → E}
    (hX₁ : ∀ t, StronglyMeasurable (X₁ t)) (hX₂ : ∀ t, StronglyMeasurable (X₂ t))
    (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P) (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P)
    (hV₁ : IsControlIntegrable 𝓕 A₁ V) (hV₂ : IsControlIntegrable 𝓕 A₂ V) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (X₁ + X₂) 𝓕 P t ω =
      stochIntegral B V X₁ 𝓕 P t ω + stochIntegral B V X₂ 𝓕 P t ω :=
  (stochIntegral_add_right (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX₁
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX₂ hA₁ hA₂ hV₁ hV₂).2

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {V₁ V₂ : ℝ≥0 → Ω → E}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hV₁ : IsStochIntegrable B V₁ X 𝓕 P) (hV₂ : IsStronglyPredictable 𝓕 V₂)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V₂ s ω‖) '' Set.Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (V₁ + V₂) X 𝓕 P t ω =
      stochIntegral B V₁ X 𝓕 P t ω + stochIntegral B V₂ X 𝓕 P t ω :=
  (hV₁.add_of_bddAbove hX_rc hX hV₂ h_bdd).2

end Examples
