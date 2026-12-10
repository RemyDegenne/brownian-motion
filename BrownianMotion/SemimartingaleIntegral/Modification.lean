/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Characterization
public import BrownianMotion.SemimartingaleIntegral.SemimartingaleControl

/-! # The integral against an almost surely right-continuous process

The construction of the integral with respect to control processes (`stochIntegral`) assumes that
every path of the integrator `X` is right-continuous. An integrator whose paths are only almost
surely right-continuous is indistinguishable from a process `Y` with right-continuous paths,
obtained by changing `X` on a measurable null set, and the integrals against `X` and `Y` are
indistinguishable. All the properties of the integral therefore hold for almost surely
right-continuous integrators; this file states the main ones.

## Main statements

* `ProbabilityTheory.exists_isRightContinuous_ae_eq`: an almost surely right-continuous process
  with strongly measurable values is indistinguishable from a right-continuous one.
* `ProbabilityTheory.ae_stochIntegral_eq_of_ae_eq`: the integrals against indistinguishable
  integrators are indistinguishable, as soon as one of them is right-continuous.
* `ProbabilityTheory.IsApproxSeq.ae_tendsto_stochIntegral_of_ae`: the characterization of the
  integral as the limit of the elementary integrals of an approximating sequence.
* `ProbabilityTheory.stochIntegral_add_of_ae`, `ProbabilityTheory.stochIntegral_smul_of_ae`,
  `ProbabilityTheory.tendstoUcp_stochIntegral_of_ae`,
  `ProbabilityTheory.isElementaryIntegralExtension_stochIntegral_of_ae`: linearity, dominated
  convergence and the characterization of the integral as an extension of the elementary
  integral.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X Y : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

omit [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedSpace ℝ F] in
/-- **Right-continuous modification**: a process with almost surely right-continuous paths and
strongly measurable values is indistinguishable from a process with right-continuous paths and
strongly measurable values, equal to `0` on a measurable null set. -/
lemma exists_isRightContinuous_ae_eq (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) :
    ∃ Y : ι → Ω → F, (∀ ω, IsRightContinuous (Y · ω)) ∧ (∀ t, StronglyMeasurable (Y t)) ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  classical
  obtain ⟨S, hS_sub, hS_meas, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hX_rc)
  refine ⟨fun t ω ↦ if ω ∈ S then 0 else X t ω, fun ω ↦ ?_, fun t ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ S
    · simp only [hω, ite_true]
      exact IsRightContinuous.const
    · simp only [hω, ite_false]
      exact not_not.1 fun h ↦ hω (hS_sub h)
  · exact StronglyMeasurable.ite hS_meas stronglyMeasurable_const (hX t)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with ω hω t
    simp [hω]

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] [NormedSpace ℝ F] in
/-- Indistinguishable processes have indistinguishable increments from `⊥`. -/
lemma ae_sub_bot_eq_of_ae_eq (hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω - Y ⊥ ω = X t ω - X ⊥ ω := by
  filter_upwards [hXY] with ω hω t
  rw [hω t, hω ⊥]

/-- **The integral against indistinguishable integrators**: if `X` and `Y` are indistinguishable
and `Y` has right-continuous paths and strongly measurable values, the integrals against `X` and
`Y` are indistinguishable. No integrability of `V` is assumed: both integrals vanish if `V` has no
approximating sequence. -/
theorem ae_stochIntegral_eq_of_ae_eq [IsFiniteMeasure P]
    (hY_rc : ∀ ω, IsRightContinuous (Y · ω)) (hY : ∀ t, StronglyMeasurable (Y t))
    (hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓕 P t ω = stochIntegral B V Y 𝓕 P t ω := by
  by_cases hex : ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), IsApproxSeq B X A V W P
  · -- the chosen approximating sequence for `X` is one for `Y`
    have h₀ : IsApproxSeq B X hex.choose V hex.choose_spec.choose P := hex.choose_spec.choose_spec
    have h_def : stochIntegral B V X 𝓕 P =
        fun t ω ↦ limUnder atTop fun n ↦ (hex.choose_spec.choose n ●[B] X) t ω := by
      rw [stochIntegral, dite_eq_left hex]
    filter_upwards [(h₀.congr (ae_sub_bot_eq_of_ae_eq hXY)).ae_tendsto_stochIntegral hY_rc hY,
      hXY] with ω hω hXYω t
    have h_eq (n : ℕ) : (hex.choose_spec.choose n ●[B] X) t ω
        = (hex.choose_spec.choose n ●[B] Y) t ω :=
      (hex.choose_spec.choose n).integral_apply_eq_of_sub_bot (fun s ↦ by rw [hXYω s, hXYω ⊥]) t
    rw [h_def]
    simp_rw [h_eq]
    exact (hω t).limUnder_eq
  · -- otherwise neither integral is defined
    have hex' : ¬ ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), IsApproxSeq B Y A V W P :=
      fun ⟨A, W, h⟩ ↦ hex ⟨A, W, h.congr (ae_sub_bot_eq_of_ae_eq
        (hXY.mono fun ω h t ↦ (h t).symm))⟩
    refine ae_of_all _ fun ω t ↦ ?_
    simp only [stochIntegral, hex, hex', ↓reduceDIte]

/-- **Characterization of the stochastic integral, for an almost surely right-continuous
integrator**: for every control process of `X` and every approximating sequence `W` of `V`, the
elementary integrals `W n ●[B] X` converge almost surely to the stochastic integral, for all
`t`. -/
theorem IsApproxSeq.ae_tendsto_stochIntegral_of_ae [IsFiniteMeasure P]
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    {W : ℕ → SimpleProcess E 𝓕} (h : IsApproxSeq B X A V W P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop
      (𝓝 (stochIntegral B V X 𝓕 P t ω)) := by
  obtain ⟨Y, hY_rc, hY, hXY⟩ := exists_isRightContinuous_ae_eq hX_rc hX
  have hYX := ae_sub_bot_eq_of_ae_eq hXY
  filter_upwards [(h.congr hYX).ae_tendsto_stochIntegral hY_rc hY,
    ae_stochIntegral_eq_of_ae_eq (B := B) (V := V) (𝓕 := 𝓕) hY_rc hY hXY, hXY]
    with ω h_lim h_eq hω t
  rw [h_eq t]
  simp_rw [(W _).integral_apply_eq_of_sub_bot (Y := X) (X := Y) (fun s ↦ by rw [hω s, hω ⊥])]
  exact h_lim t

/-- **Additivity of the stochastic integral, for an almost surely right-continuous integrator.** -/
theorem stochIntegral_add_of_ae [IsFiniteMeasure P]
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {V₁ V₂ : ι → Ω → E} (hV₁ : IsControlIntegrable 𝓕 A V₁)
    (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (V₁ + V₂) X 𝓕 P t ω =
      stochIntegral B V₁ X 𝓕 P t ω + stochIntegral B V₂ X 𝓕 P t ω := by
  obtain ⟨Y, hY_rc, hY, hXY⟩ := exists_isRightContinuous_ae_eq hX_rc hX
  have hYX := ae_sub_bot_eq_of_ae_eq hXY
  filter_upwards [stochIntegral_add hY_rc hY (hA.congr hYX) hV₁ hV₂,
    ae_stochIntegral_eq_of_ae_eq (B := B) (V := V₁ + V₂) (𝓕 := 𝓕) hY_rc hY hXY,
    ae_stochIntegral_eq_of_ae_eq (B := B) (V := V₁) (𝓕 := 𝓕) hY_rc hY hXY,
    ae_stochIntegral_eq_of_ae_eq (B := B) (V := V₂) (𝓕 := 𝓕) hY_rc hY hXY]
    with ω h h₀ h₁ h₂ t
  rw [h₀ t, h₁ t, h₂ t, h t]

/-- **Homogeneity of the stochastic integral, for an almost surely right-continuous
integrator.** -/
theorem stochIntegral_smul_of_ae [IsFiniteMeasure P]
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (c • V) X 𝓕 P t ω = c • stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨Y, hY_rc, hY, hXY⟩ := exists_isRightContinuous_ae_eq hX_rc hX
  have hYX := ae_sub_bot_eq_of_ae_eq hXY
  filter_upwards [stochIntegral_smul hY_rc hY (hA.congr hYX) hV c,
    ae_stochIntegral_eq_of_ae_eq (B := B) (V := c • V) (𝓕 := 𝓕) hY_rc hY hXY,
    ae_stochIntegral_eq_of_ae_eq (B := B) (V := V) (𝓕 := 𝓕) hY_rc hY hXY]
    with ω h h₀ h₁ t
  rw [h₀ t, h₁ t, h t]

/-- **Dominated convergence theorem in ucp, for an almost surely right-continuous integrator**: if
predictable processes `Vₙ` converge pointwise to `V` and are dominated by a process `Φ` integrable
with respect to a control process of `X`, then `∫ B (Vₙ, dX) → ∫ B (V, dX)` in ucp. -/
theorem tendstoUcp_stochIntegral_of_ae [IsFiniteMeasure P]
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    TendstoUcp P (fun n ↦ stochIntegral B (V' n) X 𝓕 P) (stochIntegral B V X 𝓕 P) := by
  obtain ⟨Y, hY_rc, hY, hXY⟩ := exists_isRightContinuous_ae_eq hX_rc hX
  have hYX := ae_sub_bot_eq_of_ae_eq hXY
  have h := (tendstoUcp_stochIntegral hY_rc hY (hA.congr hYX) hV' hΦ h_le h_lim).congr
    fun n ↦ (ae_stochIntegral_eq_of_ae_eq (B := B) (V := V' n) (𝓕 := 𝓕) hY_rc hY hXY).mono
      fun ω h t ↦ (h t).symm
  intro T ε hε
  refine (h T ε hε).congr fun n ↦ measure_congr ?_
  filter_upwards [ae_stochIntegral_eq_of_ae_eq (B := B) (V := V) (𝓕 := 𝓕) hY_rc hY hXY]
    with ω hω
  simp_rw [hω]

/-- **Characterization of the stochastic integral, for an almost surely right-continuous
integrator**: the stochastic integral is an extension of the elementary integral (linear,
respecting indistinguishability and satisfying the dominated convergence theorem) on the
processes integrable with respect to a control process `A` of `X`; by
`ProbabilityTheory.IsElementaryIntegralExtension.ae_eq_stochIntegral`, applied to a
right-continuous modification of `X`, it is the only one. -/
theorem isElementaryIntegralExtension_stochIntegral_of_ae [IsFiniteMeasure P]
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) :
    IsElementaryIntegralExtension B X 𝓕 P (fun V ↦ stochIntegral B V X 𝓕 P)
      {V | IsControlIntegrable 𝓕 A V} := by
  obtain ⟨Y, hY_rc, hY, hXY⟩ := exists_isRightContinuous_ae_eq hX_rc hX
  have hYX := ae_sub_bot_eq_of_ae_eq hXY
  have hext := isElementaryIntegralExtension_stochIntegral hY_rc hY (hA.congr hYX)
  have h_eq (V : ι → Ω → E) := ae_stochIntegral_eq_of_ae_eq (B := B) (V := V) (𝓕 := 𝓕) hY_rc hY hXY
  refine ⟨hext.mem_simple, fun W ↦ ?_, hext.add_mem, fun h₁ h₂ ↦ ?_, hext.smul_mem,
    fun c h ↦ ?_, fun h₁ h₂ h₁₂ ↦ ?_, hext.mem_of_tendsto, fun {V'} {V₀} {Φ} hV' hΦ h_le h_lim ↦ ?_⟩
  · filter_upwards [hext.simple W, h_eq W, hXY] with ω h₁ h₂ hω t
    rw [h₂ t, h₁ t]
    exact W.integral_apply_eq_of_sub_bot (fun s ↦ by rw [hω s, hω ⊥]) t
  · filter_upwards [hext.add h₁ h₂, h_eq (_ + _), h_eq _, h_eq _] with ω h e e₁ e₂ t
    rw [e t, e₁ t, e₂ t, h t]
  · filter_upwards [hext.smul c h, h_eq (c • _), h_eq _] with ω h e e₁ t
    rw [e t, e₁ t, h t]
  · filter_upwards [hext.congr h₁ h₂ h₁₂, h_eq _, h_eq _] with ω h e₁ e₂ t
    rw [e₁ t, e₂ t, h t]
  · have h := (hext.tendstoUcp hV' hΦ h_le h_lim).congr fun n ↦ (h_eq _).mono
      fun ω h t ↦ (h t).symm
    intro T ε hε
    refine (h T ε hε).congr fun n ↦ measure_congr ?_
    filter_upwards [h_eq V₀] with ω hω
    simp_rw [hω]

end ProbabilityTheory
