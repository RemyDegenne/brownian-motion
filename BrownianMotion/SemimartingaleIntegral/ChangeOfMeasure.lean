/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Corollaries
public import BrownianMotion.SemimartingaleIntegral.IntegralProperties

/-!
# Invariance of the stochastic integral under absolutely continuous changes of measure

Let `Q ≪ P` be finite measures. A semimartingale `X` under `P` with values in a separable Hilbert
space is a semimartingale under `Q` (`IsSemimartingale.of_absolutelyContinuous`, from the
Bichteler–Dellacherie theorem). The integral does not depend on the measure either: `L(X)` under `P`
is contained in `L(X)` under `Q`, and the two integrals are `Q`-indistinguishable. The integral is
thus an object attached to the integrator and the filtration, not to the measure, up to the
null sets.

## Main statements

* `ProbabilityTheory.ae_stochIntegral_of_absolutelyContinuous`: the integrals with respect to a
  process `A` which is a control process for both `P` and `Q` agree `Q`-almost surely.
* `ProbabilityTheory.TendstoEmery.of_absolutelyContinuous`: the convergence in the Émery topology
  under `P` implies the convergence under `Q`.
* `ProbabilityTheory.IsSemimartIntegrable.of_absolutelyContinuous`: `L(X)` under `P` is contained in
  `L(X)` under `Q`, with `Q`-indistinguishable integrals.

## Implementation notes

The integrals of bounded processes agree by the monotone class principle for the processes
integrable with respect to a control process (`IsControlIntegrable.induction`), with the control
process `A_P + A_Q` for control processes `A_P` under `P` and `A_Q` under `Q`. The convergence in
probability under `P` implies the convergence in probability under `Q`, uniformly in the events,
which gives the convergence of the integrals of the truncations in the Émery topology under `Q`.

## References

* P. Protter, *Stochastic Integration and Differential Equations*, Chapters II and IV.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Convergence

variable {ι Ω G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  [IsFiniteMeasure P] [IsFiniteMeasure Q] [NormedAddCommGroup G]

/-- The convergence uniformly on compacts in probability under `P` implies the convergence under
`Q ≪ P`. -/
lemma TendstoUcp.of_absolutelyContinuous {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoUcp P Y Z) (hQP : Q ≪ P) :
    TendstoUcp Q Y Z :=
  fun T ε hε ↦ hQP.tendsto_measure_zero (h T ε hε)

end Convergence

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [𝓕.IsComplete Q]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E} {A : ι → Ω → ℝ}

omit [CompleteSpace F] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [𝓕.IsComplete Q] in
/-- **The integral does not depend on the measure**: for a process `A` which is a control process
of `X` under both `P` and `Q ≪ P`, the integrals under `P` and `Q` of a process integrable with
respect to `A` agree `Q`-almost surely. -/
theorem ae_stochIntegral_of_absolutelyContinuous (hQP : Q ≪ P)
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hAP : IsControlProcess B X A 𝓕 P) (hAQ : IsControlProcess B X A 𝓕 Q)
    (hV : IsControlIntegrable 𝓕 A V) :
    ∀ᵐ ω ∂Q, ∀ t, stochIntegral B V X 𝓕 P t ω = stochIntegral B V X 𝓕 Q t ω := by
  refine IsControlIntegrable.induction
    (p := fun V ↦ ∀ᵐ ω ∂Q, ∀ t, stochIntegral B V X 𝓕 P t ω = stochIntegral B V X 𝓕 Q t ω)
    (fun W ↦ ?_) (fun V₁ V₂ h₁ h₂ hp₁ hp₂ ↦ ?_) (fun V' V Φ hV' hΦ h_le h_lim hp ↦ ?_) hV
  · filter_upwards [hQP.ae_le (stochIntegral_simpleProcess hX_rc hX hAP W),
      stochIntegral_simpleProcess hX_rc hX hAQ W] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  · filter_upwards [hQP.ae_le (stochIntegral_add hX_rc hX hAP h₁ h₂), hp₁, hp₂,
      stochIntegral_add hX_rc hX hAQ h₁ h₂] with ω e e₁ e₂ e₃ t
    rw [e t, e₁ t, e₂ t, e₃ t]
  · have h₁ := (tendstoUcp_stochIntegral hX_rc hX hAP hV' hΦ h_le h_lim).of_absolutelyContinuous hQP
    have h₂ := (tendstoUcp_stochIntegral hX_rc hX hAQ hV' hΦ h_le h_lim).congr
      fun n ↦ (hp n).mono fun ω hω t ↦ (hω t).symm
    exact h₁.ae_eq h₂

/-- **The integral of a locally bounded process does not depend on the measure**: for a process `X`
which is a semimartingale under `P` and under `Q ≪ P`, the integrals under `P` and `Q` of a locally
bounded predictable process agree `Q`-almost surely. -/
theorem IsSemimartingale.ae_stochIntegral_of_absolutelyContinuous (hQP : Q ≪ P)
    (hX : IsSemimartingale X 𝓕 P) (hXQ : IsSemimartingale X 𝓕 Q) (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂Q, ∀ t, stochIntegral B V X 𝓕 P t ω = stochIntegral B V X 𝓕 Q t ω := by
  obtain ⟨AP, hAP⟩ := hX.exists_isControlProcess B
  obtain ⟨AQ, hAQ⟩ := hXQ.exists_isControlProcess B
  have hP := hAP.add_right hAQ.adapted hAQ.nonneg hAQ.monotone hAQ.isRightContinuous
  have hQ := hAQ.add_right hAP.adapted hAP.nonneg hAP.monotone hAP.isRightContinuous
  rw [add_comm] at hQ
  exact _root_.ProbabilityTheory.ae_stochIntegral_of_absolutelyContinuous hQP hX.isRightContinuous
    hX.stronglyMeasurable hP hQ (IsControlIntegrable.of_bddAbove hV h_bdd)

/-- **The convergence in the Émery topology under `P` implies the convergence under `Q ≪ P`**, for
semimartingales under both measures. The integrals of the bounded predictable processes against
`Y n - Z` agree under `P` and `Q`, and their convergence in probability is uniform in the
integrands. -/
lemma TendstoEmery.of_absolutelyContinuous {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Z) (hQP : Q ≪ P) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (hYQ : ∀ n, IsSemimartingale (Y n) 𝓕 Q)
    (hZQ : IsSemimartingale Z 𝓕 Q) :
    TendstoEmery 𝓕 Q Y Z := by
  refine ⟨fun ε hε ↦ hQP.tendsto_measure_zero (h.1 ε hε), fun T ε hε ↦ ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨δ, hδ, hδη⟩ := hQP.exists_pos_measure_lt hη
  filter_upwards [(h.2 T ε hε).eventually (gt_mem_nhds hδ)] with n hn
  refine iSup₂_le fun K hK ↦ iSup_le fun hK_le ↦ ?_
  have hD : IsSemimartingale (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P := (hY n).sub hZ
  have hDQ : IsSemimartingale (fun t ω ↦ Y n t ω - Z t ω) 𝓕 Q := (hYQ n).sub hZQ
  have h_eq := hD.ae_stochIntegral_of_absolutelyContinuous (B := ContinuousLinearMap.lsmul ℝ ℝ)
    hQP hDQ hK fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩
  have hPK : P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
      (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P t ω‖ₑ} < δ := by
    refine lt_of_le_of_lt ?_ hn
    exact le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl)
  refine (measure_congr ?_).trans_le (hδη _ hPK).le
  filter_upwards [h_eq] with ω hω
  simp only [hω]

/-- **The integral does not depend on the measure**: for finite measures `Q ≪ P` such that the
filtration is complete for `Q`, a semimartingale `X` under `P` with values in a separable Hilbert
space, and a process `V ∈ L(X)` under `P`, with integral in a separable Hilbert space, `V ∈ L(X)`
under `Q` and the integrals under `P` and `Q` are `Q`-indistinguishable. -/
theorem IsSemimartIntegrable.of_absolutelyContinuous [TopologicalSpace.SeparableSpace F]
    [TopologicalSpace.SeparableSpace G] (hQP : Q ≪ P) (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) :
    IsSemimartIntegrable B V X 𝓕 Q ∧
      ∀ᵐ ω ∂Q, ∀ t, (V ●[B; 𝓕, Q] X) t ω = (V ●[B; 𝓕, P] X) t ω := by
  have hV_pred := hV.isStronglyPredictable
  have hXQ := hX.of_absolutelyContinuous hQP
  have hZ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  have hZQ := hZ.of_absolutelyContinuous hQP
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have hYQ (n : ℕ) := (hY n).of_absolutelyContinuous hQP
  have hY_eqQ (n : ℕ) : ∀ᵐ ω ∂Q, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 Q t ω := by
    filter_upwards [hQP.ae_le (hY_eq n), hX.ae_stochIntegral_of_absolutelyContinuous (B := B) hQP
      hXQ (hV_pred.ite_norm_le n)
      fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hT := ((hV.tendstoEmery hY hY_eq).of_absolutelyContinuous hQP hY hZ hYQ hZQ)
  have hint := IsSemimartIntegrable.of_tendstoEmery hV_pred hYQ hY_eqQ hZQ hT
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hYQ hY_eqQ hZQ hT] with ω hω t using (hω t).symm⟩

end ProbabilityTheory
