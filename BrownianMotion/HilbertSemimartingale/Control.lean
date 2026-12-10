/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.HilbertSemimartingale.Decomposition
public import BrownianMotion.SemimartingaleIntegral.StoppedProcessBefore

/-!
# Hilbert-valued processes with a control process are semimartingales

An adapted process with càdlàg paths and values in a separable Hilbert space `H`, which has a
control process for the elementary integral of simple processes with values in the dual `H →L[ℝ] ℝ`,
is a semimartingale (Métivier, 23.14). Together with the existence of control processes for
semimartingales (`IsSemimartingale.exists_isControlProcess`), this characterizes the `H`-valued
semimartingales.

The process `X - X_⊥`, stopped strictly before the first time at which the control process or the
norm of `X - X_⊥` reaches `k`, is a bounded quasimartingale
(`IsControlProcess.isQuasimartingale_stoppedProcessBefore`), hence a semimartingale
(`IsQuasimartingale.isSemimartingale`). Adding back the jump and localizing gives the result.

For `H = ℝ`, the real integrands and the integrands in `ℝ →L[ℝ] ℝ` give the same elementary
integrals, so that a real adapted càdlàg process with a control process for the real integrands is
a semimartingale (Métivier, 23.11). The class of integrators of the control-process construction of
the stochastic integral cannot be enlarged.

## Main statements

* `IsControlProcess.isQuasimartingale_stoppedProcessBefore`: a bounded process vanishing at `⊥` and
  stopped strictly before the first time at which a control process reaches `k` is a
  quasimartingale.
* `IsControlProcess.isSemimartingale_eval`: an adapted càdlàg process with values in a separable
  Hilbert space which has a control process is a semimartingale.
* `isSemimartingale_iff_exists_isControlProcess_eval`: an adapted càdlàg process with values in a
  separable Hilbert space is a semimartingale if and only if it has a control process.
* `IsControlProcess.isSemimartingale`, `isSemimartingale_iff_exists_isControlProcess`: the same for
  real processes and real integrands.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.11 and 23.14.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology Function

namespace ProbabilityTheory

open scoped SimpleProcess

variable {ι Ω F H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} {A : ι → Ω → ℝ}

/-- For a control process `A` of a process `X` with values in a normed space `F`, for the
elementary integral of simple processes with values in the dual of `F`, the process `X` stopped
strictly before a stopping time `τ`, which is at most the first time at which `A` reaches `k` and
such that the stopped process is bounded, is a quasimartingale. -/
lemma IsControlProcess.isQuasimartingale_stoppedProcessBefore [𝓕.IsRightContinuous]
    [𝓕.IsComplete P] [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ι → Ω → F}
    (hA : IsControlProcess (.id ℝ (F →L[ℝ] ℝ)) X A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (k : ℕ)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hτk : ∀ ω, τ ω ≤ controlTime A (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) k ω) {c : ℝ}
    (h_bdd : ∀ t ω, ‖stoppedProcessBefore X τ t ω‖ ≤ c) :
    IsQuasimartingale 𝓕 (stoppedProcessBefore X τ) P := by
  have hY_adapted : StronglyAdapted 𝓕 (stoppedProcessBefore X τ) := by
    have h_stop : StronglyAdapted 𝓕 (MeasureTheory.stoppedProcess X τ) :=
      (hX.isStronglyProgressive_of_rightContinuous fun ω ↦
        (hX_cadlag ω).isRightContinuous).stronglyAdapted_stoppedProcess hτ
    have h_jump : StronglyAdapted 𝓕 (singleJump τ (jumpAt X τ)) :=
      stronglyAdapted_singleJump hτ (hX.stronglyMeasurable_jumpAt P hX_cadlag hτ)
    exact fun t ↦ (h_stop t).sub (h_jump t)
  have h_ne_top : (1 + (k : ℝ≥0∞) ^ 2) * P univ ≠ ∞ := by finiteness
  refine ⟨hY_adapted, fun t ↦ ?_,
    fun t ↦ ⟨((1 + (k : ℝ≥0∞) ^ 2) * P univ).toReal, fun V hV ↦ ?_⟩⟩
  · exact Integrable.of_bound ((hY_adapted t).mono (𝓕.le t)).aestronglyMeasurable c
      (ae_of_all _ (h_bdd t))
  · calc P[(V ●L stoppedProcessBefore X τ) t]
        ≤ ‖P[(V ●L stoppedProcessBefore X τ) t]‖ := Real.le_norm_self _
      _ ≤ (∫⁻ ω, ENNReal.ofReal ‖(V ●L stoppedProcessBefore X τ) t ω‖ ∂P).toReal :=
          norm_integral_le_lintegral_norm _
      _ ≤ ((1 + (k : ℝ≥0∞) ^ 2) * P univ).toReal := by
          simp_rw [ofReal_norm]
          exact ENNReal.toReal_mono h_ne_top
            (hA.lintegral_enorm_integral_stoppedProcessBefore_le hX_cadlag k hτ hτk V hV t)
    exact le_rfl

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → H}

/-- **A Hilbert-valued process with a control process is a semimartingale** (Métivier, 23.14): an
adapted process with càdlàg paths and values in a separable Hilbert space `H`, which has a control
process for the elementary integral of simple processes with values in `H →L[ℝ] ℝ`, is a
semimartingale. -/
theorem IsControlProcess.isSemimartingale_eval
    (hA : IsControlProcess (.id ℝ (H →L[ℝ] ℝ)) X A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P := by
  -- reduction to a process vanishing at `⊥`
  set Y : ι → Ω → H := fun t ω ↦ X t ω - X ⊥ ω
  have hY_adapted : StronglyAdapted 𝓕 Y := fun t ↦ (hX t).sub ((hX ⊥).mono (𝓕.mono bot_le))
  have hY_cadlag (ω : Ω) : IsCadlag (Y · ω) := (hX_cadlag ω).sub IsCadlag.const
  have hY_bot (ω : Ω) : Y ⊥ ω = 0 := sub_self _
  have hAY : IsControlProcess (.id ℝ (H →L[ℝ] ℝ)) Y A 𝓕 P := hA.sub_const (X ⊥)
  suffices hY : IsSemimartingale Y 𝓕 P by
    have h_eq : X = Y + fun _ ↦ X ⊥ := by
      ext t ω
      simp [Y]
    rw [h_eq]
    exact hY.add ((hasFiniteVariation_const_fun (X ⊥)).isSemimartingale
      fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le))
  -- the first times at which the control process or the norm of `Y` reaches `k`
  set ρ : ℕ → Ω → WithTop ι := fun k ↦ controlTime A (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) k
  have hρ_loc : IsLocalizingSequence 𝓕 ρ P :=
    ⟨⟨fun k ↦ isStoppingTime_controlTime hA.adapted hA.monotone hA.isRightContinuous
      (isStronglyProgressive_const _ _)
      (lintegral_one_Ioc_ne_top hA.monotone hA.isRightContinuous) k,
      ae_of_all _ fun ω ↦ (WithTop.tendsto_nhds_top_iff _).2 fun t ↦ eventually_lt_controlTime
        hA.monotone hA.isRightContinuous
        (lintegral_one_Ioc_ne_top hA.monotone hA.isRightContinuous) ω t⟩,
      ae_of_all _ fun ω ↦ monotone_controlTime A _ ω⟩
  set π : ℕ → Ω → WithTop ι := fun k ↦ leastGE (fun t ω ↦ ‖Y t ω‖) k
  have hπ_loc : IsLocalizingSequence 𝓕 π P :=
    isLocalizingSequence_leastGE 𝓕 (fun t ↦ (hY_adapted t).norm) fun ω ↦ (hY_cadlag ω).norm
  set σ : ℕ → Ω → WithTop ι := min ρ π
  have hσ_loc : IsLocalizingSequence 𝓕 σ P := hρ_loc.min hπ_loc
  have hσ (k : ℕ) : IsStoppingTime 𝓕 (σ k) := hσ_loc.isStoppingTime k
  -- `Y` stopped at `σ k` is a semimartingale
  have h_stop (k : ℕ) : IsSemimartingale (MeasureTheory.stoppedProcess Y (σ k)) 𝓕 P := by
    have hbdd (t : ι) (ω : Ω) : ‖stoppedProcessBefore Y (σ k) t ω‖ ≤ k := by
      refine norm_stoppedProcessBefore_le (hY_cadlag ω) (hY_bot ω) (Nat.cast_nonneg k)
        (fun s hs ↦ ?_) t
      have h := Function.notMem_of_lt_hittingAfter (f := fun t ↦ ‖Y t ω‖)
        (A := Set.Ici ((k : ℕ) : ℝ)) bot_le (hs.trans_le (min_le_right (ρ k ω) (π k ω)))
      simp only [Set.mem_Ici, not_le] at h
      exact h.le
    have hZ := (hAY.isQuasimartingale_stoppedProcessBefore hY_adapted hY_cadlag k (hσ k)
      (fun ω ↦ min_le_left (ρ k ω) (π k ω)) hbdd).isSemimartingale
      (fun ω ↦ isCadlag_stoppedProcessBefore (hY_cadlag ω))
    have hJ : IsSemimartingale (singleJump (σ k) (jumpAt Y (σ k))) 𝓕 P :=
      (hasFiniteVariation_singleJump _ _).isSemimartingale (stronglyAdapted_singleJump (hσ k)
        (hY_adapted.stronglyMeasurable_jumpAt P hY_cadlag (hσ k)))
    have h_eq : MeasureTheory.stoppedProcess Y (σ k)
        = stoppedProcessBefore Y (σ k) + singleJump (σ k) (jumpAt Y (σ k)) := by
      simp [stoppedProcessBefore]
    rw [h_eq]
    exact hZ.add hJ
  refine isSemimartingale_of_locally hY_adapted hY_cadlag ⟨σ, hσ_loc, fun k ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator, ← stopIndicator_stoppedProcess]
  exact (h_stop k).stopIndicator (hσ k)

/-- **Characterization of Hilbert-valued semimartingales by control processes** (Métivier, 23.14):
an adapted process with càdlàg paths and values in a separable Hilbert space `H` is a semimartingale
if and only if it has a control process for the elementary integral of simple processes with values
in `H →L[ℝ] ℝ`. -/
theorem isSemimartingale_iff_exists_isControlProcess_eval (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (.id ℝ (H →L[ℝ] ℝ)) X A 𝓕 P :=
  ⟨fun h ↦ h.exists_isControlProcess _, fun ⟨_, hA⟩ ↦ hA.isSemimartingale_eval hX hX_cadlag⟩

section Real

variable {X : ι → Ω → ℝ}

/-- **A process with a control process is a semimartingale** (Métivier, 23.11): a real adapted
process with càdlàg paths which has a control process for the elementary integral is a
semimartingale. This is the case `H = ℝ` of `IsControlProcess.isSemimartingale_eval`. -/
theorem IsControlProcess.isSemimartingale
    (hA : IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P) (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P := by
  refine IsControlProcess.isSemimartingale_eval (A := A) ?_ hX hX_cadlag
  have h_eq : (ContinuousLinearMap.mul ℝ ℝ).comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      = ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ) := by
    ext φ
    simp
  rw [← h_eq]
  exact hA.comp_left _ fun φ ↦ (φ.le_opNorm 1).trans (by simp)

/-- **Characterization of real semimartingales by control processes** (Métivier, 23.11 and 23.14):
a real adapted process with càdlàg paths is a semimartingale if and only if it has a control
process for the elementary integral. -/
theorem isSemimartingale_iff_exists_isControlProcess (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  ⟨fun h ↦ h.exists_isControlProcess _, fun ⟨_, hA⟩ ↦ hA.isSemimartingale hX hX_cadlag⟩

end Real

end ProbabilityTheory

section Examples

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  isSemimartingale_iff_exists_isControlProcess hX hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ A, IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) X A 𝓕 P :=
  isSemimartingale_iff_exists_isControlProcess hX hX_cadlag

end Examples
