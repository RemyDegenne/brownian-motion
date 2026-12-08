/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.SimpleProcess
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The elementary stochastic integral of a martingale

The elementary stochastic integral `V ●[B] X` of a simple process `V` against a martingale `X` is a
martingale. This holds for any continuous bilinear map `B : E →L[ℝ] F →L[ℝ] G` between Banach
spaces and for any linearly ordered index with a bottom element, which covers `ℕ` and `ℝ≥0`.

## Main statements

* `Martingale.finsetSum`: a finite sum of martingales is a martingale.
* `Martingale.bilin_sub_min`: if `X` is a martingale, `s ≤ t` and `v` is bounded and
  `𝓕 s`-measurable, then `i ↦ B v (X (min t i) - X (min s i))` is a martingale.
* `SimpleProcess.martingale_integral`: the elementary integral of a martingale is a martingale.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §16 and §23.8.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

variable {ι Ω E κ : Type*} [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

/-- A finite sum of martingales is a martingale. -/
lemma Martingale.finsetSum {s : Finset κ} {X : κ → ι → Ω → E}
    (hX : ∀ k ∈ s, Martingale (X k) 𝓕 P) :
    Martingale (fun i ω ↦ ∑ k ∈ s, X k i ω) 𝓕 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact martingale_zero (E := E) 𝓕 P
  | insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hX k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' ↦ hX k' (Finset.mem_insert_of_mem hk'))

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- One step of a martingale transform: if `X` is a martingale, `s ≤ t`, and `v` is bounded and
`𝓕 s`-measurable, then `i ↦ B v (X (min t i) - X (min s i))` is a martingale. -/
lemma _root_.MeasureTheory.Martingale.bilin_sub_min [Nonempty ι] [SigmaFiniteFiltration P 𝓕]
    (hX : Martingale X 𝓕 P) {s t : ι} (hst : s ≤ t) {v : Ω → E}
    (hv : StronglyMeasurable[𝓕 s] v) {C : ℝ} (hvC : ∀ ω, ‖v ω‖ ≤ C) :
    Martingale (fun i ω ↦ B (v ω) (X (min t i) ω - X (min s i) ω)) 𝓕 P := by
  set Y : ι → Ω → F := fun i ω ↦ X (min t i) ω - X (min s i) ω with hY_def
  have hY : Martingale Y 𝓕 P := by
    have h_eq (r : ι) : stoppedProcess X (fun _ ↦ (r : WithTop ι)) = fun i ↦ X (min r i) := by
      ext i ω
      simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe, min_comm]
    have h := (hX.stoppedProcess_const t).sub (hX.stoppedProcess_const s)
    rwa [h_eq, h_eq] at h
  -- before `s`, the process `Y` vanishes
  have hY_le {i : ι} (hi : i ≤ s) : Y i = 0 := by
    ext ω
    simp [hY_def, min_eq_right hi, min_eq_right (hi.trans hst)]
  have h_int (i : ι) : Integrable (fun ω ↦ B (v ω) (Y i ω)) P := by
    refine Integrable.mono' (((hY.integrable i).norm.const_mul (‖B‖ * C))) ?_
      (ae_of_all _ fun ω ↦ ?_)
    · exact (B.continuous₂.comp_stronglyMeasurable ((hv.mono (𝓕.le s)).prodMk
        ((hY.stronglyAdapted i).mono (𝓕.le i)))).aestronglyMeasurable
    · calc ‖B (v ω) (Y i ω)‖ ≤ ‖B‖ * ‖v ω‖ * ‖Y i ω‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * C * ‖Y i ω‖ := by gcongr; exact hvC ω
  change Martingale (fun i ω ↦ B (v ω) (Y i ω)) 𝓕 P
  -- the martingale property after `s`, where `v` can be pulled out
  have h_after {i j : ι} (hsi : s ≤ i) (hij : i ≤ j) :
      P[fun ω ↦ B (v ω) (Y j ω) | 𝓕 i] =ᵐ[P] fun ω ↦ B (v ω) (Y i ω) := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left B (hv.mono (𝓕.mono hsi)) (h_int j)
      (hY.integrable j), hY.condExp_ae_eq hij] with ω h1 h2
    rw [h1, h2]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases le_total s i with hsi | his
    · exact B.continuous₂.comp_stronglyMeasurable ((hv.mono (𝓕.mono hsi)).prodMk
        (hY.stronglyAdapted i))
    · simp only [hY_le his, Pi.zero_apply, map_zero]
      exact stronglyMeasurable_const
  change P[fun ω ↦ B (v ω) (Y j ω) | 𝓕 i] =ᵐ[P] fun ω ↦ B (v ω) (Y i ω)
  rcases le_total s i with hsi | his
  · exact h_after hsi hij
  -- before `s`: both sides vanish, using the tower property through `𝓕 s`
  have h_zero : (fun ω ↦ B (v ω) (Y i ω)) = 0 := by
    ext ω
    simp [hY_le his]
  rw [h_zero]
  rcases le_total j s with hjs | hsj
  · have : (fun ω ↦ B (v ω) (Y j ω)) = 0 := by
      ext ω
      simp [hY_le hjs]
    rw [this, condExp_zero]
  calc P[fun ω ↦ B (v ω) (Y j ω) | 𝓕 i]
      =ᵐ[P] P[P[fun ω ↦ B (v ω) (Y j ω) | 𝓕 s] | 𝓕 i] :=
        (condExp_condExp_of_le (𝓕.mono his) (𝓕.le s)).symm
    _ =ᵐ[P] P[fun ω ↦ B (v ω) (Y s ω) | 𝓕 i] := condExp_congr_ae (h_after le_rfl hsj)
    _ = 0 := by
      have : (fun ω ↦ B (v ω) (Y s ω)) = 0 := by
        ext ω
        simp [hY_le le_rfl]
      rw [this, condExp_zero]

variable [OrderBot ι]

namespace SimpleProcess

/-- The elementary stochastic integral of a martingale is a martingale. -/
theorem martingale_integral [SigmaFiniteFiltration P 𝓕] (V : SimpleProcess E 𝓕)
    (hX : Martingale X 𝓕 P) :
    Martingale (V ●[B] X) 𝓕 P := by
  have h_eq : (V ●[B] X) = fun i ω ↦ ∑ p ∈ V.value.support,
      B (V.value p ω) (X (min p.2 i) ω - X (min p.1 i) ω) := by
    ext i ω
    exact integral_apply_eq_sum V X i ω
  rw [h_eq]
  exact Martingale.finsetSum fun p hp ↦ hX.bilin_sub_min (V.le_of_mem_support_value p hp)
    (V.stronglyMeasurable_value p) (V.value_le_valueBound p)

end SimpleProcess

end ProbabilityTheory
