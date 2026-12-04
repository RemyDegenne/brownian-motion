/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic

/-!
# Martingales built from processes with independent increments

Let `X` be a real process adapted to a filtration `𝓕` such that each increment `X t - X s`
(`s ≤ t`) is independent of `𝓕 s`. Then a function of the increment has a constant conditional
expectation given `𝓕 s`, which gives three classical families of martingales.

## Main statements

* `ProbabilityTheory.martingale_of_indep_increments`: if the increments are centered, then `X` is
  a martingale.
* `ProbabilityTheory.martingale_sq_sub_of_indep_increments`: if the increments are centered
  with `𝔼[(X t - X s) ^ 2] = v t - v s`, then `t ↦ X t ^ 2 - v t` is a martingale.
* `ProbabilityTheory.martingale_exp_sub_of_indep_increments`: if
  `𝔼[exp (X t - X s)] = exp (ψ t - ψ s)`, then `t ↦ exp (X t - ψ t)` is a martingale.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {ι Ω : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ}

/-- If the increment `X t - X s` is independent of `𝓕 s`, then for a measurable `g`,
`𝔼[g (X t - X s) | 𝓕 s] = 𝔼[g (X t - X s)]` almost everywhere. -/
lemma condExp_comp_sub_of_indep_increment [SigmaFiniteFiltration P 𝓕] {s t : ι}
    (hX : StronglyAdapted 𝓕 X)
    (hindep : Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    {g : ℝ → ℝ} (hg : Measurable g) :
    P[fun ω ↦ g (X t ω - X s ω) | 𝓕 s] =ᵐ[P] fun _ ↦ ∫ ω, g (X t ω - X s ω) ∂P :=
  condExp_indep_eq
    (((hX t).mono (𝓕.le t)).measurable.sub ((hX s).mono (𝓕.le s)).measurable).comap_le (𝓕.le s)
    (hg.comp (comap_measurable (X t - X s))).stronglyMeasurable hindep

section Linear

variable [SigmaFiniteFiltration P 𝓕]

/-- If `X` is adapted to `𝓕`, each `X t` is integrable, and each increment `X t - X s` (`s ≤ t`)
is independent of `𝓕 s` and centered, then `X` is a martingale. -/
theorem martingale_of_indep_increments (hX : StronglyAdapted 𝓕 X)
    (hindep : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    (hint : ∀ t, Integrable (X t) P) (hmean : ∀ s t, s ≤ t → P[X t - X s] = 0) :
    Martingale X 𝓕 P := by
  refine ⟨hX, fun s t hst ↦ ?_⟩
  have hD : P[X t - X s | 𝓕 s] =ᵐ[P] fun _ ↦ P[X t - X s] :=
    condExp_comp_sub_of_indep_increment hX (hindep s t hst) (g := fun x ↦ x) measurable_id'
  rw [← sub_add_cancel (X t) (X s)]
  filter_upwards [condExp_add ((hint t).sub (hint s)) (hint s) (𝓕 s), hD,
    (condExp_of_stronglyMeasurable (𝓕.le s) (hX s) (hint s)).eventuallyEq] with ω h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, hmean s t hst, h₃]
  simp

end Linear

section Square

variable [IsFiniteMeasure P]

/-- If the increment `X t - X s` is independent of `𝓕 s` and centered, then
`𝔼[X t ^ 2 | 𝓕 s] = X s ^ 2 + 𝔼[(X t - X s) ^ 2]`. -/
lemma condExp_sq_of_indep_increment {s t : ι} (hX : StronglyAdapted 𝓕 X)
    (hindep : Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    (hs : MemLp (X s) 2 P) (ht : MemLp (X t) 2 P) (hmean : P[X t - X s] = 0) :
    P[fun ω ↦ X t ω ^ 2 | 𝓕 s] =ᵐ[P] fun ω ↦ X s ω ^ 2 + P[(X t - X s) ^ 2] := by
  have hD := ht.sub hs
  have hcross : Integrable (X s * (X t - X s)) P := hs.integrable_mul hD
  have hD₁ : P[X t - X s | 𝓕 s] =ᵐ[P] fun _ ↦ P[X t - X s] :=
    condExp_comp_sub_of_indep_increment hX hindep (g := fun x ↦ x) measurable_id'
  have hD₂ : P[(X t - X s) ^ 2 | 𝓕 s] =ᵐ[P] fun _ ↦ P[(X t - X s) ^ 2] :=
    condExp_comp_sub_of_indep_increment hX hindep (g := fun x ↦ x ^ 2) (by fun_prop)
  have hcentered : P[X s * (X t - X s) | 𝓕 s] =ᵐ[P] 0 :=
    (condExp_mul_of_stronglyMeasurable_left (hX s) hcross (hD.integrable one_le_two)).trans <| by
      filter_upwards [hD₁] with ω hω
      rw [Pi.mul_apply, hω, hmean, mul_zero]
      rfl
  calc
    _ = P[(X s ^ 2 + (2 : ℝ) • (X s * (X t - X s))) + (X t - X s) ^ 2 | 𝓕 s] := by
        congr 1; ext; simp; ring
    _ =ᵐ[P] P[X s ^ 2 + (2 : ℝ) • (X s * (X t - X s)) | 𝓕 s] + P[(X t - X s) ^ 2 | 𝓕 s] :=
        condExp_add (hs.integrable_sq.add (hcross.smul _)) hD.integrable_sq _
    _ =ᵐ[P] (X s ^ 2 + (2 : ℝ) • 0) + fun _ ↦ P[(X t - X s) ^ 2] :=
        ((condExp_add hs.integrable_sq (hcross.smul _) _).trans
          ((condExp_of_stronglyMeasurable (𝓕.le s) ((hX s).pow 2) hs.integrable_sq).eventuallyEq.add
            ((condExp_smul _ _ _).trans (hcentered.const_smul _)))).add hD₂
    _ = fun ω ↦ X s ω ^ 2 + P[(X t - X s) ^ 2] := by ext; simp

/-- If `X` is adapted to `𝓕` and square integrable, and each increment `X t - X s` (`s ≤ t`) is
independent of `𝓕 s` and centered with `𝔼[(X t - X s) ^ 2] = v t - v s`, then `t ↦ X t ^ 2 - v t`
is a martingale. -/
theorem martingale_sq_sub_of_indep_increments {v : ι → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hindep : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    (hX₂ : ∀ t, MemLp (X t) 2 P) (hmean : ∀ s t, s ≤ t → P[X t - X s] = 0)
    (hvar : ∀ s t, s ≤ t → P[(X t - X s) ^ 2] = v t - v s) :
    Martingale (fun t ω ↦ X t ω ^ 2 - v t) 𝓕 P := by
  refine ⟨fun t ↦ ((hX t).pow 2).sub stronglyMeasurable_const, fun s t hst ↦ ?_⟩
  refine (condExp_sub (hX₂ t).integrable_sq (integrable_const (v t)) (𝓕 s)).trans ?_
  filter_upwards [condExp_sq_of_indep_increment hX (hindep s t hst) (hX₂ s) (hX₂ t)
    (hmean s t hst)] with ω hω
  rw [Pi.sub_apply, hω, condExp_const (𝓕.le s), hvar s t hst]
  ring

end Square

section Exp

variable [SigmaFiniteFiltration P 𝓕]

/-- If the increment `X t - X s` is independent of `𝓕 s`, then
`𝔼[exp (X t) | 𝓕 s] = exp (X s) * 𝔼[exp (X t - X s)]`. -/
lemma condExp_exp_of_indep_increment {s t : ι} (hX : StronglyAdapted 𝓕 X)
    (hindep : Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    (ht : Integrable (fun ω ↦ Real.exp (X t ω)) P)
    (hD : Integrable (fun ω ↦ Real.exp (X t ω - X s ω)) P) :
    P[fun ω ↦ Real.exp (X t ω) | 𝓕 s]
      =ᵐ[P] fun ω ↦ Real.exp (X s ω) * ∫ ω', Real.exp (X t ω' - X s ω') ∂P := by
  have hsplit (ω : Ω) : Real.exp (X t ω) = Real.exp (X s ω) * Real.exp (X t ω - X s ω) := by
    rw [← Real.exp_add, add_sub_cancel]
  simp_rw [hsplit] at ht ⊢
  refine (condExp_mul_of_stronglyMeasurable_left
    (Real.continuous_exp.comp_stronglyMeasurable (hX s)) ht hD).trans ?_
  filter_upwards [condExp_comp_sub_of_indep_increment hX hindep Real.measurable_exp] with ω hω
  rw [Pi.mul_apply, hω]

/-- If `X` is adapted to `𝓕`, each `exp (X t)` is integrable, and each increment `X t - X s`
(`s ≤ t`) is independent of `𝓕 s` with `𝔼[exp (X t - X s)] = exp (ψ t - ψ s)`, then
`t ↦ exp (X t - ψ t)` is a martingale. -/
theorem martingale_exp_sub_of_indep_increments {ψ : ι → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hindep : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P)
    (hint : ∀ t, Integrable (fun ω ↦ Real.exp (X t ω)) P)
    (hmean : ∀ s t, s ≤ t → ∫ ω, Real.exp (X t ω - X s ω) ∂P = Real.exp (ψ t - ψ s)) :
    Martingale (fun t ω ↦ Real.exp (X t ω - ψ t)) 𝓕 P := by
  refine ⟨fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
    ((hX t).sub stronglyMeasurable_const), fun s t hst ↦ ?_⟩
  have hD : Integrable (fun ω ↦ Real.exp (X t ω - X s ω)) P :=
    .of_integral_ne_zero (by rw [hmean s t hst]; exact (Real.exp_pos _).ne')
  have hfun : (fun ω ↦ Real.exp (X t ω - ψ t)) = Real.exp (-ψ t) • fun ω ↦ Real.exp (X t ω) := by
    ext; simp [← Real.exp_add, sub_eq_neg_add, add_comm]
  change P[fun ω ↦ Real.exp (X t ω - ψ t) | 𝓕 s] =ᵐ[P] fun ω ↦ Real.exp (X s ω - ψ s)
  rw [hfun]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [condExp_exp_of_indep_increment hX (hindep s t hst) (hint t) hD] with ω hω
  rw [Pi.smul_apply, hω, hmean s t hst, smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Exp

end ProbabilityTheory
