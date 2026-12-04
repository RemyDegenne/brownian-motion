/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import BrownianMotion.Auxiliary.IndepIncrements
public import BrownianMotion.Gaussian.BrownianMotion

/-!
# Martingales built from a filtered pre-Brownian motion

For a filtered pre-Brownian motion `X` with respect to a filtration `𝓕`, besides `X` itself
(`IsPreBrownianReal.isMartingale`), the processes `t ↦ X t ^ 2 - t` and
`t ↦ exp (α * X t - α ^ 2 * t / 2)`, for `α : ℝ`, are martingales for `𝓕`. They are obtained from
the corresponding statements for processes with independent increments
(`martingale_sq_sub_of_indep_increments`, `martingale_exp_sub_of_indep_increments`), using the
Gaussian law of the increments.

## Main statements

* `IsFilteredPreBrownian.congr`: an adapted modification of a filtered pre-Brownian motion is
  a filtered pre-Brownian motion.
* `IsPreBrownianReal.isMartingale_sq_sub`: `t ↦ X t ^ 2 - t` is a martingale.
* `IsPreBrownianReal.isMartingale_exp`: `t ↦ exp (α * X t - α ^ 2 * t / 2)` is a martingale.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- An adapted modification of a filtered pre-Brownian motion is a filtered pre-Brownian
motion. -/
lemma IsFilteredPreBrownian.congr {Y : ℝ≥0 → Ω → ℝ} (hX : IsFilteredPreBrownian X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (h : ∀ t, X t =ᵐ[P] Y t) : IsFilteredPreBrownian Y 𝓕 P where
  toIsPreBrownianReal := hX.toIsPreBrownianReal.congr h
  stronglyAdapted := hY
  indep s t hst := by
    have hXi := hX.indep s t hst
    rw [Indep_iff] at hXi ⊢
    rintro _ C ⟨B, hB, rfl⟩ hC
    have he := ((h t).sub (h s)).symm.preimage B
    rw [measure_congr (he.inter (Filter.EventuallyEqSet.rfl (s := C))), measure_congr he]
    exact hXi _ _ ⟨B, hB, rfl⟩ hC

/-- The increments of a pre-Brownian motion are centered. -/
lemma IsPreBrownianReal.integral_sub_eq_zero (hX : IsPreBrownianReal X P) (s t : ℝ≥0) :
    P[X t - X s] = 0 := by
  rw [(hX.hasLaw_sub t s).integral_eq, integral_id_gaussianReal]

/-- The increment `X t - X s` of a pre-Brownian motion has second moment `t - s`. -/
lemma IsPreBrownianReal.integral_sub_sq {s t : ℝ≥0} (hX : IsPreBrownianReal X P) (hst : s ≤ t) :
    P[(X t - X s) ^ 2] = (t : ℝ) - s := by
  have h := hX.hasLaw_sub t s
  refine (variance_of_integral_eq_zero h.aemeasurable (hX.integral_sub_eq_zero s t)).symm.trans ?_
  rw [h.variance_eq, variance_id_gaussianReal]
  simp [Real.dist_eq, abs_of_nonneg, hst]

/-- For a filtered pre-Brownian motion `X`, `t ↦ X t ^ 2 - t` is a martingale. -/
lemma IsPreBrownianReal.isMartingale_sq_sub (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] [hX : IsFilteredPreBrownian X 𝓕 P] :
    Martingale (fun t ω ↦ X t ω ^ 2 - t) 𝓕 P :=
  martingale_sq_sub_of_indep_increments (v := fun t : ℝ≥0 ↦ (t : ℝ)) hX.stronglyAdapted hX.indep
    (fun t ↦ (hX.hasLaw_eval t).memLp (memLp_id_gaussianReal 2))
    (fun s t _ ↦ hX.integral_sub_eq_zero s t) fun _ _ hst ↦ hX.integral_sub_sq hst

/-- For a filtered pre-Brownian motion `X` and `α : ℝ`, `t ↦ exp (α * X t - α ^ 2 * t / 2)` is a
martingale. -/
lemma IsPreBrownianReal.isMartingale_exp (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsProbabilityMeasure P] [hX : IsFilteredPreBrownian X 𝓕 P] (α : ℝ) :
    Martingale (fun t ω ↦ Real.exp (α * X t ω - α ^ 2 * t / 2)) 𝓕 P :=
  martingale_exp_sub_of_indep_increments (X := fun t ω ↦ α * X t ω) (ψ := fun t ↦ α ^ 2 * t / 2)
    (fun t ↦ (hX.stronglyAdapted t).const_mul α)
    (fun s t hst ↦ indep_of_indep_of_le_left (hX.indep s t hst)
      (MeasurableSpace.comap_le_comap_of_eq_comp (fun x ↦ α * x) (by fun_prop)
        (by ext; simp [mul_sub])))
    (fun t ↦ (hX.hasLaw_eval t).integrable_comp (f := fun x ↦ Real.exp (α * x))
      (integrable_exp_mul_gaussianReal α))
    fun s t hst ↦ (show _ = Real.exp (((t : ℝ) - s) * α ^ 2 / 2) by
      simpa [mgf, mul_sub, Real.dist_eq, abs_of_nonneg, NNReal.coe_le_coe.2 hst] using
        mgf_gaussianReal (hX.hasLaw_sub t s) α).trans (congrArg Real.exp (by ring))

end ProbabilityTheory
