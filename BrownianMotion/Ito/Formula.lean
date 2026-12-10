/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.FormulaFiniteDim

/-!
# Itô's formula

For a real semimartingale `X` and a function `f : ℝ → ℝ` of class `C²`, almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - f' (X_{s-}) ΔX_s - ½ f'' (X_{s-}) ΔX_s²)`,
where `[X]` is the quadratic variation of `X` (`semimartQuadVariation`).

This is the case `F = ℝ` of Itô's formula in finite dimension
(`IsSemimartingale.ae_itoFormula_of_orthonormalBasis`), for the orthonormal basis `(1)`. The
derivative `Df (x) = f' (x) • id` is the image of `f' (x)` by the isometry `ℝ ≃ (ℝ →L[ℝ] ℝ)`, which
does not change the stochastic integral (`ae_stochIntegral_comp_linearIsometryEquiv`), and
`D²f (x) (1, 1) = f'' (x)`.

## Main statements

* `IsSemimartingale.ae_itoFormula`: Itô's formula for real semimartingales, at a fixed time.
* `IsSemimartingale.ae_itoFormula_forall`: Itô's formula, almost surely for all times at once.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 27.1.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace

/-- The second Fréchet derivative of a function of class `C²` on `ℝ`, evaluated at `(1, 1)`, is its
second derivative. -/
lemma ContDiff.fderiv_fderiv_apply_one_one {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    fderiv ℝ (fderiv ℝ f) x 1 1 = deriv (deriv f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h_eq : deriv f = fun y ↦ fderiv ℝ f y 1 := funext fun y ↦ fderiv_apply_one_eq_deriv.symm
  rw [h_eq, ← fderiv_apply_one_eq_deriv, fderiv_clm_apply hd (differentiableAt_const 1)]
  simp

namespace ProbabilityTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] {X : ι → Ω → ℝ}

/-- For a function `g` of class `C¹`, the integral of `Dg (X₋)` against a real semimartingale `X` is
the integral of `g' (X₋)`, up to indistinguishability. -/
lemma IsSemimartingale.ae_stochIntegral_fderiv_comp_leftLimProcess (hX : IsSemimartingale X 𝓕 P)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
        (fun s ω ↦ fderiv ℝ g (leftLimProcess X s ω)) X 𝓕 P t ω
      = stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ω ↦ deriv g (leftLimProcess X s ω))
          X 𝓕 P t ω := by
  set φ := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  have hg1 : Continuous (deriv g) := hg.continuous_deriv le_rfl
  set Y : ι → Ω → ℝ := fun s ω ↦ deriv g (X s ω)
  have hY : StronglyAdapted 𝓕 Y := fun s ↦ hg1.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY_cadlag (ω : Ω) : IsCadlag (Y · ω) := (hX.isCadlag ω).continuous_comp hg1
  have hY_eq : leftLimProcess Y = fun s ω ↦ deriv g (leftLimProcess X s ω) := by
    funext s ω
    exact leftLimProcess_comp_apply hg1 ((hX.isCadlag ω).tendsto_nhdsLT s)
  have h_comp : (ContinuousLinearMap.apply ℝ ℝ).flip.comp (φ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp [φ]
  have h_int : IsStochIntegrable ((ContinuousLinearMap.apply ℝ ℝ).flip.comp
      (φ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (fun s ω ↦ deriv g (leftLimProcess X s ω)) X 𝓕 P := by
    rw [h_comp, ← hY_eq]
    exact hX.isStochIntegrable_leftLimProcess hY hY_cadlag _
  have h_fd : (fun s ω ↦ φ (deriv g (leftLimProcess X s ω)))
      = fun s ω ↦ fderiv ℝ g (leftLimProcess X s ω) := by
    funext s ω
    ext
    simp [φ]
  filter_upwards [ae_stochIntegral_comp_linearIsometryEquiv hX.isRightContinuous
    hX.stronglyMeasurable φ h_int] with ω h t
  rw [h_comp, h_fd] at h
  exact (h t).symm

/-- The second-order term of Itô's formula in finite dimension for `F = ℝ` and the orthonormal
basis `(1)` is the integral of `f'' (X₋)` against the quadratic variation. -/
lemma IsSemimartingale.ae_sum_stieltjesIntegral_singleton_eq (hX : IsSemimartingale X 𝓕 P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, ∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
        (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)
          (OrthonormalBasis.singleton (Fin 1) ℝ i) (OrthonormalBasis.singleton (Fin 1) ℝ j))
        (semimartCovariation (fun s ω ↦ ⟪OrthonormalBasis.singleton (Fin 1) ℝ i, X s ω⟫)
          (fun s ω ↦ ⟪OrthonormalBasis.singleton (Fin 1) ℝ j, X s ω⟫) 𝓕 P · ω) t
      = ∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω)) := by
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have hf2 : Continuous (deriv (deriv f)) := hf'.continuous_deriv le_rfl
  have hXX : (fun s ω ↦ ⟪(1 : ℝ), X s ω⟫) = X := by
    funext s ω
    simp
  filter_upwards [hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation]
    with ω hmono hcad t
  simp only [Fin.sum_univ_one, OrthonormalBasis.singleton_apply, hXX, semimartCovariation_self,
    hf.fderiv_fderiv_apply_one_one]
  have h_left : (fun s ↦ deriv (deriv f) (leftLimProcess X s ω))
      = fun s ↦ deriv (deriv f) (X s ω) - Δ (fun s ↦ deriv (deriv f) (X s ω)) s := by
    funext s
    exact (leftLimProcess_comp_apply hf2 ((hX.isCadlag ω).tendsto_nhdsLT s)).symm
  rw [h_left]
  exact stieltjesIntegral_mul_eq_setIntegral_stieltjesMeasureOfMono hmono hcad.isRightContinuous
    ((hX.isCadlag ω).continuous_comp hf2) t

/-- For a function `f : ℝ → ℝ` of class `C²`,
`Df (y) a + D²f (y) (a, a) / 2 = f' (y) a + f'' (y) a² / 2`: the jump terms of Itô's formula in
finite dimension for `F = ℝ` are those of the real formula. -/
lemma _root_.ContDiff.fderiv_apply_add_fderiv_fderiv_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (y a : ℝ) :
    fderiv ℝ f y a + fderiv ℝ (fderiv ℝ f) y a a / 2
      = deriv f y * a + deriv (deriv f) y / 2 * a ^ 2 := by
  have hL (L : ℝ →L[ℝ] ℝ) (a : ℝ) : L a = L 1 * a := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h2 : fderiv ℝ (fderiv ℝ f) y a = a • fderiv ℝ (fderiv ℝ f) y 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hL (fderiv ℝ f y), fderiv_apply_one_eq_deriv, h2, _root_.smul_apply, smul_eq_mul,
    hL (fderiv ℝ (fderiv ℝ f) y 1), hf.fderiv_fderiv_apply_one_one]
  ring

/-- Version of `IsSemimartingale.ae_itoFormula` for the integral with respect to control processes,
`stochIntegral`. -/
theorem IsSemimartingale.ae_itoFormula_stochIntegral (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ω ↦ deriv f (leftLimProcess X s ω)) X
          𝓕 P t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) := by
  filter_upwards [hX.ae_itoFormula_of_orthonormalBasis_stochIntegral
      (OrthonormalBasis.singleton (Fin 1) ℝ) hf t,
    hX.ae_stochIntegral_fderiv_comp_leftLimProcess (hf.of_le (by norm_num)),
    hX.ae_sum_stieltjesIntegral_singleton_eq hf] with ω h₁ h₂ h₃
  rw [h₁, h₂ t]
  congr 2
  · exact congrArg (fun x : ℝ ↦ x / 2) (h₃ t)
  funext s
  linear_combination -(hf.fderiv_apply_add_fderiv_fderiv_apply (leftLimProcess X s ω) (Δ (X · ω) s))

/-- **Itô's formula** (Métivier, 27.1): for a real semimartingale `X`, a function `f` of class `C²`
and a time `t`, almost surely,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - f' (X_{s-}) ΔX_s - ½ f'' (X_{s-}) ΔX_s²)`. -/
theorem IsSemimartingale.ae_itoFormula (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (t : ι) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ deriv f (leftLimProcess X s ω)) ●[𝓕, P] X) t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) := by
  filter_upwards [hX.ae_itoFormula_stochIntegral hf t,
    (hX.semimartIntegral_comp_leftLimProcess (ContinuousLinearMap.lsmul ℝ ℝ)
      (hf.continuous_deriv (by norm_num))).2] with ω h₁ h₂
  rw [h₁, h₂ t, ContinuousLinearMap.lsmul_self_eq_mul]

/-- Version of `IsSemimartingale.ae_itoFormula_forall` for the integral with respect to control
processes, `stochIntegral`. -/
theorem IsSemimartingale.ae_itoFormula_forall_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + stochIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ω ↦ deriv f (leftLimProcess X s ω)) X
          𝓕 P t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) := by
  filter_upwards [hX.ae_itoFormula_of_orthonormalBasis_forall_stochIntegral
      (OrthonormalBasis.singleton (Fin 1) ℝ) hf,
    hX.ae_stochIntegral_fderiv_comp_leftLimProcess (hf.of_le (by norm_num)),
    hX.ae_sum_stieltjesIntegral_singleton_eq hf] with ω h₁ h₂ h₃ t
  rw [h₁ t, h₂ t]
  congr 2
  · exact congrArg (fun x : ℝ ↦ x / 2) (h₃ t)
  funext s
  linear_combination -(hf.fderiv_apply_add_fderiv_fderiv_apply (leftLimProcess X s ω) (Δ (X · ω) s))

/-- **Itô's formula, for all times at once** (Métivier, 27.1): for a real semimartingale `X` and a
function `f` of class `C²`, almost surely, for all `t`,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X]
  + ∑_{s ≤ t} (f (X_s) - f (X_{s-}) - f' (X_{s-}) ΔX_s - ½ f'' (X_{s-}) ΔX_s²)`. -/
theorem IsSemimartingale.ae_itoFormula_forall (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ deriv f (leftLimProcess X s ω)) ●[𝓕, P] X) t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) := by
  filter_upwards [hX.ae_itoFormula_forall_stochIntegral hf,
    (hX.semimartIntegral_comp_leftLimProcess (ContinuousLinearMap.lsmul ℝ ℝ)
      (hf.continuous_deriv (by norm_num))).2] with ω h₁ h₂ t
  rw [h₁ t, h₂ t, ContinuousLinearMap.lsmul_self_eq_mul]

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ deriv f (leftLimProcess X s ω)) ●[𝓕, P] X) t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) :=
  hX.ae_itoFormula_forall hf

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, f (X t ω) = f (X ⊥ ω)
      + ((fun s ω ↦ deriv f (leftLimProcess X s ω)) ●[𝓕, P] X) t ω
      + (∫ s in Set.Ioc ⊥ t, deriv (deriv f) (leftLimProcess X s ω)
          ∂(stieltjesMeasureOfMono (semimartQuadVariation X 𝓕 P · ω))) / 2
      + ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω)
          - deriv f (leftLimProcess X s ω) * Δ (X · ω) s
          - deriv (deriv f) (leftLimProcess X s ω) / 2 * Δ (X · ω) s ^ 2) :=
  hX.ae_itoFormula hf t

end Examples
