/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.BracketUnbounded

/-!
# The class `L(X)` for vector integrands

For a semimartingale `X` with values in a Hilbert space `F`, a continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G` with values in a Hilbert space `G` and a predictable process `V` with values
in `E`, the class `L(X)` of the integrands of `∫ B (V, dX)` depends on `B`, not only on `‖V‖`. It is
described through the bounded process `U = (1 + ‖V‖)⁻¹ V`: the integral `Z = ∫ B (U, dX)` is a
semimartingale with values in `G`, and by associativity `V ∈ L(X)` if and only if the real process
`1 + ‖V‖` is integrable with respect to `Z`, with `∫ B (V, dX) = ∫ (1 + ‖V‖) dZ`. Since `L(Z)` is
the class of the processes integrable for a decomposition of `Z` for real integrands, this describes
`L(X)` by a decomposition of `Z`, for any Hilbert spaces `F` and `G`.

## Main statements

* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable_normalize`:
  `V ∈ L(X)` if and only if `1 + ‖V‖` is integrable for a decomposition of
  `∫ B ((1 + ‖V‖)⁻¹ V, dX)`.
* `ProbabilityTheory.IsSemimartIntegrable.ae_semimartIntegral_eq_normalize`:
  `∫ B (V, dX) = ∫ (1 + ‖V‖) d(∫ B ((1 + ‖V‖)⁻¹ V, dX))`.
* `ProbabilityTheory.IsSemimartIntegrable.ae_semimartCovariation_semimartIntegral_normalize`: for
  `V ∈ L(X)` for `B` and `V' ∈ L(X)` for `B'`,
  `[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} (1 + ‖V‖) (1 + ‖V'‖) d[Z, Z']` with the normalized
  integrals `Z` and `Z'`.

Mémin's criterion for vector integrands, by the Cauchy property of the integrals of the truncations
when `G` is finite-dimensional, is
`ProbabilityTheory.isSemimartIntegrable_iff_cauchyEmery`, in
`BrownianMotion.SemimartingaleIntegral.EmeryCompleteness`.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedSpace ℝ E] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The real process `1 + ‖V‖` of a predictable process is predictable. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.one_add_norm (hV : IsStronglyPredictable 𝓕 V) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ 1 + ‖V t ω‖) :=
  stronglyMeasurable_const.add (show IsStronglyPredictable 𝓕 (fun t ω ↦ ‖V t ω‖) from hV.norm)

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The normalization `(1 + ‖V‖)⁻¹ V` of a predictable process is predictable. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.normalize (hV : IsStronglyPredictable 𝓕 V) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) :=
  IsStronglyPredictable.smul (hV.one_add_norm.measurable.inv.stronglyMeasurable) hV

/-- The normalization `(1 + ‖v‖)⁻¹ v` has norm at most `1`. -/
lemma norm_inv_one_add_norm_smul_le (v : E) : ‖(1 + ‖v‖)⁻¹ • v‖ ≤ 1 := by
  have h : 0 < 1 + ‖v‖ := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h, inv_mul_le_iff₀ h]
  linarith [norm_nonneg v]

omit [NormedSpace ℝ E] in
lemma one_add_norm_smul_inv_one_add_norm_smul [NormedSpace ℝ E] (v : E) :
    (1 + ‖v‖) • ((1 + ‖v‖)⁻¹ • v) = v := by
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The normalized integral `∫ B ((1 + ‖V‖)⁻¹ V, dX)` of a predictable process. -/
lemma IsSemimartingale.isSemimartIntegrable_normalize (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) :
    IsSemimartIntegrable B (fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) X 𝓕 P :=
  hX.isSemimartIntegrable_of_bddAbove hV.normalize fun ω t ↦
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact norm_inv_one_add_norm_smul_le _⟩

/-- **Description of `L(X)` for vector integrands**: for a predictable process `V`, `V ∈ L(X)` if
and only if the real process `1 + ‖V‖` is integrable for a decomposition of the semimartingale
`∫ B ((1 + ‖V‖)⁻¹ V, dX)`, the integral of a bounded process. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable_normalize
    (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) :
    IsSemimartIntegrable B V X 𝓕 P ↔ IsDecompositionIntegrable (fun t ω ↦ 1 + ‖V t ω‖)
      ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) 𝓕 P := by
  have hZ : IsSemimartingale ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  rw [← hZ.isSemimartIntegrable_iff_isDecompositionIntegrable,
    (hX.isSemimartIntegrable_normalize hV).isSemimartIntegrable_semimartIntegral_iff hX
      hV.one_add_norm]
  simp only [one_add_norm_smul_inv_one_add_norm_smul]

/-- For `V ∈ L(X)`, the real process `1 + ‖V‖` is integrable against the normalized integral
`∫ B ((1 + ‖V‖)⁻¹ V, dX)`. -/
theorem IsSemimartIntegrable.isSemimartIntegrable_one_add_norm (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (fun t ω ↦ 1 + ‖V t ω‖)
      ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) 𝓕 P := by
  rw [(hX.isSemimartIntegrable_normalize
    hV.isStronglyPredictable).isSemimartIntegrable_semimartIntegral_iff hX
    hV.isStronglyPredictable.one_add_norm]
  simpa only [one_add_norm_smul_inv_one_add_norm_smul] using hV

/-- **The integral of a vector integrand through its normalization**: for `V ∈ L(X)`,
`∫ B (V, dX) = ∫ (1 + ‖V‖) d(∫ B ((1 + ‖V‖)⁻¹ V, dX))`. -/
theorem IsSemimartIntegrable.ae_semimartIntegral_eq_normalize (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = ((fun t ω ↦ 1 + ‖V t ω‖) ●[𝓕, P]
      ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X)) t ω := by
  have h := ((hX.isSemimartIntegrable_normalize
    hV.isStronglyPredictable).smul_of_isSemimartIntegrable hX
    (hV.isSemimartIntegrable_one_add_norm hX)).2
  simp only [one_add_norm_smul_inv_one_add_norm_smul] at h
  exact h

section Bracket

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {B' : E' →L[ℝ] F →L[ℝ] G}
  {V' : ι → Ω → E'}

/-- **The covariation of the integrals of two vector integrands**: for `V ∈ L(X)` for `B` and
`V' ∈ L(X)` for `B'`, let `Z = ∫ B ((1 + ‖V‖)⁻¹ V, dX)` and `Z' = ∫ B' ((1 + ‖V'‖)⁻¹ V', dX)`.
Almost surely, `(1 + ‖V‖) (1 + ‖V'‖)` is integrable against `|d[Z, Z']|` on `(⊥, t]` and
`[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} (1 + ‖V‖) (1 + ‖V'‖) d[Z, Z']`.

The covariation `[Z, Z']` is `∫ ⟨β(U, U'), d[[X]]⟩` for the bounded normalized integrands
(`IsSemimartingale.semimartCovariation_semimartIntegral_indistinguishable`), so that the right-hand
side is the integral of `⟨β(V, V'), d[[X]]⟩` grouped as `(1 + ‖V‖) (1 + ‖V'‖) ⟨β(U, U'), d[[X]]⟩`:
the integrand `⟨β(V, V'), d[[X]]⟩` itself need not be integrable against `|d[[X]]|`. -/
theorem IsSemimartIntegrable.ae_semimartCovariation_semimartIntegral_normalize
    (hX : IsSemimartingale X 𝓕 P) (hV : IsSemimartIntegrable B V X 𝓕 P)
    (hV' : IsSemimartIntegrable B' V' X 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, (stieltjesMeasureIic (semimartCovariation
        ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X)
        ((fun t ω ↦ (1 + ‖V' t ω‖)⁻¹ • V' t ω) ●[B'; 𝓕, P] X) 𝓕 P · ω) t).Integrable
          (fun s ↦ (1 + ‖V s ω‖) * (1 + ‖V' s ω‖)) ∧
      semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω
        = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ (1 + ‖V s ω‖) * (1 + ‖V' s ω‖)) (semimartCovariation
            ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X)
            ((fun t ω ↦ (1 + ‖V' t ω‖)⁻¹ • V' t ω) ●[B'; 𝓕, P] X) 𝓕 P · ω) t := by
  set Z := (fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X with hZ_def
  set Z' := (fun t ω ↦ (1 + ‖V' t ω‖)⁻¹ • V' t ω) ●[B'; 𝓕, P] X with hZ'_def
  set K : ι → Ω → ℝ := fun t ω ↦ 1 + ‖V t ω‖ with hK_def
  set K' : ι → Ω → ℝ := fun t ω ↦ 1 + ‖V' t ω‖ with hK'_def
  have hZ : IsSemimartingale Z 𝓕 P := isSemimartingale_semimartIntegral
  have hZ' : IsSemimartingale Z' 𝓕 P := isSemimartingale_semimartIntegral
  have hKZ : IsSemimartingale (K ●[𝓕, P] Z) 𝓕 P := isSemimartingale_semimartIntegral
  have hKZ' : IsSemimartingale (K' ●[𝓕, P] Z') 𝓕 P := isSemimartingale_semimartIntegral
  have hVX : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  have hVX' : IsSemimartingale (V' ●[B'; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  filter_upwards [hZ.ae_semimartCovariation_semimartIntegral_semimartIntegral hZ'
      (hV.isSemimartIntegrable_one_add_norm hX) (hV'.isSemimartIntegrable_one_add_norm hX) t,
    hVX.semimartCovariation_ae_eq_of_ae_eq hKZ hVX' (hV.ae_semimartIntegral_eq_normalize hX) t,
    hVX'.semimartCovariation_ae_eq_of_ae_eq hKZ' hKZ (hV'.ae_semimartIntegral_eq_normalize hX) t]
    with ω h e₁ e₂
  refine ⟨h.1, ?_⟩
  rw [e₁, semimartCovariation_comm (X := K ●[𝓕, P] Z), e₂,
    semimartCovariation_comm (X := K' ●[𝓕, P] Z')]
  exact h.2

end Bracket

end ProbabilityTheory
