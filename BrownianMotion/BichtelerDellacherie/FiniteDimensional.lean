/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Theorem

/-!
# Semimartingales with values in a finite-dimensional space

A process with values in a finite-dimensional space `F` is a semimartingale as soon as its images
under all continuous linear functionals are real semimartingales: it is a finite sum of its
coordinates times the vectors of a basis. With the real Bichteler–Dellacherie theorem and the real
characterization by control processes, this gives:

* `isSemimartingale_iff_forall_isGoodIntegrator`: an adapted càdlàg process with values in `F` is a
  semimartingale if and only if `φ ∘ X` is a good integrator for every `φ ∈ F*`.
* `IsControlProcess.isSemimartingale_of_finiteDimensional`: an adapted càdlàg process with values in
  `F` which has a control process for the `F*`-valued integrands is a semimartingale (Métivier,
  23.14 (2°), in finite dimension).

In infinite dimension, the images under continuous linear functionals do not suffice (Métivier,
23.15 and exercise E.10).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section FiniteDimensional

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}

omit [IsFiniteMeasure P] in
/-- A control process for `X` and the integrands with values in `E` is a control process for the
integrands with values in `E'`, mapped to `E` by a linear contraction. -/
lemma IsControlProcess.comp_left {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
    {A : ι → Ω → ℝ} (hA : IsControlProcess B X A 𝓕 P) (L : E' →L[ℝ] E)
    (hL : ∀ e, ‖L e‖ ≤ ‖e‖) :
    IsControlProcess (B.comp L) X A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le := fun V {τ} hτ ↦ by
    have h := hA.lintegral_iSup_le (V.map L) hτ
    rw [SimpleProcess.integral_map] at h
    refine h.trans (lintegral_mono fun ω ↦ mul_le_mul' le_rfl (lintegral_mono fun s ↦ ?_))
    gcongr
    rw [SimpleProcess.coe_map, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hL _)

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {X : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- A finite sum of semimartingales is a semimartingale. -/
lemma IsSemimartingale.finsetSum {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Finset κ) {Y : κ → ι → Ω → E}
    (h : ∀ k ∈ s, IsSemimartingale (Y k) 𝓕 P) :
    IsSemimartingale (∑ k ∈ s, Y k) 𝓕 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (hasFiniteVariation_const (0 : E)).isSemimartingale (stronglyAdapted_zero E 𝓕)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- A process with values in a finite-dimensional space whose images under all continuous linear
functionals are semimartingales is a semimartingale. -/
theorem isSemimartingale_of_forall_continuousLinearMap
    (h : ∀ φ : F →L[ℝ] ℝ, IsSemimartingale (fun t ω ↦ φ (X t ω)) 𝓕 P) :
    IsSemimartingale X 𝓕 P := by
  set b := Module.finBasis ℝ F
  set φ : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun i ↦
    LinearMap.toContinuousLinearMap (b.coord i)
  have h_eq : X = ∑ i, fun t ω ↦
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (b i)) (φ i (X t ω)) := by
    ext t ω
    simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      φ, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, b.sum_repr]
  rw [h_eq]
  exact IsSemimartingale.finsetSum _ fun i _ ↦ (h (φ i)).continuousLinearMap_comp _

/-- **The Bichteler–Dellacherie theorem in finite dimension**: an adapted càdlàg process with values
in a finite-dimensional space is a semimartingale if and only if its images under all continuous
linear functionals are good integrators. -/
theorem isSemimartingale_iff_forall_isGoodIntegrator (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔
      ∀ φ : F →L[ℝ] ℝ, IsGoodIntegrator (ContinuousLinearMap.mul ℝ ℝ) (fun t ω ↦ φ (X t ω)) 𝓕 P :=
  ⟨fun h φ ↦ (h.continuousLinearMap_comp φ).isGoodIntegrator _,
    fun h ↦ isSemimartingale_of_forall_continuousLinearMap fun φ ↦
      (h φ).isSemimartingale (fun t ↦ φ.continuous.comp_stronglyMeasurable (hX t))
        fun ω ↦ (hX_cadlag ω).continuous_comp φ.continuous⟩

/-- **Processes with a control process are semimartingales, in finite dimension** (Métivier, 23.14
(2°)): an adapted càdlàg process with values in a finite-dimensional space `F`, which has a control
process for the `F*`-valued integrands, is a semimartingale. -/
theorem IsControlProcess.isSemimartingale_of_finiteDimensional {A : ι → Ω → ℝ}
    (hA : IsControlProcess (ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)) X A 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P := by
  -- for `‖φ‖ ≤ 1`, `A` is a control process for `φ ∘ X`
  have h_unit (φ : F →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) :
      IsSemimartingale (fun t ω ↦ φ (X t ω)) 𝓕 P := by
    set L : ℝ →L[ℝ] (F →L[ℝ] ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) φ
    have hL (r : ℝ) : ‖L r‖ ≤ ‖r‖ := by
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) hφ
    have hA' := hA.comp_left L hL
    have h_control : IsControlProcess (ContinuousLinearMap.mul ℝ ℝ) (fun t ω ↦ φ (X t ω)) A 𝓕 P :=
      { adapted := hA.adapted
        nonneg := hA.nonneg
        monotone := hA.monotone
        isRightContinuous := hA.isRightContinuous
        lintegral_iSup_le := fun V {τ} hτ ↦ by
          have h_int : (V ● fun t ω ↦ φ (X t ω))
              = (V ●[(ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)).comp L] X) := by
            ext t ω
            simp only [SimpleProcess.integral_apply_eq_sum, ContinuousLinearMap.mul_apply',
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, L,
              ContinuousLinearMap.smulRight_apply, map_sub]
            simp
          rw [h_int]
          exact hA'.lintegral_iSup_le V hτ }
    exact h_control.isSemimartingale (fun t ↦ φ.continuous.comp_stronglyMeasurable (hX t))
      fun ω ↦ (hX_cadlag ω).continuous_comp φ.continuous
  refine isSemimartingale_of_forall_continuousLinearMap fun φ ↦ ?_
  rcases eq_or_ne φ 0 with rfl | hφ
  · simpa using (hasFiniteVariation_const (0 : ℝ)).isSemimartingale (P := P)
      (stronglyAdapted_zero ℝ 𝓕)
  have hφ0 : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 hφ
  have hψ := h_unit (‖φ‖⁻¹ • φ) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hφ0])
  have h_eq : (fun t ω ↦ φ (X t ω)) = ‖φ‖ • fun t ω ↦ (‖φ‖⁻¹ • φ) (X t ω) := by
    ext t ω
    simp [← mul_assoc, mul_inv_cancel₀ hφ0]
  rw [h_eq]
  exact hψ.const_smul _

end FiniteDimensional

end ProbabilityTheory
