/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.ElementaryIntegral

/-!
# Martingale transforms: submartingales and a characterization of martingales

The elementary stochastic integral of a nonnegative simple process against a real submartingale
is a submartingale, and an adapted integrable process is a martingale if and only if the
elementary integrals of all simple processes against it have zero mean. Both hold for any linearly
ordered index with a bottom element, which covers `ℕ` and `ℝ≥0`.

## Main statements

* `Submartingale.stoppedProcess_const`: a submartingale stopped at a constant time is a
  submartingale.
* `Submartingale.finsetSum`: a finite sum of submartingales is a submartingale.
* `Submartingale.mul_sub_min`: if `X` is a real submartingale, `s ≤ t` and `v ≥ 0` is bounded and
  `𝓕 s`-measurable, then `i ↦ v * (X (min t i) - X (min s i))` is a submartingale.
* `SimpleProcess.submartingale_integral`: the elementary integral of a nonnegative simple
  process against a real submartingale is a submartingale.
* `martingale_iff_integral_integral_eq_zero`: an adapted integrable real process is a martingale
  iff `E[(V ● X) t] = 0` for every simple process `V` and every `t`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §8 and §16.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, chapter II.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

section Sum

variable {ι Ω κ : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ}

/-- A finite sum of real submartingales is a submartingale. -/
lemma Submartingale.finsetSum {s : Finset κ} {X : κ → ι → Ω → ℝ}
    (hX : ∀ k ∈ s, Submartingale (X k) 𝓕 P) :
    Submartingale (fun i ω ↦ ∑ k ∈ s, X k i ω) 𝓕 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (martingale_zero (E := ℝ) 𝓕 P).submartingale
  | insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hX k (Finset.mem_insert_self k s)).add
      (ih fun k' hk' ↦ hX k' (Finset.mem_insert_of_mem hk'))

end Sum

section LinearOrder

variable {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ}

/-- A submartingale stopped at a constant time is a submartingale. -/
lemma Submartingale.stoppedProcess_const [SigmaFiniteFiltration P 𝓕]
    (hX : Submartingale X 𝓕 P) (s : ι) :
    Submartingale (fun i ↦ X (min s i)) 𝓕 P := by
  refine ⟨fun i ↦ (hX.stronglyAdapted (min s i)).mono (𝓕.mono (min_le_right _ _)),
    fun i j hij ↦ ?_, fun i ↦ hX.integrable _⟩
  rcases le_total j s with hjs | hsj
  · simpa only [min_eq_right hjs, min_eq_right (hij.trans hjs)] using hX.ae_le_condExp hij
  rcases le_total i s with his | hsi
  · simpa only [min_eq_left hsj, min_eq_right his] using hX.ae_le_condExp his
  · simp only [min_eq_left hsj, min_eq_left hsi]
    rw [condExp_of_stronglyMeasurable (𝓕.le i) ((hX.stronglyAdapted s).mono (𝓕.mono hsi))
      (hX.integrable s)]

/-- One step of a submartingale transform: if `X` is a real submartingale, `s ≤ t`, and `v ≥ 0` is
bounded and `𝓕 s`-measurable, then `i ↦ v * (X (min t i) - X (min s i))` is a submartingale. -/
lemma Submartingale.mul_sub_min [SigmaFiniteFiltration P 𝓕]
    (hX : Submartingale X 𝓕 P) {s t : ι} (hst : s ≤ t) {v : Ω → ℝ}
    (hv : StronglyMeasurable[𝓕 s] v) (hv_nonneg : ∀ ω, 0 ≤ v ω) {C : ℝ} (hvC : ∀ ω, v ω ≤ C) :
    Submartingale (fun i ω ↦ v ω * (X (min t i) ω - X (min s i) ω)) 𝓕 P := by
  set Y : ι → Ω → ℝ := fun i ω ↦ X (min t i) ω - X (min s i) ω with hY_def
  have hXt := hX.stoppedProcess_const t
  have hY_le {i : ι} (hi : i ≤ s) : Y i = 0 := by
    ext ω
    simp [hY_def, min_eq_right hi, min_eq_right (hi.trans hst)]
  have hY_int (i : ι) : Integrable (Y i) P := (hXt.integrable i).sub (hX.integrable _)
  have h_int (i : ι) : Integrable (fun ω ↦ v ω * Y i ω) P := by
    refine (hY_int i).bdd_mul (hv.mono (𝓕.le s)).aestronglyMeasurable (c := C)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hv_nonneg ω)]
    exact hvC ω
  have hY_meas (i : ι) : StronglyMeasurable[𝓕 i] (Y i) :=
    (hXt.stronglyAdapted i).sub ((hX.stronglyAdapted _).mono (𝓕.mono (min_le_right _ _)))
  -- after `s`, the value `X s` is known and `v` can be pulled out
  have h_after {i j : ι} (hsi : s ≤ i) (hij : i ≤ j) :
      (fun ω ↦ v ω * Y i ω) ≤ᵐ[P] P[fun ω ↦ v ω * Y j ω | 𝓕 i] := by
    have hYj : P[Y j | 𝓕 i] =ᵐ[P] fun ω ↦ P[fun ω ↦ X (min t j) ω | 𝓕 i] ω - X s ω := by
      have h_s : (fun ω ↦ X (min s j) ω) = X s := by rw [min_eq_left (hsi.trans hij)]
      filter_upwards [condExp_sub (hXt.integrable j) (hX.integrable (min s j)) (𝓕 i),
        (condExp_of_stronglyMeasurable (𝓕.le i) (by
          rw [min_eq_left (hsi.trans hij)]
          exact (hX.stronglyAdapted s).mono (𝓕.mono hsi)) (hX.integrable (min s j))).eventuallyEq]
        with ω h1 h2
      change P[X (min t j) - X (min s j) | 𝓕 i] ω = P[X (min t j) | 𝓕 i] ω - X s ω
      rw [h1, Pi.sub_apply, h2, min_eq_left (hsi.trans hij)]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hv.mono (𝓕.mono hsi)) (h_int j)
      (hY_int j), hYj, hXt.ae_le_condExp hij] with ω h1 h2 h3
    change v ω * Y i ω ≤ P[v * Y j | 𝓕 i] ω
    rw [h1]
    simp only [Pi.mul_apply]
    rw [h2]
    gcongr
    · exact hv_nonneg ω
    · simp only [hY_def, min_eq_left hsi]
      exact sub_le_sub_right h3 _
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, h_int⟩
  · change StronglyMeasurable[𝓕 i] fun ω ↦ v ω * Y i ω
    rcases le_total s i with hsi | his
    · exact (hv.mono (𝓕.mono hsi)).mul (hY_meas i)
    · simp only [hY_le his, Pi.zero_apply, mul_zero]
      exact stronglyMeasurable_const
  change (fun ω ↦ v ω * Y i ω) ≤ᵐ[P] P[fun ω ↦ v ω * Y j ω | 𝓕 i]
  rcases le_total s i with hsi | his
  · exact h_after hsi hij
  have h_zero (k : ι) (hk : k ≤ s) : (fun ω ↦ v ω * Y k ω) = 0 := by
    ext ω
    simp [hY_le hk]
  rw [h_zero i his]
  rcases le_total j s with hjs | hsj
  · rw [h_zero j hjs, condExp_zero]
  calc (0 : Ω → ℝ) = P[fun ω ↦ v ω * Y s ω | 𝓕 i] := by rw [h_zero s le_rfl, condExp_zero]
    _ ≤ᵐ[P] P[P[fun ω ↦ v ω * Y j ω | 𝓕 s] | 𝓕 i] :=
        condExp_mono (h_int s) integrable_condExp (h_after le_rfl hsj)
    _ =ᵐ[P] P[fun ω ↦ v ω * Y j ω | 𝓕 i] := condExp_condExp_of_le (𝓕.mono his) (𝓕.le s)

end LinearOrder

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ}

open scoped SimpleProcess

namespace SimpleProcess

/-- The elementary integral of a nonnegative simple process against a real submartingale is a
submartingale. -/
theorem submartingale_integral [SigmaFiniteFiltration P 𝓕] (V : SimpleProcess ℝ 𝓕)
    (hV : ∀ p ω, 0 ≤ V.value p ω) (hX : Submartingale X 𝓕 P) :
    Submartingale (V ● X) 𝓕 P := by
  have h_eq : (V ● X) = fun i ω ↦ ∑ p ∈ V.value.support,
      V.value p ω * (X (min p.2 i) ω - X (min p.1 i) ω) := by
    ext i ω
    simp [integral_apply_eq_sum]
  rw [h_eq]
  refine Submartingale.finsetSum fun p hp ↦ hX.mul_sub_min (V.le_of_mem_support_value p hp)
    (V.stronglyMeasurable_value p) (hV p) (C := V.valueBound) fun ω ↦ ?_
  exact (le_abs_self _).trans (V.value_le_valueBound p ω)

end SimpleProcess

/-- An adapted integrable real process is a martingale if and only if the elementary integrals of
all simple processes against it have zero mean. -/
theorem martingale_iff_integral_integral_eq_zero [SigmaFiniteFiltration P 𝓕]
    (hX : StronglyAdapted 𝓕 X) (hX_int : ∀ t, Integrable (X t) P) :
    Martingale X 𝓕 P ↔ ∀ (V : SimpleProcess ℝ 𝓕) (t : ι), ∫ ω, (V ● X) t ω ∂P = 0 := by
  refine ⟨fun hM V t ↦ ?_, fun h ↦ ?_⟩
  · have hVX := V.martingale_integral (B := ContinuousLinearMap.mul ℝ ℝ) hM
    have h := hVX.setIntegral_eq (bot_le : ⊥ ≤ t) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [← h]
    simp
  refine ⟨hX, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hX_int t)
    (fun A _ _ ↦ (hX_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hX s).aestronglyMeasurable).symm
  have h := h ((ElementaryPredictableSet.IocProd s t hA).indicator 1) t
  rw [ElementaryPredictableSet.integral_integral_indicator_one hX_int] at h
  simp only [ElementaryPredictableSet.IocProd, ite_eq_left hst, Finset.sum_singleton,
    min_self, min_eq_left hst] at h
  rw [integral_sub (hX_int t).integrableOn (hX_int s).integrableOn, sub_eq_zero] at h
  exact h.symm

end ProbabilityTheory
