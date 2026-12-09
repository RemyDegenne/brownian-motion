/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Main

/-!
# Quasimartingales at stopping times

For a quasimartingale `X` with values in a Hilbert space `H` and with right-continuous paths, and a
time `T`, the values `X_ρ` at the stopping times `ρ ≤ T` are integrable, with
`E‖X_ρ‖ ≤ E‖X_T‖ + C`, where `C` bounds the expectations of the elementary integrals at `T` of the
simple processes with values in the unit ball of the dual of `H`
(`IsQuasimartingale.integrable_stoppedValue`).

For `ρ` with values in a finite set `D`, pair the increment `X_T - X_ρ` with the direction `u` of
`X_ρ`: the simple process `∑_{d ∈ D} 1_{ρ = d} ⟪u, ·⟫ 1_{(d, T]}` has values in the unit ball of
the dual, and its elementary integral at `T` is `⟪u, X_T⟫ - ‖X_ρ‖`. A general `ρ` is approximated
from above by the stopping times `gridCeil (D n) ρ`, with values in finite grids `D n`, and Fatou's
lemma concludes.

## Main statements

* `isStoppingTime_gridCeil`: the least point of a finite grid above a stopping time is a stopping
  time.
* `IsQuasimartingale.integrable_stoppedValue`: the values of a right-continuous Hilbert-valued
  quasimartingale at the bounded stopping times are integrable.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

open scoped SimpleProcess

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The least point of a finite grid `D` above a stopping time `ρ ≤ T`, for `T ∈ D`, is a stopping
time. -/
lemma isStoppingTime_gridCeil {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) {D : Finset ι} {T : ι}
    (hTD : T ∈ D) (hρT : ∀ ω, ρ ω ≤ T) :
    IsStoppingTime 𝓕 (fun ω ↦ ((gridCeil D (ρ ω).untopA : ι) : WithTop ι)) := by
  classical
  have hρ_eq (ω : Ω) : ρ ω = ((ρ ω).untopA : WithTop ι) := by
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hρT ω))
    rw [← hx]
    rfl
  have hxT (ω : Ω) : (ρ ω).untopA ≤ T := WithTop.coe_le_coe.1 ((hρ_eq ω).symm ▸ hρT ω)
  intro t
  by_cases h : ({d ∈ D | d ≤ t}).Nonempty
  · set m := ({d ∈ D | d ≤ t}).max' h
    have hm := Finset.mem_filter.1 (({d ∈ D | d ≤ t}).max'_mem h)
    have h_eq : {ω | ((gridCeil D (ρ ω).untopA : ι) : WithTop ι) ≤ t} = {ω | ρ ω ≤ m} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hρ_eq ω, WithTop.coe_le_coe, WithTop.coe_le_coe]
      constructor
      · intro hg
        exact le_gridCeil.trans (Finset.le_max' _ _ (Finset.mem_filter.2
          ⟨gridCeil_mem hTD (hxT ω), hg⟩))
      · intro hx
        exact (gridCeil_le hm.1 hx).trans hm.2
    rw [h_eq]
    exact 𝓕.mono hm.2 _ (hρ m)
  · have h_eq : {ω | ((gridCeil D (ρ ω).untopA : ι) : WithTop ι) ≤ t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, WithTop.coe_le_coe]
      exact fun hg ↦ h ⟨_, Finset.mem_filter.2 ⟨gridCeil_mem hTD (hxT ω), hg⟩⟩
    rw [h_eq]
    exact @MeasurableSet.empty _ (𝓕 t)

variable {X : ι → Ω → H}

/-- **A quasimartingale at a finitely valued stopping time**: for a quasimartingale `X` with values
in a Hilbert space, whose elementary integrals at `T` of the simple processes with values in the
unit ball of the dual have expectations at most `C`, and a stopping time `ρ` with values in a
finite set `D ⊆ Iic T`, the value `X_ρ` is integrable with `E‖X_ρ‖ ≤ E‖X_T‖ + C`. -/
lemma IsQuasimartingale.integrable_and_integral_norm_le_of_finite
    (hX : IsQuasimartingale 𝓕 X P) {T : ι} {C : ℝ}
    (hC : ∀ V : SimpleProcess (H →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → P[(V ●L X) T] ≤ C)
    {D : Finset ι} (hDT : ∀ d ∈ D, d ≤ T) {ρ : Ω → ι} (hρD : ∀ ω, ρ ω ∈ D)
    (hρ : IsStoppingTime 𝓕 (fun ω ↦ (ρ ω : WithTop ι))) :
    Integrable (fun ω ↦ X (ρ ω) ω) P ∧ ∫ ω, ‖X (ρ ω) ω‖ ∂P ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
  classical
  have hρd (d : ι) : MeasurableSet[𝓕 d] {ω | ρ ω = d} := by
    have h_eq : {ω | ρ ω = d} = {ω | (ρ ω : WithTop ι) ≤ d}
        \ ⋃ d' ∈ {d' ∈ D | d' < d}, {ω | (ρ ω : WithTop ι) ≤ d'} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter,
        WithTop.coe_le_coe, exists_prop]
      constructor
      · rintro rfl
        exact ⟨le_rfl, fun ⟨d', ⟨_, h1⟩, h2⟩ ↦ absurd (h1.trans_le h2) (lt_irrefl _)⟩
      · rintro ⟨hle, hlt⟩
        exact le_antisymm hle (not_lt.1 fun h ↦ hlt ⟨ρ ω, ⟨hρD ω, h⟩, le_rfl⟩)
    rw [h_eq]
    exact (hρ d).diff (Finset.measurableSet_biUnion _ fun d' hd' ↦
      𝓕.mono (Finset.mem_filter.1 hd').2.le _ (hρ d'))
  -- `X_ρ` is a finite sum of integrable processes
  have hXρ_eq : (fun ω ↦ X (ρ ω) ω) = fun ω ↦ ∑ d ∈ D, {ω | ρ ω = d}.indicator (X d) ω := by
    ext ω
    rw [Finset.sum_eq_single (ρ ω) (fun d _ hd ↦ Set.indicator_of_notMem (Ne.symm hd) _)
      (fun h ↦ absurd (hρD ω) h), Set.indicator_of_mem (show ω ∈ {ω' | ρ ω' = ρ ω} from rfl)]
  have hXρ_int : Integrable (fun ω ↦ X (ρ ω) ω) P := by
    rw [hXρ_eq]
    exact integrable_finsetSum _ fun d _ ↦ (hX.integrable d).indicator (𝓕.le d _ (hρd d))
  have hXρ_meas : StronglyMeasurable (fun ω ↦ X (ρ ω) ω) := by
    rw [hXρ_eq]
    exact Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
      ((hX.stronglyAdapted d).mono (𝓕.le d)).indicator (𝓕.le d _ (hρd d))
  have h_unit (x : H) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖x‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have h_inner (x : H) : ⟪‖x‖⁻¹ • x, x⟫ = ‖x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖x‖ 0 with h | h
    · simp [h]
    · field_simp
  -- the simple process `∑_{d ∈ D} 1_{ρ = d} ⟪u, ·⟫ 1_{(d, T]}`
  set c : ι → Ω → H →L[ℝ] ℝ := fun d ω ↦
    {ω | ρ ω = d}.indicator (1 : Ω → ℝ) ω • innerSL ℝ (‖X d ω‖⁻¹ • X d ω)
  have hc (d : ι) : StronglyMeasurable[𝓕 d] (c d) :=
    stronglyMeasurable_indicator_one_smul (hρd d) ((innerSL ℝ).continuous.comp_stronglyMeasurable
      (((hX.stronglyAdapted d).norm.measurable.inv.stronglyMeasurable).smul
        (hX.stronglyAdapted d)))
  have hc_bdd (d : ι) (ω : Ω) : ‖c d ω‖ ≤ 1 :=
    norm_indicator_one_smul_le (x := innerSL ℝ (‖X d ω‖⁻¹ • X d ω))
      (by rw [innerSL_apply_norm]; exact h_unit _) ω
  have hc_zero (d : ι) (ω : Ω) (hd : ρ ω ≠ d) : c d ω = 0 := by
    simp only [c, Set.indicator_of_notMem (show ω ∉ {ω | ρ ω = d} from hd), zero_smul]
  have hc_self (ω : Ω) : c (ρ ω) ω = innerSL ℝ (‖X (ρ ω) ω‖⁻¹ • X (ρ ω) ω) := by
    simp only [c, Set.indicator_of_mem (show ω ∈ {ω' | ρ ω' = ρ ω} from rfl), Pi.one_apply,
      one_smul]
  set V : SimpleProcess (H →L[ℝ] ℝ) 𝓕 := SimpleProcess.ofFamily D (fun d ↦ d) (fun _ ↦ T)
    (fun d hd ↦ hDT d hd) c (fun d _ ↦ hc d) ⟨1, fun d _ ω ↦ hc_bdd d ω⟩
  have hV_bdd (s : ι) (ω : Ω) : ‖((-1 : ℝ) • V) s ω‖ ≤ 1 := by
    rw [SimpleProcess.coe_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_neg, norm_one,
      one_mul, SimpleProcess.ofFamily_apply, Finset.sum_eq_single (ρ ω)
        (fun d _ hd ↦ by rw [hc_zero d ω (Ne.symm hd)]; simp)
        (fun h ↦ absurd (hρD ω) h)]
    exact (norm_indicator_le_norm_self _ _).trans (hc_bdd _ ω)
  have hV_int (ω : Ω) : ((-1 : ℝ) • V ●L X) T ω
      = ‖X (ρ ω) ω‖ - innerSL ℝ (‖X (ρ ω) ω‖⁻¹ • X (ρ ω) ω) (X T ω) := by
    simp only [SimpleProcess.integral_smul_left, Pi.smul_apply]
    simp only [V, SimpleProcess.integral_ofFamily_apply, ContinuousLinearMap.id_apply, min_self]
    rw [Finset.sum_eq_single (ρ ω) (fun d _ hd ↦ by rw [hc_zero d ω (Ne.symm hd), zero_apply])
      (fun h ↦ absurd (hρD ω) h), hc_self, min_eq_left (hDT _ (hρD ω)), map_sub]
    simp only [coe_innerSL_apply, h_inner, smul_eq_mul]
    ring
  -- `‖X_ρ‖ = ⟪u, X_T⟫ + ((-V) ●L X)_T`
  set f : Ω → ℝ := fun ω ↦ innerSL ℝ (‖X (ρ ω) ω‖⁻¹ • X (ρ ω) ω) (X T ω)
  have hf_int : Integrable f P :=
    integrable_apply_of_norm_le_one ((innerSL ℝ).continuous.comp_stronglyMeasurable
      ((hXρ_meas.norm.measurable.inv.stronglyMeasurable).smul hXρ_meas))
      (fun ω ↦ by rw [innerSL_apply_norm]; exact h_unit _) (hX.integrable T)
  have h_split (ω : Ω) : ‖X (ρ ω) ω‖ = f ω + ((-1 : ℝ) • V ●L X) T ω := by
    rw [hV_int]
    ring
  have hV_int' : Integrable (((-1 : ℝ) • V ●L X) T) P := by
    have : ((-1 : ℝ) • V ●L X) T = fun ω ↦ ‖X (ρ ω) ω‖ - f ω := by
      ext ω
      rw [h_split]
      ring
    rw [this]
    exact hXρ_int.norm.sub hf_int
  refine ⟨hXρ_int, ?_⟩
  calc ∫ ω, ‖X (ρ ω) ω‖ ∂P = ∫ ω, f ω ∂P + P[((-1 : ℝ) • V ●L X) T] := by
        simp_rw [h_split]
        exact integral_add hf_int hV_int'
    _ ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
        refine add_le_add (integral_mono hf_int (hX.integrable T).norm fun ω ↦ ?_)
          (hC _ hV_bdd)
        refine (Real.le_norm_self _).trans (((innerSL ℝ _).le_opNorm _).trans ?_)
        rw [innerSL_apply_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) (h_unit _)

variable [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι]

/-- **A quasimartingale at a bounded stopping time**: for a quasimartingale `X` with values in a
Hilbert space and with right-continuous paths, whose elementary integrals at `T` of the simple
processes with values in the unit ball of the dual have expectations at most `C`, and a stopping
time `ρ ≤ T`, the value `X_ρ` is integrable with `E‖X_ρ‖ ≤ E‖X_T‖ + C`. -/
theorem IsQuasimartingale.integrable_and_integral_norm_stoppedValue_le
    (hX : IsQuasimartingale 𝓕 X P) (hX_rc : ∀ ω, IsRightContinuous (X · ω)) {T : ι} {C : ℝ}
    (hC : ∀ V : SimpleProcess (H →L[ℝ] ℝ) 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → P[(V ●L X) T] ≤ C)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (hρT : ∀ ω, ρ ω ≤ T) :
    Integrable (stoppedValue X ρ) P ∧ ∫ ω, ‖stoppedValue X ρ ω‖ ∂P ≤ ∫ ω, ‖X T ω‖ ∂P + C := by
  obtain ⟨D, -, hDT, hTD, hD⟩ := exists_grids T
  set x : Ω → ι := fun ω ↦ (ρ ω).untopA
  have hxT (ω : Ω) : x ω ≤ T := by
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hρT ω))
    have h := hρT ω
    rw [← hy, WithTop.coe_le_coe] at h
    simp only [x, ← hy]
    exact h
  -- the approximations from above with values in the grids
  have h_fin (n : ℕ) := hX.integrable_and_integral_norm_le_of_finite hC (hDT n)
    (fun ω ↦ gridCeil_mem (hTD n) (hxT ω)) (isStoppingTime_gridCeil hρ (hTD n) hρT)
  have h_tend (ω : Ω) : Tendsto (fun n ↦ X (gridCeil (D n) (x ω)) ω) atTop
      (𝓝 (stoppedValue X ρ ω)) := by
    have h1 : Tendsto (fun n ↦ gridCeil (D n) (x ω)) atTop (𝓝[≥] (x ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨hD _ (hxT ω), Eventually.of_forall fun n ↦ le_gridCeil⟩
    exact ((continuousWithinAt_Ioi_iff_Ici.1 (hX_rc ω (x ω))).tendsto).comp h1
  have hmeas : AEStronglyMeasurable (stoppedValue X ρ) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (h_fin n).1.aestronglyMeasurable)
      (ae_of_all _ h_tend)
  have h_nonneg : 0 ≤ ∫ ω, ‖X T ω‖ ∂P + C :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans (h_fin 0).2
  -- Fatou's lemma
  have h_le : ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
    calc ∫⁻ ω, ‖stoppedValue X ρ ω‖ₑ ∂P
        = ∫⁻ ω, liminf (fun n ↦ ‖X (gridCeil (D n) (x ω)) ω‖ₑ) atTop ∂P :=
          lintegral_congr fun ω ↦ ((h_tend ω).eNorm.liminf_eq).symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ‖X (gridCeil (D n) (x ω)) ω‖ₑ ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (h_fin n).1.aestronglyMeasurable.eNorm
      _ ≤ ENNReal.ofReal (∫ ω, ‖X T ω‖ ∂P + C) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (h_fin n).1]
          exact ENNReal.ofReal_le_ofReal (h_fin n).2
  have h_int : Integrable (stoppedValue X ρ) P := ⟨hmeas, h_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h_int, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hmeas]
  exact ENNReal.toReal_le_of_le_ofReal h_nonneg h_le

/-- The values of a right-continuous quasimartingale with values in a Hilbert space at the bounded
stopping times are integrable. -/
theorem IsQuasimartingale.integrable_stoppedValue (hX : IsQuasimartingale 𝓕 X P)
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) {T : ι} {ρ : Ω → WithTop ι}
    (hρ : IsStoppingTime 𝓕 ρ) (hρT : ∀ ω, ρ ω ≤ T) :
    Integrable (stoppedValue X ρ) P := by
  obtain ⟨C, hC⟩ := hX.boundedVariation T
  exact (hX.integrable_and_integral_norm_stoppedValue_le hX_rc hC hρ hρT).1

end ProbabilityTheory
