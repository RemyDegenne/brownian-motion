/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.Banach
public import BrownianMotion.Compensator.PredictableVariation
public import BrownianMotion.HilbertSemimartingale.Quasimartingale
public import BrownianMotion.Semimartingale.QuasimartingaleSemimartingale

/-!
# Domination of the drifts of a quasimartingale

Let `X` be a càdlàg quasimartingale with values in a normed space `F` and `T` a time. Every real
process `φ ∘ X^T`, for `φ ∈ F*` with `‖φ‖ ≤ 1`, has a compensator (its drift), and the increments of
these compensators are all dominated by the increments of a single predictable increasing process
`B` (`IsQuasimartingale.exists_dominating`).

The process `B` is the compensator of the càdlàg regularization `R` of `-U`, where `U` is the
dominating supermartingale of `X` (`IsQuasimartingale.exists_supermartingale_add`): `R + φ ∘ X^T`
and `R - φ ∘ X^T` are càdlàg submartingales, whose compensators `C₊` and `C₋` are increasing, with
`(C₊ + C₋) / 2` a compensator of `R` and `(C₊ - C₋) / 2` a compensator of `φ ∘ X^T`.

## Main statements

* `ae_abs_sub_le_of_isLocalSubmartingale`: if `R + Y` and `R - Y` are càdlàg local
  submartingales, the increments of the compensators of `Y` are dominated by those of the
  compensators of `R`.
* `IsQuasimartingale.exists_dominating`: the domination of the drifts of a quasimartingale.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] in
/-- A process which is adapted and agrees almost surely at each time with a submartingale is a
submartingale. -/
lemma _root_.MeasureTheory.Submartingale.congr_ae {X Y : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (h : ∀ t, Y t =ᵐ[P] X t) :
    Submartingale Y 𝓕 P := by
  refine ⟨hY, fun i j hij ↦ ?_, fun i ↦ (hX.integrable i).congr (h i).symm⟩
  filter_upwards [h i, hX.2.1 i j hij, condExp_congr_ae (m := 𝓕 i) (h j)] with ω h₁ h₂ h₃
  rw [h₁, h₃]
  exact h₂

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- If `S` and `S + Y` are submartingales, with `Y` adapted with right-continuous paths, then the
càdlàg regularization of `S` plus `Y` is a submartingale. -/
lemma submartingale_cadlagModifReal_add {S Y : ι → Ω → ℝ} (hS : Submartingale S 𝓕 P)
    (hSY : Submartingale (S + Y) 𝓕 P) (hY : StronglyAdapted 𝓕 Y)
    (hY_rc : ∀ ω, IsRightContinuous (Y · ω)) :
    Submartingale (cadlagModifReal S + Y) 𝓕 P := by
  have h_ind := indistinguishable_rightContModifReal_sub hSY.isRealQuasimartingale
    hS.isRealQuasimartingale hY_rc (fun t _ ↦ ae_of_all _ fun ω ↦ by simp)
  refine hSY.submartingale_cadlagModifReal.congr_ae
    ((stronglyAdapted_cadlagModifReal hS.isRealQuasimartingale).add hY) fun t ↦ ?_
  filter_upwards [h_ind, cadlagModifReal_ae_eq_rightContModifReal hS.isRealQuasimartingale,
    cadlagModifReal_ae_eq_rightContModifReal hSY.isRealQuasimartingale] with ω hω h₁ h₂
  simp only [Pi.add_apply]
  rw [h₁ t, h₂ t, hω t]
  ring

/-- **Domination of compensators**: if `R + Y` and `R - Y` are càdlàg local submartingales, the
increments of every compensator of `Y` are almost surely dominated by those of every compensator of
`R`. -/
lemma ae_abs_sub_le_of_isLocalSubmartingale {R Y C B : ι → Ω → ℝ}
    (hp : IsLocalSubmartingale (R + Y) 𝓕 P) (hm : IsLocalSubmartingale (R - Y) 𝓕 P)
    (hp_c : ∀ ω, IsCadlag ((R + Y) · ω)) (hm_c : ∀ ω, IsCadlag ((R - Y) · ω))
    (hC : IsCompensator Y C 𝓕 P) (hB : IsCompensator R B 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → |C t ω - C s ω| ≤ B t ω - B s ω := by
  set Cp := hp.predictablePart (R + Y) hp_c
  set Cm := hm.predictablePart (R - Y) hm_c
  have hCp := hp.isCompensator_predictablePart hp_c
  have hCm := hm.isCompensator_predictablePart hm_c
  have hY' : IsCompensator Y ((1 / 2 : ℝ) • (Cp - Cm)) 𝓕 P := by
    convert (hCp.sub hCm).const_smul (1 / 2 : ℝ) using 1
    ext t ω
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hR' : IsCompensator R ((1 / 2 : ℝ) • (Cp + Cm)) 𝓕 P := by
    convert (hCp.add hCm).const_smul (1 / 2 : ℝ) using 1
    ext t ω
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  filter_upwards [hC.ae_eq hY', hB.ae_eq hR'] with ω h₁ h₂ s t hst
  rw [h₁ t, h₁ s, h₂ t, h₂ s]
  have mp := hp.monotone_predictablePart hp_c ω hst
  have mm := hm.monotone_predictablePart hm_c ω hst
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  rw [abs_le]
  constructor <;> linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ι → Ω → F}

/-- **Domination of the drifts of a quasimartingale**: for a càdlàg quasimartingale `X` with values
in a normed space and a time `T`, there is a predictable process `B` with increasing paths and
locally integrable variation such that, for every `φ ∈ F*` with `‖φ‖ ≤ 1`, the process `φ ∘ X^T`
has a compensator, and the increments of all its compensators are almost surely dominated by the
increments of `B`. -/
theorem IsQuasimartingale.exists_dominating (hX : IsQuasimartingale 𝓕 X P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (T : ι) :
    ∃ B : ι → Ω → ℝ, IsStronglyPredictable 𝓕 B ∧ (∀ ω, Monotone (B · ω)) ∧
      (∀ ω, IsRightContinuous (B · ω)) ∧ HasLocallyIntegrableVariation B 𝓕 P ∧ B ⊥ = 0 ∧
      ∀ φ : F →L[ℝ] ℝ, ‖φ‖ ≤ 1 →
        (∃ C, IsCompensator (fun t ω ↦ φ (X (min t T) ω)) C 𝓕 P) ∧
        ∀ C, IsCompensator (fun t ω ↦ φ (X (min t T) ω)) C 𝓕 P →
          ∀ᵐ ω ∂P, ∀ s t, s ≤ t → |C t ω - C s ω| ≤ B t ω - B s ω := by
  obtain ⟨U, -, hU, hUφ⟩ := hX.exists_supermartingale_add T
  set Y : (F →L[ℝ] ℝ) → ι → Ω → ℝ := fun φ t ω ↦ φ (X (min t T) ω)
  have hY_adapted (φ : F →L[ℝ] ℝ) : StronglyAdapted 𝓕 (Y φ) := fun t ↦
    φ.continuous.comp_stronglyMeasurable
      ((hX.stronglyAdapted (min t T)).mono (𝓕.mono (min_le_left _ _)))
  have hY_cadlag (φ : F →L[ℝ] ℝ) (ω : Ω) : IsCadlag (Y φ · ω) :=
    ((hX_cadlag ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
      (continuous_id.min continuous_const)).continuous_comp φ.continuous
  -- the regularization `R` of `-U`
  have hR₀ : Submartingale (-U) 𝓕 P := hU.neg
  set R := cadlagModifReal (-U)
  have hR_cadlag (ω : Ω) : IsCadlag (R · ω) := isCadlag_cadlagModifReal ω
  have hR : Submartingale R 𝓕 P := hR₀.submartingale_cadlagModifReal
  -- `R - φ ∘ X^T` is a càdlàg submartingale for `‖φ‖ ≤ 1`
  have hRY (φ : F →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) : Submartingale (R - Y φ) 𝓕 P := by
    have h₁ : Submartingale (-U + -Y φ) 𝓕 P := by
      convert (hUφ φ hφ).neg using 1
      ext t ω
      simp [Y]
      ring
    have h := submartingale_cadlagModifReal_add hR₀ h₁ (hY_adapted φ).neg
      (fun ω t ↦ ((hY_cadlag φ ω).isRightContinuous t).neg)
    simpa [sub_eq_add_neg] using h
  have hRY' (φ : F →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) : Submartingale (R + Y φ) 𝓕 P := by
    have h := hRY (-φ) (by rwa [norm_neg])
    convert h using 1
    ext t ω
    simp [Y]
  have hcadlag_add (φ : F →L[ℝ] ℝ) (ω : Ω) : IsCadlag ((R + Y φ) · ω) :=
    (hR_cadlag ω).add (hY_cadlag φ ω)
  have hcadlag_sub (φ : F →L[ℝ] ℝ) (ω : Ω) : IsCadlag ((R - Y φ) · ω) :=
    (hR_cadlag ω).sub (hY_cadlag φ ω)
  have hR_loc : IsLocalSubmartingale R 𝓕 P := Submartingale.IsLocalSubmartingale hR hR_cadlag
  set B := hR_loc.predictablePart R hR_cadlag
  have hB := hR_loc.isCompensator_predictablePart hR_cadlag
  refine ⟨B, hB.isStronglyPredictable, hR_loc.monotone_predictablePart hR_cadlag,
    fun ω ↦ (hR_loc.cadlag_predictablePart hR_cadlag ω).isRightContinuous,
    hB.hasLocallyIntegrableVariation, hB.bot_eq_zero, fun φ hφ ↦ ⟨?_, fun C hC ↦ ?_⟩⟩
  · -- a compensator of `φ ∘ X^T`
    have hp := Submartingale.IsLocalSubmartingale (hRY' φ hφ) (hcadlag_add φ)
    have hm := Submartingale.IsLocalSubmartingale (hRY φ hφ) (hcadlag_sub φ)
    refine ⟨(1 / 2 : ℝ) • (hp.predictablePart (R + Y φ) (hcadlag_add φ)
      - hm.predictablePart (R - Y φ) (hcadlag_sub φ)), ?_⟩
    convert ((hp.isCompensator_predictablePart (hcadlag_add φ)).sub
      (hm.isCompensator_predictablePart (hcadlag_sub φ))).const_smul (1 / 2 : ℝ) using 1
    ext t ω
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  · exact ae_abs_sub_le_of_isLocalSubmartingale
      (Submartingale.IsLocalSubmartingale (hRY' φ hφ) (hcadlag_add φ))
      (Submartingale.IsLocalSubmartingale (hRY φ hφ) (hcadlag_sub φ)) (hcadlag_add φ)
      (hcadlag_sub φ) hC hB

end ProbabilityTheory
