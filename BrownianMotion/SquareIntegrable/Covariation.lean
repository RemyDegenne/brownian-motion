/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SquareIntegrable.QuadVariationHilbert

/-! # Bilinearity of the predictable quadratic covariation

For locally square-integrable processes with càdlàg paths in a Hilbert space, the predictable
quadratic covariation `⟨X, Y⟩` is bilinear, up to indistinguishability. Additivity in the first
argument is `ProbabilityTheory.predQuadCovariation_add_left`.

## Main statements

* `ProbabilityTheory.predQuadCovariation_add_right`: `⟨X, Y + Y'⟩ = ⟨X, Y⟩ + ⟨X, Y'⟩`.
* `ProbabilityTheory.predQuadCovariation_const_smul_left`,
  `ProbabilityTheory.predQuadCovariation_const_smul_right`: `⟨c • X, Y⟩ = c ⟨X, Y⟩` and
  `⟨X, c • Y⟩ = c ⟨X, Y⟩`.
* `ProbabilityTheory.predQuadCovariation_neg_left`, `ProbabilityTheory.predQuadCovariation_sub_left`
  and their versions on the right.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §2.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {X X' Y Y' : ι → Ω → F}

/-- A predictable process with càdlàg monotone paths and locally integrable supremum. -/
private def IsPredIncr (A : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  IsStronglyPredictable 𝓕 A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧
    HasLocallyIntegrableSup A 𝓕 P

private lemma isPredIncr_predQuadVariation (Z : ι → Ω → F) : IsPredIncr ⟨Z; P, 𝓕⟩ₘ 𝓕 P :=
  ⟨isStronglyPredictable_predQuadVariation, isCadlag_predQuadVariation,
    monotone_predQuadVariation, hasLocallyIntegrableSup_predQuadVariation⟩

omit [Approximable 𝓕 P] in
private lemma IsPredIncr.add {A B : ι → Ω → ℝ} (hA : IsPredIncr A 𝓕 P) (hB : IsPredIncr B 𝓕 P) :
    IsPredIncr (A + B) 𝓕 P :=
  ⟨hA.1.add hB.1, fun ω ↦ (hA.2.1 ω).add (hB.2.1 ω), fun ω ↦ (hA.2.2.1 ω).add (hB.2.2.1 ω),
    hA.2.2.2.add hB.2.2.2 hA.1.stronglyAdapted (fun ω ↦ (hA.2.1 ω).isRightContinuous)
      hB.1.stronglyAdapted (fun ω ↦ (hB.2.1 ω).isRightContinuous)⟩

omit [Approximable 𝓕 P] in
private lemma IsPredIncr.const_smul {A : ι → Ω → ℝ} (hA : IsPredIncr A 𝓕 P) {c : ℝ}
    (hc : 0 ≤ c) :
    IsPredIncr (c • A) 𝓕 P :=
  ⟨hA.1.const_smul c, fun ω ↦ (hA.2.1 ω).const_smul c,
    fun ω _ _ h ↦ smul_le_smul_of_nonneg_left (hA.2.2.1 ω h) hc,
    hA.2.2.2.const_smul hA.1.stronglyAdapted (fun ω ↦ (hA.2.1 ω).isRightContinuous) c⟩

/-- If `A₁ - A₂ - (B₁ - B₂)` is a local martingale for predictable processes with càdlàg monotone
paths and locally integrable supremum, vanishing at `⊥`, then `A₁ - A₂` and `B₁ - B₂` are
indistinguishable. -/
private lemma indistinguishable_of_isPredIncr {A₁ A₂ B₁ B₂ : ι → Ω → ℝ}
    (hA₁ : IsPredIncr A₁ 𝓕 P) (hA₂ : IsPredIncr A₂ 𝓕 P) (hB₁ : IsPredIncr B₁ 𝓕 P)
    (hB₂ : IsPredIncr B₂ 𝓕 P) (h_bot : A₁ ⊥ - A₂ ⊥ = B₁ ⊥ - B₂ ⊥)
    (h : IsLocalMartingale (A₁ - A₂ - (B₁ - B₂)) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, A₁ t ω - A₂ t ω = B₁ t ω - B₂ t ω :=
  indistinguishable_sub_of_isLocalMartingale hA₁.1 (fun ω ↦ (hA₁.2.1 ω).isRightContinuous)
    hA₁.2.2.1 hA₁.2.2.2 hA₂.1 (fun ω ↦ (hA₂.2.1 ω).isRightContinuous) hA₂.2.2.1 hA₂.2.2.2
    hB₁.1 (fun ω ↦ (hB₁.2.1 ω).isRightContinuous) hB₁.2.2.1 hB₁.2.2.2
    hB₂.1 (fun ω ↦ (hB₂.2.1 ω).isRightContinuous) hB₂.2.2.1 hB₂.2.2.2 (by rw [h_bot]) h

/-- The predictable quadratic covariation is the difference of two predictable processes with
càdlàg monotone paths and locally integrable supremum. -/
private lemma predQuadCovariation_eq_sub (X Y : ι → Ω → F) :
    ⟨X, Y; P, 𝓕⟩ₘ = (2⁻¹ : ℝ) • ⟨X + Y; P, 𝓕⟩ₘ - (2⁻¹ : ℝ) • (⟨X; P, 𝓕⟩ₘ + ⟨Y; P, 𝓕⟩ₘ) := by
  ext t ω
  simp only [predQuadCovariation, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
    smul_eq_mul, Pi.ofNat_apply]
  ring

private lemma isPredIncr_left (X Y : ι → Ω → F) :
    IsPredIncr ((2⁻¹ : ℝ) • ⟨X + Y; P, 𝓕⟩ₘ) 𝓕 P :=
  (isPredIncr_predQuadVariation _).const_smul (by norm_num)

private lemma isPredIncr_right (X Y : ι → Ω → F) :
    IsPredIncr ((2⁻¹ : ℝ) • (⟨X; P, 𝓕⟩ₘ + ⟨Y; P, 𝓕⟩ₘ)) 𝓕 P :=
  ((isPredIncr_predQuadVariation _).add (isPredIncr_predQuadVariation _)).const_smul
    (by norm_num)

/-- The predictable quadratic covariation is additive in its second argument, up to
indistinguishability. -/
theorem predQuadCovariation_add_right (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hY' : IsLocallySquareIntegrable Y' 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hY_cadlag : ∀ ω, IsCadlag (Y · ω))
    (hY'_cadlag : ∀ ω, IsCadlag (Y' · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X, Y + Y'; P, 𝓕⟩ₘ t ω = ⟨X, Y; P, 𝓕⟩ₘ t ω + ⟨X, Y'; P, 𝓕⟩ₘ t ω := by
  have h := predQuadCovariation_add_left hY hY' hX hY_cadlag hY'_cadlag hX_cadlag
  simpa only [predQuadCovariation_comm X] using h

/-- The predictable quadratic covariation is homogeneous in its first argument, up to
indistinguishability. -/
theorem predQuadCovariation_const_smul_left (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨c • X, Y; P, 𝓕⟩ₘ t ω = c * ⟨X, Y; P, 𝓕⟩ₘ t ω := by
  have hcX_cadlag (ω : Ω) : IsCadlag ((c • X) · ω) := (hX_cadlag ω).const_smul c
  -- `⟨c • X, Y⟩ - c ⟨X, Y⟩` is a local martingale
  have h_mart : IsLocalMartingale (⟨c • X, Y; P, 𝓕⟩ₘ - c • ⟨X, Y; P, 𝓕⟩ₘ) 𝓕 P := by
    have h := ((isLocalMartingale_inner_sub_predQuadCovariation hX hY hX_cadlag
      hY_cadlag).const_smul c).sub (isLocalMartingale_inner_sub_predQuadCovariation
        (hX.const_smul c) hY hcX_cadlag hY_cadlag)
    convert h using 1
    ext t ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [predQuadCovariation_eq_sub (c • X)] at h_mart
  rw [predQuadCovariation_eq_sub X, smul_sub] at h_mart
  rcases le_total 0 c with hc | hc
  · have h := indistinguishable_of_isPredIncr (isPredIncr_left (c • X) Y)
      (isPredIncr_right (c • X) Y) ((isPredIncr_left X Y).const_smul hc)
      ((isPredIncr_right X Y).const_smul hc) (by simp) h_mart
    filter_upwards [h] with ω hω t
    rw [predQuadCovariation_eq_sub (c • X), predQuadCovariation_eq_sub X]
    simp only [Pi.sub_apply] at hω ⊢
    rw [hω t]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · have h_eq : c • ((2⁻¹ : ℝ) • ⟨X + Y; P, 𝓕⟩ₘ) - c • ((2⁻¹ : ℝ) • (⟨X; P, 𝓕⟩ₘ + ⟨Y; P, 𝓕⟩ₘ))
        = (-c) • ((2⁻¹ : ℝ) • (⟨X; P, 𝓕⟩ₘ + ⟨Y; P, 𝓕⟩ₘ)) - (-c) • ((2⁻¹ : ℝ) • ⟨X + Y; P, 𝓕⟩ₘ) := by
      rw [neg_smul, neg_smul]
      abel
    rw [h_eq] at h_mart
    have h := indistinguishable_of_isPredIncr (isPredIncr_left (c • X) Y)
      (isPredIncr_right (c • X) Y) ((isPredIncr_right X Y).const_smul (neg_nonneg.2 hc))
      ((isPredIncr_left X Y).const_smul (neg_nonneg.2 hc)) (by simp) h_mart
    filter_upwards [h] with ω hω t
    rw [predQuadCovariation_eq_sub (c • X), predQuadCovariation_eq_sub X]
    simp only [Pi.sub_apply] at hω ⊢
    rw [hω t]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The predictable quadratic covariation is homogeneous in its second argument, up to
indistinguishability. -/
theorem predQuadCovariation_const_smul_right (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X, c • Y; P, 𝓕⟩ₘ t ω = c * ⟨X, Y; P, 𝓕⟩ₘ t ω := by
  have h := predQuadCovariation_const_smul_left hY hX hY_cadlag hX_cadlag c
  simpa only [predQuadCovariation_comm X] using h

/-- `⟨-X, Y⟩ = -⟨X, Y⟩`, up to indistinguishability. -/
theorem predQuadCovariation_neg_left (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨-X, Y; P, 𝓕⟩ₘ t ω = -⟨X, Y; P, 𝓕⟩ₘ t ω := by
  have h := predQuadCovariation_const_smul_left hX hY hX_cadlag hY_cadlag (-1)
  simpa only [neg_one_smul, neg_one_mul] using h

/-- `⟨X, -Y⟩ = -⟨X, Y⟩`, up to indistinguishability. -/
theorem predQuadCovariation_neg_right (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X, -Y; P, 𝓕⟩ₘ t ω = -⟨X, Y; P, 𝓕⟩ₘ t ω := by
  have h := predQuadCovariation_neg_left hY hX hY_cadlag hX_cadlag
  simpa only [predQuadCovariation_comm X] using h

/-- `⟨X - X', Y⟩ = ⟨X, Y⟩ - ⟨X', Y⟩`, up to indistinguishability. -/
theorem predQuadCovariation_sub_left (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hX' : IsLocallySquareIntegrable X' 𝓕 P) (hY : IsLocallySquareIntegrable Y 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX'_cadlag : ∀ ω, IsCadlag (X' · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X - X', Y; P, 𝓕⟩ₘ t ω = ⟨X, Y; P, 𝓕⟩ₘ t ω - ⟨X', Y; P, 𝓕⟩ₘ t ω := by
  have h := predQuadCovariation_add_left hX hX'.neg hY hX_cadlag
    (fun ω ↦ (hX'_cadlag ω).neg) hY_cadlag
  have h' := predQuadCovariation_neg_left hX' hY hX'_cadlag hY_cadlag
  filter_upwards [h, h'] with ω hω hω' t
  rw [sub_eq_add_neg, hω t, hω' t, sub_eq_add_neg]

/-- `⟨X, Y - Y'⟩ = ⟨X, Y⟩ - ⟨X, Y'⟩`, up to indistinguishability. -/
theorem predQuadCovariation_sub_right (hX : IsLocallySquareIntegrable X 𝓕 P)
    (hY : IsLocallySquareIntegrable Y 𝓕 P) (hY' : IsLocallySquareIntegrable Y' 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hY_cadlag : ∀ ω, IsCadlag (Y · ω))
    (hY'_cadlag : ∀ ω, IsCadlag (Y' · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X, Y - Y'; P, 𝓕⟩ₘ t ω = ⟨X, Y; P, 𝓕⟩ₘ t ω - ⟨X, Y'; P, 𝓕⟩ₘ t ω := by
  have h := predQuadCovariation_sub_left hY hY' hX hY_cadlag hY'_cadlag hX_cadlag
  simpa only [predQuadCovariation_comm X] using h

section Examples

open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X Y : ℕ → Ω → F}
    (hX : IsLocallySquareIntegrable X 𝓕 P) (hY : IsLocallySquareIntegrable Y 𝓕 P)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, ⟨c • X, Y; P, 𝓕⟩ₘ t ω = c * ⟨X, Y; P, 𝓕⟩ₘ t ω :=
  predQuadCovariation_const_smul_left hX hY hX_cadlag hY_cadlag c

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X Y Y' : ℝ≥0 → Ω → F}
    (hX : IsLocallySquareIntegrable X 𝓕 P) (hY : IsLocallySquareIntegrable Y 𝓕 P)
    (hY' : IsLocallySquareIntegrable Y' 𝓕 P) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (hY'_cadlag : ∀ ω, IsCadlag (Y' · ω)) :
    ∀ᵐ ω ∂P, ∀ t, ⟨X, Y + Y'; P, 𝓕⟩ₘ t ω = ⟨X, Y; P, 𝓕⟩ₘ t ω + ⟨X, Y'; P, 𝓕⟩ₘ t ω :=
  predQuadCovariation_add_right hX hY hY' hX_cadlag hY_cadlag hY'_cadlag

end Examples

end ProbabilityTheory
