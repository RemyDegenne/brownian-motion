/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Semimartingale.Basic

/-! # Stability properties of semimartingales

We prove that semimartingales form a vector space, stable under continuous linear maps and under
stopping, and that the property of being a semimartingale is local: an adapted càdlàg process which
is locally a semimartingale is a semimartingale.

## Main statements

* `ProbabilityTheory.IsSemimartingale.add`, `IsSemimartingale.neg`, `IsSemimartingale.sub`,
  `IsSemimartingale.const_smul`: semimartingales form a vector space.
* `ProbabilityTheory.IsSemimartingale.finset_sum`: a finite sum of semimartingales is a
  semimartingale.
* `ProbabilityTheory.IsSemimartingale.continuousLinearMap_comp`: the image of a semimartingale by a
  continuous linear map is a semimartingale.
* `ProbabilityTheory.isSemimartingale_of_forall_basis_repr`: a process is a semimartingale if its
  coordinates in a finite basis are.
* `ProbabilityTheory.IsSemimartingale.stopIndicator`, `IsSemimartingale.stoppedProcess`: stopped
  semimartingales are semimartingales.
* `ProbabilityTheory.isStable_isSemimartingale`: semimartingales form a stable class.
* `ProbabilityTheory.exists_hasFiniteVariation_stopIndicator_eq`: gluing compatible adapted
  processes with finite variation.
* `ProbabilityTheory.isSemimartingale_of_locally`, `ProbabilityTheory.locally_isSemimartingale_iff`:
  an adapted càdlàg process which is locally a semimartingale is a semimartingale.

## Implementation notes

For the localization theorem, the semimartingale decompositions of the stopped processes
`1_{τ n > ⊥} X^{τ n}` are not compatible with each other. We paste them: the process
`pasteStop τ Z n` is equal to `Z k` on the stochastic interval `]]τ (k - 1), τ k]]`, up to a
correction making it continuous at `τ (k - 1)`, for `k ≤ n`. The pasted finite variation parts are
compatible and can be glued with `ProbabilityTheory.exists_eventually_eq_of_compatible`.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VIII, §1.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, I.4.25.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace ProbabilityTheory

section Algebra

variable {ι Ω F F' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {X Y M N A B : ι → Ω → F}

namespace IsSemimartingaleDecomposition

/-- A scalar multiple of a semimartingale decomposition is a semimartingale decomposition. -/
lemma const_smul [CompleteSpace F] (h : IsSemimartingaleDecomposition X M A 𝓕 P) (c : ℝ) :
    IsSemimartingaleDecomposition (c • X) (c • M) (c • A) 𝓕 P where
  isLocalMartingale := h.isLocalMartingale.const_smul c
  stronglyAdapted := h.stronglyAdapted.smul c
  hasFiniteVariation := h.hasFiniteVariation.smul c
  localMartingale_bot := by simp [h.localMartingale_bot]
  finiteVariation_bot := by simp [h.finiteVariation_bot]
  eq_add t ω := by simp [h.eq_add t ω]

/-- The negation of a semimartingale decomposition is a semimartingale decomposition. -/
lemma neg [CompleteSpace F] (h : IsSemimartingaleDecomposition X M A 𝓕 P) :
    IsSemimartingaleDecomposition (-X) (-M) (-A) 𝓕 P := by
  simpa using h.const_smul (-1)

/-- The image of a semimartingale decomposition by a continuous linear map is a semimartingale
decomposition. -/
lemma continuousLinearMap_comp [CompleteSpace F] [CompleteSpace F']
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (L : F →L[ℝ] F') :
    IsSemimartingaleDecomposition (fun t ω ↦ L (X t ω)) (fun t ω ↦ L (M t ω))
      (fun t ω ↦ L (A t ω)) 𝓕 P where
  isLocalMartingale := h.isLocalMartingale.continuousLinearMap_comp L
  stronglyAdapted t := L.continuous.comp_stronglyMeasurable (h.stronglyAdapted t)
  hasFiniteVariation :=
    ⟨fun ω ↦ (h.hasFiniteVariation.isRightContinuous ω).continuous_comp L.continuous,
      fun ω ↦ L.lipschitzWith.comp_locallyBoundedVariationOn
        (h.hasFiniteVariation.locallyBoundedVariationOn ω)⟩
  localMartingale_bot := by ext ω; simp [congr_fun h.localMartingale_bot ω]
  finiteVariation_bot := by ext ω; simp [congr_fun h.finiteVariation_bot ω]
  eq_add t ω := by simp [h.eq_add t ω]

variable [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [CompleteSpace F]
  [IsFiniteMeasure P] [Approximable 𝓕 P]

/-- The sum of two semimartingale decompositions is a semimartingale decomposition. -/
lemma add (hX : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hY : IsSemimartingaleDecomposition Y N B 𝓕 P) :
    IsSemimartingaleDecomposition (X + Y) (M + N) (A + B) 𝓕 P where
  isLocalMartingale := hX.isLocalMartingale.add hY.isLocalMartingale
  stronglyAdapted := hX.stronglyAdapted.add hY.stronglyAdapted
  hasFiniteVariation := hX.hasFiniteVariation.add hY.hasFiniteVariation
  localMartingale_bot := by simp [hX.localMartingale_bot, hY.localMartingale_bot]
  finiteVariation_bot := by simp [hX.finiteVariation_bot, hY.finiteVariation_bot]
  eq_add t ω := by
    simp only [Pi.add_apply]
    rw [hX.eq_add t ω, hY.eq_add t ω]
    abel

/-- The difference of two semimartingale decompositions is a semimartingale decomposition. -/
lemma sub (hX : IsSemimartingaleDecomposition X M A 𝓕 P)
    (hY : IsSemimartingaleDecomposition Y N B 𝓕 P) :
    IsSemimartingaleDecomposition (X - Y) (M - N) (A - B) 𝓕 P := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

end IsSemimartingaleDecomposition

namespace IsSemimartingale

/-- A scalar multiple of a semimartingale is a semimartingale. -/
lemma const_smul [CompleteSpace F] (hX : IsSemimartingale X 𝓕 P) (c : ℝ) :
    IsSemimartingale (c • X) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  ⟨hX.stronglyAdapted.smul c, fun ω ↦ (hX.isCadlag ω).const_smul c, _, _, h.const_smul c⟩

/-- The negation of a semimartingale is a semimartingale. -/
lemma neg [CompleteSpace F] (hX : IsSemimartingale X 𝓕 P) : IsSemimartingale (-X) 𝓕 P := by
  simpa using hX.const_smul (-1)

/-- The image of a semimartingale by a continuous linear map is a semimartingale. -/
lemma continuousLinearMap_comp [CompleteSpace F] [CompleteSpace F'] (hX : IsSemimartingale X 𝓕 P)
    (L : F →L[ℝ] F') :
    IsSemimartingale (fun t ω ↦ L (X t ω)) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  ⟨fun t ↦ L.continuous.comp_stronglyMeasurable (hX.stronglyAdapted t),
    fun ω ↦ (hX.isCadlag ω).continuous_comp L.continuous, _, _, h.continuousLinearMap_comp L⟩

variable [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [CompleteSpace F]
  [IsFiniteMeasure P] [Approximable 𝓕 P]

/-- The sum of two semimartingales is a semimartingale. -/
lemma add (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) :
    IsSemimartingale (X + Y) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  have ⟨_, _, h'⟩ := hY.exists_isSemimartingaleDecomposition
  ⟨hX.stronglyAdapted.add hY.stronglyAdapted, fun ω ↦ (hX.isCadlag ω).add (hY.isCadlag ω), _, _,
    h.add h'⟩

/-- The difference of two semimartingales is a semimartingale. -/
lemma sub (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) :
    IsSemimartingale (X - Y) 𝓕 P := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- A finite sum of semimartingales is a semimartingale. -/
lemma finset_sum {κ : Type*} (s : Finset κ) {Z : κ → ι → Ω → F}
    (h : ∀ i ∈ s, IsSemimartingale (Z i) 𝓕 P) :
    IsSemimartingale (fun t ω ↦ ∑ i ∈ s, Z i t ω) 𝓕 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasFiniteVariation_const (0 : F)).isSemimartingale_of_isCadlag (P := P)
      (stronglyAdapted_zero F 𝓕) fun _ ↦ IsCadlag.const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end IsSemimartingale

variable [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] [CompleteSpace F]
  [IsFiniteMeasure P] [Approximable 𝓕 P]

/-- A process is a semimartingale if its coordinates in a finite basis are semimartingales. -/
lemma isSemimartingale_of_forall_basis_repr {κ : Type*} [Finite κ] (b : Module.Basis κ ℝ F)
    (h : ∀ i, IsSemimartingale (fun t ω ↦ b.repr (X t ω) i) 𝓕 P) :
    IsSemimartingale X 𝓕 P := by
  have := Fintype.ofFinite κ
  have h_eq : X = fun t ω ↦ ∑ i, b.repr (X t ω) i • b i := by
    ext t ω
    exact (b.sum_repr (X t ω)).symm
  rw [h_eq]
  exact IsSemimartingale.finset_sum _ fun i _ ↦
    (h i).continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))

end Algebra

section StoppedProcess

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} [Zero E]
  {X : ι → Ω → E}

-- TODO: move to `BrownianMotion/Auxiliary/StoppedProcess.lean`
/-- For a process vanishing at `⊥`, the stopped process `X^τ` is `1_{τ > ⊥} X^τ`. -/
lemma stoppedProcess_eq_stopIndicator_of_bot_eq_zero (hX : X ⊥ = 0) (τ : Ω → WithTop ι) :
    stoppedProcess X τ = stopIndicator τ X := by
  ext t ω
  rw [stopIndicator_apply]
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · rw [ite_eq_right (by simp [h]), stoppedProcess, h, min_eq_right bot_le,
      ← WithTop.coe_bot, WithTop.untopA_coe, hX, Pi.zero_apply]
  · rw [ite_eq_left h]
    rfl

end StoppedProcess

section Stopping

variable {ι Ω F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure P]
  [Approximable 𝓕 P] {X M A : ι → Ω → F} {τ : Ω → WithTop ι}

namespace IsSemimartingaleDecomposition

/-- A semimartingale decomposition of `X` gives a semimartingale decomposition of the stopped
process `1_{τ > ⊥} X^τ`. -/
lemma stopIndicator (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingaleDecomposition (MeasureTheory.stopIndicator τ X)
      (MeasureTheory.stopIndicator τ M) (MeasureTheory.stopIndicator τ A) 𝓕 P where
  isLocalMartingale := h.isLocalMartingale.stopIndicator hτ
  stronglyAdapted := stronglyAdapted_stopIndicator h.stronglyAdapted
    h.hasFiniteVariation.isRightContinuous hτ
  hasFiniteVariation := isStable_hasFiniteVariation A h.hasFiniteVariation τ hτ
  localMartingale_bot := by simp [stopIndicator_bot, h.localMartingale_bot]
  finiteVariation_bot := by simp [stopIndicator_bot, h.finiteVariation_bot]
  eq_add t ω := by
    have hb : (min ((⊥ : ι) : WithTop ι) (τ ω)).untopA = ⊥ := by
      rw [min_eq_left (by simp), WithTop.untopA_coe]
    simp only [stopIndicator_apply]
    split_ifs with hω
    · rw [hb, h.eq_add]
    · simp

/-- A semimartingale decomposition of `X` gives a semimartingale decomposition of the stopped
process `X^τ`. -/
lemma stoppedProcess (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingaleDecomposition (MeasureTheory.stoppedProcess X τ)
      (MeasureTheory.stopIndicator τ M) (MeasureTheory.stopIndicator τ A) 𝓕 P where
  isLocalMartingale := h.isLocalMartingale.stopIndicator hτ
  stronglyAdapted := stronglyAdapted_stopIndicator h.stronglyAdapted
    h.hasFiniteVariation.isRightContinuous hτ
  hasFiniteVariation := isStable_hasFiniteVariation A h.hasFiniteVariation τ hτ
  localMartingale_bot := by simp [stopIndicator_bot, h.localMartingale_bot]
  finiteVariation_bot := by simp [stopIndicator_bot, h.finiteVariation_bot]
  eq_add t ω := by
    rw [← stoppedProcess_eq_stopIndicator_of_bot_eq_zero h.localMartingale_bot,
      ← stoppedProcess_eq_stopIndicator_of_bot_eq_zero h.finiteVariation_bot]
    have hb : (min ((⊥ : ι) : WithTop ι) (τ ω)).untopA = ⊥ := by
      rw [min_eq_left (by simp), WithTop.untopA_coe]
    simp only [MeasureTheory.stoppedProcess]
    rw [hb, h.eq_add]

end IsSemimartingaleDecomposition

/-- A semimartingale stopped at a stopping time `τ` and multiplied by `1_{τ > ⊥}` is a
semimartingale. -/
lemma IsSemimartingale.stopIndicator (hX : IsSemimartingale X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingale (stopIndicator τ X) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  ⟨stronglyAdapted_stopIndicator hX.stronglyAdapted hX.isRightContinuous hτ,
    isCadlag_stopIndicator hX.isCadlag hτ, _, _, h.stopIndicator hτ⟩

/-- Semimartingales form a stable class. -/
lemma isStable_isSemimartingale : IsStable 𝓕 (IsSemimartingale (F := F) · 𝓕 P) :=
  fun _ hX _ hτ ↦ hX.stopIndicator hτ

/-- A stopped semimartingale is a semimartingale. -/
lemma IsSemimartingale.stoppedProcess (hX : IsSemimartingale X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingale (stoppedProcess X τ) 𝓕 P :=
  have ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  ⟨by
    borelize ι
    exact ((hX.stronglyAdapted.isStronglyProgressive_of_rightContinuous
      hX.isRightContinuous).stoppedProcess hτ).stronglyAdapted,
    fun ω ↦ (hX.isCadlag ω).stoppedProcess τ, _, _, h.stoppedProcess hτ⟩

end Stopping

end ProbabilityTheory

namespace ProbabilityTheory

section Pasting

/-! ### Pasting processes along a sequence of stopping times -/

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω} [AddCommGroup E]
  {τ : ℕ → Ω → WithTop ι}

/-- Pasting of processes along a sequence of times `τ`: `pasteStop τ Z 0 = 1_{τ 0 > ⊥} (Z 0)^{τ 0}`
and `pasteStop τ Z (n + 1)` adds to `pasteStop τ Z n` the increment of `Z (n + 1)` between the times
`τ n` and `τ (n + 1)`. -/
private noncomputable def pasteStop (τ : ℕ → Ω → WithTop ι) (Z : ℕ → ι → Ω → E) :
    ℕ → ι → Ω → E
  | 0 => stopIndicator (τ 0) (Z 0)
  | n + 1 => pasteStop τ Z n + stopIndicator (τ (n + 1)) (Z (n + 1))
      - stopIndicator (τ n) (Z (n + 1))

omit [OrderBot ι] in
private lemma inf_eq_of_monotone (hτ : ∀ ω, Monotone (τ · ω)) {j k : ℕ} (hkj : k ≤ j) :
    τ j ⊓ τ k = τ k ∧ τ k ⊓ τ j = τ k :=
  ⟨funext fun ω ↦ inf_eq_right.2 (hτ ω hkj), funext fun ω ↦ inf_eq_left.2 (hτ ω hkj)⟩

private lemma stopIndicator_pasteStop_of_le (hτ : ∀ ω, Monotone (τ · ω)) (Z : ℕ → ι → Ω → E)
    {n m : ℕ} (hnm : n ≤ m) :
    stopIndicator (τ m) (pasteStop τ Z n) = pasteStop τ Z n := by
  induction n with
  | zero =>
    simp only [pasteStop]
    rw [stopIndicator_stopIndicator, (inf_eq_of_monotone hτ hnm).1]
  | succ n ih =>
    simp only [pasteStop]
    rw [stopIndicator_sub, stopIndicator_add, ih (by omega), stopIndicator_stopIndicator,
      stopIndicator_stopIndicator, (inf_eq_of_monotone hτ hnm).1,
      (inf_eq_of_monotone hτ (show n ≤ m by omega)).1]

private lemma stopIndicator_pasteStop_of_ge (hτ : ∀ ω, Monotone (τ · ω)) (Z : ℕ → ι → Ω → E)
    {n m : ℕ} (hnm : n ≤ m) :
    stopIndicator (τ n) (pasteStop τ Z m) = pasteStop τ Z n := by
  induction m, hnm using Nat.le_induction with
  | base => exact stopIndicator_pasteStop_of_le hτ Z le_rfl
  | succ m hnm ih =>
    simp only [pasteStop]
    rw [stopIndicator_sub, stopIndicator_add, ih, stopIndicator_stopIndicator,
      stopIndicator_stopIndicator, (inf_eq_of_monotone hτ (show n ≤ m + 1 by omega)).2,
      (inf_eq_of_monotone hτ hnm).2, add_sub_cancel_right]

private lemma pasteStop_add (Z W : ℕ → ι → Ω → E) (n : ℕ) :
    pasteStop τ (Z + W) n = pasteStop τ Z n + pasteStop τ W n := by
  induction n with
  | zero => simp [pasteStop, stopIndicator_add]
  | succ n ih =>
    simp only [pasteStop, ih, Pi.add_apply, stopIndicator_add]
    abel

private lemma pasteStop_stopIndicator (hτ : ∀ ω, Monotone (τ · ω)) (X : ι → Ω → E) (n : ℕ) :
    pasteStop τ (fun k ↦ stopIndicator (τ k) X) n = stopIndicator (τ n) X := by
  induction n with
  | zero => simp [pasteStop, stopIndicator_stopIndicator]
  | succ n ih =>
    simp only [pasteStop, ih, stopIndicator_stopIndicator, inf_idem,
      (inf_eq_of_monotone hτ (Nat.le_succ n)).2]
    abel

private lemma pasteStop_bot {Z : ℕ → ι → Ω → E} (hZ : ∀ k, Z k ⊥ = 0) (n : ℕ) :
    pasteStop τ Z n ⊥ = 0 := by
  induction n with
  | zero => simp [pasteStop, stopIndicator_bot, hZ]
  | succ n ih => simp [pasteStop, ih, stopIndicator_bot, hZ]

end Pasting

section Gluing

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [CompleteSpace F] [𝓕.IsComplete P]

/-- **Gluing processes with finite variation**: let `τ` be a sequence of times which tends to `⊤`
almost surely, and let `A n` be adapted processes with finite variation, vanishing at `⊥`, such that
`1_{τ n > ⊥} (A m)^{τ n}` is indistinguishable from `A n` for `n ≤ m`. Then there is an adapted
process `Z` with finite variation, vanishing at `⊥`, such that `1_{τ n > ⊥} Z^{τ n}` is
indistinguishable from `A n` for all `n`. -/
lemma exists_hasFiniteVariation_stopIndicator_eq {τ : ℕ → Ω → WithTop ι}
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤)) {A : ℕ → ι → Ω → F}
    (hA : ∀ n, StronglyAdapted 𝓕 (A n)) (hA_fv : ∀ n, HasFiniteVariation (A n))
    (hA_bot : ∀ n, A n ⊥ = 0)
    (h_cons : ∀ n m, n ≤ m → ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (A m) t ω = A n t ω) :
    ∃ Z : ι → Ω → F, StronglyAdapted 𝓕 Z ∧ HasFiniteVariation Z ∧ Z ⊥ = 0 ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) Z t ω = A n t ω := by
  obtain ⟨Y, G, hG, hY_ev, hY_zero, hY_lim, hY_cadlag, hY_eq⟩ :=
    exists_eventually_eq_of_compatible (𝓕 := 𝓕) hτ (fun n ω ↦ (hA_fv n).isCadlag ω) h_cons
  refine ⟨Y, fun t ↦ stronglyMeasurable_of_tendsto atTop
    (fun n ↦ (hA n t).indicator (𝓕.mono bot_le _ hG)) (tendsto_pi_nhds.2 (hY_lim t)),
    ⟨fun ω ↦ (hY_cadlag ω).isRightContinuous, fun ω ↦ ?_⟩, ?_, hY_eq⟩
  · by_cases hω : ω ∈ G
    · intro a b _ _
      obtain ⟨n, hn⟩ := (hY_ev ω hω b).exists
      rw [BoundedVariationOn,
        eVariationOn.eq_of_eqOn (s := univ ∩ Icc a b) fun s hs ↦ hn s hs.2.2]
      exact (hA_fv n).locallyBoundedVariationOn ω a b (mem_univ _) (mem_univ _)
    · rw [show (Y · ω) = fun _ ↦ 0 from funext (hY_zero ω hω)]
      exact (boundedVariationOn_const (0 : F) univ).locallyBoundedVariationOn
  · ext ω
    by_cases hω : ω ∈ G
    · obtain ⟨n, hn⟩ := (hY_ev ω hω ⊥).exists
      simp [hn ⊥ le_rfl, hA_bot]
    · exact hY_zero ω hω ⊥

end Gluing

section Localization

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure P]
  [Approximable 𝓕 P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

/-- **Semimartingales are a local class**: an adapted process with càdlàg paths which is locally a
semimartingale is a semimartingale. -/
theorem isSemimartingale_of_locally (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (h : Locally (IsSemimartingale · 𝓕 P) 𝓕 X P) :
    IsSemimartingale X 𝓕 P := by
  obtain ⟨τ, hτ, hτ_mono, hτX⟩ := isStable_isSemimartingale.exists_monotone_localSeq h
  choose M A hMA using fun n ↦ (hτX n).exists_isSemimartingaleDecomposition
  have hτ_st := hτ.isStoppingTime
  -- the pasted local martingale and finite variation parts
  set M' := pasteStop τ M
  set A' := pasteStop τ A
  have h_dec (n : ℕ) :
      stopIndicator (τ n) X = stopIndicator (τ n) (fun _ ↦ X ⊥) + M' n + A' n := by
    have h1 : (fun k ↦ stopIndicator (τ k) X)
        = (fun k ↦ stopIndicator (τ k) (fun _ ↦ X ⊥)) + M + A := by
      ext k t ω
      simp only [Pi.add_apply]
      rw [stopIndicator_const_bot]
      exact (hMA k).eq_add t ω
    rw [← pasteStop_stopIndicator hτ_mono X n, h1, pasteStop_add, pasteStop_add,
      pasteStop_stopIndicator hτ_mono]
  have hA'_fv (n : ℕ) : StronglyAdapted 𝓕 (A' n) ∧ HasFiniteVariation (A' n) := by
    have hs (k j : ℕ) : StronglyAdapted 𝓕 (stopIndicator (τ j) (A k)) ∧
        HasFiniteVariation (stopIndicator (τ j) (A k)) :=
      ⟨stronglyAdapted_stopIndicator (hMA k).stronglyAdapted
        (hMA k).hasFiniteVariation.isRightContinuous (hτ_st j),
        isStable_hasFiniteVariation _ (hMA k).hasFiniteVariation _ (hτ_st j)⟩
    induction n with
    | zero => exact hs 0 0
    | succ n ih =>
      exact ⟨(ih.1.add (hs _ _).1).sub (hs _ _).1, (ih.2.add (hs _ _).2).sub (hs _ _).2⟩
  have hM' (n : ℕ) : IsLocalMartingale (M' n) 𝓕 P := by
    induction n with
    | zero => exact (hMA 0).isLocalMartingale.stopIndicator (hτ_st 0)
    | succ n ih =>
      exact (ih.add ((hMA (n + 1)).isLocalMartingale.stopIndicator (hτ_st (n + 1)))).sub
        ((hMA (n + 1)).isLocalMartingale.stopIndicator (hτ_st n))
  -- glue the compatible finite variation parts
  obtain ⟨A₀, hA₀, hA₀_fv, hA₀_bot, hA₀_eq⟩ := exists_hasFiniteVariation_stopIndicator_eq
    hτ.tendsto_top (fun n ↦ (hA'_fv n).1) (fun n ↦ (hA'_fv n).2)
    (pasteStop_bot fun k ↦ (hMA k).finiteVariation_bot)
    (fun n m hnm ↦ ae_of_all _ fun ω t ↦ by rw [stopIndicator_pasteStop_of_ge hτ_mono A hnm])
  -- the local martingale part of `X`
  set M₀ : ι → Ω → F := fun t ω ↦ X t ω - X ⊥ ω - A₀ t ω with hM₀_def
  have hM₀ : StronglyAdapted 𝓕 M₀ := (hX.sub fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le)).sub hA₀
  have hM₀_cadlag (ω : Ω) : IsCadlag (M₀ · ω) :=
    ((hX_cadlag ω).sub IsCadlag.const).sub (hA₀_fv.isCadlag ω)
  have hM₀_loc : IsLocalMartingale M₀ 𝓕 P := by
    refine (isStable_martingale.locally_locally_iff' (𝓕 := 𝓕) (P := P)).1 ⟨τ, hτ, fun n ↦ ?_⟩
    refine (hM' n).congr (stronglyAdapted_stopIndicator hM₀
      (fun ω ↦ (hM₀_cadlag ω).isRightContinuous) (hτ_st n))
      (isCadlag_stopIndicator hM₀_cadlag (hτ_st n)) ?_
    filter_upwards [hA₀_eq n] with ω hω t
    have h_eq : stopIndicator (τ n) M₀
        = stopIndicator (τ n) X - stopIndicator (τ n) (fun _ ↦ X ⊥) - stopIndicator (τ n) A₀ := by
      rw [← stopIndicator_sub, ← stopIndicator_sub]
      rfl
    change M' n t ω = stopIndicator (τ n) M₀ t ω
    rw [h_eq, h_dec n]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hω t]
    abel
  refine ⟨hX, hX_cadlag, M₀, A₀, hM₀_loc, hA₀, hA₀_fv, ?_, hA₀_bot, fun t ω ↦ ?_⟩
  · ext ω
    simp [M₀, hA₀_bot]
  · simp only [M₀]
    abel

/-- An adapted process with càdlàg paths is a semimartingale if and only if it is locally a
semimartingale. -/
theorem locally_isSemimartingale_iff (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    Locally (IsSemimartingale · 𝓕 P) 𝓕 X P ↔ IsSemimartingale X 𝓕 P :=
  ⟨isSemimartingale_of_locally hX hX_cadlag, fun h ↦ .of_prop h⟩

end Localization

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

example {𝓕 : Filtration ℕ mΩ} {X Y : ℕ → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) (c : ℝ) :
    IsSemimartingale (X + c • Y) 𝓕 P :=
  hX.add (hY.const_smul c)

example {𝓕 : Filtration ℝ≥0 mΩ} {X Y : ℝ≥0 → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) (c : ℝ) :
    IsSemimartingale (X + c • Y) 𝓕 P :=
  hX.add (hY.const_smul c)

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartingale (stoppedProcess X τ) 𝓕 P :=
  hX.stoppedProcess hτ

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    Locally (IsSemimartingale · 𝓕 P) 𝓕 X P ↔ IsSemimartingale X 𝓕 P :=
  locally_isSemimartingale_iff hX hX_cadlag

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    Locally (IsSemimartingale · 𝓕 P) 𝓕 X P ↔ IsSemimartingale X 𝓕 P :=
  locally_isSemimartingale_iff hX hX_cadlag

end Examples
