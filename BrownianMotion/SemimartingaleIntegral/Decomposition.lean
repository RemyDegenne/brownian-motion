/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Compensator.PredictableDensity
public import BrownianMotion.Compensator.PredictableVariation
public import BrownianMotion.Semimartingale.Canonical
public import BrownianMotion.SemimartingaleIntegral.LocalMartingale
public import BrownianMotion.SemimartingaleIntegral.Memin
public import BrownianMotion.SemimartingaleIntegral.MeminVector

/-!
# The integral and the decompositions of the integrator

For a decomposition `X = X_⊥ + N + A` of a semimartingale with values in a Hilbert space, a process
`V` integrable with respect to `N` and to `A` is integrable with respect to `X`, and
`∫ B (V, dX) = ∫ B (V, dN) + ∫ B (V, dA)`. Integrability with respect to `N` and `A` follows from
conditions which depend on the bilinear map `B`, unlike those of the decomposition class
`IsDecompositionIntegrable`: bounds, uniform in `n`, on the predictable quadratic variations of the
integrals `∫ B (V 1_{‖V‖ ≤ n}, dN)` of the truncations and on the variations of
`∫ B (V 1_{‖V‖ ≤ n}, dA)`. The jumps need no separate condition: `∑_{s ≤ t} ‖B (V s, ΔN s)‖² < ∞`
follows from the weighted Bessel inequality (`WeightedBessel.lean`).

For a special semimartingale `X` with canonical decomposition `X = X_⊥ + M + C` (`C` predictable),
and `V ∈ L(X)`, the integral `∫ B (V, dX)` is a special semimartingale if and only if `V` is
integrable with respect to `M` and to `C`, `∫ B (V, dM)` is a local martingale and `∫ B (V, dC)` is
predictable (up to indistinguishability). Its canonical decomposition is then
`∫ B (V, dM) + ∫ B (V, dC)`.

## Main statements

* `ProbabilityTheory.IsSemimartingaleDecomposition.isSemimartIntegrable_of_isSemimartIntegrable`:
  `V ∈ L(N) ∩ L(A)` implies `V ∈ L(X)`, with `∫ B (V, dX) = ∫ B (V, dN) + ∫ B (V, dA)`.
* `ProbabilityTheory.HasFiniteVariation.isSemimartIntegrable_of_iSup_eVariationOn_ne_top`: a
  bilinear criterion for `V ∈ L(A)`, for `A` of finite variation.
* `IsLocallySquareIntegrable.isSemimartIntegrable_of_iSup_predQuadVariation_ne_top`: a bilinear
  criterion for `V ∈ L(N)`, for `N` locally square-integrable, with `∫ B (V, dN)`
  locally square-integrable.
* `ProbabilityTheory.IsSemimartingaleDecomposition.isSemimartIntegrable_of_iSup_ne_top`: the two
  criteria together, a sufficient condition for `V ∈ L(X)` in terms of a decomposition of `X`.
* `ProbabilityTheory.IsSemimartIntegrable.exists_isSemimartingaleDecomposition_iSup_ne_top`: the
  converse, every `V ∈ L(X)` satisfies these conditions for some decomposition of `X`
  (Cherny–Shiryaev), and
  `IsSemimartingale.isSemimartIntegrable_iff_exists_isSemimartingaleDecomposition`: the resulting
  description of `L(X)`.
* `ProbabilityTheory.ae_eq_of_add_ae_eq_add`: uniqueness of the canonical decomposition up to
  indistinguishability.
* `ProbabilityTheory.IsSemimartIntegrable.isSpecialSemimartingale_semimartIntegral_iff`: the
  canonical decomposition of an integral against a special semimartingale, from
  `ProbabilityTheory.IsSemimartIntegrable.ae_eq_truncation_of_isSemimartingaleDecomposition`.

## Implementation notes

The bilinear criteria go through the normalization `U = (1 + ‖V‖)⁻¹ V` of
`BrownianMotion.SemimartingaleIntegral.MeminVector`: the conditions say that `1 + ‖V‖` is
integrable for the decomposition `∫ B (U, dN) + ∫ B (U, dA)` of `∫ B (U, dX)`. For the part of
finite variation, the variation of
`∫ B (V 1_{‖V‖ ≤ n}, dA) = ∫ (1 + ‖V‖) 1_{‖V‖ ≤ n} d(∫ B (U, dA))` is computed by
`MeasureTheory.VectorMeasure.variation_withDensity`.

For the canonical decomposition, the integral of the truncation `V 1_{‖V‖ ≤ n} = 1_{‖V‖ ≤ n} V`
against `X` has the two canonical decompositions `∫ B (V 1_{‖V‖ ≤ n}, dM) + ∫ B (V 1_{‖V‖ ≤ n}, dC)`
and, by associativity, `∫ 1_{‖V‖ ≤ n} dM' + ∫ 1_{‖V‖ ≤ n} dC'` for the canonical decomposition
`M' + C'` of `∫ B (V, dX)`. They agree by uniqueness, and the integrals against `M'` and `C'`
converge in the Émery topology to `M'` and `C'` by dominated convergence: the truncated integrals
against `M` and `C` converge to semimartingales, so that `V ∈ L(M) ∩ L(C)`.

For the converse of the sufficient conditions, the jumps with `‖ΔX‖ > 1` or `‖B (V, ΔX)‖ > 1`,
finitely many on compacts, are removed (`MeasureTheory.StronglyAdapted.exists_jump_le_one`). Then
`X - J` and `∫ B (V, d(X - J))` have bounded jumps, hence canonical decompositions with locally
square-integrable martingale parts, and the agreement of the truncated canonical decompositions
bounds the integrals of the truncations by the parts of the canonical decomposition of
`∫ B (V, d(X - J))`.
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
  {B : E →L[ℝ] F →L[ℝ] G} {X M A : ι → Ω → F} {V : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The local martingale part of a decomposition of a semimartingale is adapted with càdlàg paths,
hence a semimartingale. -/
lemma IsSemimartingaleDecomposition.isSemimartingale_localMartingale
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hX : IsSemimartingale X 𝓕 P) :
    StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧ IsSemimartingale M 𝓕 P := by
  have hM : M = fun t ω ↦ X t ω - X ⊥ ω - A t ω := by
    ext t ω
    rw [h.eq_add t ω]
    abel
  have hM_ad : StronglyAdapted 𝓕 M := by
    rw [hM]
    exact fun t ↦ ((hX.stronglyAdapted t).sub ((hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le))).sub
      (h.stronglyAdapted t)
  have hM_cadlag (ω : Ω) : IsCadlag (M · ω) := by
    rw [hM]
    exact ((hX.isCadlag ω).sub IsCadlag.const).sub (h.hasFiniteVariation.isCadlag ω)
  exact ⟨hM_ad, hM_cadlag, h.isLocalMartingale.isSemimartingale hM_ad hM_cadlag⟩

/-- **The integral against a decomposition**: for a decomposition `X = X_⊥ + M + A`, a process `V`
integrable with respect to `M` and to `A` is integrable with respect to `X`, and
`∫ B (V, dX) = ∫ B (V, dM) + ∫ B (V, dA)`. -/
theorem IsSemimartingaleDecomposition.isSemimartIntegrable_of_isSemimartIntegrable
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (hX : IsSemimartingale X 𝓕 P)
    (hVM : IsSemimartIntegrable B V M 𝓕 P) (hVA : IsSemimartIntegrable B V A 𝓕 P) :
    IsSemimartIntegrable B V X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = (V ●[B; 𝓕, P] M) t ω + (V ●[B; 𝓕, P] A) t ω := by
  have hMs := (h.isSemimartingale_localMartingale hX).2.2
  have hAs : IsSemimartingale A 𝓕 P := h.hasFiniteVariation.isSemimartingale h.stronglyAdapted
  obtain ⟨hMA, hMA_eq⟩ := hVM.add_right hMs hAs hVA
  obtain ⟨hX', hX'_eq⟩ := hMA.congr_right (hMs.add hAs) hX (ae_of_all _ fun ω t ↦ by
    rw [h.eq_add t ω]
    simp [h.localMartingale_bot, h.finiteVariation_bot, add_assoc])
  refine ⟨hX', ?_⟩
  filter_upwards [hX'_eq, hMA_eq] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]

/-- Auxiliary statement for `HasFiniteVariation.isSemimartIntegrable_of_iSup_eVariationOn_ne_top`:
the case of a bound on every path. -/
private theorem HasFiniteVariation.isSemimartIntegrable_of_iSup_eVariationOn_ne_top_aux
    (hA_ad : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A) (hV : IsStronglyPredictable 𝓕 V)
    (hVA : ∀ ω t, ⨆ n : ℕ, eVariationOn (fun s ↦ stieltjesIntegralProcess B
      (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) A s ω) (Iic t) ≠ ∞) :
    IsSemimartIntegrable B V A 𝓕 P ∧ ∃ A' : ι → Ω → G, HasFiniteVariation A' ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] A) t ω = A' t ω := by
  set U : ι → Ω → E := fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω with hU_def
  set K : ι → Ω → ℝ := fun t ω ↦ 1 + ‖V t ω‖ with hK_def
  set T : ℕ → ι → Ω → E := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 + ‖V t ω‖ else 0 with hS_def
  have hU_pred : IsStronglyPredictable 𝓕 U := hV.normalize
  have hK_pred : IsStronglyPredictable 𝓕 K := hV.one_add_norm
  have hS_pred (n : ℕ) : IsStronglyPredictable 𝓕 (S n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV).measurable
      measurable_const) hK_pred stronglyMeasurable_const
  have hS_le (n : ℕ) (t : ι) (ω : Ω) : ‖S n t ω‖ ≤ n + 1 := by
    simp only [hS_def]
    split_ifs with h
    · rw [Real.norm_of_nonneg (by positivity)]
      linarith
    · simp only [norm_zero]
      positivity
  have hSU (n : ℕ) (t : ι) (ω : Ω) : S n t ω • U t ω = T n t ω := by
    simp only [hS_def, hU_def, hT_def]
    split_ifs
    · exact one_add_norm_smul_inv_one_add_norm_smul _
    · exact zero_smul _ _
  have hU_le (t : ι) (ω : Ω) : ‖U t ω‖ ≤ 1 := norm_inv_one_add_norm_smul_le _
  have hUA : StieltjesIntegrable U A :=
    hU_pred.isStronglyProgressive.stieltjesIntegrable hA fun ω t ↦ ⟨1, fun s _ ↦ hU_le s ω⟩
  set FU := stieltjesIntegralProcess B U A with hFU_def
  have hFU : HasFiniteVariation FU := hasFiniteVariation_stieltjesIntegralProcess hA hUA
  have hFU_ad : StronglyAdapted 𝓕 FU :=
    stronglyAdapted_stieltjesIntegralProcess hA_ad hA hU_pred.isStronglyProgressive hUA
  -- `1 + ‖V‖` is integrable against the variation of `d(∫ B (U, dA))`
  have hKF : StieltjesIntegrable K FU := by
    intro ω t
    have hf := hA.locallyBoundedVariationOn ω
    have hf_rc := hA.isRightContinuous ω
    have hg := hFU.locallyBoundedVariationOn ω
    have hg_rc := hFU.isRightContinuous ω
    set μ := stieltjesMeasureIic (FU · ω) t with hμ_def
    have hKm : StronglyMeasurable (K · ω) := hK_pred.stronglyMeasurable_apply_right ω
    have hSm (n : ℕ) : StronglyMeasurable (S n · ω) :=
      (hS_pred n).stronglyMeasurable_apply_right ω
    have hS_int (n : ℕ) (u : ι) : (stieltjesMeasureIic (FU · ω) u).Integrable (S n · ω) :=
      integrable_stieltjesMeasureIic_of_norm_le hg hg_rc (hSm n) fun s _ ↦ hS_le n s ω
    -- the variation of `∫ B (V 1_{‖V‖ ≤ n}, dA)` is `∫ S n d|dFU|`
    have h_var (n : ℕ) : ∫⁻ s, ‖S n s ω‖ₑ ∂μ.variation
        = eVariationOn (fun s ↦ stieltjesIntegralProcess B (T n) A s ω) (Iic t) := by
      have h_fun : (fun s ↦ stieltjesIntegralProcess B (T n) A s ω)
          = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (S n · ω) (FU · ω) := by
        ext u
        have h := stieltjesIntegral_assoc
          (B₁ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (B₂ := B)
          (B₃ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)) (B₄ := B)
          (fun x y z ↦ by simp) hf hf_rc (fun u ↦ hUA ω u) (hSm n).aestronglyMeasurable
          (Integrable.of_bound ((hSm n).norm.mul
            (hU_pred.stronglyMeasurable_apply_right ω).norm).aestronglyMeasurable ((n + 1) * 1)
            (ae_of_all _ fun s ↦ ?_)) (t := u)
        · simp only [ContinuousLinearMap.lsmul_apply, hSU] at h
          exact h.symm
        · rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (hS_le n s ω) (hU_le s ω) (norm_nonneg _) (by positivity)
      have hI := locallyBoundedVariationOn_stieltjesIntegral
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) hg hg_rc (hS_int n)
      have hI_rc := isRightContinuous_stieltjesIntegral
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) hg hg_rc (hS_int n)
      rw [h_fun, ← _root_.variation_stieltjesMeasureIic_univ hI hI_rc,
        stieltjesMeasureIic_stieltjesIntegral hg hg_rc (hS_int n),
        VectorMeasure.variation_withDensity (hS_int n t) (fun x y ↦ by simp [nnNorm_smul]),
        VectorMeasure.variation_transpose_eq _ _ (by simp [nnNorm_smul, mul_comm]),
        MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    -- monotone convergence
    have h_mono : Monotone fun n s ↦ ‖S n s ω‖ₑ := by
      intro m n hmn s
      simp only [hS_def]
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact absurd (h₁.trans (Nat.cast_le.2 hmn)) h₂
      · simp
      · exact le_rfl
    have h_sup (s : ι) : ⨆ n, ‖S n s ω‖ₑ = ‖K s ω‖ₑ := by
      refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le ⌈‖V s ω‖⌉₊ ?_)
      · simp only [hS_def, hK_def]
        split_ifs <;> simp
      · simp only [hS_def, hK_def, Nat.le_ceil, ↓reduceIte, le_refl]
    refine ⟨hKm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_congr fun s ↦ h_sup s,
      lintegral_iSup (fun n ↦ (hSm n).measurable.eNorm) h_mono]
    simp_rw [h_var]
    exact (hVA ω t).lt_top
  -- `K ∈ L(∫ B (U, dA))`, hence `V = K U ∈ L(A)`
  have hAs : IsSemimartingale A 𝓕 P := hA.isSemimartingale hA_ad
  have hFUs : IsSemimartingale FU 𝓕 P := hFU.isSemimartingale hFU_ad
  obtain ⟨hKi, hK_eq⟩ := hFU.isSemimartIntegrable
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (P := P) hFU_ad hK_pred hKF
  obtain ⟨hU_int, hU_eq⟩ := hA.isSemimartIntegrable (B := B) (P := P) hA_ad hU_pred hUA
  obtain ⟨hK', hK'_eq⟩ := hKi.congr_right hFUs isSemimartingale_semimartIntegral
    (X' := U ●[B; 𝓕, P] A) (by
      filter_upwards [hU_eq] with ω h t
      rw [h t, h ⊥])
  have hKU : (fun t ω ↦ K t ω • U t ω) = V := by
    ext t ω
    exact one_add_norm_smul_inv_one_add_norm_smul _
  have hVA' := (hU_int.isSemimartIntegrable_semimartIntegral_iff hAs hK_pred).1 hK'
  rw [hKU] at hVA'
  refine ⟨hVA', stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K FU,
    hasFiniteVariation_stieltjesIntegralProcess hFU hKF, ?_⟩
  have h_assoc := (hU_int.smul_of_isSemimartIntegrable hAs hK').2
  rw [hKU] at h_assoc
  filter_upwards [h_assoc, hK'_eq, hK_eq] with ω e₁ e₂ e₃ t
  rw [e₁ t, e₂ t, e₃ t]

/-- **A bilinear criterion for integrands against a process with finite variation**: if, almost
surely, the integrals `∫ B (V 1_{‖V‖ ≤ n}, dA)` of the truncations of `V` have variation on `(⊥, t]`
bounded uniformly in `n`, then `V ∈ L(A)` and `∫ B (V, dA)` has finite variation (up to
indistinguishability). The condition depends on `B`: it bounds the variation of the measure
`B (V, dA)`, not `∫ ‖V‖ d|A|`. The proof goes through the normalization `U = (1 + ‖V‖)⁻¹ V`:
`1 + ‖V‖` is integrable against the variation of `∫ B (U, dA)`, by `variation_withDensity` and
monotone convergence. -/
theorem HasFiniteVariation.isSemimartIntegrable_of_iSup_eVariationOn_ne_top
    (hA_ad : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A) (hV : IsStronglyPredictable 𝓕 V)
    (hVA : ∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, eVariationOn (fun s ↦ stieltjesIntegralProcess B
      (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) A s ω) (Iic t) ≠ ∞) :
    IsSemimartIntegrable B V A 𝓕 P ∧ ∃ A' : ι → Ω → G, HasFiniteVariation A' ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] A) t ω = A' t ω := by
  classical
  -- `A₀` is `A` outside a null set of `𝓕 ⊥` containing the paths without the bound, and `0` on it
  obtain ⟨N₀, hN₀_sub, -, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hVA)
  set A₀ : ι → Ω → F := fun t ω ↦ if ω ∈ N₀ then 0 else A t ω with hA₀_def
  have hA₀_ad : StronglyAdapted 𝓕 A₀ := fun t ↦ StronglyMeasurable.ite
    (Filtration.IsComplete.measurableSet_of_null hN₀ t) stronglyMeasurable_const (hA_ad t)
  have hA₀_path (ω : Ω) : (A₀ · ω) = if ω ∈ N₀ then fun _ ↦ 0 else (A · ω) := by
    by_cases hω : ω ∈ N₀ <;> simp [hA₀_def, hω]
  have hA₀ : HasFiniteVariation A₀ :=
    { isRightContinuous := fun ω ↦ by
        rw [hA₀_path]
        split_ifs
        · exact (hasFiniteVariation_const (0 : F)).isRightContinuous ω
        · exact hA.isRightContinuous ω
      locallyBoundedVariationOn := fun ω ↦ by
        rw [hA₀_path]
        split_ifs
        · exact (hasFiniteVariation_const (0 : F)).locallyBoundedVariationOn ω
        · exact hA.locallyBoundedVariationOn ω }
  have hVA₀ (ω : Ω) (t : ι) : ⨆ n : ℕ, eVariationOn (fun s ↦ stieltjesIntegralProcess B
      (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) A₀ s ω) (Iic t) ≠ ∞ := by
    simp only [stieltjesIntegralProcess_apply, hA₀_path]
    split_ifs with hω
    · simp [eVariationOn.constant_on (f := fun _ : ι ↦ (0 : G)) (s := Iic t)
        (by simp [Set.subsingleton_singleton])]
    · exact not_not.1 (fun h ↦ hω (hN₀_sub h)) t
  obtain ⟨h₀, A', hA'_fv, hA'_eq⟩ :=
    hA₀.isSemimartIntegrable_of_iSup_eVariationOn_ne_top_aux (P := P) hA₀_ad hV hVA₀
  have hAA₀ : ∀ᵐ ω ∂P, ∀ t, A₀ t ω = A t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN₀] with ω hω t
    simp [hA₀_def, hω]
  obtain ⟨h, h_eq⟩ := h₀.congr_right (hA₀.isSemimartingale hA₀_ad) (hA.isSemimartingale hA_ad)
    (by filter_upwards [hAA₀] with ω h t; rw [h t, h ⊥])
  refine ⟨h, A', hA'_fv, ?_⟩
  filter_upwards [h_eq, hA'_eq] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]

/-- The integral of a bounded predictable process against a locally square-integrable martingale
is a locally square-integrable martingale. -/
theorem IsLocallySquareIntegrable.isLocallySquareIntegrable_semimartIntegral {N : ι → Ω → F}
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W) {c : ℝ}
    (hW_le : ∀ t ω, ‖W t ω‖ ≤ c) : IsLocallySquareIntegrable (W ●[B; 𝓕, P] N) 𝓕 P := by
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  obtain ⟨Y, hY, -, -, -, hY_eq⟩ :=
    hN.exists_isLocallySquareIntegrable_stochIntegral (B := B) hN_ad hN_cadlag hW hW_le
  have hWs : IsSemimartingale (W ●[B; 𝓕, P] N) 𝓕 P := isSemimartingale_semimartIntegral
  refine hY.congr_of_ae hWs.stronglyAdapted hWs.isCadlag ?_
  filter_upwards [hY_eq, hNs.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hW
    fun ω t ↦ ⟨c, by rintro _ ⟨s, -, rfl⟩; exact hW_le s ω⟩] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]

/-- **A bilinear criterion for integrands against a locally square-integrable martingale**: if the
predictable quadratic variations of the integrals `∫ B (V 1_{‖V‖ ≤ n}, dN)` of the truncations of
`V` are bounded in `n` on each `(⊥, t]`, almost surely, then `V ∈ L(N)` and `∫ B (V, dN)` is a
locally square-integrable martingale. The condition depends on `B`: it is
`∫ ⟨β(V, V), d⟨⟨N⟩⟩⟩ < ∞`, without the tensor bracket `⟨⟨N⟩⟩`. The proof goes through the
normalization `U = (1 + ‖V‖)⁻¹ V`: `1 + ‖V‖` is square-integrable against `⟨∫ B (U, dN)⟩`, so that
`IsLocallySquareIntegrable.isSemimartIntegrable` applies to `∫ B (U, dN)`. -/
theorem IsLocallySquareIntegrable.isSemimartIntegrable_of_iSup_predQuadVariation_ne_top
    {N : ι → Ω → F} (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, ENNReal.ofReal (predQuadVariation
      ((fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) ●[B; 𝓕, P] N) P 𝓕 t ω) ≠ ∞) :
    IsSemimartIntegrable B V N 𝓕 P ∧ IsLocallySquareIntegrable (V ●[B; 𝓕, P] N) 𝓕 P := by
  set U : ι → Ω → E := fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω with hU_def
  set K : ι → Ω → ℝ := fun t ω ↦ 1 + ‖V t ω‖ with hK_def
  set T : ℕ → ι → Ω → E := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 + ‖V t ω‖ else 0 with hS_def
  have hU_pred : IsStronglyPredictable 𝓕 U := hV.normalize
  have hK_pred : IsStronglyPredictable 𝓕 K := hV.one_add_norm
  have hT_pred (n : ℕ) : IsStronglyPredictable 𝓕 (T n) := hV.ite_norm_le n
  have hS_pred (n : ℕ) : IsStronglyPredictable 𝓕 (S n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV).measurable
      measurable_const) hK_pred stronglyMeasurable_const
  have hS_le (n : ℕ) (t : ι) (ω : Ω) : ‖S n t ω‖ ≤ n + 1 := by
    simp only [hS_def]
    split_ifs with h
    · rw [Real.norm_of_nonneg (by positivity)]
      linarith
    · simp only [norm_zero]
      positivity
  have hT_le (n : ℕ) (t : ι) (ω : Ω) : ‖T n t ω‖ ≤ n := norm_ite_norm_le_le n.cast_nonneg
  have hU_le (t : ι) (ω : Ω) : ‖U t ω‖ ≤ 1 := norm_inv_one_add_norm_smul_le _
  have hSU (n : ℕ) : (fun t ω ↦ S n t ω • U t ω) = T n := by
    ext t ω
    simp only [hS_def, hU_def, hT_def]
    split_ifs
    · exact one_add_norm_smul_inv_one_add_norm_smul _
    · exact zero_smul _ _
  have hKU : (fun t ω ↦ K t ω • U t ω) = V := by
    ext t ω
    exact one_add_norm_smul_inv_one_add_norm_smul _
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  have hU_int : IsSemimartIntegrable B U N 𝓕 P :=
    hNs.isSemimartIntegrable_of_bddAbove hU_pred fun ω t ↦
      ⟨1, by rintro _ ⟨s, -, rfl⟩; exact hU_le s ω⟩
  set NU := U ●[B; 𝓕, P] N with hNU_def
  have hNUs : IsSemimartingale NU 𝓕 P := isSemimartingale_semimartIntegral
  -- integrals of bounded processes against `N` are locally square-integrable
  have h_loc {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W) {c : ℝ}
      (hW_le : ∀ t ω, ‖W t ω‖ ≤ c) : IsLocallySquareIntegrable (W ●[B; 𝓕, P] N) 𝓕 P :=
    hN.isLocallySquareIntegrable_semimartIntegral hN_ad hN_cadlag hW hW_le
  have hNU : IsLocallySquareIntegrable NU 𝓕 P := h_loc hU_pred hU_le
  -- `⟨∫ B (V 1_{‖V‖ ≤ n}, dN)⟩ = ∫ (S n)² d⟨∫ B (U, dN)⟩`
  have h_pqv (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      ENNReal.ofReal (predQuadVariation (T n ●[B; 𝓕, P] N) P 𝓕 t ω)
        = ∫⁻ s in Ioc ⊥ t, ‖S n s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
          (predQuadVariation NU P 𝓕 · ω)) := by
    have hTs : IsSemimartingale (T n ●[B; 𝓕, P] N) 𝓕 P := isSemimartingale_semimartIntegral
    have hS_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖S n s ω‖) '' Iic t) :=
      ⟨n + 1, by rintro _ ⟨s, -, rfl⟩; exact hS_le n s ω⟩
    have h_assoc := (hU_int.isSemimartIntegrable_semimartIntegral hNs (hS_pred n) (by
      rw [hSU n]
      exact hNs.isSemimartIntegrable_of_bddAbove (hT_pred n) fun ω t ↦
        ⟨n, by rintro _ ⟨s, -, rfl⟩; exact hT_le n s ω⟩)).2
    rw [hSU n] at h_assoc
    have h_eq := hNU.ae_stieltjesIntegralProcess_eq_predQuadVariation
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (fun v x ↦ norm_smul v x)
      hNUs.stronglyAdapted hNUs.isCadlag (hS_pred n) (hS_le n) (h_loc (hT_pred n) (hT_le n))
      hTs.isCadlag (by
        filter_upwards [h_assoc, hNUs.semimartIntegral_eq_stochIntegral_of_bddAbove
          (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (hS_pred n) hS_bdd]
          with ω e₁ e₂ t
        rw [← e₁ t, e₂ t])
    filter_upwards [h_eq] with ω h t
    rw [← h t, ofReal_stieltjesIntegralProcess_eq_setLIntegral
      (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous)
      (fun ω ↦ monotone_predQuadVariation ω) (h := fun t ω ↦ ‖S n t ω‖ ^ 2)
      (fun ω ↦ ((hS_pred n).stronglyMeasurable_apply_right ω).measurable.norm.pow_const 2)
      (fun t ω ↦ by positivity) (c := ((n : ℝ) + 1) ^ 2)
      (fun t ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hS_le n t ω) 2) t ω]
    refine lintegral_congr fun s ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- `1 + ‖V‖` is square-integrable against `⟨∫ B (U, dN)⟩`
  have hKNU : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖K s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation NU P 𝓕 · ω)) ≠ ∞ := by
    filter_upwards [hVN, ae_all_iff.2 h_pqv] with ω h₁ h₃ t
    have h_mono : Monotone fun n s ↦ ‖S n s ω‖ₑ ^ 2 := by
      intro m n hmn s
      simp only [hS_def]
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact absurd (h₁.trans (Nat.cast_le.2 hmn)) h₂
      · simp
      · exact le_rfl
    have h_sup (s : ι) : ⨆ n, ‖S n s ω‖ₑ ^ 2 = ‖K s ω‖ₑ ^ 2 := by
      refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le ⌈‖V s ω‖⌉₊ ?_)
      · simp only [hS_def, hK_def]
        split_ifs <;> simp
      · simp only [hS_def, hK_def, Nat.le_ceil, ↓reduceIte, le_refl]
    rw [← lintegral_congr fun s ↦ h_sup s, lintegral_iSup (fun n ↦
      ((hS_pred n).stronglyMeasurable_apply_right ω).measurable.eNorm.pow_const 2) h_mono]
    simp_rw [← h₃ _ t]
    exact h₁ t
  obtain ⟨hKi, hK_eq⟩ := hNU.isSemimartIntegrable
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) hNUs.stronglyAdapted
    hNUs.isCadlag hK_pred hKNU
  have hVN' := (hU_int.isSemimartIntegrable_semimartIntegral_iff hNs hK_pred).1 hKi
  rw [hKU] at hVN'
  refine ⟨hVN', ?_⟩
  obtain ⟨Y, hY, -, -, -, hY_eq⟩ := hNU.exists_isLocallySquareIntegrable_stochIntegral_of_ae
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) hNUs.stronglyAdapted
    hNUs.isCadlag hK_pred hKNU
  have h_assoc := (hU_int.smul_of_isSemimartIntegrable hNs hKi).2
  rw [hKU] at h_assoc
  have hVs : IsSemimartingale (V ●[B; 𝓕, P] N) 𝓕 P := isSemimartingale_semimartIntegral
  refine hY.congr_of_ae hVs.stronglyAdapted hVs.isCadlag ?_
  filter_upwards [hY_eq, hK_eq, h_assoc] with ω e₁ e₂ e₃ t
  rw [e₁ t, ← e₂ t, e₃ t]

/-- **A bilinear criterion for `L(X)` through a decomposition**: for a decomposition
`X = X_⊥ + N + A` with `N` locally square-integrable, if the integrals of the truncations
`V 1_{‖V‖ ≤ n}` against `N` have predictable quadratic variations bounded in `n` and the integrals
of the truncations against `A` have variations bounded in `n`, almost surely, then `V ∈ L(X)` and
`∫ B (V, dX) = ∫ B (V, dN) + ∫ B (V, dA)`, where the first term is a locally square-integrable
martingale and the second one has finite variation. The conditions depend on `B`, unlike those of
the decomposition class `IsDecompositionIntegrable`. -/
theorem IsSemimartingaleDecomposition.isSemimartIntegrable_of_iSup_ne_top {N : ι → Ω → F}
    (h : IsSemimartingaleDecomposition X N A 𝓕 P) (hX : IsSemimartingale X 𝓕 P)
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, ENNReal.ofReal (predQuadVariation
      ((fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) ●[B; 𝓕, P] N) P 𝓕 t ω) ≠ ∞)
    (hVA : ∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, eVariationOn (fun s ↦ stieltjesIntegralProcess B
      (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) A s ω) (Iic t) ≠ ∞) :
    IsSemimartIntegrable B V X 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = (V ●[B; 𝓕, P] N) t ω + (V ●[B; 𝓕, P] A) t ω) ∧
      IsLocallySquareIntegrable (V ●[B; 𝓕, P] N) 𝓕 P ∧
      ∃ A' : ι → Ω → G, HasFiniteVariation A' ∧ ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] A) t ω = A' t ω := by
  obtain ⟨hN_ad, hN_cadlag, -⟩ := h.isSemimartingale_localMartingale hX
  obtain ⟨hVN', hloc⟩ := hN.isSemimartIntegrable_of_iSup_predQuadVariation_ne_top hN_ad hN_cadlag
    hV hVN
  obtain ⟨hVA', hfv⟩ :=
    h.hasFiniteVariation.isSemimartIntegrable_of_iSup_eVariationOn_ne_top h.stronglyAdapted hV hVA
  obtain ⟨hVX, h_eq⟩ := h.isSemimartIntegrable_of_isSemimartIntegrable hX hVN' hVA'
  exact ⟨hVX, h_eq, hloc, hfv⟩

/-- **Uniqueness of the canonical decomposition, up to indistinguishability**: if
`M₁ + A₁ = M₂ + A₂` up to indistinguishability, for local martingales `M₁`, `M₂` and predictable
processes `A₁`, `A₂` with finite variation, all vanishing at `⊥`, then `M₁ = M₂` and `A₁ = A₂` up to
indistinguishability. -/
lemma ae_eq_of_add_ae_eq_add {M₁ M₂ A₁ A₂ : ι → Ω → G}
    (hM₁ : IsLocalMartingale M₁ 𝓕 P) (hM₁_ad : StronglyAdapted 𝓕 M₁)
    (hM₁_cadlag : ∀ ω, IsCadlag (M₁ · ω)) (hM₁_bot : M₁ ⊥ = 0)
    (hM₂ : IsLocalMartingale M₂ 𝓕 P)
    (hA₁ : IsStronglyPredictable 𝓕 A₁) (hA₁_fv : HasFiniteVariation A₁) (hA₁_bot : A₁ ⊥ = 0)
    (hA₂ : IsStronglyPredictable 𝓕 A₂) (hA₂_fv : HasFiniteVariation A₂) (hA₂_bot : A₂ ⊥ = 0)
    (h : ∀ᵐ ω ∂P, ∀ t, M₁ t ω + A₁ t ω = M₂ t ω + A₂ t ω) :
    (∀ᵐ ω ∂P, ∀ t, A₁ t ω = A₂ t ω) ∧ ∀ᵐ ω ∂P, ∀ t, M₁ t ω = M₂ t ω := by
  have h₁ : IsSemimartingaleDecomposition (M₁ + A₁) M₁ A₁ 𝓕 P :=
    { isLocalMartingale := hM₁
      stronglyAdapted := hA₁.stronglyAdapted
      hasFiniteVariation := hA₁_fv
      localMartingale_bot := hM₁_bot
      finiteVariation_bot := hA₁_bot
      eq_add := fun t ω ↦ by simp [hM₁_bot, hA₁_bot] }
  have hN : IsLocalMartingale (M₁ + A₁ - A₂) 𝓕 P := by
    refine hM₂.congr ((hM₁_ad.add hA₁.stronglyAdapted).sub hA₂.stronglyAdapted)
      (fun ω ↦ ((hM₁_cadlag ω).add (hA₁_fv.isCadlag ω)).sub (hA₂_fv.isCadlag ω)) ?_
    filter_upwards [h] with ω hω t
    simp only [Pi.sub_apply, Pi.add_apply, hω t, add_sub_cancel_right]
  have h₂ : IsSemimartingaleDecomposition (M₁ + A₁) (M₁ + A₁ - A₂) A₂ 𝓕 P :=
    { isLocalMartingale := hN
      stronglyAdapted := hA₂.stronglyAdapted
      hasFiniteVariation := hA₂_fv
      localMartingale_bot := by
        ext ω
        simp [hM₁_bot, hA₁_bot, hA₂_bot]
      finiteVariation_bot := hA₂_bot
      eq_add := fun t ω ↦ by simp [hM₁_bot, hA₁_bot] }
  have hA := h₁.ae_eq_finiteVariation_of_isStronglyPredictable hA₁ h₂ hA₂
  refine ⟨hA, ?_⟩
  filter_upwards [hA, h] with ω hA' h' t
  have := h' t
  rw [hA' t] at this
  exact add_right_cancel this

/-- **The truncated integrals and the canonical decompositions**: let `X = X_⊥ + M + C` and
`∫ B (V, dX) = M' + C'` be decompositions with `C` and `C'` predictable. The integral of the
truncation `V 1_{‖V‖ ≤ n} = 1_{‖V‖ ≤ n} V` against `X` has the two canonical decompositions
`∫ B (V 1_{‖V‖ ≤ n}, dM) + ∫ B (V 1_{‖V‖ ≤ n}, dC)` and, by associativity,
`∫ 1_{‖V‖ ≤ n} dM' + ∫ 1_{‖V‖ ≤ n} dC'`, which agree up to indistinguishability. -/
theorem IsSemimartIntegrable.ae_eq_truncation_of_isSemimartingaleDecomposition
    (hX : IsSemimartingale X 𝓕 P) {C : ι → Ω → F} (hXd : IsSemimartingaleDecomposition X M C 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hV : IsSemimartIntegrable B V X 𝓕 P) {M' C' : ι → Ω → G}
    (hYd : IsSemimartingaleDecomposition (V ●[B; 𝓕, P] X) M' C' 𝓕 P)
    (hC' : IsStronglyPredictable 𝓕 C') (n : ℕ) :
    (∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess B
        (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) C t ω
      = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ)
        (fun t ω ↦ if ‖V t ω‖ ≤ n then (1 : ℝ) else 0) C' t ω) ∧
    ∀ᵐ ω ∂P, ∀ t, ((fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) ●[B; 𝓕, P] M) t ω
      = ((fun t ω ↦ if ‖V t ω‖ ≤ n then (1 : ℝ) else 0) ●[𝓕, P] M') t ω := by
  have hY : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨hM_ad, hM_cadlag, hMs⟩ := hXd.isSemimartingale_localMartingale hX
  have hCs : IsSemimartingale C 𝓕 P := hXd.hasFiniteVariation.isSemimartingale hXd.stronglyAdapted
  obtain ⟨hM'_ad, hM'_cadlag, hM's⟩ := hYd.isSemimartingale_localMartingale hY
  have hC's : IsSemimartingale C' 𝓕 P :=
    hYd.hasFiniteVariation.isSemimartingale hYd.stronglyAdapted
  -- the truncations
  set T : ℕ → ι → Ω → E := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 else 0 with hS_def
  have hT_pred (n : ℕ) : IsStronglyPredictable 𝓕 (T n) := hV_pred.ite_norm_le n
  have hS_pred (n : ℕ) : IsStronglyPredictable 𝓕 (S n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  have hT_le (n : ℕ) (t : ι) (ω : Ω) : ‖T n t ω‖ ≤ n := norm_ite_norm_le_le n.cast_nonneg
  have hS_le (n : ℕ) (t : ι) (ω : Ω) : |S n t ω| ≤ 1 := by
    simp only [hS_def]
    split_ifs <;> simp
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact hT_le n s ω⟩
  have hS_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖S n s ω‖) '' Iic t) :=
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact (Real.norm_eq_abs _).trans_le (hS_le n s ω)⟩
  have hST (n : ℕ) : (fun t ω ↦ S n t ω • V t ω) = T n := by
    ext t ω
    simp only [hS_def, hT_def]
    split_ifs <;> simp
  have hS_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ S n t ω) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V t ω‖⌉₊] with n hn
    simp only [hS_def, (Nat.le_ceil _).trans (Nat.cast_le.2 hn), ↓reduceIte]
  have hTC (n : ℕ) : StieltjesIntegrable (T n) C :=
    (hT_pred n).isStronglyProgressive.stieltjesIntegrable hXd.hasFiniteVariation
      fun ω t ↦ ⟨n, fun s _ ↦ hT_le n s ω⟩
  have hSC' (n : ℕ) : StieltjesIntegrable (S n) C' :=
    (hS_pred n).isStronglyProgressive.stieltjesIntegrable hYd.hasFiniteVariation
      fun ω t ↦ ⟨1, fun s _ ↦ (Real.norm_eq_abs _).trans_le (hS_le n s ω)⟩
  have hTX := hX.isSemimartIntegrable_of_bddAbove (B := B) (hT_pred n) (hT_bdd n)
  have hTM := hMs.isSemimartIntegrable_of_bddAbove (B := B) (hT_pred n) (hT_bdd n)
  have hTC' := hCs.isSemimartIntegrable_of_bddAbove (B := B) (hT_pred n) (hT_bdd n)
  have hSM' := hM's.isSemimartIntegrable_of_bddAbove
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (hS_pred n) (hS_bdd n)
  have hSC'i := hC's.isSemimartIntegrable_of_bddAbove
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (hS_pred n) (hS_bdd n)
  have h_assoc := (hV.isSemimartIntegrable_semimartIntegral hX (hS_pred n)
    (by rw [hST n]; exact hTX)).2
  rw [hST n] at h_assoc
  refine ae_eq_of_add_ae_eq_add
    (hXd.isLocalMartingale.isLocalMartingale_semimartIntegral hM_ad hM_cadlag (hT_pred n)
      (hT_le n))
    isSemimartingale_semimartIntegral.stronglyAdapted isSemimartingale_semimartIntegral.isCadlag
    semimartIntegral_bot
    (hYd.isLocalMartingale.isLocalMartingale_semimartIntegral hM'_ad hM'_cadlag (hS_pred n)
      (fun t ω ↦ (Real.norm_eq_abs _).trans_le (hS_le n t ω)))
    (hXd.hasFiniteVariation.isStronglyPredictable_stieltjesIntegralProcess hC (hT_pred n)
      (hTC n))
    (hasFiniteVariation_stieltjesIntegralProcess hXd.hasFiniteVariation (hTC n))
    stieltjesIntegralProcess_bot
    (hYd.hasFiniteVariation.isStronglyPredictable_stieltjesIntegralProcess hC' (hS_pred n)
      (hSC' n))
    (hasFiniteVariation_stieltjesIntegralProcess hYd.hasFiniteVariation (hSC' n))
    stieltjesIntegralProcess_bot ?_
  filter_upwards [(hXd.hasFiniteVariation.isSemimartIntegrable (B := B) (P := P)
      hXd.stronglyAdapted (hT_pred n) (hTC n)).2,
    (hXd.isSemimartIntegrable_of_isSemimartIntegrable hX hTM hTC').2, h_assoc,
    (hYd.isSemimartIntegrable_of_isSemimartIntegrable hY hSM' hSC'i).2,
    (hYd.hasFiniteVariation.isSemimartIntegrable
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (P := P)
      hYd.stronglyAdapted (hS_pred n) (hSC' n)).2] with ω e₁ e₂ e₃ e₄ e₅ t
  rw [← e₁ t, ← e₂ t, ← e₃ t, e₄ t, e₅ t]

/-- **The canonical decomposition of an integral against a special semimartingale**: for a special
semimartingale `X` with canonical decomposition `X = X_⊥ + M + C` (`C` predictable) and
`V ∈ L(X)`, the integral `∫ B (V, dX)` is a special semimartingale if and only if `V` is
integrable with respect to `M` and to `C`, `∫ B (V, dM)` is a local martingale and `∫ B (V, dC)` is
indistinguishable from a predictable process with finite variation. Then
`∫ B (V, dX) = ∫ B (V, dM) + ∫ B (V, dC)`
(`IsSemimartingaleDecomposition.isSemimartIntegrable_of_isSemimartIntegrable`) is its canonical
decomposition. -/
theorem IsSemimartIntegrable.isSpecialSemimartingale_semimartIntegral_iff
    (hX : IsSemimartingale X 𝓕 P) {C : ι → Ω → F} (hXd : IsSemimartingaleDecomposition X M C 𝓕 P)
    (hC : IsStronglyPredictable 𝓕 C) (hV : IsSemimartIntegrable B V X 𝓕 P) :
    IsSpecialSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P ↔
      IsSemimartIntegrable B V M 𝓕 P ∧ IsSemimartIntegrable B V C 𝓕 P ∧
        IsLocalMartingale (V ●[B; 𝓕, P] M) 𝓕 P ∧
        ∃ A' : ι → Ω → G, IsStronglyPredictable 𝓕 A' ∧ HasFiniteVariation A' ∧ A' ⊥ = 0 ∧
          ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] C) t ω = A' t ω := by
  have hY : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  refine ⟨fun hYs ↦ ?_, fun ⟨hVM, hVC, hloc, A', hA', hA'_fv, hA'_bot, hCA⟩ ↦ ?_⟩
  swap
  · -- the converse: `∫ B (V, dX) = ∫ B (V, dM) + A'`
    have h_eq := (hXd.isSemimartIntegrable_of_isSemimartIntegrable hX hVM hVC).2
    refine IsSemimartingaleDecomposition.isSpecialSemimartingale_of_isStronglyPredictable
      (M := (V ●[B; 𝓕, P] X) - A') ⟨?_, hA'.stronglyAdapted, hA'_fv, ?_, hA'_bot, fun t ω ↦ ?_⟩
      hA' hY.stronglyAdapted hY.isCadlag
    · refine hloc.congr (hY.stronglyAdapted.sub hA'.stronglyAdapted)
        (fun ω ↦ (hY.isCadlag ω).sub (hA'_fv.isCadlag ω)) ?_
      filter_upwards [h_eq, hCA] with ω h₁ h₂ t
      simp only [Pi.sub_apply]
      rw [h₁ t, h₂ t, add_sub_cancel_right]
    · ext ω
      simp [semimartIntegral_bot, hA'_bot]
    · simp [semimartIntegral_bot]
  -- the canonical decomposition `M' + C'` of `∫ B (V, dX)`
  obtain ⟨M', C', hYd, hC', -⟩ := hYs.exists_isStronglyPredictable
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨hM_ad, hM_cadlag, hMs⟩ := hXd.isSemimartingale_localMartingale hX
  have hCs : IsSemimartingale C 𝓕 P := hXd.hasFiniteVariation.isSemimartingale hXd.stronglyAdapted
  obtain ⟨hM'_ad, hM'_cadlag, hM's⟩ := hYd.isSemimartingale_localMartingale hY
  have hC's : IsSemimartingale C' 𝓕 P :=
    hYd.hasFiniteVariation.isSemimartingale hYd.stronglyAdapted
  -- the truncations
  set T : ℕ → ι → Ω → E := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 else 0 with hS_def
  have hT_pred (n : ℕ) : IsStronglyPredictable 𝓕 (T n) := hV_pred.ite_norm_le n
  have hS_pred (n : ℕ) : IsStronglyPredictable 𝓕 (S n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  have hT_le (n : ℕ) (t : ι) (ω : Ω) : ‖T n t ω‖ ≤ n := norm_ite_norm_le_le n.cast_nonneg
  have hS_le (n : ℕ) (t : ι) (ω : Ω) : |S n t ω| ≤ 1 := by
    simp only [hS_def]
    split_ifs <;> simp
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact hT_le n s ω⟩
  have hS_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖S n s ω‖) '' Iic t) :=
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact (Real.norm_eq_abs _).trans_le (hS_le n s ω)⟩
  have hST (n : ℕ) : (fun t ω ↦ S n t ω • V t ω) = T n := by
    ext t ω
    simp only [hS_def, hT_def]
    split_ifs <;> simp
  have hS_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ S n t ω) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V t ω‖⌉₊] with n hn
    simp only [hS_def, (Nat.le_ceil _).trans (Nat.cast_le.2 hn), ↓reduceIte]
  have hTC (n : ℕ) : StieltjesIntegrable (T n) C :=
    (hT_pred n).isStronglyProgressive.stieltjesIntegrable hXd.hasFiniteVariation
      fun ω t ↦ ⟨n, fun s _ ↦ hT_le n s ω⟩
  have hSC' (n : ℕ) : StieltjesIntegrable (S n) C' :=
    (hS_pred n).isStronglyProgressive.stieltjesIntegrable hYd.hasFiniteVariation
      fun ω t ↦ ⟨1, fun s _ ↦ (Real.norm_eq_abs _).trans_le (hS_le n s ω)⟩
  -- the two canonical decompositions of `∫ B (V 1_{‖V‖ ≤ n}, dX)` agree
  have h_unique (n : ℕ) :
      (∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess B (T n) C t ω
        = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) (S n) C' t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, (T n ●[B; 𝓕, P] M) t ω = (S n ●[𝓕, P] M') t ω :=
    hV.ae_eq_truncation_of_isSemimartingaleDecomposition hX hXd hC hYd hC' n
  -- `∫ 1_{‖V‖ ≤ n} dZ → Z` in the Émery topology, for `Z = M'` and `Z = C'`
  have h_lim {Z : ι → Ω → G} (hZ : IsSemimartingale Z 𝓕 P) (hZ_bot : Z ⊥ = 0) :
      TendstoEmery 𝓕 P (fun n ↦ S n ●[𝓕, P] Z) Z := by
    have h1_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖(fun _ _ ↦ (1 : ℝ)) s ω‖) '' Iic t) :=
      ⟨1, by rintro _ ⟨s, -, rfl⟩; simp⟩
    have h1_pred : IsStronglyPredictable 𝓕 (fun _ _ ↦ (1 : ℝ)) := stronglyMeasurable_const
    have h1 : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P :=
      hZ.isSemimartIntegrable_of_bddAbove h1_pred h1_bdd
    have h := h1.tendstoEmery_smul hZ hS_pred hS_le hS_lim (C := fun _ ↦ 1)
      (fun n t ω ↦ by simpa [Real.norm_eq_abs] using hS_le n t ω)
      (Y := fun n ↦ S n ●[𝓕, P] Z) (fun n ↦ isSemimartingale_semimartIntegral) (fun n ↦ by
        simp only [smul_eq_mul, mul_one]
        exact hZ.semimartIntegral_eq_stochIntegral_of_bddAbove (hS_pred n) (hS_bdd n))
    refine h.congr_ae (fun n ↦ isSemimartingale_semimartIntegral) hZ
      (fun n ↦ ae_of_all _ fun _ _ ↦ rfl) ?_
    filter_upwards [hZ.semimartIntegral_eq_stochIntegral_of_bddAbove
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) h1_pred h1_bdd,
      hZ.ae_stochIntegral_lsmul_one] with ω e₁ e₂ t
    rw [e₁ t, e₂ t, hZ_bot, Pi.zero_apply, sub_zero]
  have hKV (n : ℕ) (t : ι) (ω : Ω) : ‖S n t ω • V t ω‖ ≤ n := by
    rw [show S n t ω • V t ω = T n t ω from congrFun (congrFun (hST n) t) ω]
    exact hT_le n t ω
  -- the integrals of the truncations against `M` and `C`
  have hYM_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, (S n ●[𝓕, P] M') t ω
      = stochIntegral B (fun t ω ↦ S n t ω • V t ω) M 𝓕 P t ω := by
    rw [hST n]
    filter_upwards [(h_unique n).2,
      hMs.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) (hT_pred n) (hT_bdd n)]
      with ω e₁ e₂ t
    rw [← e₁ t, e₂ t]
  have hYC_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, (S n ●[𝓕, P] C') t ω
      = stochIntegral B (fun t ω ↦ S n t ω • V t ω) C 𝓕 P t ω := by
    rw [hST n]
    filter_upwards [(hYd.hasFiniteVariation.isSemimartIntegrable
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (P := P)
        hYd.stronglyAdapted (hS_pred n) (hSC' n)).2, (h_unique n).1,
      (hXd.hasFiniteVariation.isSemimartIntegrable (B := B) (P := P)
        hXd.stronglyAdapted (hT_pred n) (hTC n)).2,
      hCs.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) (hT_pred n) (hT_bdd n)]
      with ω e₁ e₂ e₃ e₄ t
    rw [e₁ t, ← e₂ t, ← e₃ t, e₄ t]
  obtain ⟨hVM, hVM_eq⟩ := hMs.isSemimartIntegrable_of_tendstoEmery_smul hV_pred hS_pred hS_le
    hS_lim hKV (Y := fun n ↦ S n ●[𝓕, P] M') (fun n ↦ isSemimartingale_semimartIntegral) hYM_eq
    hM's (h_lim hM's hYd.localMartingale_bot)
  obtain ⟨hVC, hVC_eq⟩ := hCs.isSemimartIntegrable_of_tendstoEmery_smul hV_pred hS_pred hS_le
    hS_lim hKV (Y := fun n ↦ S n ●[𝓕, P] C') (fun n ↦ isSemimartingale_semimartIntegral) hYC_eq
    hC's (h_lim hC's hYd.finiteVariation_bot)
  have hVMs : IsSemimartingale (V ●[B; 𝓕, P] M) 𝓕 P := isSemimartingale_semimartIntegral
  refine ⟨hVM, hVC, hYd.isLocalMartingale.congr hVMs.stronglyAdapted hVMs.isCadlag ?_, C', hC',
    hYd.hasFiniteVariation, hYd.finiteVariation_bot, hVC_eq⟩
  filter_upwards [hVM_eq] with ω h t using (h t).symm

/-- **Every integrand satisfies the bilinear conditions for some decomposition** (Cherny–Shiryaev,
Jacod): for `V ∈ L(X)` there is a decomposition `X = X_⊥ + N + A` with `N` locally
square-integrable such that, almost surely, the predictable quadratic variations of the integrals
`∫ B (V 1_{‖V‖ ≤ n}, dN)` and the variations of `∫ B (V 1_{‖V‖ ≤ n}, dA)` on `(⊥, t]` are bounded
in `n`. This is the converse of
`IsSemimartingaleDecomposition.isSemimartIntegrable_of_iSup_ne_top`.

The decomposition depends on `V`: `A = C + J`, where `J` collects the jumps with `‖ΔX‖ > 1` or
`‖B (V, ΔX)‖ > 1` and `X - J = (X - J)_⊥ + N + C` is the canonical decomposition. The truncated
integrals against `N` and `C` are those of `1_{‖V‖ ≤ n}` against the parts of the canonical
decomposition `M' + C'` of `∫ B (V, d(X - J))`
(`IsSemimartIntegrable.ae_eq_truncation_of_isSemimartingaleDecomposition`), bounded by `⟨M'⟩` and
by the variation of `C'`. -/
theorem IsSemimartIntegrable.exists_isSemimartingaleDecomposition_iSup_ne_top
    (hX : IsSemimartingale X 𝓕 P) (hV : IsSemimartIntegrable B V X 𝓕 P) :
    ∃ N A : ι → Ω → F, IsSemimartingaleDecomposition X N A 𝓕 P ∧
      IsLocallySquareIntegrable N 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, ENNReal.ofReal (predQuadVariation
        ((fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) ●[B; 𝓕, P] N) P 𝓕 t ω) ≠ ∞) ∧
      ∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, eVariationOn (fun s ↦ stieltjesIntegralProcess B
        (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) A s ω) (Iic t) ≠ ∞ := by
  have hV_pred := hV.isStronglyPredictable
  have hY : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  -- the jumps with `‖ΔX‖ > 1` or `‖B (V, ΔX)‖ > 1`
  have h_fin : ∀ᵐ ω ∂P, ∀ T, ({s | 1 < ‖B (V s ω) (Δ (X · ω) s)‖} ∩ Iic T).Finite := by
    filter_upwards [hV.ae_jump_semimartIntegral hX] with ω hω T
    refine ((hY.isCadlag ω).finite_setOf_le_norm_jump_inter_Iic one_pos T).subset
      fun s ⟨hs, hsT⟩ ↦ ⟨?_, hsT⟩
    change 1 ≤ ‖Δ ((V ●[B; 𝓕, P] X) · ω) s‖
    rw [hω s]
    exact le_of_lt hs
  obtain ⟨J, hJ_ad, hJ_fv, hJ_cadlag, hJ_bot, hVJ, hJ_jump⟩ :=
    hX.stronglyAdapted.exists_jump_le_one (P := P) B hX.isCadlag hV_pred h_fin
  have hJs : IsSemimartingale J 𝓕 P := hJ_fv.isSemimartingale hJ_ad
  set X' : ι → Ω → F := X - J with hX'_def
  have hX's : IsSemimartingale X' 𝓕 P := hX.sub hJs
  have hX'_jump (ω : Ω) (s : ι) : Δ (X' · ω) s = Δ (X · ω) s - Δ (J · ω) s :=
    jump_sub ((hX.isCadlag ω).tendsto_nhdsLT s) ((hJ_cadlag ω).tendsto_nhdsLT s)
  -- `V ∈ L(X - J)`
  obtain ⟨hVJi, -⟩ := hJ_fv.isSemimartIntegrable (B := B) (P := P) hJ_ad hV_pred hVJ
  obtain ⟨hVnJ, -⟩ := hVJi.smul_right hJs (-1)
  obtain ⟨hVX', -⟩ := hV.add_right hX (hJs.const_smul (-1)) hVnJ
  have hX'_eq : X + (-1 : ℝ) • J = X' := by
    ext t ω
    simp [hX'_def, sub_eq_add_neg]
  rw [hX'_eq] at hVX'
  have hY's : IsSemimartingale (V ●[B; 𝓕, P] X') 𝓕 P := isSemimartingale_semimartIntegral
  -- the canonical decompositions of `X - J` and `∫ B (V, d(X - J))`, with bounded jumps
  obtain ⟨M, C, hXd, hC, -, hM_loc, hM_ad, hM_cadlag, -⟩ :=
    hX's.exists_isLocallySquareIntegrable_of_jump_le_one (by
      filter_upwards [hJ_jump] with ω hω s
      rw [hX'_jump]
      exact (hω s).1)
  obtain ⟨M', C', hYd, hC', -, hM'_loc, hM'_ad, hM'_cadlag, -⟩ :=
    hY's.exists_isLocallySquareIntegrable_of_jump_le_one (by
      filter_upwards [hVX'.ae_jump_semimartIntegral hX's, hJ_jump] with ω h₁ h₂ s
      rw [h₁ s, hX'_jump]
      exact (h₂ s).2)
  have hMs : IsSemimartingale M 𝓕 P := hXd.isLocalMartingale.isSemimartingale hM_ad hM_cadlag
  have hM's : IsSemimartingale M' 𝓕 P :=
    hYd.isLocalMartingale.isSemimartingale hM'_ad hM'_cadlag
  have hC_fv := hXd.hasFiniteVariation
  have hC'_fv := hYd.hasFiniteVariation
  -- the truncations
  set T : ℕ → ι → Ω → E := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0 with hT_def
  set S : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 else 0 with hS_def
  have h_unique (n : ℕ) :
      (∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess B (T n) C t ω
        = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) (S n) C' t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, (T n ●[B; 𝓕, P] M) t ω = (S n ●[𝓕, P] M') t ω :=
    hVX'.ae_eq_truncation_of_isSemimartingaleDecomposition hX's hXd hC hYd hC' n
  have hT_pred (n : ℕ) : IsStronglyPredictable 𝓕 (T n) := hV_pred.ite_norm_le n
  have hS_pred (n : ℕ) : IsStronglyPredictable 𝓕 (S n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  have hT_le (n : ℕ) (t : ι) (ω : Ω) : ‖T n t ω‖ ≤ n := norm_ite_norm_le_le n.cast_nonneg
  have hS_le (n : ℕ) (t : ι) (ω : Ω) : ‖S n t ω‖ ≤ 1 := by
    simp only [hS_def]
    split_ifs <;> simp
  have hS_le' (n : ℕ) (t : ι) (ω : Ω) : ‖S n t ω‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hS_le n t ω)
  have hT_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
    ⟨n, by rintro _ ⟨s, -, rfl⟩; exact hT_le n s ω⟩
  have hS_bdd (n : ℕ) (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖S n s ω‖) '' Iic t) :=
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact hS_le n s ω⟩
  -- the decomposition `X = X_⊥ + M + (C + J)`
  have hd : IsSemimartingaleDecomposition X M (C + J) 𝓕 P :=
    { isLocalMartingale := hXd.isLocalMartingale
      stronglyAdapted := hXd.stronglyAdapted.add hJ_ad
      hasFiniteVariation := hC_fv.add hJ_fv
      localMartingale_bot := hXd.localMartingale_bot
      finiteVariation_bot := by rw [Pi.add_apply, hXd.finiteVariation_bot, hJ_bot, add_zero]
      eq_add := fun t ω ↦ by
        have h := hXd.eq_add t ω
        have hJ0 : J ⊥ ω = 0 := by rw [hJ_bot, Pi.zero_apply]
        simp only [hX'_def, Pi.sub_apply, hJ0, sub_zero] at h
        rw [Pi.add_apply, Pi.add_apply, ← add_assoc, ← h, sub_add_cancel] }
  refine ⟨M, C + J, hd, hM_loc, ?_, ?_⟩
  · -- `⟨∫ B (V 1_{‖V‖ ≤ n}, dM)⟩ = ∫ 1_{‖V‖ ≤ n} d⟨M'⟩ ≤ ⟨M'⟩`
    have h_pqv (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
        ENNReal.ofReal (predQuadVariation (T n ●[B; 𝓕, P] M) P 𝓕 t ω)
          ≤ stieltjesMeasureOfMono (predQuadVariation M' P 𝓕 · ω) (Ioc ⊥ t) := by
      have hTs : IsSemimartingale (T n ●[B; 𝓕, P] M) 𝓕 P := isSemimartingale_semimartIntegral
      have hSs : IsSemimartingale (S n ●[𝓕, P] M') 𝓕 P := isSemimartingale_semimartIntegral
      have h₁ := predQuadVariation_congr
        (hM_loc.isLocallySquareIntegrable_semimartIntegral hM_ad hM_cadlag (hT_pred n) (hT_le n))
        hTs.isCadlag hSs.stronglyAdapted hSs.isCadlag (h_unique n).2
      have h₂ := hM'_loc.ae_stieltjesIntegralProcess_eq_predQuadVariation
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (fun v x ↦ norm_smul v x)
        hM'_ad hM'_cadlag (hS_pred n) (hS_le n)
        (hM'_loc.isLocallySquareIntegrable_semimartIntegral hM'_ad hM'_cadlag (hS_pred n)
          (hS_le n)) hSs.isCadlag
        (hM's.semimartIntegral_eq_stochIntegral_of_bddAbove (hS_pred n) (hS_bdd n))
      filter_upwards [h₁, h₂] with ω e₁ e₂ t
      rw [e₁ t, ← e₂ t, ofReal_stieltjesIntegralProcess_eq_setLIntegral
        (fun ω ↦ (isCadlag_predQuadVariation ω).isRightContinuous)
        (fun ω ↦ monotone_predQuadVariation ω) (h := fun t ω ↦ ‖S n t ω‖ ^ 2)
        (fun ω ↦ ((hS_pred n).stronglyMeasurable_apply_right ω).measurable.norm.pow_const 2)
        (fun t ω ↦ by positivity) (c := 1)
        (fun t ω ↦ pow_le_one₀ (norm_nonneg _) (hS_le n t ω)) t ω]
      calc ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (‖S n s ω‖ ^ 2)
            ∂(stieltjesMeasureOfMono (predQuadVariation M' P 𝓕 · ω))
          ≤ ∫⁻ _ in Ioc ⊥ t, 1 ∂(stieltjesMeasureOfMono (predQuadVariation M' P 𝓕 · ω)) :=
            lintegral_mono fun s ↦
              ENNReal.ofReal_le_one.2 (pow_le_one₀ (norm_nonneg _) (hS_le n s ω))
        _ = _ := by rw [setLIntegral_const, one_mul]
    filter_upwards [ae_all_iff.2 h_pqv] with ω h t
    exact ne_top_of_le_ne_top measure_Ioc_lt_top.ne (iSup_le fun n ↦ h n t)
  · -- the variations of `∫ B (V 1_{‖V‖ ≤ n}, d(C + J))`
    have hTC (n : ℕ) : StieltjesIntegrable (T n) C :=
      (hT_pred n).isStronglyProgressive.stieltjesIntegrable hC_fv
        fun ω t ↦ ⟨n, fun s _ ↦ hT_le n s ω⟩
    have hTJ (n : ℕ) : StieltjesIntegrable (T n) J :=
      hVJ.of_norm_le hJ_fv (hT_pred n).isStronglyProgressive 1 fun t ω ↦ by
        rw [one_mul]
        exact norm_ite_norm_le_self
    have hSC' (n : ℕ) : StieltjesIntegrable (S n) C' :=
      (hS_pred n).isStronglyProgressive.stieltjesIntegrable hC'_fv
        fun ω t ↦ ⟨1, fun s _ ↦ hS_le n s ω⟩
    have hlsmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.opNorm_lsmul_le
    have h_var (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
        eVariationOn (fun s ↦ stieltjesIntegralProcess B (T n) (C + J) s ω) (Iic t)
          ≤ eVariationOn (C' · ω) (Iic t)
            + ‖B‖ₑ * ∫⁻ s, ‖V s ω‖ₑ ∂(stieltjesMeasureIic (J · ω) t).variation := by
      filter_upwards [(h_unique n).1] with ω h t
      rw [stieltjesIntegralProcess_add_right hC_fv hJ_fv (hTC n) (hTJ n)]
      refine (eVariationOn_add_le _ _ _).trans (add_le_add ?_ ?_)
      · have h_fun : (fun s ↦ stieltjesIntegralProcess B (T n) C s ω)
            = stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (S n · ω) (C' · ω) := funext h
        rw [h_fun, ← Icc_bot]
        refine (eVariationOn_stieltjesIntegral_Icc_le (hC'_fv.locallyBoundedVariationOn ω)
          (hC'_fv.isRightContinuous ω) (hSC' n ω t) le_rfl).trans ?_
        rw [Icc_bot, ← _root_.variation_stieltjesMeasureIic_univ
          (hC'_fv.locallyBoundedVariationOn ω) (hC'_fv.isRightContinuous ω)]
        calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ
              * ∫⁻ x in Ioc ⊥ t, ‖S n x ω‖ₑ ∂(stieltjesMeasureIic (C' · ω) t).variation
            ≤ 1 * ∫⁻ _ in Ioc ⊥ t, 1 ∂(stieltjesMeasureIic (C' · ω) t).variation :=
              mul_le_mul' hlsmul (lintegral_mono fun x ↦ hS_le' n x ω)
          _ ≤ (stieltjesMeasureIic (C' · ω) t).variation univ := by
              rw [one_mul, setLIntegral_const, one_mul]
              exact measure_mono (subset_univ _)
      · rw [← Icc_bot]
        refine (eVariationOn_stieltjesIntegral_Icc_le (hJ_fv.locallyBoundedVariationOn ω)
          (hJ_fv.isRightContinuous ω) (hTJ n ω t) le_rfl).trans ?_
        refine mul_le_mul_right ((lintegral_mono fun x ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)) _
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal norm_ite_norm_le_self
    filter_upwards [ae_all_iff.2 h_var] with ω h t
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top eNorm_ne_top
      (hVJ ω t).2.ne⟩) (iSup_le fun n ↦ h n t)
    have h_bv := hC'_fv.locallyBoundedVariationOn ω ⊥ t (mem_univ _) (mem_univ _)
    rwa [BoundedVariationOn, univ_inter, Icc_bot] at h_bv

/-- **`L(X)` through decompositions, for vector integrands and a general bilinear map**: a process
`V` belongs to `L(X)` if and only if it is predictable and there is a decomposition
`X = X_⊥ + N + A` with `N` locally square-integrable such that, almost surely, the predictable
quadratic variations of the integrals `∫ B (V 1_{‖V‖ ≤ n}, dN)` and the variations of
`∫ B (V 1_{‖V‖ ≤ n}, dA)` on `(⊥, t]` are bounded in `n`. Unlike the decomposition class
`IsDecompositionIntegrable`, these conditions depend on `B`. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_exists_isSemimartingaleDecomposition
    (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartIntegrable B V X 𝓕 P ↔ IsStronglyPredictable 𝓕 V ∧
      ∃ N A : ι → Ω → F, IsSemimartingaleDecomposition X N A 𝓕 P ∧
        IsLocallySquareIntegrable N 𝓕 P ∧
        (∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, ENNReal.ofReal (predQuadVariation
          ((fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) ●[B; 𝓕, P] N) P 𝓕 t ω) ≠ ∞) ∧
        ∀ᵐ ω ∂P, ∀ t, ⨆ n : ℕ, eVariationOn (fun s ↦ stieltjesIntegralProcess B
          (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) A s ω) (Iic t) ≠ ∞ := by
  refine ⟨fun hV ↦ ⟨hV.isStronglyPredictable,
    hV.exists_isSemimartingaleDecomposition_iSup_ne_top hX⟩, ?_⟩
  rintro ⟨hV, N, A, hd, hN, hVN, hVA⟩
  exact (hd.isSemimartIntegrable_of_iSup_ne_top hX hN hV hVN hVA).1

end ProbabilityTheory
