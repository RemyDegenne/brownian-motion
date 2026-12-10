/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.Integral
public import BrownianMotion.SemimartingaleIntegral.Memin

/-! # Maximality of the class of integrands in finite dimension

Let `X` be a semimartingale with values in a finite-dimensional real inner product space `F` and `V`
a real predictable process. Then `V` is integrable with respect to `X` in the sense of
semimartingales if and only if the integrals of the truncations `V 1_{|V| ≤ n}` against `X` form a
Cauchy sequence in the Émery topology. This extends Mémin's theorem for real semimartingales
(`ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery`) by reduction to the
coordinates `⟪b i, X⟫` of `X` in an orthonormal basis `b`.

The statement is false for infinite-dimensional `F`: the integrals of the truncations can then
converge in the Émery topology while `V` is not integrable.

## Main statements

* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable`: for real
  integrands, the class `L(X)` of the stochastic integral is the class of the processes integrable
  for a decomposition of `X`.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_cauchyEmery_of_finiteDimensional`:
  Mémin's theorem for `L(X)`.

* `IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery_of_finiteDimensional`: Mémin's
  theorem in finite dimension.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_iff_forall_inner`: in finite
  dimension, `V` is integrable with respect to `X` if and only if it is integrable with respect to
  each coordinate `⟪b i, X⟫`.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_continuousLinearMap_comp`,
  `ProbabilityTheory.IsSemimartingale.ae_decompositionIntegral_continuousLinearMap_comp`: for a
  continuous linear form `φ`, a real process integrable with respect to `X` is integrable with
  respect to `φ ∘ X`, and `∫ V d(φ ∘ X) = φ (∫ V dX)`.
* `IsSemimartingale.isDecompositionIntegrable_continuousLinearMap_comp_of_finiteDimensional`: the
  same integrability for a continuous linear map `L` with finite-dimensional codomain.
* `ProbabilityTheory.IsDecompositionIntegrable.linearIsometry_comp`: a process integrable with
  respect to `X` is integrable with respect to `L ∘ X` for a linear isometry `L`.
* `ProbabilityTheory.IsSemimartingale.ae_decompositionIntegral_continuousLinearMap_comp_of_norm_le`:
  for a bounded predictable real process `K` and a continuous linear map `L`,
  `∫ K d(L ∘ X) = L (∫ K dX)`.
* `ProbabilityTheory.CauchyEmery.continuousLinearMap_comp`: the image of a Cauchy sequence of
  semimartingales in the Émery topology by a continuous linear map is a Cauchy sequence.

## Implementation notes

For a bounded predictable `K` and a continuous linear map `L`, `∫ K d(L ∘ Z) = L (∫ K dZ)`
(`IsSemimartingale.ae_decompositionIntegral_continuousLinearMap_comp_of_norm_le`) follows from two
applications of the associativity of the integral, writing `L ∘ Z - L Z_⊥` as the integral of the
constant `1_{(⊥, ∞)}` against `Z` for the bilinear map `(r, z) ↦ r L z`. It makes the coordinates of
a Cauchy sequence in the Émery topology Cauchy sequences, so that Mémin's theorem for real
semimartingales applies to each coordinate. Conversely, `X = ∑ i ⟪b i, X⟫ b i`, and a process
integrable with respect to the real semimartingale `⟪b i, X⟫` is integrable with respect to
`⟪b i, X⟫ b i`, since `r ↦ r b i` is a linear isometry: it preserves the predictable quadratic
variation, the jumps and the variation (`IsDecompositionIntegrable.linearIsometry_comp`).

## References

* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Z. Wahrsch. Verw. Gebiete
  52, 1980.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω E F F' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {X : ι → Ω → F}

/-! ### Linear isometries of the integrator -/

section LinearIsometry

omit [NormedSpace ℝ E] in
/-- **Integrability against the image of the integrator by a linear isometry**: a process
integrable with respect to `X` is integrable with respect to `L ∘ X` for a linear isometry `L`,
which preserves the predictable quadratic variation, the jumps and the variation. -/
theorem IsDecompositionIntegrable.linearIsometry_comp {V : ι → Ω → E}
    (hV : IsDecompositionIntegrable V X 𝓕 P) (L : F →ₗᵢ[ℝ] F') :
    IsDecompositionIntegrable V (fun t ω ↦ L (X t ω)) 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  have hLA : HasFiniteVariation (fun t ω ↦ L (A t ω)) :=
    hA.continuousLinearMap_comp L.toContinuousLinearMap
  refine ⟨fun t ω ↦ L (N t ω), fun t ω ↦ L (A t ω),
    hN.continuousLinearMap_comp L.toContinuousLinearMap,
    fun t ↦ L.continuous.comp_stronglyMeasurable (hN_ad t),
    fun ω ↦ (hN_cadlag ω).continuous_comp L.continuous,
    fun t ↦ L.continuous.comp_stronglyMeasurable (hA_ad t), hLA, ?_, hV_pred, ?_, fun ω t ↦ ?_⟩
  · filter_upwards [hXNA] with ω hω t
    rw [hω t, map_add, map_add]
  · filter_upwards [hVN, predQuadVariation_linearIsometry_comp hN hN_cadlag L] with ω hω hq t
    have h_eq : (fun s ↦ predQuadVariation (fun t ω ↦ L (N t ω)) P 𝓕 s ω
        + jumpSqSumReal (fun t ω ↦ L (N t ω)) s ω)
        = fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω := by
      ext s
      rw [hq s, jumpSqSumReal_linearIsometry_comp L (fun s ↦ (hN_cadlag ω).tendsto_nhdsLT s) s]
    rw [h_eq]
    exact hω t
  · change Integrable (V · ω) (stieltjesMeasureIic (fun s ↦ L (A s ω)) t).variation
    rw [hLA.variation_stieltjesMeasureIic_eq ω t, L.isometry.variationProcess_comp,
      ← hA.variation_stieltjesMeasureIic_eq ω t]
    exact hVA ω t

/-- A process integrable with respect to finitely many semimartingales is integrable with respect
to their sum. -/
theorem IsSemimartingale.isDecompositionIntegrable_finset_sum {κ : Type*} {s : Finset κ}
    {X : κ → ι → Ω → F} (hX : ∀ i ∈ s, IsSemimartingale (X i) 𝓕 P) {V : ι → Ω → E}
    (hV_pred : IsStronglyPredictable 𝓕 V) (hV : ∀ i ∈ s, IsDecompositionIntegrable V (X i) 𝓕 P) :
    IsDecompositionIntegrable V (∑ i ∈ s, X i) 𝓕 P := by
  classical
  suffices IsSemimartingale (∑ i ∈ s, X i) 𝓕 P ∧ IsDecompositionIntegrable V (∑ i ∈ s, X i) 𝓕 P from
    this.2
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : HasFiniteVariation (0 : ι → Ω → F) := hasFiniteVariation_const_fun (fun _ ↦ 0)
    exact ⟨h0.isSemimartingale fun _ ↦ stronglyMeasurable_const,
      h0.isDecompositionIntegrable (fun _ ↦ stronglyMeasurable_const) hV_pred
        (stieltjesIntegrable_const (fun _ ↦ 0))⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨hs, hVs⟩ := ih (fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hV j (Finset.mem_insert_of_mem hj))
    have hXi := hX i (Finset.mem_insert_self i s)
    exact ⟨hXi.add hs, (hXi.ae_decompositionIntegral_add_right (B := (0 : E →L[ℝ] F →L[ℝ] F)) hs
      (hV i (Finset.mem_insert_self i s)) hVs).1⟩

/-- **Integrability from the coordinates**: for an orthonormal basis `b` of `F` (which is then
finite-dimensional), a predictable process integrable with respect to each coordinate `⟪b i, X⟫`
of the semimartingale `X` is integrable with respect to `X`. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_forall_inner {κ : Type*} [Fintype κ]
    (hX : IsSemimartingale X 𝓕 P) (b : OrthonormalBasis κ ℝ F) {V : ι → Ω → E}
    (hV_pred : IsStronglyPredictable 𝓕 V)
    (hV : ∀ i, IsDecompositionIntegrable V (fun t ω ↦ ⟪b i, X t ω⟫) 𝓕 P) :
    IsDecompositionIntegrable V X 𝓕 P := by
  set L : κ → ℝ →ₗᵢ[ℝ] F := fun i ↦ LinearIsometry.toSpanSingleton ℝ F (b.orthonormal.1 i)
  have h_eq : X = ∑ i, fun t ω ↦ L i ⟪b i, X t ω⟫ := by
    ext t ω
    simp [L, Finset.sum_apply, b.sum_repr']
  rw [h_eq]
  exact isDecompositionIntegrable_finset_sum
    (fun i _ ↦ (hX.continuousLinearMap_comp (innerSL ℝ (b i))).continuousLinearMap_comp
      (L i).toContinuousLinearMap) hV_pred fun i _ ↦ (hV i).linearIsometry_comp (L i)

end LinearIsometry

/-! ### Continuous linear maps of the integrator, for bounded integrands -/

section ContinuousLinearMap

/-- **The integral commutes with continuous linear maps of the integrator**, for a bounded
predictable real process `K`: `∫ K d(L ∘ Z) = L (∫ K dZ)`, up to indistinguishability.

For the bilinear map `B (r, z) = r L z` and `U = 1_{(⊥, ∞)}`, `L ∘ Z - L Z_⊥ = ∫ B (U, dZ)`, and
both sides are `∫ B (K U, dZ)` by the associativity of the integral. -/
theorem IsSemimartingale.ae_decompositionIntegral_continuousLinearMap_comp_of_norm_le
    {Z : ι → Ω → F} (hZ : IsSemimartingale Z 𝓕 P) (L : F →L[ℝ] F') {K : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) {C : ℝ} (hK_le : ∀ t ω, ‖K t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, (K ●ᵈ[𝓕, P] (fun t ω ↦ L (Z t ω))) t ω = L ((K ●ᵈ[𝓕, P] Z) t ω) := by
  set B : ℝ →L[ℝ] F →L[ℝ] F' := ContinuousLinearMap.toSpanSingleton ℝ L
  have hB (r : ℝ) (z : F) : B r z = r • L z := rfl
  set U : ι → Ω → ℝ := fun s _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hU_def
  have hU : IsStronglyPredictable 𝓕 U :=
    StronglyMeasurable.ite (isStoppingTime_const' 𝓕 ⊥).measurableSet_predictable_setOf_le
      stronglyMeasurable_const stronglyMeasurable_const
  have hU_le (t : ι) (ω : Ω) : ‖U t ω‖ ≤ 1 := by
    simp only [hU_def]
    split_ifs <;> simp
  have hU_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hU_le s ω⟩
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  have hKZ : IsDecompositionIntegrable K Z 𝓕 P := hZ.isDecompositionIntegrable_of_bddAbove hK hK_bdd
  -- `Y₁ = L ∘ Z - L Z_⊥ = ∫ B (U, dZ)`
  set c : Ω → F' := fun ω ↦ L (Z ⊥ ω)
  set Y₁ : ι → Ω → F' := fun t ω ↦ L (Z t ω) - c ω with hY₁_def
  have hc : StronglyMeasurable[𝓕 ⊥] c :=
    L.continuous.comp_stronglyMeasurable (hZ.stronglyAdapted ⊥)
  have hY₁ : IsSemimartingale Y₁ 𝓕 P := (hZ.continuousLinearMap_comp L).sub
    ((hasFiniteVariation_const_fun c).isSemimartingale fun t ↦ hc.mono (𝓕.mono bot_le))
  have hY₁_eq : ∀ᵐ ω ∂P, ∀ t, Y₁ t ω = (U ●ᵈ[B; 𝓕, P] Z) t ω := by
    filter_upwards [hZ.ae_stochIntegral_const (B := B) (1 : ℝ),
      hZ.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B) hU hU_bdd] with ω e₁ e₂ t
    rw [e₂ t, e₁ t, hB, one_smul, map_sub]
  -- `∫ K d(L ∘ Z) = ∫ K dY₁ = ∫ B (K U, dZ)`
  have h₀ : ∀ᵐ ω ∂P, ∀ t, (K ●ᵈ[𝓕, P] (fun t ω ↦ L (Z t ω))) t ω = (K ●ᵈ[𝓕, P] Y₁) t ω := by
    have h_eq : (fun t ω ↦ L (Z t ω)) = Y₁ + fun _ ↦ c := by
      ext t ω
      simp [hY₁_def]
    rw [h_eq]
    exact hY₁.ae_decompositionIntegral_add_const (hY₁.isDecompositionIntegrable_of_bddAbove hK
        hK_bdd) hc
  have h₁ := hZ.ae_decompositionIntegral_decompositionIntegral_of_norm_le (B := B)
    (B₁ := ContinuousLinearMap.lsmul ℝ ℝ) (B₃ := ContinuousLinearMap.mul ℝ ℝ) (B₄ := B)
    (fun x y z ↦ by simp [hB, smul_smul, mul_comm x y])
    (hZ.isDecompositionIntegrable_of_bddAbove hU hU_bdd) hY₁ hY₁_eq hK hK_le
  -- `L (∫ K dZ) = ∫ B (U, d(∫ K dZ)) = ∫ B (K U, dZ)`
  obtain ⟨Y₂, hY₂, hY₂_eq⟩ :=
    hZ.exists_isSemimartingale_decompositionIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) hKZ
  have h₂ := hZ.ae_decompositionIntegral_decompositionIntegral_of_norm_le
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (B₁ := B) (B₃ := (ContinuousLinearMap.mul ℝ ℝ).flip)
    (B₄ := B) (fun x y z ↦ by simp [hB, smul_smul, mul_comm x y]) hKZ hY₂ hY₂_eq hU hU_le
  have h₃ : ∀ᵐ ω ∂P, ∀ t, (U ●ᵈ[B; 𝓕, P] Y₂) t ω = L (Y₂ t ω) := by
    filter_upwards [hY₂.ae_stochIntegral_const (B := B) (1 : ℝ),
      hY₂.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B) hU hU_bdd, hY₂_eq]
      with ω e₁ e₂ e₃ t
    rw [e₂ t, e₁ t, e₃ ⊥, decompositionIntegral_bot, hB, one_smul, Pi.zero_apply, sub_zero]
  filter_upwards [h₀, h₁, h₂, h₃, hY₂_eq] with ω e₀ e₁ e₂ e₃ e₄ t
  rw [e₀ t, e₁ t, ← e₄ t, ← e₃ t, e₂ t]
  simp only [ContinuousLinearMap.flip_apply]

/-- **The integral commutes with continuous linear maps of the integrator**, for a bounded
predictable real process `K` and the integral with respect to control processes:
`∫ K d(L ∘ Z) = L (∫ K dZ)`, up to indistinguishability. -/
theorem IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_of_norm_le
    {Z : ι → Ω → F} (hZ : IsSemimartingale Z 𝓕 P) (L : F →L[ℝ] F') {K : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) {C : ℝ} (hK_le : ∀ t ω, ‖K t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ L (Z t ω)) 𝓕 P t ω
      = L (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω) := by
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  filter_upwards [hZ.ae_decompositionIntegral_continuousLinearMap_comp_of_norm_le L hK hK_le,
    hZ.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ) hK
      hK_bdd,
    (hZ.continuousLinearMap_comp L).decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_bdd] with ω h₁ h₂ h₃ t
  rw [← h₃ t, h₁ t, h₂ t]

/-- **The image of a Cauchy sequence in the Émery topology by a continuous linear map** is a
Cauchy sequence in the Émery topology, for semimartingales: the integrals against the image are
the images of the integrals
(`IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_of_norm_le`). -/
lemma CauchyEmery.continuousLinearMap_comp {Y : ℕ → ι → Ω → F} (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (L : F →L[ℝ] F') :
    CauchyEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) := by
  have hc : ‖L‖ₑ + 1 ≠ ∞ := by finiteness
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.1 _ (ENNReal.div_pos hε.ne' hc)) (fun _ ↦ zero_le) fun p ↦ measure_mono fun ω hω ↦ ?_
    refine ENNReal.div_le_of_le_mul' ((show ε ≤ _ from hω).trans ?_)
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← map_sub]
    exact (L.le_opENorm _).trans (mul_le_mul_left le_self_add _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.2 T _ (ENNReal.div_pos hε.ne' hc)) (fun _ ↦ zero_le) fun p ↦ ?_
    refine iSup_mono fun K ↦ iSup_mono fun hK ↦ iSup_mono fun hK1 ↦ ?_
    have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
    refine measure_le_iSup_enorm_le_of_ae_eq_comp L ?_ T ε
    have h_eq : (fun t ω ↦ L (Y p.1 t ω) - L (Y p.2 t ω))
        = fun t ω ↦ L (Y p.1 t ω - Y p.2 t ω) := by
      ext t ω
      exact (map_sub L _ _).symm
    rw [h_eq]
    exact ((hY p.1).sub (hY p.2)).ae_stochIntegral_continuousLinearMap_comp_of_norm_le
      (Z := fun t ω ↦ Y p.1 t ω - Y p.2 t ω) L hK hK_le

end ContinuousLinearMap

/-! ### Mémin's theorem in finite dimension -/

section Memin

variable {V : ι → Ω → ℝ}

/-- Mémin's theorem for the image of a semimartingale by a continuous linear form: if the integrals
of the truncations of `V` against `X` form a Cauchy sequence in the Émery topology, then `V` is
integrable with respect to `φ ∘ X`. -/
lemma IsSemimartingale.isDecompositionIntegrable_continuousLinearMap_comp_of_cauchyEmery
    (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → F}
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) (φ : F →L[ℝ] ℝ) :
    IsDecompositionIntegrable V (fun t ω ↦ φ (X t ω)) 𝓕 P := by
  refine (hX.continuousLinearMap_comp φ).isDecompositionIntegrable_of_cauchyEmery hV
    (Y := fun n t ω ↦ φ (Y n t ω)) (fun n ↦ (hY n).continuousLinearMap_comp φ) (fun n ↦ ?_)
    (h.continuousLinearMap_comp hY φ)
  filter_upwards [hY_eq n, hX.ae_stochIntegral_continuousLinearMap_comp_of_norm_le φ
    (hV.ite_abs_le n) fun _ _ ↦ Real.norm_ite_abs_le_le n.cast_nonneg] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- **Integrability against a coordinate**: for a continuous linear form `φ`, a real process
integrable with respect to the semimartingale `X` is integrable with respect to `φ ∘ X`. The proof
applies Mémin's theorem for real semimartingales: the integrals of the truncations against `φ ∘ X`
are the images by `φ` of a Cauchy sequence in the Émery topology. -/
theorem IsSemimartingale.isDecompositionIntegrable_continuousLinearMap_comp
    (hX : IsSemimartingale X 𝓕 P) (hV : IsDecompositionIntegrable V X 𝓕 P) (φ : F →L[ℝ] ℝ) :
    IsDecompositionIntegrable V (fun t ω ↦ φ (X t ω)) 𝓕 P := by
  have hV_pred := hV.isStronglyPredictable
  choose Y hY hY_eq using fun n : ℕ ↦ hX.exists_isSemimartingale_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hV_pred.ite_abs_le n)
    fun _ _ ↦ Real.norm_ite_abs_le_le n.cast_nonneg
  exact hX.isDecompositionIntegrable_continuousLinearMap_comp_of_cauchyEmery hV_pred hY hY_eq
    (hX.cauchyEmery_of_isDecompositionIntegrable hV hY hY_eq) φ

/-- **The integral commutes with continuous linear forms of the integrator**: for a real process
`V` integrable with respect to `X` and a continuous linear form `φ`, `∫ V d(φ ∘ X) = φ (∫ V dX)`,
up to indistinguishability. Both sides are limits in ucp of the integrals of the truncations. -/
theorem IsSemimartingale.ae_decompositionIntegral_continuousLinearMap_comp
    (hX : IsSemimartingale X 𝓕 P) (hV : IsDecompositionIntegrable V X 𝓕 P) (φ : F →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[𝓕, P] (fun t ω ↦ φ (X t ω))) t ω = φ ((V ●ᵈ[𝓕, P] X) t ω) := by
  obtain ⟨V', hV', -, hV'_le, hV'_bdd, hV'_lim⟩ :=
    hV.isStronglyPredictable.exists_seq_tendsto_norm_le
  have h₁ := ((hX.continuousLinearMap_comp φ).tendstoUcp_decompositionIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hX.isDecompositionIntegrable_continuousLinearMap_comp hV
        φ)
    hV' hV'_le hV'_lim).2.2
  have h₂ := (hX.tendstoUcp_decompositionIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) hV hV' hV'_le
    hV'_lim).2.2.continuousLinearMap_comp φ
  refine h₁.ae_eq (h₂.congr fun n ↦ ?_)
  filter_upwards [hX.ae_decompositionIntegral_continuousLinearMap_comp_of_norm_le φ (hV' n)
    (hV'_bdd n)] with ω h t
  exact (h t).symm

/-- **Integrability in finite dimension is integrability against the coordinates**: for an
orthonormal basis `b` of `F`, a predictable real process is integrable with respect to the
semimartingale `X` if and only if it is integrable with respect to each coordinate `⟪b i, X⟫`. -/
theorem IsSemimartingale.isDecompositionIntegrable_iff_forall_inner {κ : Type*} [Fintype κ]
    (hX : IsSemimartingale X 𝓕 P) (b : OrthonormalBasis κ ℝ F)
    (hV : IsStronglyPredictable 𝓕 V) :
    IsDecompositionIntegrable V X 𝓕 P ↔ ∀ i, IsDecompositionIntegrable V (fun t ω ↦ ⟪b i, X t ω⟫) 𝓕
        P :=
  ⟨fun hVX i ↦ hX.isDecompositionIntegrable_continuousLinearMap_comp hVX (innerSL ℝ (b i)),
    hX.isDecompositionIntegrable_of_forall_inner b hV⟩

/-- **Integrability against the image of the integrator by a linear map of finite rank**: for a
continuous linear map `L` into a finite-dimensional space, a real process integrable with respect
to the semimartingale `X` is integrable with respect to `L ∘ X`. -/
theorem IsSemimartingale.isDecompositionIntegrable_continuousLinearMap_comp_of_finiteDimensional
    [FiniteDimensional ℝ F'] (hX : IsSemimartingale X 𝓕 P) (hV : IsDecompositionIntegrable V X 𝓕 P)
    (L : F →L[ℝ] F') :
    IsDecompositionIntegrable V (fun t ω ↦ L (X t ω)) 𝓕 P :=
  (hX.continuousLinearMap_comp L).isDecompositionIntegrable_of_forall_inner (stdOrthonormalBasis ℝ
      F')
    hV.isStronglyPredictable fun j ↦ hX.isDecompositionIntegrable_continuousLinearMap_comp hV
      ((innerSL ℝ (stdOrthonormalBasis ℝ F' j)).comp L)

/-- **Maximality of the class of integrands in finite dimension** (Mémin): for a semimartingale `X`
with values in a finite-dimensional real inner product space and a predictable real process `V`, `V`
is integrable with respect to `X` if and only if (versions `Y n` of) the integrals of the
truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology. They then converge to
`∫ V dX` in the Émery topology (`IsSemimartingale.tendstoEmery_decompositionIntegral`).

The coordinates `⟪b i, Y n⟫` in an orthonormal basis `b` form Cauchy sequences, so that `V` is
integrable with respect to each coordinate `⟪b i, X⟫` by Mémin's theorem for real semimartingales
(`IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery`), hence with respect to `X`
(`IsSemimartingale.isDecompositionIntegrable_iff_forall_inner`). The statement is false for
infinite-dimensional `F`. -/
theorem IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery_of_finiteDimensional
    [FiniteDimensional ℝ F] (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    {Y : ℕ → ι → Ω → F} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    IsDecompositionIntegrable V X 𝓕 P ↔ CauchyEmery 𝓕 P Y :=
  ⟨fun hVX ↦ hX.cauchyEmery_of_isDecompositionIntegrable hVX hY hY_eq, fun h ↦
    (hX.isDecompositionIntegrable_iff_forall_inner (stdOrthonormalBasis ℝ F) hV).2 fun i ↦
      hX.isDecompositionIntegrable_continuousLinearMap_comp_of_cauchyEmery hV hY hY_eq h
        (innerSL ℝ (stdOrthonormalBasis ℝ F i))⟩

end Memin

/-! ### The integral of real processes in finite dimension -/

section Integral

variable {V : ι → Ω → ℝ}

/-- **The integrable real processes in finite dimension**: for a semimartingale `X` with values in
a finite-dimensional real inner product space, a real process is integrable with respect to `X` if
and only if it is integrable for a decomposition `X = X_⊥ + N + A` (He–Wang–Yan 9.13), and the two
integrals then agree (`IsSemimartingale.isSemimartIntegrable_of_isDecompositionIntegrable`). The
integrals of the truncations converge in the Émery topology, hence form a Cauchy sequence, and
Mémin's theorem applies. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable [FiniteDimensional ℝ F]
    (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P ↔
      IsDecompositionIntegrable V X 𝓕 P := by
  refine ⟨fun hV ↦ ?_, fun hV ↦ (hX.isSemimartIntegrable_of_isDecompositionIntegrable hV).1⟩
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hV_pred
  refine (hX.isDecompositionIntegrable_iff_cauchyEmery_of_finiteDimensional hV_pred hY
    fun n ↦ ?_).2 ((hV.tendstoEmery hY hY_eq).cauchyEmery hY isSemimartingale_semimartIntegral)
  simpa only [Real.norm_eq_abs] using hY_eq n

/-- **Mémin's theorem in finite dimension**: for a semimartingale `X` with values in a
finite-dimensional real inner product space and a predictable real process `V`, `V` is integrable
with respect to `X` if and only if (versions `Y n` of) the integrals of the truncations
`V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_cauchyEmery_of_finiteDimensional
    [FiniteDimensional ℝ F] (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    {Y : ℕ → ι → Ω → F} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P ↔ CauchyEmery 𝓕 P Y := by
  rw [hX.isSemimartIntegrable_iff_isDecompositionIntegrable]
  exact hX.isDecompositionIntegrable_iff_cauchyEmery_of_finiteDimensional hV hY hY_eq

end Integral

end ProbabilityTheory
