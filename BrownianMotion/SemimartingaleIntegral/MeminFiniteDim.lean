/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.IntegralProperties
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

## Implementation notes

The coordinates of a Cauchy sequence in the Émery topology are Cauchy sequences
(`ProbabilityTheory.CauchyEmery.continuousLinearMap_comp`), so that Mémin's theorem for real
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
