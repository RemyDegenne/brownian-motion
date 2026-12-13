/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.IntegralProperties
public import BrownianMotion.SemimartingaleIntegral.Memin

/-! # Maximality of the class of integrands for real integrands

Let `X` be a semimartingale with values in a Hilbert space `F` and `V` a real predictable process.
Then `V` is integrable with respect to `X` in the sense of semimartingales (`L(X)`, defined through
the Émery topology) if and only if it is integrable for a decomposition `X = X_⊥ + N + A`
(He–Wang–Yan 9.13). If moreover `F` is finite-dimensional, this holds if and only if the integrals
of the truncations `V 1_{|V| ≤ n}` against `X` form a Cauchy sequence in the Émery topology. This
extends Mémin's theorem for real semimartingales
(`ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery`), by reduction to
the coordinates `⟪b i, X⟫` of `X` in an orthonormal basis `b`.

The Cauchy criterion is false for infinite-dimensional `F`: the integrals of the truncations can
then form a Cauchy sequence in the Émery topology whose limit is not a semimartingale.

For `L(X)` = decomposition class, write `V = 1_{|V| < 1} V + 1_{|V| ≥ 1} V`. The first part is
bounded. For the second, with `W = V⁻¹`, bounded by `1`, the process `1_{V ≠ 0} · X` is the integral
`∫ W dZ` against the semimartingale `Z = ∫ V dX`, and `V W = 1_{V ≠ 0}` is bounded: `V` is
integrable for a decomposition of `∫ W dZ` (`IsSemimartingale.isDecompositionIntegrable_of_mul`),
and of `1_{V = 0} · X` since `V 1_{V = 0} = 0`.

## Main statements

* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable`: for real
  integrands, the class `L(X)` of the stochastic integral is the class of the processes integrable
  for a decomposition of `X`, in any Hilbert space.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_mul`: for a bounded `U`, a
  process `V` with `U V` integrable for a decomposition of `X` is integrable for a decomposition of
  `∫ U dX`.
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

/-! ### Integrability against an integral -/

section IntegralIntegrability

variable {U V : ι → Ω → ℝ}

omit [NormedSpace ℝ E] in
/-- **Integrability for indistinguishable integrators**: the decomposition class of `X` is that of
every process indistinguishable from `X`. -/
lemma IsDecompositionIntegrable.congr_right {V : ι → Ω → E} {X' : ι → Ω → F}
    (hV : IsDecompositionIntegrable V X 𝓕 P) (h : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) :
    IsDecompositionIntegrable V X' 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  refine ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, ?_, hV_pred, hVN, hVA⟩
  filter_upwards [hXNA, h] with ω h1 h2 t
  rw [← h2 t, ← h2 ⊥, h1 t]

/-- **Integrability against an integral** for the decomposition class: for a bounded predictable
real process `U` and a predictable real process `V` such that `U V` is integrable with respect to
`X` for a decomposition, `V` is integrable for a decomposition of every semimartingale `Y`
indistinguishable from `∫ U dX`.

For a decomposition `X = X_⊥ + N + A` making `U V` integrable, `Y = N' + ∫ U dA` with `N'` the
locally square-integrable martingale `∫ U dN`, whose predictable quadratic variation is
`∫ U² d⟨N⟩` and whose jumps are `U ΔN`; `V` is integrable against `N'` and `∫ U dA` since `U V` is
integrable against `N` and `A`. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_mul (hX : IsSemimartingale X 𝓕 P)
    (hU : IsStronglyPredictable 𝓕 U) {C : ℝ} (hU_le : ∀ t ω, |U t ω| ≤ C)
    (hV : IsStronglyPredictable 𝓕 V)
    (hUV : IsDecompositionIntegrable (fun t ω ↦ U t ω * V t ω) X 𝓕 P)
    {Y : ι → Ω → F} (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = (U ●ᵈ[𝓕, P] X) t ω) :
    IsDecompositionIntegrable V Y 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, -, hUVN, hUVA⟩ := hUV
  have hU_norm (t : ι) (ω : Ω) : ‖U t ω‖ ≤ C := (Real.norm_eq_abs _).trans_le (hU_le t ω)
  have hU_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hU_norm s ω⟩
  -- `U` is integrable for the same decomposition
  have hUN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖U s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ :=
    ae_of_all _ fun ω t ↦ (IsControlIntegrable.of_bddAbove (A := fun t ω ↦
      predQuadVariation N P 𝓕 t ω + jumpSqSumReal N t ω) hU hU_bdd).lintegral_ne_top ω t
  have hUA : StieltjesIntegrable U A :=
    hU.isStronglyProgressive.stieltjesIntegrable hA fun ω t ↦ ⟨C, fun s _ ↦ hU_norm s ω⟩
  -- the decomposition `Y = N' + ∫ U dA`
  obtain ⟨N', hN', hN'_ad, hN'_cadlag, -, hN'_eq⟩ :=
    hN.exists_isLocallySquareIntegrable_stochIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) hN_ad
      hN_cadlag hU hU_norm
  have hA'_ad := stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hA_ad hA hU hUA
  have hA'_fv := hasFiniteVariation_stieltjesIntegralProcess (B := ContinuousLinearMap.lsmul ℝ ℝ)
    hA hUA
  have h_dec := hX.decompositionIntegral_indistinguishable (B := ContinuousLinearMap.lsmul ℝ ℝ) hN
    hN_ad hN_cadlag hA_ad hA hXNA hU hUN hUA
  have hYNA : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y ⊥ ω + N' t ω
      + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) U A t ω := by
    filter_upwards [hY_eq, h_dec, hN'_eq] with ω h1 h2 h3 t
    rw [h1 t, h1 ⊥, h2 t, decompositionIntegral_bot, Pi.zero_apply, zero_add, h3 t]
  refine ⟨N', _, hN', hN'_ad, hN'_cadlag, hA'_ad, hA'_fv, hYNA, hV, ?_, fun ω t ↦ ?_⟩
  · -- `∫ V² d(⟨N'⟩ + ∑ ‖ΔN'‖²) = ∫ (U V)² d(⟨N⟩ + ∑ ‖ΔN‖²)`
    have hNs : IsSemimartingale N 𝓕 P :=
      IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
        hN_cadlag
    have hQ := hN.ae_stieltjesIntegralProcess_eq_predQuadVariation
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (fun v x ↦ by simp [norm_smul]) hN_ad hN_cadlag hU
      hU_norm hN' hN'_cadlag hN'_eq
    have hJ := hNs.ae_jump_stochIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (hNs.isStochIntegrable_of_bddAbove hU hU_bdd)
    have hV_meas (ω : Ω) : Measurable fun s ↦ ‖V s ω‖ₑ ^ 2 :=
      ((hV.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).eNorm.pow_const 2
    filter_upwards [hUVN, hQ, hJ, hN'_eq, hN.ae_jumpSqSum_ne_top, hN'.ae_jumpSqSum_ne_top]
      with ω h1 hq hj h3 hjs hjs' t
    have h_path : (predQuadVariation N' P 𝓕 · ω) = (stieltjesIntegralProcess
        (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖U t ω‖ ^ 2)
        (predQuadVariation N P 𝓕) · ω) := funext fun s ↦ (hq s).symm
    have hj' (s : ι) : Δ (N' · ω) s = U s ω • Δ (N · ω) s := by
      rw [show (N' · ω) = (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) U N 𝓕 P · ω) from
        funext h3, hj s, ContinuousLinearMap.lsmul_apply]
    have h1' := h1 t
    rw [setLIntegral_predQuadVariation_add_jumpSqSumReal,
      setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal hjs] at h1'
    rw [setLIntegral_predQuadVariation_add_jumpSqSumReal, h_path,
      setLIntegral_stieltjesMeasureOfMono_stieltjesIntegralProcess_sq_norm N hU hU_norm ω
        (hV_meas ω) t, setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal hjs']
    convert h1' using 3
    · exact funext fun s ↦ by rw [eNorm_mul, mul_pow]
    · refine funext fun s ↦ ?_
      rw [hj', eNorm_smul, eNorm_mul, mul_pow, mul_pow]
      ring
  · -- `V` is integrable against `∫ U dA`
    refine integrable_stieltjesMeasureIic_stieltjesIntegral (hA.locallyBoundedVariationOn ω)
      (hA.isRightContinuous ω) (hUA ω)
      (hV.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω t) ?_
    refine (hUVA ω t).norm.congr (ae_of_all _ fun s ↦ ?_)
    simp only [norm_mul]
    ring

/-- **Real integrands of `L(X)` are integrable for a decomposition**, when `|V| ≥ 1` wherever
`V ≠ 0`. With `W = V⁻¹`, bounded by `1`, `1_{V ≠ 0} · X = ∫ W d(∫ V dX)` and `V W = 1_{V ≠ 0}` is
bounded, so that `V` is integrable for a decomposition of `1_{V ≠ 0} · X`; it is also integrable
for a decomposition of `1_{V = 0} · X`, and `X - X_⊥` is the sum of the two. -/
lemma IsSemimartingale.isDecompositionIntegrable_of_isSemimartIntegrable_of_one_le
    (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P)
    (hV_one : ∀ t ω, V t ω ≠ 0 → 1 ≤ |V t ω|) :
    IsDecompositionIntegrable V X 𝓕 P := by
  have hV_pred := hV.isStronglyPredictable
  have hZ := isSemimartingale_semimartIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) (V := V)
    (X := X) (𝓕 := 𝓕) (P := P)
  -- `W = V⁻¹` and `W V = 1_{V ≠ 0}`, `E₀ = 1 - W V = 1_{V = 0}`
  set W : ι → Ω → ℝ := fun t ω ↦ (V t ω)⁻¹ with hW_def
  have hW : IsStronglyPredictable 𝓕 W := hV_pred.measurable.inv.stronglyMeasurable
  have hW_le (t : ι) (ω : Ω) : |W t ω| ≤ 1 := by
    rcases eq_or_ne (V t ω) 0 with h | h
    · simp [hW_def, h]
    · rw [hW_def, abs_inv]
      exact inv_le_one_of_one_le₀ (hV_one t ω h)
  set E₀ : ι → Ω → ℝ := fun t ω ↦ 1 - W t ω * V t ω with hE₀_def
  have hE₀ : IsStronglyPredictable 𝓕 E₀ :=
    stronglyMeasurable_const.sub (hW.mul hV_pred)
  have hWV_le (t : ι) (ω : Ω) : |W t ω * V t ω| ≤ 1 := by
    rcases eq_or_ne (V t ω) 0 with h | h
    · simp [h]
    · rw [hW_def, inv_mul_cancel₀ h, abs_one]
  have hE₀_le (t : ι) (ω : Ω) : |E₀ t ω| ≤ 1 := by
    rcases eq_or_ne (V t ω) 0 with h | h
    · simp [hE₀_def, h]
    · simp [hE₀_def, hW_def, inv_mul_cancel₀ h]
  have hE₀V (t : ι) (ω : Ω) : E₀ t ω * V t ω = 0 := by
    rcases eq_or_ne (V t ω) 0 with h | h
    · simp [h]
    · simp [hE₀_def, hW_def, inv_mul_cancel₀ h]
  have hbdd {K : ι → Ω → ℝ} (hK : ∀ t ω, |K t ω| ≤ 1) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK s ω)⟩
  -- `V` is integrable for decompositions of versions of `∫ W dZ` and `∫ E₀ dX`
  obtain ⟨Y₁, hY₁, hY₁_eq⟩ := hZ.exists_isSemimartingale_decompositionIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hZ.isDecompositionIntegrable_of_bddAbove hW (hbdd hW_le))
  obtain ⟨Y₀, hY₀, hY₀_eq⟩ := hX.exists_isSemimartingale_decompositionIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hX.isDecompositionIntegrable_of_bddAbove hE₀
      (hbdd hE₀_le))
  have h₁ : IsDecompositionIntegrable V Y₁ 𝓕 P :=
    hZ.isDecompositionIntegrable_of_mul hW hW_le hV_pred
      (hZ.isDecompositionIntegrable_of_bddAbove (hW.mul hV_pred) (hbdd hWV_le)) hY₁_eq
  have h₀ : IsDecompositionIntegrable V Y₀ 𝓕 P := by
    refine hX.isDecompositionIntegrable_of_mul hE₀ hE₀_le hV_pred ?_ hY₀_eq
    refine hX.isDecompositionIntegrable_of_bddAbove (hE₀.mul hV_pred) fun ω t ↦ ⟨0, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    simp [hE₀V]
  -- `X = X_⊥ + Y₁ + Y₀`
  have h_sum := (hY₁.ae_decompositionIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ) hY₀
    h₁ h₀).1
  refine (h_sum.add_const (X ⊥)).congr_right ?_
  -- `∫ W dZ = ∫ W V dX` and `∫ W V dX + ∫ E₀ dX = ∫ 1 dX = X - X_⊥`
  obtain ⟨-, h_assoc⟩ := hV.smul_left hX hW (C := 1) hW_le
  have e₁ := hZ.decompositionIntegral_eq_stochIntegral_of_bddAbove
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hW (hbdd hW_le)
  have e₂ := hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (hW.smul hV_pred) (hbdd hWV_le)
  have e₃ := hX.decompositionIntegral_eq_stochIntegral_of_bddAbove
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hE₀ (hbdd hE₀_le)
  have e₄ := hX.stochIntegral_add (B := ContinuousLinearMap.lsmul ℝ ℝ) (hW.smul hV_pred)
    (hbdd hWV_le) hE₀ (hbdd hE₀_le)
  have h_one : (fun t ω ↦ W t ω • V t ω) + E₀ = fun _ _ ↦ (1 : ℝ) := by
    ext t ω
    simp [hE₀_def]
  rw [h_one] at e₄
  have e₅ := hX.ae_stochIntegral_lsmul_one
  filter_upwards [hY₁_eq, hY₀_eq, h_assoc, e₁, e₂, e₃, e₄, e₅] with ω g₁ g₀ ga g₁' g₂ g₃ g₄ g₅ t
  simp only [Pi.add_apply]
  rw [g₁ t, g₀ t, g₁' t, ← ga t, g₂ t, g₃ t, ← g₄ t, g₅ t]
  abel

end IntegralIntegrability

/-! ### The integrable real processes -/

section Integral

variable {V : ι → Ω → ℝ}

/-- **The integrable real processes** (Mémin): for a semimartingale `X` with values in a Hilbert
space, a real process is integrable with respect to `X` if and only if it is integrable for a
decomposition `X = X_⊥ + N + A` (He–Wang–Yan 9.13), and the two integrals then agree
(`IsSemimartingale.isSemimartIntegrable_of_isDecompositionIntegrable`).

Write `V = 1_{|V| < 1} V + 1_{|V| ≥ 1} V`: the first part is bounded, and the second is integrable
for a decomposition
(`IsSemimartingale.isDecompositionIntegrable_of_isSemimartIntegrable_of_one_le`).
The proof uses that the limit `∫ V dX` of the integrals of the truncations is a semimartingale: the
integrals of the truncations may form a Cauchy sequence in the Émery topology without converging to
a semimartingale when `X` is infinite-dimensional. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable
    (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P ↔
      IsDecompositionIntegrable V X 𝓕 P := by
  refine ⟨fun hV ↦ ?_, fun hV ↦ (hX.isSemimartIntegrable_of_isDecompositionIntegrable hV).1⟩
  have hV_pred := hV.isStronglyPredictable
  -- the indicator `I = 1_{|V| ≥ 1}`
  set I : ι → Ω → ℝ := fun t ω ↦ if 1 ≤ |V t ω| then 1 else 0 with hI_def
  have hI : IsStronglyPredictable 𝓕 I :=
    StronglyMeasurable.ite (measurableSet_le measurable_const
      (continuous_abs.measurable.comp hV_pred.measurable)) stronglyMeasurable_const
      stronglyMeasurable_const
  have hI_le (t : ι) (ω : Ω) : |I t ω| ≤ 1 := by
    simp only [hI_def]
    split_ifs <;> simp
  have h_split : V = (fun t ω ↦ (1 - I t ω) * V t ω) + fun t ω ↦ I t ω • V t ω := by
    ext t ω
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  rw [h_split]
  refine hX.isDecompositionIntegrable_add ?_ ?_
  · refine hX.isDecompositionIntegrable_of_bddAbove
      ((stronglyMeasurable_const.sub hI).mul hV_pred) fun ω t ↦ ⟨1, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    simp only [hI_def, norm_mul, Real.norm_eq_abs]
    split_ifs with h
    · simp
    · simpa using (not_le.1 h).le
  · refine hX.isDecompositionIntegrable_of_isSemimartIntegrable_of_one_le
      (hV.smul_left hX hI hI_le).1 fun t ω h ↦ ?_
    simp only [hI_def, smul_eq_mul] at h ⊢
    split_ifs at h ⊢ with h'
    · simpa using h'
    · simp at h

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
