/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.BracketUnbounded

/-!
# The class `L(X)` for vector integrands

For a semimartingale `X` with values in a Hilbert space `F`, a continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G` with values in a Hilbert space `G` and a predictable process `V` with values
in `E`, the class `L(X)` of the integrands of `∫ B (V, dX)` depends on `B`, not only on `‖V‖`. It is
described through the bounded process `U = (1 + ‖V‖)⁻¹ V`: the integral `Z = ∫ B (U, dX)` is a
semimartingale with values in `G`, and by associativity `V ∈ L(X)` if and only if the real process
`1 + ‖V‖` is integrable with respect to `Z`, with `∫ B (V, dX) = ∫ (1 + ‖V‖) dZ`. Mémin's theorem
for real integrands then describes `L(X)` by a decomposition of `Z`, and gives the Cauchy criterion
when `G` is finite-dimensional.

## Main statements

* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable_normalize`:
  `V ∈ L(X)` if and only if `1 + ‖V‖` is integrable for a decomposition of
  `∫ B ((1 + ‖V‖)⁻¹ V, dX)`.
* `ProbabilityTheory.IsSemimartIntegrable.ae_semimartIntegral_eq_normalize`:
  `∫ B (V, dX) = ∫ (1 + ‖V‖) d(∫ B ((1 + ‖V‖)⁻¹ V, dX))`.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_cauchyEmery`: **Mémin's criterion for
  vector integrands**: for `G` finite-dimensional, `V ∈ L(X)` if and only if the integrals of the
  truncations `V 1_{‖V‖ ≤ n}` form a Cauchy sequence in the Émery topology.
* `ProbabilityTheory.IsSemimartIntegrable.ae_semimartCovariation_semimartIntegral_normalize`: for
  `V ∈ L(X)` for `B` and `V' ∈ L(X)` for `B'`,
  `[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} (1 + ‖V‖) (1 + ‖V'‖) d[Z, Z']` with the normalized
  integrals `Z` and `Z'`.

## Implementation notes

In infinite dimension the Cauchy criterion fails for the Émery topology tested with real integrands:
for the trivial filtration, a real deterministic `X` with jumps `1 / n²` at times `tₙ`,
`B (v, x) = x v` and `V tₙ = n eₙ` for an orthonormal sequence `eₙ`, the integrals of the
truncations `∑_{k ≤ n} k⁻¹ eₖ 1_{t ≥ tₖ}` form a Cauchy sequence, but their limit has infinite
variation and is not a semimartingale. The description through `∫ B ((1 + ‖V‖)⁻¹ V, dX)` holds for
any Hilbert spaces `F` and `G`.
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
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedSpace ℝ E] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The real process `1 + ‖V‖` of a predictable process is predictable. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.one_add_norm (hV : IsStronglyPredictable 𝓕 V) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ 1 + ‖V t ω‖) :=
  stronglyMeasurable_const.add (show IsStronglyPredictable 𝓕 (fun t ω ↦ ‖V t ω‖) from hV.norm)

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The normalization `(1 + ‖V‖)⁻¹ V` of a predictable process is predictable. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.normalize (hV : IsStronglyPredictable 𝓕 V) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) :=
  IsStronglyPredictable.smul (hV.one_add_norm.measurable.inv.stronglyMeasurable) hV

/-- The normalization `(1 + ‖v‖)⁻¹ v` has norm at most `1`. -/
lemma norm_inv_one_add_norm_smul_le (v : E) : ‖(1 + ‖v‖)⁻¹ • v‖ ≤ 1 := by
  have h : 0 < 1 + ‖v‖ := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h, inv_mul_le_iff₀ h]
  linarith [norm_nonneg v]

omit [NormedSpace ℝ E] in
lemma one_add_norm_smul_inv_one_add_norm_smul [NormedSpace ℝ E] (v : E) :
    (1 + ‖v‖) • ((1 + ‖v‖)⁻¹ • v) = v := by
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The normalized integral `∫ B ((1 + ‖V‖)⁻¹ V, dX)` of a predictable process. -/
lemma IsSemimartingale.isSemimartIntegrable_normalize (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) :
    IsSemimartIntegrable B (fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) X 𝓕 P :=
  hX.isSemimartIntegrable_of_bddAbove hV.normalize fun ω t ↦
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact norm_inv_one_add_norm_smul_le _⟩

/-- **Description of `L(X)` for vector integrands**: for a predictable process `V`, `V ∈ L(X)` if
and only if the real process `1 + ‖V‖` is integrable for a decomposition of the semimartingale
`∫ B ((1 + ‖V‖)⁻¹ V, dX)`, the integral of a bounded process. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable_normalize
    (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V) :
    IsSemimartIntegrable B V X 𝓕 P ↔ IsDecompositionIntegrable (fun t ω ↦ 1 + ‖V t ω‖)
      ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) 𝓕 P := by
  have hZ : IsSemimartingale ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  rw [← hZ.isSemimartIntegrable_iff_isDecompositionIntegrable,
    (hX.isSemimartIntegrable_normalize hV).isSemimartIntegrable_semimartIntegral_iff hX
      hV.one_add_norm]
  simp only [one_add_norm_smul_inv_one_add_norm_smul]

/-- For `V ∈ L(X)`, the real process `1 + ‖V‖` is integrable against the normalized integral
`∫ B ((1 + ‖V‖)⁻¹ V, dX)`. -/
theorem IsSemimartIntegrable.isSemimartIntegrable_one_add_norm (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (fun t ω ↦ 1 + ‖V t ω‖)
      ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) 𝓕 P := by
  rw [(hX.isSemimartIntegrable_normalize
    hV.isStronglyPredictable).isSemimartIntegrable_semimartIntegral_iff hX
    hV.isStronglyPredictable.one_add_norm]
  simpa only [one_add_norm_smul_inv_one_add_norm_smul] using hV

/-- **The integral of a vector integrand through its normalization**: for `V ∈ L(X)`,
`∫ B (V, dX) = ∫ (1 + ‖V‖) d(∫ B ((1 + ‖V‖)⁻¹ V, dX))`. -/
theorem IsSemimartIntegrable.ae_semimartIntegral_eq_normalize (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = ((fun t ω ↦ 1 + ‖V t ω‖) ●[𝓕, P]
      ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X)) t ω := by
  have h := ((hX.isSemimartIntegrable_normalize
    hV.isStronglyPredictable).smul_of_isSemimartIntegrable hX
    (hV.isSemimartIntegrable_one_add_norm hX)).2
  simp only [one_add_norm_smul_inv_one_add_norm_smul] at h
  exact h

omit [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- A subsequence (or any reindexing tending to infinity) of a Cauchy sequence in the Émery
topology is Cauchy. -/
lemma CauchyEmery.comp {Y : ℕ → ι → Ω → G} (h : CauchyEmery 𝓕 P Y) {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) : CauchyEmery 𝓕 P fun n ↦ Y (g n) := by
  have hgg : Tendsto (fun p : ℕ × ℕ ↦ (g p.1, g p.2)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact hg.prodMap hg
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · have h₁ := (h.1 ε hε).comp hgg
    simp only [Function.comp_def] at h₁
    exact h₁
  · have h₂ := (h.2 T ε hε).comp hgg
    simp only [Function.comp_def] at h₂
    exact h₂

omit [NormedSpace ℝ E] in
/-- The truncations of `1 + ‖V‖` at level `n`, multiplied by `(1 + ‖V‖)⁻¹ V`, are the truncations
of `V` at level `n - 1`. -/
lemma ite_one_add_norm_smul_eq [NormedSpace ℝ E] (n : ℕ) (v : E) :
    (if |1 + ‖v‖| ≤ n then 1 + ‖v‖ else 0) • ((1 + ‖v‖)⁻¹ • v)
      = if ‖v‖ ≤ ((n - 1 : ℕ) : ℝ) then v else 0 := by
  have hk := norm_nonneg v
  have habs : |1 + ‖v‖| = 1 + ‖v‖ := abs_of_pos (by positivity)
  rw [habs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ¬ (1 + ‖v‖ ≤ 0) := not_le.2 (by positivity)
    simp only [Nat.cast_zero, zero_tsub, h1, ↓reduceIte, zero_smul]
    split_ifs with h
    · exact (norm_le_zero_iff.1 h).symm
    · rfl
  · have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    by_cases h : ‖v‖ ≤ ((n - 1 : ℕ) : ℝ)
    · have h' : 1 + ‖v‖ ≤ n := by rw [hcast] at h; linarith
      simp only [h, h', ↓reduceIte, one_add_norm_smul_inv_one_add_norm_smul]
    · have h' : ¬ (1 + ‖v‖ ≤ n) := fun h' ↦ h (by rw [hcast]; linarith)
      simp only [h, h', ↓reduceIte, zero_smul]

/-- **Mémin's criterion for vector integrands**: for a predictable process `V` and an integral with
values in a finite-dimensional space, `V ∈ L(X)` if and only if (versions of) the integrals of the
truncations `V 1_{‖V‖ ≤ n}` form a Cauchy sequence in the Émery topology. Through the
normalization, it is Mémin's criterion for the real integrand `1 + ‖V‖` against
`∫ B ((1 + ‖V‖)⁻¹ V, dX)`. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_cauchyEmery [FiniteDimensional ℝ G]
    (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    {Y : ℕ → ι → Ω → G} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω) :
    IsSemimartIntegrable B V X 𝓕 P ↔ CauchyEmery 𝓕 P Y := by
  refine ⟨fun h ↦ (h.tendstoEmery hY hY_eq).cauchyEmery hY isSemimartingale_semimartIntegral,
    fun hC ↦ ?_⟩
  set U : ι → Ω → E := fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω with hU_def
  set K : ι → Ω → ℝ := fun t ω ↦ 1 + ‖V t ω‖ with hK_def
  have hU := hX.isSemimartIntegrable_normalize (B := B) hV
  have hZ : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  have hK := hV.one_add_norm
  -- the truncations of `K` against `Z = ∫ B (U, dX)` are the truncations of `V` against `X`
  have hKn (n : ℕ) : IsStronglyPredictable 𝓕 (fun t ω ↦ if |K t ω| ≤ n then K t ω else 0) := by
    have := hK.ite_norm_le n
    simpa only [Real.norm_eq_abs] using this
  have hKn_le (n : ℕ) (t : ι) (ω : Ω) : ‖if |K t ω| ≤ n then K t ω else 0‖ ≤ n := by
    have := norm_ite_norm_le_le (x := K t ω) (c := n) n.cast_nonneg
    simpa only [Real.norm_eq_abs] using this
  have hKn_int (n : ℕ) : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |K t ω| ≤ n then K t ω else 0) (U ●[B; 𝓕, P] X) 𝓕 P :=
    hZ.isSemimartIntegrable_of_bddAbove (hKn n) fun ω t ↦
      ⟨n, by rintro _ ⟨s, -, rfl⟩; exact hKn_le n s ω⟩
  have hT_bdd (m : ℕ) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖if ‖V s ω‖ ≤ m then V s ω else 0‖) '' Iic t) :=
    ⟨m, by rintro _ ⟨s, -, rfl⟩; exact norm_ite_norm_le_le m.cast_nonneg⟩
  have hY'_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y (n - 1) t ω
      = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
        (fun t ω ↦ if |K t ω| ≤ n then K t ω else 0) (U ●[B; 𝓕, P] X) 𝓕 P t ω := by
    have h_fun : (fun t ω ↦ (if |K t ω| ≤ n then K t ω else 0) • U t ω)
        = fun t ω ↦ if ‖V t ω‖ ≤ ((n - 1 : ℕ) : ℝ) then V t ω else 0 := by
      ext t ω
      exact ite_one_add_norm_smul_eq n (V t ω)
    have h₂ := (hU.smul_of_isSemimartIntegrable hX (hKn_int n)).2
    rw [h_fun] at h₂
    filter_upwards [hY_eq (n - 1), hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B)
      (hV.ite_norm_le ((n - 1 : ℕ) : ℝ)) (hT_bdd (n - 1)), h₂,
      hZ.semimartIntegral_eq_stochIntegral_of_bddAbove
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (hKn n) fun ω t ↦
        ⟨n, by rintro _ ⟨s, -, rfl⟩; exact hKn_le n s ω⟩] with ω e₁ e₂ e₃ e₄ t
    rw [e₁ t, ← e₂ t, e₃ t, e₄ t]
  -- the shifted sequence is Cauchy
  have hC' : CauchyEmery 𝓕 P fun n ↦ Y (n - 1) := hC.comp (tendsto_sub_atTop_nat 1)
  have hKi := (hZ.isSemimartIntegrable_iff_cauchyEmery_of_finiteDimensional hK
    (fun n ↦ hY (n - 1)) hY'_eq).2 hC'
  have h := (hU.smul_of_isSemimartIntegrable hX hKi).1
  simpa only [hU_def, hK_def, one_add_norm_smul_inv_one_add_norm_smul] using h

section Bracket

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {B' : E' →L[ℝ] F →L[ℝ] G}
  {V' : ι → Ω → E'}

/-- **The covariation of the integrals of two vector integrands**: for `V ∈ L(X)` for `B` and
`V' ∈ L(X)` for `B'`, let `Z = ∫ B ((1 + ‖V‖)⁻¹ V, dX)` and `Z' = ∫ B' ((1 + ‖V'‖)⁻¹ V', dX)`.
Almost surely, `(1 + ‖V‖) (1 + ‖V'‖)` is integrable against `|d[Z, Z']|` on `(⊥, t]` and
`[∫ B (V, dX), ∫ B' (V', dX)]_t = ∫_{(⊥, t]} (1 + ‖V‖) (1 + ‖V'‖) d[Z, Z']`.

The covariation `[Z, Z']` is `∫ ⟨β(U, U'), d[[X]]⟩` for the bounded normalized integrands
(`IsSemimartingale.semimartCovariation_semimartIntegral_indistinguishable`), so that the right-hand
side is the integral of `⟨β(V, V'), d[[X]]⟩` grouped as `(1 + ‖V‖) (1 + ‖V'‖) ⟨β(U, U'), d[[X]]⟩`:
the integrand `⟨β(V, V'), d[[X]]⟩` itself need not be integrable against `|d[[X]]|`. -/
theorem IsSemimartIntegrable.ae_semimartCovariation_semimartIntegral_normalize
    (hX : IsSemimartingale X 𝓕 P) (hV : IsSemimartIntegrable B V X 𝓕 P)
    (hV' : IsSemimartIntegrable B' V' X 𝓕 P) (t : ι) :
    ∀ᵐ ω ∂P, (stieltjesMeasureIic (semimartCovariation
        ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X)
        ((fun t ω ↦ (1 + ‖V' t ω‖)⁻¹ • V' t ω) ●[B'; 𝓕, P] X) 𝓕 P · ω) t).Integrable
          (fun s ↦ (1 + ‖V s ω‖) * (1 + ‖V' s ω‖)) ∧
      semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] X) 𝓕 P t ω
        = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ (1 + ‖V s ω‖) * (1 + ‖V' s ω‖)) (semimartCovariation
            ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X)
            ((fun t ω ↦ (1 + ‖V' t ω‖)⁻¹ • V' t ω) ●[B'; 𝓕, P] X) 𝓕 P · ω) t := by
  set Z := (fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X with hZ_def
  set Z' := (fun t ω ↦ (1 + ‖V' t ω‖)⁻¹ • V' t ω) ●[B'; 𝓕, P] X with hZ'_def
  set K : ι → Ω → ℝ := fun t ω ↦ 1 + ‖V t ω‖ with hK_def
  set K' : ι → Ω → ℝ := fun t ω ↦ 1 + ‖V' t ω‖ with hK'_def
  have hZ : IsSemimartingale Z 𝓕 P := isSemimartingale_semimartIntegral
  have hZ' : IsSemimartingale Z' 𝓕 P := isSemimartingale_semimartIntegral
  have hKZ : IsSemimartingale (K ●[𝓕, P] Z) 𝓕 P := isSemimartingale_semimartIntegral
  have hKZ' : IsSemimartingale (K' ●[𝓕, P] Z') 𝓕 P := isSemimartingale_semimartIntegral
  have hVX : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  have hVX' : IsSemimartingale (V' ●[B'; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  filter_upwards [hZ.ae_semimartCovariation_semimartIntegral_semimartIntegral hZ'
      (hV.isSemimartIntegrable_one_add_norm hX) (hV'.isSemimartIntegrable_one_add_norm hX) t,
    hVX.semimartCovariation_ae_eq_of_ae_eq hKZ hVX' (hV.ae_semimartIntegral_eq_normalize hX) t,
    hVX'.semimartCovariation_ae_eq_of_ae_eq hKZ' hKZ (hV'.ae_semimartIntegral_eq_normalize hX) t]
    with ω h e₁ e₂
  refine ⟨h.1, ?_⟩
  rw [e₁, semimartCovariation_comm (X := K ●[𝓕, P] Z), e₂,
    semimartCovariation_comm (X := K' ●[𝓕, P] Z')]
  exact h.2

end Bracket

end ProbabilityTheory
