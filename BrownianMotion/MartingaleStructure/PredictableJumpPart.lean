/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.PredictableJump

/-! # The predictable-jump part of a square-integrable martingale

Let `M` be a square-integrable martingale with values in a Hilbert space. Its jumps are covered by
the graphs of countably many predictable times `S n` and totally inaccessible times, all with
pairwise disjoint graphs. The single jumps `ΔM_{S n} 1_{[[S n, ∞[[}` are pairwise orthogonal
square-integrable martingales, and their sum `M̌` converges in the Hilbert space of
square-integrable martingales: `M̌` is the *pure jump-martingale part* of `M` at predictable times
(Métivier 19.3). The martingale `N = M - M̌` does not jump at predictable times, and is strongly
orthogonal to `M̌`. As a consequence, `⟨N⟩` has no jumps and `⟨M⟩ = ⟨N⟩ + ⟨M̌⟩`.

The results are stated for general series of single jumps `ξ n 1_{[[S n, ∞[[}` at stopping times
with pairwise disjoint graphs, where `ξ n` is a square-integrable `𝓕_{S n}`-measurable random
variable with `E[ξ n 1_{S n < ∞} | 𝓕_{S n -}] = 0` (`IsCenteredJump`).

## Main definitions

* `ProbabilityTheory.IsCenteredJump S ξ 𝓕 P`: `ξ` is square-integrable, `𝓕_S`-measurable, with
  `E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`.
* `ProbabilityTheory.IsCenteredJump.toSquareIntegrable`: the square-integrable martingale
  `ξ 1_{[[S, ∞[[}`, as an element of the Hilbert space of square-integrable martingales.

## Main statements

* `ProbabilityTheory.IsCenteredJump.inner_toSquareIntegrable`: `⟪L, ξ 1_{[[S, ∞[[}⟫ = E⟪ΔL_S, ξ⟫`.
* `ProbabilityTheory.ae_jump_of_hasSum`, `ProbabilityTheory.ae_jump_tsum_toSquareIntegrable`: the
  jumps of a convergent series of square-integrable martingales jumping on disjoint graphs, for
  example of single jumps at times with disjoint graphs, are the jumps of its terms.
* `ProbabilityTheory.isStronglyOrthogonal_tsum_toSquareIntegrable`: a square-integrable martingale
  which does not jump at the times `S n` is strongly orthogonal to the series.
* `ProbabilityTheory.IsSquareIntegrable.exists_predictableJumpPart`: the decomposition
  `M = N + M̌` of a square-integrable martingale into a martingale without predictable jumps and
  its pure jump-martingale part at predictable times.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 17.7 and 19.3.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §3.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ### Orthogonal series in a Hilbert space -/

section OrthogonalSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : ℕ → H}

-- TODO: move to `Mathlib/Analysis/InnerProductSpace/Subspace.lean`
/-- The squared norm of a finite sum of pairwise orthogonal vectors is the sum of the squared
norms. -/
lemma norm_sum_sq_of_pairwise_inner_eq_zero (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0)
    (s : Finset ℕ) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ hv (Ne.symm hji)) (fun h ↦ absurd hi h),
    real_inner_self_eq_norm_sq]

-- TODO: move to `Mathlib/Analysis/InnerProductSpace/Subspace.lean`
/-- A family of pairwise orthogonal vectors with summable squared norms is summable. -/
lemma summable_of_pairwise_inner_eq_zero [CompleteSpace H]
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) (h : Summable fun i ↦ ‖v i‖ ^ 2) :
    Summable v := by
  set K : ℕ → Submodule ℝ H := fun i ↦ Submodule.span ℝ {v i}
  have hK : OrthogonalFamily ℝ (fun i ↦ K i) fun i ↦ (K i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise fun i j hij ↦ by
      change K i ⟂ K j
      rw [Submodule.isOrtho_span]
      intro u hu w hw
      rw [mem_singleton_iff] at hu hw
      subst hu hw
      exact hv hij
  have := (hK.summable_iff_norm_sq_summable
    (fun i ↦ ⟨v i, Submodule.mem_span_singleton_self (v i)⟩)).2 h
  simpa using this

-- TODO: move to `Mathlib/Analysis/InnerProductSpace/Subspace.lean`
/-- **Bessel's inequality** for pairwise orthogonal vectors `v i` such that `v i` is the orthogonal
projection of `m` on the line spanned by `v i`, that is `⟪m, v i⟫ = ‖v i‖²`. -/
lemma sum_norm_sq_le_of_inner_eq_norm_sq (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) {m : H}
    (hm : ∀ i, ⟪m, v i⟫ = ‖v i‖ ^ 2) (s : Finset ℕ) :
    ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ‖m‖ ^ 2 := by
  have h_inner : ⟪m, ∑ i ∈ s, v i⟫ = ‖∑ i ∈ s, v i‖ ^ 2 := by
    rw [inner_sum, norm_sum_sq_of_pairwise_inner_eq_zero hv]
    exact Finset.sum_congr rfl fun i _ ↦ hm i
  have h_nonneg := sq_nonneg ‖m - ∑ i ∈ s, v i‖
  rw [norm_sub_sq_real, h_inner] at h_nonneg
  rw [← norm_sum_sq_of_pairwise_inner_eq_zero hv]
  linarith

end OrthogonalSeries

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} {L M : ι → Ω → F} {S : Ω → WithTop ι} {ξ : Ω → F}

/-! ### Centered jumps -/

/-- A random variable `ξ` is a *centered jump* at the stopping time `S` if it is `𝓕_S`-measurable,
square-integrable and `E[ξ 1_{S < ∞} | 𝓕_{S-}] = 0`. Then `ξ 1_{[[S, ∞[[}` is a square-integrable
martingale (`IsCenteredJump.isSquareIntegrable`). The jump of a square-integrable martingale at a
predictable time is a centered jump (`IsSquareIntegrable.isCenteredJump_jumpAt`). -/
structure IsCenteredJump (S : Ω → WithTop ι) (ξ : Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    Prop where
  isStoppingTime : IsStoppingTime 𝓕 S
  stronglyMeasurable : StronglyMeasurable[isStoppingTime.measurableSpace] ξ
  memLp : MemLp ξ 2 P
  setIntegral_eq_zero : ∀ B, MeasurableSet[leftMeasurableSpace 𝓕 S] B →
    ∫ ω in B, {ω | S ω ≠ ⊤}.indicator ξ ω ∂P = 0

namespace IsCenteredJump

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The conditional expectation of a centered jump `ξ 1_{S < ∞}` given `𝓕_{S-}` vanishes. -/
lemma condExp_eq_zero (h : IsCenteredJump S ξ 𝓕 P) :
    P[{ω | S ω ≠ ⊤}.indicator ξ | leftMeasurableSpace 𝓕 S] =ᵐ[P] 0 := by
  have hS_top : MeasurableSet[h.isStoppingTime.measurableSpace] {ω | S ω ≠ ⊤} := by
    simpa [lt_top_iff_ne_top] using h.isStoppingTime.measurableSet_lt_top
  exact (ae_eq_condExp_of_forall_setIntegral_eq h.isStoppingTime.leftMeasurableSpace_le_ambient
    ((h.memLp.integrable one_le_two).indicator (h.isStoppingTime.measurableSpace_le _ hS_top))
    (fun _ _ _ ↦ integrableOn_zero) (fun B hB _ ↦ by rw [h.setIntegral_eq_zero B hB]; simp)
    aestronglyMeasurable_zero).symm

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- A single centered jump is a square-integrable martingale. -/
lemma isSquareIntegrable (h : IsCenteredJump S ξ 𝓕 P) :
    IsSquareIntegrable (singleJump S ξ) 𝓕 P :=
  isSquareIntegrable_singleJump h.isStoppingTime h.stronglyMeasurable h.memLp
    h.setIntegral_eq_zero

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- The terminal value of the single jump `ξ 1_{[[S, ∞[[}` is `ξ 1_{S < ∞}`. -/
lemma limitProcess_singleJump (h : IsCenteredJump S ξ 𝓕 P) :
    𝓕.limitProcess (singleJump S ξ) P =ᵐ[P] {ω | S ω ≠ ⊤}.indicator ξ := by
  filter_upwards [h.isSquareIntegrable.ae_tendsto_limitProcess] with ω hω
  exact tendsto_nhds_unique hω (tendsto_singleJump_atTop S ξ ω)

omit [MeasurableSpace ι] [BorelSpace ι] [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι] in
/-- A centered jump vanishes almost surely on `{S = ⊥}`. -/
lemma ae_eq_zero_of_eq_bot (h : IsCenteredJump S ξ 𝓕 P) :
    ∀ᵐ ω ∂P, S ω = ⊥ → ξ ω = 0 := by
  set g := {ω | S ω ≤ ((⊥ : ι) : WithTop ι)}.indicator ξ with hg_def
  have hm : leftMeasurableSpace 𝓕 S ≤ mΩ := h.isStoppingTime.leftMeasurableSpace_le_ambient
  have hg_meas : StronglyMeasurable[leftMeasurableSpace 𝓕 S] g :=
    (h.isStoppingTime.stronglyMeasurable_indicator_le h.stronglyMeasurable ⊥).mono le_sup_left
  have hA : MeasurableSet {ω | S ω ≤ ((⊥ : ι) : WithTop ι)} :=
    𝓕.le ⊥ _ (h.isStoppingTime.measurableSet_le ⊥)
  have hg_int : Integrable g P := (h.memLp.integrable one_le_two).indicator hA
  have h_zero : 0 =ᵐ[P] P[g | leftMeasurableSpace 𝓕 S] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hg_int (fun _ _ _ ↦ integrableOn_zero)
      (fun B hB _ ↦ ?_) aestronglyMeasurable_zero
    have hB' : MeasurableSet[leftMeasurableSpace 𝓕 S] (B ∩ {ω | S ω ≤ ((⊥ : ι) : WithTop ι)}) :=
      hB.inter (le_sup_left (a := 𝓕 ⊥) _ (h.isStoppingTime.measurableSet_le ⊥))
    simp only [Pi.zero_apply, integral_zero]
    rw [hg_def, setIntegral_indicator hA]
    refine (h.setIntegral_eq_zero _ hB').symm.trans (setIntegral_congr_fun (hm _ hB') fun ω hω ↦ ?_)
    have : S ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hω.2
    simp [this]
  rw [condExp_of_stronglyMeasurable hm hg_meas hg_int] at h_zero
  filter_upwards [h_zero] with ω hω h_bot
  have : g ω = ξ ω := by simp [hg_def, h_bot]
  rw [← this, ← hω]
  rfl

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

/-- The single jump `ξ 1_{[[S, ∞[[}`, as an element of the Hilbert space of square-integrable
martingales. -/
noncomputable def toSquareIntegrable (h : IsCenteredJump S ξ 𝓕 P) : SquareIntegrable F P 𝓕 :=
  SquareIntegrable.mk (singleJump S ξ) h.isSquareIntegrable.isAESquareIntegrable

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
lemma coe_toSquareIntegrable (h : IsCenteredJump S ξ 𝓕 P) :
    (h.toSquareIntegrable : ι → Ω → F) ≡ᵐ[P] singleJump S ξ :=
  SquareIntegrable.mk_indist _

/-- **Inner product with a single jump** (He-Wang-Yan 6.21): `⟪L, ξ 1_{[[S, ∞[[}⟫ = E⟪ΔL_S, ξ⟫`
in the Hilbert space of square-integrable martingales. -/
lemma inner_mk_toSquareIntegrable (h : IsCenteredJump S ξ 𝓕 P) (hL : IsSquareIntegrable L 𝓕 P) :
    ⟪SquareIntegrable.mk L hL.isAESquareIntegrable, h.toSquareIntegrable⟫
      = ∫ ω, ⟪jumpAt L S ω, ξ ω⟫ ∂P := by
  rw [toSquareIntegrable, ← IsAESquareIntegrable.inner_limitProcess_eq]
  exact hL.integral_inner_limitProcess_singleJump h.isStoppingTime h.stronglyMeasurable h.memLp
    h.setIntegral_eq_zero

/-- **Inner product with a single jump** (He-Wang-Yan 6.21): `⟪X, ξ 1_{[[S, ∞[[}⟫ = E⟪ΔX_S, ξ⟫`
in the Hilbert space of square-integrable martingales. -/
lemma inner_toSquareIntegrable (h : IsCenteredJump S ξ 𝓕 P) (X : SquareIntegrable F P 𝓕) :
    ⟪X, h.toSquareIntegrable⟫ = ∫ ω, ⟪jumpAt X S ω, ξ ω⟫ ∂P := by
  have hX : X = SquareIntegrable.mk X X.isAESquareIntegrable_coe := by
    ext
    exact (SquareIntegrable.mk_indist _).symm
  conv_lhs => rw [hX]
  exact h.inner_mk_toSquareIntegrable X.isSquareIntegrable_coe

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- The squared norm of a single jump `ξ 1_{[[S, ∞[[}` is `E‖ξ 1_{S < ∞}‖²`. -/
lemma norm_toSquareIntegrable_sq (h : IsCenteredJump S ξ 𝓕 P) :
    ‖h.toSquareIntegrable‖ ^ 2 = ∫ ω, ‖{ω | S ω ≠ ⊤}.indicator ξ ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, SquareIntegrable.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [𝓕.limitProcess_congr h.coe_toSquareIntegrable, h.limitProcess_singleJump]
    with ω h1 h2
  rw [h1, h2, real_inner_self_eq_norm_sq]

end IsCenteredJump



/-! ### Series of single jumps -/

section Series

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [InnerProductSpace ℝ F] [CompleteSpace F] [IsFiniteMeasure P] in
-- TODO: move to `BrownianMotion/StochasticIntegral/StochasticInterval.lean`
/-- If two random times have disjoint graphs, they can only coincide at `⊤`. -/
lemma eq_top_of_disjoint_stochGraph {σ τ : Ω → WithTop ι}
    (h : Disjoint (stochGraph σ) (stochGraph τ)) {ω : Ω} (hω : σ ω = τ ω) : σ ω = ⊤ := by
  by_contra h_ne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h_ne
  exact (Set.disjoint_left.1 h) (show (t, ω) ∈ stochGraph σ from ht)
    (show (t, ω) ∈ stochGraph τ from ht.trans hω)

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsFiniteMeasure P] in
/-- A single jump at `σ` does not jump at a time `τ` whose graph is disjoint from the graph of
`σ`. -/
lemma jumpAt_singleJump_of_disjoint {σ τ : Ω → WithTop ι}
    (h : Disjoint (stochGraph σ) (stochGraph τ)) (ζ : Ω → F) :
    jumpAt (singleJump σ ζ) τ = 0 := by
  ext ω
  cases hτ : τ ω with
  | top => simp [hτ]
  | coe t =>
    rw [jumpAt_of_eq_coe hτ, Pi.zero_apply]
    by_cases ht : t = ⊥
    · subst ht
      exact jump_bot
    · have hσ : σ ω ≠ t := fun hσ ↦
        WithTop.coe_ne_top (hσ ▸ eq_top_of_disjoint_stochGraph h (hσ.trans hτ.symm))
      simp [jump_singleJump σ ζ ht, hσ]

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsFiniteMeasure P] [TopologicalSpace ι] [OrderTopology ι] in
/-- The jumps of indistinguishable processes at a random time are almost surely equal. -/
lemma jumpAt_congr {X Y : ι → Ω → F} (h : X ≡ᵐ[P] Y) (τ : Ω → WithTop ι) :
    jumpAt X τ =ᵐ[P] jumpAt Y τ := by
  filter_upwards [h] with ω hω
  simp only [jumpAt_def, indicator, stoppedValue, show (X · ω) = (Y · ω) from funext hω]

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {S : ℕ → Ω → WithTop ι} {ξ : ℕ → Ω → F}

/-- Single jumps at times with disjoint graphs are orthogonal. -/
lemma IsCenteredJump.inner_toSquareIntegrable_eq_zero {σ τ : Ω → WithTop ι} {ζ ζ' : Ω → F}
    (h : IsCenteredJump σ ζ 𝓕 P) (h' : IsCenteredJump τ ζ' 𝓕 P)
    (hστ : Disjoint (stochGraph σ) (stochGraph τ)) :
    ⟪h.toSquareIntegrable, h'.toSquareIntegrable⟫ = 0 := by
  rw [h'.inner_toSquareIntegrable]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [jumpAt_congr h.coe_toSquareIntegrable τ] with ω hω
  rw [hω, jumpAt_singleJump_of_disjoint hστ]
  simp

/-- A series of single jumps at times with pairwise disjoint graphs, with summable squared norms,
converges in the Hilbert space of square-integrable martingales. -/
lemma summable_toSquareIntegrable (hξ : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m)))
    (h : Summable fun n ↦ ‖(hξ n).toSquareIntegrable‖ ^ 2) :
    Summable fun n ↦ (hξ n).toSquareIntegrable :=
  summable_of_pairwise_inner_eq_zero
    (fun _ _ hnm ↦ (hξ _).inner_toSquareIntegrable_eq_zero (hξ _) (hS hnm)) h

/-- The inner product of a square-integrable martingale `X` with a series of single jumps is the
series of the `E⟪ΔX_{S n}, ξ n⟫`. -/
lemma hasSum_inner_tsum_toSquareIntegrable (hξ : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (h_sum : Summable fun n ↦ (hξ n).toSquareIntegrable) (X : SquareIntegrable F P 𝓕) :
    HasSum (fun n ↦ ∫ ω, ⟪jumpAt X (S n) ω, ξ n ω⟫ ∂P)
      ⟪X, ∑' n, (hξ n).toSquareIntegrable⟫ := by
  have := (innerSL ℝ X).hasSum h_sum.hasSum
  simpa only [innerSL_apply_apply, (hξ _).inner_toSquareIntegrable] using this

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- If a series of square-integrable martingales converges in the Hilbert space of
square-integrable martingales, then a subsequence of its partial sums converges almost surely
uniformly. -/
lemma exists_subseq_ae_tendstoUniformly_of_hasSum {X : ℕ → ι → Ω → F}
    (hX : ∀ n, IsSquareIntegrable (X n) 𝓕 P) {w : SquareIntegrable F P 𝓕}
    (h : HasSum (fun n ↦ SquareIntegrable.mk (X n) (hX n).isAESquareIntegrable) w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, TendstoUniformly (fun k t ↦ ∑ n ∈ Finset.range (φ k), X n t ω) (w · ω) atTop := by
  set Y : ℕ → ι → Ω → F := fun k t ω ↦ ∑ n ∈ Finset.range k, X n t ω with hY_def
  have hY_succ (k : ℕ) : Y (k + 1) = Y k + X k := by
    ext t ω
    simp [hY_def, Finset.sum_range_succ]
  have hY (k : ℕ) : IsSquareIntegrable (Y k) 𝓕 P := by
    induction k with
    | zero => simpa [hY_def] using (IsSquareIntegrable.const (c := (0 : F)) (𝓕 := 𝓕) (P := P))
    | succ k ih => rw [hY_succ]; exact ih.add (hX k)
  have hmk (k : ℕ) : SquareIntegrable.mk (Y k) (hY k).isAESquareIntegrable
      = ∑ n ∈ Finset.range k, SquareIntegrable.mk (X n) (hX n).isAESquareIntegrable := by
    induction k with
    | zero =>
      ext
      grw [SquareIntegrable.mk_indist, Finset.sum_range_zero, SquareIntegrable.coe_zero]
      exact ae_of_all _ fun ω t ↦ by simp [hY_def]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, ← SquareIntegrable.mk_add]
      rw [SquareIntegrable.mk_eq_mk, hY_succ]
  have h_tendsto : Tendsto (fun k ↦ eLpNorm (𝓕.limitProcess (Y k) P - 𝓕.limitProcess w P) 2 P)
      atTop (𝓝 0) := by
    have h1 := h.tendsto_sum_nat
    simp_rw [← hmk] at h1
    rw [tendsto_iff_eNorm_sub_tendsto_zero] at h1
    simp_rw [SquareIntegrable.enorm_def] at h1
    refine h1.congr fun k ↦ ?_
    rw [eLpNorm_congr_ae <| 𝓕.limitProcess_congr (SquareIntegrable.coe_sub _ w),
      eLpNorm_congr_ae (IsAESquareIntegrable.limitProcess_sub
        (SquareIntegrable.isAESquareIntegrable_coe _) w.isAESquareIntegrable_coe),
      eLpNorm_congr_ae ((𝓕.limitProcess_congr
        (SquareIntegrable.mk_indist (hY k).isAESquareIntegrable)).sub (ae_eq_refl _))]
  exact exists_subsequence_ae_tendsto_uniformly (fun k ↦ (hY k).isAESquareIntegrable)
    w.isAESquareIntegrable_coe h_tendsto

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- **Jumps of a series of martingales with disjoint jumps**: for square-integrable martingales
`X n` jumping only on the graphs of random times `T n`, pairwise disjoint, whose series converges in
the Hilbert space of square-integrable martingales, almost surely, the jump of the sum at `t` is
the jump of `X n` if `T n = t`, and `0` if `t` is not one of the `T n`. -/
theorem ae_jump_of_hasSum {X : ℕ → ι → Ω → F} (hX : ∀ n, IsSquareIntegrable (X n) 𝓕 P)
    {T : ℕ → Ω → WithTop ι} (hT : Pairwise fun n m ↦ Disjoint (stochGraph (T n)) (stochGraph (T m)))
    (hX_jump : ∀ n, ∀ᵐ ω ∂P, ∀ t : ι, T n ω ≠ t → Δ (X n · ω) t = 0)
    {w : SquareIntegrable F P 𝓕}
    (h : HasSum (fun n ↦ SquareIntegrable.mk (X n) (hX n).isAESquareIntegrable) w) :
    ∀ᵐ ω ∂P, (∀ n (t : ι), T n ω = t → Δ (w · ω) t = Δ (X n · ω) t) ∧
      ∀ t : ι, (∀ n, T n ω ≠ t) → Δ (w · ω) t = 0 := by
  obtain ⟨φ, hφ, h_unif⟩ := exists_subseq_ae_tendstoUniformly_of_hasSum hX h
  filter_upwards [h_unif, ae_all_iff.2 hX_jump] with ω hω hj
  have h_lim (t : ι) := tendsto_jump_of_tendstoUniformlyOn hω.tendstoUniformlyOn
    (Eventually.of_forall fun k ↦ ⟨_, tendsto_finsetSum _ fun n _ ↦
      ((hX n).cadlag ω).tendsto_nhdsLT_leftLim t⟩)
    (w.isSquareIntegrable_coe.cadlag ω |>.tendsto_nhdsLT t)
  have h_jump (k : ℕ) (t : ι) : Δ (fun u ↦ ∑ n ∈ Finset.range k, X n u ω) t
      = ∑ n ∈ Finset.range k, Δ (X n · ω) t :=
    jump_finsetSum fun n _ ↦ ((hX n).cadlag ω).tendsto_nhdsLT t
  refine ⟨fun n₀ t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine tendsto_nhds_unique (h_lim t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop n₀] with k hk
    rw [h_jump (φ k) t, Finset.sum_eq_single n₀]
    · intro n _ hn
      exact hj n t fun hn' ↦ WithTop.coe_ne_top
        (hn'.symm.trans (eq_top_of_disjoint_stochGraph (hT hn) (hn'.trans ht.symm)))
    · intro h_not
      exact absurd (Finset.mem_range.2 (hk.trans_le (hφ.id_le k))) h_not
  · refine tendsto_nhds_unique (h_lim t) (tendsto_const_nhds.congr fun k ↦ ?_)
    rw [h_jump (φ k) t]
    exact (Finset.sum_eq_zero fun n _ ↦ hj n t (ht n)).symm

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- **Jumps of a series of single jumps.** For a series of single jumps `ξ n 1_{[[S n, ∞[[}` at
times with pairwise disjoint graphs converging in the Hilbert space of square-integrable
martingales, almost surely, the jump of the sum at `t` is `ξ n` if `S n = t` and `0` if `t` is not
one of the `S n`. -/
theorem ae_jump_tsum_toSquareIntegrable (hξ : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m)))
    (h_sum : Summable fun n ↦ (hξ n).toSquareIntegrable) :
    ∀ᵐ ω ∂P, (∀ n (t : ι), S n ω = t →
        Δ ((∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕) · ω) t = ξ n ω) ∧
      ∀ t : ι, (∀ n, S n ω ≠ t) →
        Δ ((∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕) · ω) t = 0 := by
  have h_jump (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι, S n ω ≠ t → Δ (singleJump (S n) (ξ n) · ω) t = 0 :=
    ae_of_all _ fun ω t ht ↦ by
      rcases eq_or_ne t ⊥ with rfl | ht_bot
      · exact jump_bot
      · rw [jump_singleJump (S n) (ξ n) ht_bot]
        simp [ht]
  filter_upwards [ae_jump_of_hasSum (fun n ↦ (hξ n).isSquareIntegrable) hS h_jump h_sum.hasSum,
    ae_all_iff.2 fun n ↦ (hξ n).ae_eq_zero_of_eq_bot] with ω hω h_bot
  refine ⟨fun n t ht ↦ ?_, hω.2⟩
  rw [hω.1 n t ht]
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · rw [jump_bot, h_bot n (ht.trans WithTop.coe_bot)]
  · rw [jump_singleJump (S n) (ξ n) ht_bot]
    simp [ht]

/-- A square-integrable martingale `L` which almost surely does not jump at the times `S n`
satisfies `E⟪L_τ, w_τ⟫ = 0` at every bounded stopping time `τ`, for a convergent series `w` of
single jumps `ξ n 1_{[[S n, ∞[[}`. -/
theorem integral_inner_stoppedValue_tsum_toSquareIntegrable_eq_zero
    (hξ : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (h_sum : Summable fun n ↦ (hξ n).toSquareIntegrable) (hL : IsSquareIntegrable L 𝓕 P)
    (hL_jump : ∀ n, jumpAt L (S n) =ᵐ[P] 0) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    {N : ι} (hτN : ∀ ω, τ ω ≤ N) :
    ∫ ω, ⟪stoppedValue L τ ω,
      stoppedValue (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕) τ ω⟫ ∂P = 0 := by
  set w := (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕)
  have hw := w.isSquareIntegrable_coe
  have hw_mk : SquareIntegrable.mk w hw.isAESquareIntegrable = w := by
    ext
    exact SquareIntegrable.mk_indist _
  have hLτ := hL.stoppedProcess hτ
  rw [← hL.integral_inner_stoppedValue_limitProcess hw hτ hτN]
  rw [integral_congr_ae (g := fun ω ↦ ⟪𝓕.limitProcess (stoppedProcess L τ) P ω,
    𝓕.limitProcess w P ω⟫) (by
      filter_upwards [hL.limitProcess_stoppedProcess hτ] with ω hω
      rw [hω, Filtration.stoppedValue'_eq_stoppedValue
        (ne_top_of_le_ne_top WithTop.coe_ne_top (hτN ω))]),
    IsAESquareIntegrable.inner_limitProcess_eq hLτ.isAESquareIntegrable hw.isAESquareIntegrable,
    hw_mk]
  refine ((hasSum_inner_tsum_toSquareIntegrable hξ h_sum _).unique ?_)
  convert hasSum_zero with k
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [jumpAt_congr (SquareIntegrable.mk_indist hLτ.isAESquareIntegrable) (S k),
    hL_jump k] with ω h1 h2
  rw [h1]
  cases hSk : S k ω with
  | top => simp [hSk]
  | coe s =>
    rw [jumpAt_of_eq_coe hSk, jump_stoppedProcess]
    rw [jumpAt_of_eq_coe hSk] at h2
    simp [h2]

/-- **Strong orthogonality to a series of single jumps.** A square-integrable martingale which
almost surely does not jump at the times `S n` is strongly orthogonal to a convergent series of
single jumps `ξ n 1_{[[S n, ∞[[}`. -/
theorem isStronglyOrthogonal_tsum_toSquareIntegrable (hξ : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (h_sum : Summable fun n ↦ (hξ n).toSquareIntegrable) (hL : IsSquareIntegrable L 𝓕 P)
    (hL_jump : ∀ n, jumpAt L (S n) =ᵐ[P] 0) :
    IsStronglyOrthogonal L (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕) 𝓕 P := by
  refine isStronglyOrthogonal_of_forall_integral_inner_stoppedValue hL
    (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕).isSquareIntegrable_coe
    fun τ hτ ⟨n, hτn⟩ ↦ ?_
  rw [integral_inner_stoppedValue_tsum_toSquareIntegrable_eq_zero hξ h_sum hL hL_jump hτ hτn]
  have := integral_inner_stoppedValue_tsum_toSquareIntegrable_eq_zero hξ h_sum hL hL_jump
    (isStoppingTime_const 𝓕 ⊥) (τ := fun _ ↦ ((⊥ : ι) : WithTop ι)) (N := ⊥) fun _ ↦ le_rfl
  simpa only [stoppedValue, WithTop.untopA_coe] using this.symm

end Series

/-! ### The predictable-jump part of a square-integrable martingale -/

section PredictableJumpPart

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] {S : ℕ → Ω → WithTop ι}

/-- The jump of a square-integrable martingale at a predictable time is a centered jump. -/
lemma IsSquareIntegrable.isCenteredJump_jumpAt (hM : IsSquareIntegrable M 𝓕 P) {σ : Ω → WithTop ι}
    (hσ : IsPredictableTime 𝓕 σ) :
    IsCenteredJump σ (jumpAt M σ) 𝓕 P where
  isStoppingTime := hσ.isStoppingTime
  stronglyMeasurable := hM.martingale.stronglyAdapted.stronglyMeasurable_jumpAt P hM.cadlag
    hσ.isStoppingTime
  memLp := hM.memLp_jumpAt hσ.isStoppingTime
  setIntegral_eq_zero B hB := by
    rw [jumpAt_def, indicator_indicator, inter_self]
    exact hM.setIntegral_jumpAt_eq_zero hσ hB

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [InnerProductSpace ℝ F]
  [CompleteSpace F] [IsFiniteMeasure P] in
/-- The jump at a random time vanishes on the event where the time is infinite. -/
lemma indicator_jumpAt (X : ι → Ω → F) (σ : Ω → WithTop ι) :
    {ω | σ ω ≠ ⊤}.indicator (jumpAt X σ) = jumpAt X σ := by
  rw [jumpAt_def, indicator_indicator, inter_self]

/-- **Bessel's inequality for the jumps at predictable times.** The single jumps
`ΔM_{S n} 1_{[[S n, ∞[[}` of a square-integrable martingale at predictable times with pairwise
disjoint graphs form a convergent series in the Hilbert space of square-integrable martingales. -/
lemma IsSquareIntegrable.summable_toSquareIntegrable_jumpAt (hM : IsSquareIntegrable M 𝓕 P)
    (hS : ∀ n, IsPredictableTime 𝓕 (S n))
    (hS_disj : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m))) :
    Summable fun n ↦ (hM.isCenteredJump_jumpAt (hS n)).toSquareIntegrable := by
  set v := fun n ↦ (hM.isCenteredJump_jumpAt (hS n)).toSquareIntegrable
  have hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0 := fun i j hij ↦
    (hM.isCenteredJump_jumpAt (hS i)).inner_toSquareIntegrable_eq_zero
      (hM.isCenteredJump_jumpAt (hS j)) (hS_disj hij)
  have hm (i : ℕ) : ⟪SquareIntegrable.mk M hM.isAESquareIntegrable, v i⟫ = ‖v i‖ ^ 2 := by
    rw [(hM.isCenteredJump_jumpAt (hS i)).inner_mk_toSquareIntegrable hM,
      (hM.isCenteredJump_jumpAt (hS i)).norm_toSquareIntegrable_sq, indicator_jumpAt]
    simp_rw [real_inner_self_eq_norm_sq]
  refine summable_of_pairwise_inner_eq_zero hv ?_
  exact summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    fun k ↦ sum_norm_sq_le_of_inner_eq_norm_sq hv hm (Finset.range k)

/-- **The martingale without its predictable jumps does not jump at predictable times.** Let
`S n` be predictable times and `T n` totally inaccessible times such that the jumps of `M` are
contained in the union of their graphs. Then `M - M̌`, where `M̌` is the sum of the single jumps
`ΔM_{S n} 1_{[[S n, ∞[[}`, does not jump at predictable times. -/
theorem IsSquareIntegrable.jumpAt_sub_tsum_eq_zero (hM : IsSquareIntegrable M 𝓕 P)
    (hS : ∀ n, IsPredictableTime 𝓕 (S n))
    (hS_disj : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m)))
    {T : ℕ → Ω → WithTop ι} (hT : ∀ n, IsTotallyInaccessibleTime 𝓕 (T n) P)
    (h_cover : {p : ι × Ω | Δ (M · p.2) p.1 ≠ 0}
      ⊆ (⋃ n, stochGraph (S n)) ∪ ⋃ n, stochGraph (T n))
    {R : Ω → WithTop ι} (hR : IsPredictableTime 𝓕 R) :
    jumpAt (fun t ω ↦ M t ω -
      (∑' n, (hM.isCenteredJump_jumpAt (hS n)).toSquareIntegrable : SquareIntegrable F P 𝓕) t ω)
      R =ᵐ[P] 0 := by
  set w := (∑' n, (hM.isCenteredJump_jumpAt (hS n)).toSquareIntegrable : SquareIntegrable F P 𝓕)
  have h_jump := ae_jump_tsum_toSquareIntegrable (fun n ↦ hM.isCenteredJump_jumpAt (hS n)) hS_disj
    (hM.summable_toSquareIntegrable_jumpAt hS hS_disj)
  have hT_R : ∀ᵐ ω ∂P, ∀ n, ¬ (T n ω = R ω ∧ R ω < ⊤) := by
    rw [ae_all_iff]
    intro n
    exact measure_eq_zero_iff_ae_notMem.1 ((hT n).measure_eq_lt_top_eq_zero R hR)
  filter_upwards [h_jump, hT_R] with ω hω hTω
  cases hRω : R ω with
  | top => simp [hRω]
  | coe t =>
    rw [jumpAt_of_eq_coe hRω, Pi.zero_apply]
    have h_sub : Δ (fun u ↦ M u ω - w u ω) t = Δ (M · ω) t - Δ (w · ω) t :=
      jump_sub ((hM.cadlag ω).tendsto_nhdsLT t)
        ((w.isSquareIntegrable_coe.cadlag ω).tendsto_nhdsLT t)
    rw [h_sub, sub_eq_zero]
    by_cases hS_t : ∃ n, S n ω = t
    · obtain ⟨n, hn⟩ := hS_t
      rw [hω.1 n t hn, jumpAt_of_eq_coe hn]
    · push Not at hS_t
      rw [hω.2 t hS_t]
      by_contra h_ne
      rcases h_cover (show (t, ω) ∈ {p : ι × Ω | Δ (M · p.2) p.1 ≠ 0} from h_ne) with h | h
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        exact hS_t n (mem_stochGraph.1 hn).symm
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        exact hTω n ⟨(mem_stochGraph.1 hn).symm.trans hRω.symm, hRω ▸ WithTop.coe_lt_top t⟩

/-- **The pure jump-martingale part at predictable times** (Métivier 19.3). A square-integrable
martingale `M` with values in a Hilbert space can be written `M = N + Mp`, where `Mp` is a
square-integrable martingale whose jumps are jumps of `M`, `N` does not jump at predictable times,
and `N` and `Mp` are strongly orthogonal. The martingale `Mp` is the sum of the single jumps
`ΔM_{S n} 1_{[[S n, ∞[[}` at predictable times `S n` covering the predictable jumps of `M`. -/
theorem IsSquareIntegrable.exists_predictableJumpPart (hM : IsSquareIntegrable M 𝓕 P) :
    ∃ Mp : ι → Ω → F, IsSquareIntegrable Mp 𝓕 P ∧
      (∀ R, IsPredictableTime 𝓕 R → jumpAt (fun t ω ↦ M t ω - Mp t ω) R =ᵐ[P] 0) ∧
      IsStronglyOrthogonal (fun t ω ↦ M t ω - Mp t ω) Mp 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Δ (Mp · ω) t = 0 ∨ Δ (Mp · ω) t = Δ (M · ω) t := by
  obtain ⟨S, T, hS, hT, hS_disj, -, -, -, h_cover⟩ :=
    exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet P hM.martingale.stronglyAdapted
      hM.cadlag
  have hξ (n : ℕ) := hM.isCenteredJump_jumpAt (hS n)
  have hw_sum := hM.summable_toSquareIntegrable_jumpAt hS hS_disj
  set w := (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕)
  have hN_jump (R : Ω → WithTop ι) (hR : IsPredictableTime 𝓕 R) :
      jumpAt (fun t ω ↦ M t ω - w t ω) R =ᵐ[P] 0 :=
    hM.jumpAt_sub_tsum_eq_zero hS hS_disj hT h_cover hR
  refine ⟨w, w.isSquareIntegrable_coe, hN_jump,
    isStronglyOrthogonal_tsum_toSquareIntegrable hξ hw_sum (hM.sub w.isSquareIntegrable_coe)
      fun n ↦ hN_jump _ (hS n), ?_⟩
  filter_upwards [ae_jump_tsum_toSquareIntegrable hξ hS_disj hw_sum] with ω hω t
  by_cases ht : ∃ n, S n ω = t
  · obtain ⟨n, hn⟩ := ht
    right
    rw [hω.1 n t hn, jumpAt_of_eq_coe hn]
  · push Not at ht
    exact .inl (hω.2 t ht)

end PredictableJumpPart

end ProbabilityTheory

section Examples

/-! The decomposition applies to discrete and continuous time. On `ℕ`, every time is predictable,
so that `M - Mp` has no jumps: it is the constant `M 0` and `Mp = M - M 0`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) :
    ∃ Mp : ℕ → Ω → F, IsSquareIntegrable Mp 𝓕 P ∧
      (∀ R, IsPredictableTime 𝓕 R → jumpAt (fun t ω ↦ M t ω - Mp t ω) R =ᵐ[P] 0) ∧
      IsStronglyOrthogonal (fun t ω ↦ M t ω - Mp t ω) Mp 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Function.jump (Mp · ω) t = 0 ∨
        Function.jump (Mp · ω) t = Function.jump (M · ω) t :=
  hM.exists_predictableJumpPart

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) :
    ∃ Mp : ℝ≥0 → Ω → F, IsSquareIntegrable Mp 𝓕 P ∧
      (∀ R, IsPredictableTime 𝓕 R → jumpAt (fun t ω ↦ M t ω - Mp t ω) R =ᵐ[P] 0) ∧
      IsStronglyOrthogonal (fun t ω ↦ M t ω - Mp t ω) Mp 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Function.jump (Mp · ω) t = 0 ∨
        Function.jump (Mp · ω) t = Function.jump (M · ω) t :=
  hM.exists_predictableJumpPart

end Examples

