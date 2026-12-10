/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.IntegralQuadVariation

/-! # The integral for a decomposition of a semimartingale

Let `X` be a semimartingale with values in a Hilbert space `F` and `B : E →L[ℝ] F →L[ℝ] G`. A
predictable process `V` is *integrable for a decomposition of `X`* (He–Wang–Yan, 9.13; Jacod) if
`X = X_⊥ + N + A` for an adapted locally square-integrable martingale `N` with càdlàg paths and an
adapted process `A` of finite variation, such that `V` is `N`-integrable and pathwise integrable
against `dA`. The integral is then `∫ B (V, dX) = ∫ B (V, dN) + ∫ B (V, dA)`, the second integral
being a Stieltjes integral.

This is the construction step of the stochastic integral of the library, `semimartIntegral`
(`SemimartingaleIntegral/Integral.lean`), whose class `L(X)` of integrands is defined by the
convergence of the integrals of the truncations in the Émery topology. `L(X)` contains the processes
integrable for a decomposition, with the same integral, and is that class for real integrands and a
finite-dimensional `F`; for vector-valued integrands it is larger, since it depends on `B`.

The class does not depend on `B`. Against a process `A` of finite variation it asks for
`∫ ‖V‖ d|A| < ∞`, while the integrability with respect to a control process (`IsStochIntegrable`)
asks for `∫ ‖V‖² d|A| < ∞`. On the martingale part, the condition
`∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` (almost surely) refers to a fixed control process of `N`, so that it
is stable under sums.

The martingale condition only holds almost surely, since the predictable quadratic variation of `N`
is only determined up to indistinguishability. The integral does not depend on the decomposition:
both sides are limits of the integrals of the truncations `V 1_{‖V‖ ≤ n}`, which are bounded, so
that their integrals against `X` decompose (`ae_stochIntegral_eq_add_stieltjesIntegralProcess`). For
the same reason it agrees with the stochastic integral `stochIntegral` on the processes integrable
for both definitions.

## Main definitions

* `ProbabilityTheory.IsDecompositionIntegrable V X 𝓕 P`: `V` is integrable for a decomposition of
  `X`.
* `ProbabilityTheory.decompositionIntegral B V X 𝓕 P` (notation `V ●ᵈ[B; 𝓕, P] X`, and
  `V ●ᵈ[𝓕, P] X` for a real integrand `V` and `B` the scalar multiplication): the integral
  `∫ B (V, dX)`, built from `ProbabilityTheory.stochIntegral`, the integral with respect to control
  processes, and the pathwise Stieltjes integral.

## Main statements

* `ProbabilityTheory.IsSemimartingale.decompositionIntegral_indistinguishable`: for every
  decomposition `X = X_⊥ + N + A` as in the definition, `∫ B (V, dX) = ∫ B (V, dN) + ∫ B (V, dA)`.
* `ProbabilityTheory.IsSemimartingale.decompositionIntegral_eq_stochIntegral`: agreement with
  `stochIntegral`.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_bddAbove`: locally bounded
  predictable processes are integrable.
* `ProbabilityTheory.IsSemimartingale.exists_subseq_tendstoUniformlyOn_decompositionIntegral`: the
  dominated convergence theorem.
* `ProbabilityTheory.IsSemimartingale.ae_jump_decompositionIntegral`: `Δ (∫ B (V, dX)) = B (V, ΔX)`.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_add`,
  `ProbabilityTheory.IsSemimartingale.decompositionIntegral_add`,
  `ProbabilityTheory.IsDecompositionIntegrable.smul`,
  `ProbabilityTheory.IsSemimartingale.decompositionIntegral_smul`: the class of integrands is a
  vector space and the integral is linear. Two decompositions are glued along the predictable set
  `{‖V₂‖ ≤ ‖V₁‖}` (`IsSemimartingale.exists_decomposition_of_isDecompositionIntegrable`), with the
  comparison `⟨∫ 1_G dN₁ + ∫ 1_{Gᶜ} dN₂⟩ ≤ 2 (∫ 1_G d⟨N₁⟩ + ∫ 1_{Gᶜ} d⟨N₂⟩)` of
  `SemimartingaleIntegral/IntegralQuadVariation.lean`.
* `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_const`: `∫ B (1_{(⊥, ∞)} e, dX)
  = B e (X - X_⊥)`.
* `IsSquareIntegrable.ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable`:
  agreement with the isometric integral for unbounded integrands.
* `IsLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_of_ae`:
  for `V` with `∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` almost surely, `∫ B (V, dN)` is a locally
  square-integrable martingale. The localizing sequence makes the predictable increasing process
  `∫ ‖V‖² d⟨N⟩` integrable (`IsStronglyPredictable.hasLocallyIntegrableVariation`), and the
  integral stopped there is the isometric integral.
* `ProbabilityTheory.IsSemimartingale.exists_isSemimartingale_decompositionIntegral`: the integral
  of a process of `L(X)` is a semimartingale.

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IX, §3.
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714.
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
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {B : E →L[ℝ] F →L[ℝ] G} {X N A : ι → Ω → F} {V : ι → Ω → E}

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

/-- A predictable process `V` is **integrable with respect to the semimartingale `X`**
(He–Wang–Yan, 9.13) if `X = X_⊥ + N + A` up to indistinguishability, where `N` is an adapted locally
square-integrable martingale with càdlàg paths and `A` is an adapted process of finite variation,
such that almost surely `∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` on every interval `(⊥, t]`, and `V` is
integrable against `dA` along every path. The first condition makes `V` integrable against `N`
(`IsLocallySquareIntegrable.isStochIntegrable_of_ae`). -/
def IsDecompositionIntegrable (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) [IsFiniteMeasure P] [𝓕.IsRightContinuous]
    [𝓕.IsComplete P] [Approximable 𝓕 P] : Prop :=
  ∃ N A : ι → Ω → F, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧
    (∀ ω, IsCadlag (N · ω)) ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
    (∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω) ∧ IsStronglyPredictable 𝓕 V ∧
    (∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) ∧
    StieltjesIntegrable V A

omit [NormedSpace ℝ E] in
/-- A process integrable with respect to `X` is predictable. -/
lemma IsDecompositionIntegrable.isStronglyPredictable (hV : IsDecompositionIntegrable V X 𝓕 P) :
    IsStronglyPredictable 𝓕 V := by
  obtain ⟨-, -, -, -, -, -, -, -, hV_pred, -, -⟩ := hV
  exact hV_pred

open Classical in
/-- The **stochastic integral** `t ↦ ∫_{(⊥, t]} B (V_s, dX_s)` of a process `V` integrable with
respect to the semimartingale `X` (`IsDecompositionIntegrable`): `∫ B (V, dN) + ∫ B (V, dA)` for a
choice of decomposition `X = X_⊥ + N + A` as in the definition, the second integral being a
Stieltjes integral. It is `0` if `V` is not integrable. It does not depend on the decomposition, up
to indistinguishability (`IsDecompositionIntegrable.decompositionIntegral_indistinguishable`). -/
noncomputable def decompositionIntegral (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) [IsFiniteMeasure P] [𝓕.IsRightContinuous]
    [𝓕.IsComplete P] [Approximable 𝓕 P] : ι → Ω → G :=
  if h : IsDecompositionIntegrable V X 𝓕 P then
    stochIntegral B V h.choose 𝓕 P + stieltjesIntegralProcess B V h.choose_spec.choose
  else 0

/-- The stochastic integral `∫ B (V, dX)` of a process `V` integrable with respect to the
semimartingale `X`, for the filtration `𝓕` and the measure `P`: notation for
`decompositionIntegral B V X 𝓕 P`. -/
scoped notation:25 V " ●ᵈ[" B "; " 𝓕 ", " P "] " X => decompositionIntegral B V X 𝓕 P

/-- The stochastic integral `∫ V dX` of a real process `V` against a semimartingale `X`, for the
filtration `𝓕` and the measure `P`: notation for `decompositionIntegral B V X 𝓕 P` with `B` the
scalar multiplication `ContinuousLinearMap.lsmul ℝ ℝ`. -/
scoped notation:25 V " ●ᵈ[" 𝓕 ", " P "] " X =>
  decompositionIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P

omit [CompleteSpace G] in
/-- The stochastic integral vanishes at `⊥`. -/
@[simp]
lemma decompositionIntegral_bot : (V ●ᵈ[B; 𝓕, P] X) ⊥ = 0 := by
  unfold decompositionIntegral
  split_ifs <;> simp

open Classical in
/-- The control process of `N` equal to `martingaleControl` outside a measurable null set `S`, and
to `1` on `S`. -/
lemma IsLocallySquareIntegrable.isControlProcess_ite (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hN_ad : StronglyAdapted 𝓕 N) (hN_cadlag : ∀ ω, IsCadlag (N · ω)) {S : Set Ω}
    (hS0 : P S = 0) :
    IsControlProcess B N (fun t ω ↦ if ω ∈ S then 1 else martingaleControl B N P 𝓕 t ω) 𝓕 P := by
  classical
  have hS_meas (t : ι) : MeasurableSet[𝓕 t] S := Filtration.IsComplete.measurableSet_of_null hS0 t
  have hC₀ := hN.isControlProcess_martingaleControl (B := B) hN_ad hN_cadlag
  refine ⟨fun t ↦ Measurable.ite (hS_meas t) measurable_const (hC₀.adapted t),
    fun t ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun W τ hτ ↦ ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact hC₀.nonneg t ω
  · by_cases hω : ω ∈ S
    · simp only [hω, ite_true]
      exact monotone_const
    · simp only [hω, ite_false]
      exact hC₀.monotone ω
  · by_cases hω : ω ∈ S
    · simp only [hω, ite_true]
      exact fun _ ↦ continuousWithinAt_const
    · simp only [hω, ite_false]
      exact hC₀.isRightContinuous ω
  · refine (hC₀.lintegral_iSup_le W hτ).trans_eq (lintegral_congr_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with ω hω
    simp only [leftValue, hω, ite_false]

open Classical in
omit [NormedSpace ℝ E] in
/-- A predictable process `V` with `∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` on every interval `(⊥, t]`
outside a set `S` is integrable with respect to the control process equal to `martingaleControl`
outside `S` and to `1` on `S`. -/
lemma isControlIntegrable_ite {E₀ G₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup G₀] [InnerProductSpace ℝ G₀] {B₀ : E₀ →L[ℝ] F →L[ℝ] G₀}
    (hV : IsStronglyPredictable 𝓕 V) {S : Set Ω}
    (hVS : ∀ ω ∉ S, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) :
    IsControlIntegrable 𝓕 (fun t ω ↦ if ω ∈ S then 1 else martingaleControl B₀ N P 𝓕 t ω) V := by
  classical
  refine ⟨hV, fun ω t ↦ ?_⟩
  by_cases hω : ω ∈ S
  · simp only [hω, ite_true, stieltjesMeasureOfMono_const]
    simp
  simp only [hω, ite_false]
  set f : ι → ℝ := fun t ↦ predQuadVariation N P 𝓕 t ω + jumpSqSumReal N t ω
  have hf : Monotone f := (monotone_predQuadVariation ω).add (monotone_jumpSqSumReal ω)
  have hf_rc : IsRightContinuous f :=
    fun t ↦ ((isCadlag_predQuadVariation ω).isRightContinuous t).add
      (isRightContinuous_jumpSqSumReal ω t)
  have hc : (0 : ℝ) ≤ 4 * ‖B₀‖ ^ 2 := by positivity
  have h : stieltjesMeasureOfMono (martingaleControl B₀ N P 𝓕 · ω)
      = ENNReal.ofReal (4 * ‖B₀‖ ^ 2) • stieltjesMeasureOfMono f := by
    change stieltjesMeasureOfMono (fun t ↦ 1 + 4 * ‖B₀‖ ^ 2 * f t) = _
    rw [stieltjesMeasureOfMono_add monotone_const IsRightContinuous.const (hf.const_mul hc)
      (fun x ↦ (continuous_const_mul _).continuousAt.comp_continuousWithinAt (hf_rc x)),
      stieltjesMeasureOfMono_const, zero_add,
      stieltjesMeasureOfMono_const_mul_of_nonneg hf hf_rc hc]
  rw [h, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hVS ω hω t)

/-- A predictable process `V` with almost surely `∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` on every interval
`(⊥, t]` is integrable against `N`, for the control process equal to `martingaleControl` outside a
null set. -/
lemma IsLocallySquareIntegrable.isStochIntegrable_of_ae
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) :
    IsStochIntegrable B V N 𝓕 P := by
  obtain ⟨S, hS_sub, -, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hVN)
  exact ⟨_, hN.isControlProcess_ite hN_ad hN_cadlag hS0,
    isControlIntegrable_ite hV fun ω hω ↦ not_not.1 fun h ↦ hω (hS_sub h)⟩

/-- **Additivity of the stochastic integral** against a locally square-integrable martingale `N`,
for predictable processes with almost surely `∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞`. -/
lemma IsLocallySquareIntegrable.stochIntegral_add_of_ae
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) {V₁ V₂ : ι → Ω → E}
    (hV₁ : IsStronglyPredictable 𝓕 V₁)
    (hV₁N : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V₁ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞)
    (hV₂ : IsStronglyPredictable 𝓕 V₂)
    (hV₂N : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V₂ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (V₁ + V₂) N 𝓕 P t ω
      = stochIntegral B V₁ N 𝓕 P t ω + stochIntegral B V₂ N 𝓕 P t ω := by
  obtain ⟨S, hS_sub, -, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hV₁N.and hV₂N))
  have hC := hN.isControlProcess_ite (B := B) hN_ad hN_cadlag hS0
  have h_good (ω : Ω) (hω : ω ∉ S) := not_not.1 fun h ↦ hω (hS_sub h)
  exact stochIntegral_add (fun ω ↦ (hN_cadlag ω).isRightContinuous)
    (fun t ↦ (hN_ad t).mono (𝓕.le t)) hC
    (isControlIntegrable_ite hV₁ fun ω hω ↦ (h_good ω hω).1)
    (isControlIntegrable_ite hV₂ fun ω hω ↦ (h_good ω hω).2)

omit [Approximable 𝓕 P] in
/-- **Integral of a constant**: the stochastic integral of the process equal to `e` on `(⊥, ∞)` (and
to `0` at `⊥`) is `B e (X - X_⊥)`, up to indistinguishability. -/
theorem IsSemimartingale.ae_stochIntegral_const (hX : IsSemimartingale X 𝓕 P) (e : E) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (fun (s : ι) _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else e) X 𝓕 P t ω
      = B e (X t ω - X ⊥ ω) := by
  classical
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set W : ℕ → SimpleProcess E 𝓕 := fun n ↦
    (ElementaryPredictableSet.IocProd ⊥ (u n) (MeasurableSet.univ (m := 𝓕 ⊥))).indicator e
  have hW (n : ℕ) (t : ι) (ω : Ω) : W n t ω = if t ∈ Ioc ⊥ (u n) then e else 0 := by
    simp [W, Set.indicator_apply]
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess B
  have h_le (n : ℕ) (t : ι) (ω : Ω) : ‖W n t ω‖ ≤ ‖e‖ := by
    rw [hW]
    split_ifs
    · exact le_rfl
    · simp
  have h_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ W n t ω) atTop
      (𝓝 (if (t : WithTop ι) ≤ ⊥ then 0 else e)) := by
    refine tendsto_const_nhds.congr' ?_
    split_ifs with ht
    · refine Eventually.of_forall fun n ↦ ?_
      change 0 = W n t ω
      rw [hW, ite_eq_right]
      intro h
      exact absurd (WithTop.coe_le_coe.1 (ht.trans_eq WithTop.coe_bot.symm)) (not_le.2 h.1)
    · filter_upwards [hu.eventually (eventually_ge_atTop t)] with n hn
      rw [hW, ite_eq_left ⟨bot_lt_iff_ne_bot.2 fun h ↦ ht (by simp [h]), hn⟩]
  obtain ⟨-, -, φ, hφ, h⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral hX.isRightContinuous
    hX.stronglyMeasurable hC (fun n ↦ (W n).isStronglyPredictable)
    (IsControlIntegrable.const (𝓕 := 𝓕) (A := C) ‖e‖) h_le h_lim
  filter_upwards [h, ae_all_iff.2 fun n ↦ hX.stochIntegral_simpleProcess (B := B) (W (φ n))]
    with ω hω hW_eq t
  refine tendsto_nhds_unique ((hω t).tendsto_at (Set.mem_Iic.2 le_rfl)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hu.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop t)] with n hn
  rw [hW_eq n t, ElementaryPredictableSet.integral_indicator_apply]
  simp only [map_sub, ElementaryPredictableSet.IocProd, bot_le, ↓reduceIte, WithTop.coe_inj,
    stoppedProcess_of_eq_coe, mem_univ, indicator_of_mem, Finset.sum_sub_distrib,
    Finset.sum_singleton, inf_of_le_left, sub_left_inj]
  rw [min_eq_right (show t ≤ u (φ n) from hn)]

omit [NormedSpace ℝ E] in
/-- The integrability bound behind
`IsSemimartingale.exists_decomposition_of_isDecompositionIntegrable`: if
`c (∫ g² d⟨N₁⟩ + ∫ h² d⟨N₂⟩) - ⟨N⟩` is nondecreasing and `ΔN = g ΔN₁ + h ΔN₂`, a process `U`
dominated by `2 ‖V₁‖` where `g ≠ 0` and by `2 ‖V₂‖` where `h ≠ 0` inherits the integrability of `V₁`
against `N₁` and of `V₂` against `N₂`. -/
lemma ae_lintegral_ne_top_of_monotone_sub_predQuadVariation {N N₁ N₂ : ι → Ω → F}
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN₁ : IsLocallySquareIntegrable N₁ 𝓕 P)
    (hN₂ : IsLocallySquareIntegrable N₂ 𝓕 P) {g h : ι → Ω → ℝ} (hg : IsStronglyPredictable 𝓕 g)
    (hh : IsStronglyPredictable 𝓕 h) (hg_le : ∀ t ω, ‖g t ω‖ ≤ 1) (hh_le : ∀ t ω, ‖h t ω‖ ≤ 1)
    {c : ℝ} (hc : 0 ≤ c)
    (h_comp : ∀ᵐ ω ∂P, Monotone (fun t ↦ c *
      (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖g t ω‖ ^ 2)
        (predQuadVariation N₁ P 𝓕) t ω
      + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ ‖h t ω‖ ^ 2)
        (predQuadVariation N₂ P 𝓕) t ω) - predQuadVariation N P 𝓕 t ω))
    (h_jump : ∀ᵐ ω ∂P, ∀ s, Δ (N · ω) s = g s ω • Δ (N₁ · ω) s + h s ω • Δ (N₂ · ω) s)
    {U V₁ V₂ : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U)
    (hUg : ∀ s ω, ‖g s ω‖ₑ ^ 2 * ‖U s ω‖ₑ ^ 2 ≤ 4 * ‖V₁ s ω‖ₑ ^ 2)
    (hUh : ∀ s ω, ‖h s ω‖ₑ ^ 2 * ‖U s ω‖ₑ ^ 2 ≤ 4 * ‖V₂ s ω‖ₑ ^ 2)
    (hUj : ∀ s ω (a b : F), ‖U s ω‖ₑ ^ 2 * ‖g s ω • a + h s ω • b‖ₑ ^ 2
      ≤ 4 * (‖V₁ s ω‖ₑ ^ 2 * ‖a‖ₑ ^ 2) + 4 * (‖V₂ s ω‖ₑ ^ 2 * ‖b‖ₑ ^ 2))
    (hV₁N : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V₁ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N₁ P 𝓕 s ω + jumpSqSumReal N₁ s ω)) ≠ ∞)
    (hV₂N : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V₂ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N₂ P 𝓕 s ω + jumpSqSumReal N₂ s ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖U s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ := by
  have hU_meas (ω : Ω) : Measurable fun s ↦ ‖U s ω‖ₑ ^ 2 :=
    ((hU.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).eNorm.pow_const 2
  filter_upwards [h_comp, h_jump, hV₁N, hV₂N, hN.ae_jumpSqSum_ne_top, hN₁.ae_jumpSqSum_ne_top,
    hN₂.ae_jumpSqSum_ne_top] with ω h_mono h_jumpω h₁ h₂ hJ hJ₁ hJ₂ t
  -- the measures `d⟨Nᵢ⟩` and `dJᵢ` are dominated by `d(⟨Nᵢ⟩ + Jᵢ)`
  have h_split {M : ι → Ω → F} : stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)
      = stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)
        + stieltjesMeasureOfMono (jumpSqSumReal M · ω) :=
    stieltjesMeasureOfMono_add (monotone_predQuadVariation ω)
      (isCadlag_predQuadVariation ω).isRightContinuous (monotone_jumpSqSumReal ω)
      (isRightContinuous_jumpSqSumReal ω)
  rw [h_split, Measure.restrict_add, lintegral_add_measure]
  have h₁Q : ∫⁻ s in Ioc ⊥ t, ‖V₁ s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N₁ P 𝓕 · ω)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (h₁ t) ?_
    rw [h_split, Measure.restrict_add, lintegral_add_measure]
    exact le_self_add
  have h₂Q : ∫⁻ s in Ioc ⊥ t, ‖V₂ s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N₂ P 𝓕 · ω)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (h₂ t) ?_
    rw [h_split, Measure.restrict_add, lintegral_add_measure]
    exact le_self_add
  have h₁J : ∑' s : Iic t, ‖V₁ s ω‖ₑ ^ 2 * ‖Δ (N₁ · ω) s‖ₑ ^ 2 ≠ ∞ := by
    rw [← setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal hJ₁ (fun s ↦ ‖V₁ s ω‖ₑ ^ 2) t]
    refine ne_top_of_le_ne_top (h₁ t) ?_
    rw [h_split, Measure.restrict_add, lintegral_add_measure]
    exact le_add_self
  have h₂J : ∑' s : Iic t, ‖V₂ s ω‖ₑ ^ 2 * ‖Δ (N₂ · ω) s‖ₑ ^ 2 ≠ ∞ := by
    rw [← setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal hJ₂ (fun s ↦ ‖V₂ s ω‖ₑ ^ 2) t]
    refine ne_top_of_le_ne_top (h₂ t) ?_
    rw [h_split, Measure.restrict_add, lintegral_add_measure]
    exact le_add_self
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · -- the predictable quadratic variation of `N`
    set I₁ := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (fun t ω ↦ ‖g t ω‖ ^ 2) (predQuadVariation N₁ P 𝓕)
    set I₂ := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (fun t ω ↦ ‖h t ω‖ ^ 2) (predQuadVariation N₂ P 𝓕)
    obtain ⟨-, hI₁_cadlag, hI₁_eq, hI₁_nonneg, -⟩ :=
      isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) N₁ hg hg_le
    obtain ⟨-, hI₂_cadlag, hI₂_eq, hI₂_nonneg, -⟩ :=
      isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) N₂ hh hh_le
    have hI_mono {I : ι → Ω → ℝ} {M : ι → Ω → F} {V : ι → Ω → ℝ}
        (h_eq : ∀ t ω, ENNReal.ofReal (I t ω) = ∫⁻ r in Ioc ⊥ t, ‖V r ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)))
        (h_nonneg : ∀ t ω, 0 ≤ I t ω) : Monotone (I · ω) := fun a b hab ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff (h_nonneg b ω), h_eq, h_eq]
      exact lintegral_mono_set (Ioc_subset_Ioc_right hab)
    have hI₁_mono := hI_mono hI₁_eq hI₁_nonneg
    have hI₂_mono := hI_mono hI₂_eq hI₂_nonneg
    have hI_rc : IsRightContinuous (fun t ↦ I₁ t ω + I₂ t ω) :=
      (hI₁_cadlag ω).isRightContinuous.add (hI₂_cadlag ω).isRightContinuous
    have hK_rc : IsRightContinuous (fun t ↦ c * (I₁ t ω + I₂ t ω)) :=
      fun x ↦ (continuous_const_mul c).continuousAt.comp_continuousWithinAt (hI_rc x)
    have h_le_meas : stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)
        ≤ stieltjesMeasureOfMono (fun t ↦ c * (I₁ t ω + I₂ t ω)) :=
      stieltjesMeasureOfMono_le_of_monotone_sub (monotone_predQuadVariation ω)
        (isCadlag_predQuadVariation ω).isRightContinuous h_mono
        (hK_rc.sub (isCadlag_predQuadVariation ω).isRightContinuous)
    have h_meas_K : stieltjesMeasureOfMono (fun t ↦ c * (I₁ t ω + I₂ t ω))
        = ENNReal.ofReal c • (stieltjesMeasureOfMono (I₁ · ω)
          + stieltjesMeasureOfMono (I₂ · ω)) := by
      rw [stieltjesMeasureOfMono_const_mul_of_nonneg (hI₁_mono.add hI₂_mono) hI_rc hc,
        stieltjesMeasureOfMono_add hI₁_mono (hI₁_cadlag ω).isRightContinuous hI₂_mono
          (hI₂_cadlag ω).isRightContinuous]
    refine ne_top_of_le_ne_top ?_
      (lintegral_mono' (Measure.restrict_mono subset_rfl h_le_meas) le_rfl)
    rw [h_meas_K, Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_add,
      lintegral_add_measure,
      setLIntegral_stieltjesMeasureOfMono_stieltjesIntegralProcess_sq_norm N₁ hg hg_le ω
        (hU_meas ω) t,
      setLIntegral_stieltjesMeasureOfMono_stieltjesIntegralProcess_sq_norm N₂ hh hh_le ω
        (hU_meas ω) t, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) h₁Q) ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top (n := 4))]
      exact lintegral_mono fun s ↦ hUg s ω
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) h₂Q) ?_
      rw [← lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top (n := 4))]
      exact lintegral_mono fun s ↦ hUh s ω
  · -- the jumps of `N`
    rw [setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal hJ]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) h₁J,
        ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) h₂J⟩) ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun s ↦ ?_
    rw [h_jumpω s]
    exact hUj s ω _ _

omit [NormedSpace ℝ E] in
/-- **Gluing two decompositions**: for processes `V₁` and `V₂` integrable with respect to `X`, there
is a decomposition `X = X_⊥ + N + A` for which every predictable process `U` with
`‖U‖ ≤ ‖V₁‖ + ‖V₂‖` satisfies the integrability conditions of `IsDecompositionIntegrable`. It uses
the decomposition of `V₁` on the predictable set `{‖V₂‖ ≤ ‖V₁‖}` and that of `V₂` on its complement:
`N = ∫ 1_G dN₁ + ∫ 1_{Gᶜ} dN₂` and `A = ∫ 1_G dA₁ + ∫ 1_{Gᶜ} dA₂`. -/
theorem IsSemimartingale.exists_decomposition_of_isDecompositionIntegrable
    (hX : IsSemimartingale X 𝓕 P) {V₁ V₂ : ι → Ω → E} (hV₁ : IsDecompositionIntegrable V₁ X 𝓕 P)
    (hV₂ : IsDecompositionIntegrable V₂ X 𝓕 P) :
    ∃ N A : ι → Ω → F, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧
      (∀ ω, IsCadlag (N · ω)) ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
      (∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω) ∧
      ∀ U : ι → Ω → E, IsStronglyPredictable 𝓕 U →
        (∀ t ω, ‖U t ω‖ ≤ ‖V₁ t ω‖ + ‖V₂ t ω‖) →
        (∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖U s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
          (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) ∧
        StieltjesIntegrable U A := by
  classical
  obtain ⟨N₁, A₁, hN₁, hN₁_ad, hN₁_cadlag, hA₁_ad, hA₁, hXNA₁, hV₁_pred, hV₁N, hV₁A⟩ := hV₁
  obtain ⟨N₂, A₂, hN₂, hN₂_ad, hN₂_cadlag, hA₂_ad, hA₂, hXNA₂, hV₂_pred, hV₂N, hV₂A⟩ := hV₂
  set L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  -- the indicators of `G = {‖V₂‖ ≤ ‖V₁‖}` and of its complement, on `(⊥, ∞)`
  set g : ι → Ω → ℝ := fun t ω ↦
    if (t : WithTop ι) ≤ ⊥ then 0 else if ‖V₂ t ω‖ ≤ ‖V₁ t ω‖ then 1 else 0
  set h : ι → Ω → ℝ := fun t ω ↦
    if (t : WithTop ι) ≤ ⊥ then 0 else if ‖V₂ t ω‖ ≤ ‖V₁ t ω‖ then 0 else 1
  have h_bot : MeasurableSet[𝓕.predictable] {p : ι × Ω | (p.1 : WithTop ι) ≤ ⊥} :=
    (isStoppingTime_const' 𝓕 ⊥).measurableSet_predictable_setOf_le
  have h_G : MeasurableSet[𝓕.predictable] {p : ι × Ω | ‖V₂ p.1 p.2‖ ≤ ‖V₁ p.1 p.2‖} :=
    measurableSet_le hV₂_pred.norm.measurable hV₁_pred.norm.measurable
  have hg : IsStronglyPredictable 𝓕 g := StronglyMeasurable.ite h_bot stronglyMeasurable_const
    (StronglyMeasurable.ite h_G stronglyMeasurable_const stronglyMeasurable_const)
  have hh : IsStronglyPredictable 𝓕 h := StronglyMeasurable.ite h_bot stronglyMeasurable_const
    (StronglyMeasurable.ite h_G stronglyMeasurable_const stronglyMeasurable_const)
  have hg_le (t : ι) (ω : Ω) : ‖g t ω‖ ≤ 1 := by
    simp only [g]
    split_ifs <;> simp
  have hh_le (t : ι) (ω : Ω) : ‖h t ω‖ ≤ 1 := by
    simp only [h]
    split_ifs <;> simp
  have hg_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖g s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hg_le s ω⟩
  have hh_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖h s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hh_le s ω⟩
  have hgh : g + h = fun (s : ι) (_ : Ω) ↦ if (s : WithTop ι) ≤ ⊥ then (0 : ℝ) else 1 := by
    ext t ω
    simp only [Pi.add_apply, g, h]
    split_ifs <;> simp
  -- the new martingale part `N = ∫ g dN₁ + ∫ h dN₂`
  obtain ⟨Y₁, hY₁, hY₁_ad, hY₁_cadlag, -, hY₁_eq⟩ :=
    hN₁.exists_isLocallySquareIntegrable_stochIntegral (B := L) hN₁_ad hN₁_cadlag hg hg_le
  obtain ⟨Y₂, hY₂, hY₂_ad, hY₂_cadlag, -, hY₂_eq⟩ :=
    hN₂.exists_isLocallySquareIntegrable_stochIntegral (B := L) hN₂_ad hN₂_cadlag hh hh_le
  set N := Y₁ + Y₂
  -- the new finite variation part `A = ∫ g dA₁ + ∫ h dA₂`
  have hgA₁ : StieltjesIntegrable g A₁ :=
    hg.isStronglyProgressive.stieltjesIntegrable hA₁ fun ω t ↦ ⟨1, fun s _ ↦ hg_le s ω⟩
  have hhA₂ : StieltjesIntegrable h A₂ :=
    hh.isStronglyProgressive.stieltjesIntegrable hA₂ fun ω t ↦ ⟨1, fun s _ ↦ hh_le s ω⟩
  set S₁ := stieltjesIntegralProcess L g A₁
  set S₂ := stieltjesIntegralProcess L h A₂
  have hS₁ : HasFiniteVariation S₁ := hasFiniteVariation_stieltjesIntegralProcess hA₁ hgA₁
  have hS₂ : HasFiniteVariation S₂ := hasFiniteVariation_stieltjesIntegralProcess hA₂ hhA₂
  set A := S₁ + S₂
  have hA_ad : StronglyAdapted 𝓕 A :=
    (stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA₁_ad hA₁ hg hgA₁).add
      (stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA₂_ad hA₂ hh hhA₂)
  -- the decomposition `X = X_⊥ + N + A`
  have hXNA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω := by
    filter_upwards [ae_stochIntegral_eq_add_stieltjesIntegralProcess (B := L) hX.stronglyAdapted
        hX.isRightContinuous hN₁ hN₁_ad hN₁_cadlag hA₁_ad hA₁ hXNA₁ hg hg_le,
      ae_stochIntegral_eq_add_stieltjesIntegralProcess (B := L) hX.stronglyAdapted
        hX.isRightContinuous hN₂ hN₂_ad hN₂_cadlag hA₂_ad hA₂ hXNA₂ hh hh_le,
      hX.stochIntegral_add (B := L) hg hg_bdd hh hh_bdd, hX.ae_stochIntegral_const (B := L) 1,
      hY₁_eq, hY₂_eq] with ω h₁ h₂ h₃ h₄ h₅ h₆ t
    have h₇ := h₄ t
    rw [← hgh, h₃ t, h₁ t, h₂ t, ← h₅ t, ← h₆ t] at h₇
    simp only [L, ContinuousLinearMap.lsmul_apply, one_smul] at h₇
    simp only [N, A, Pi.add_apply]
    calc X t ω = X ⊥ ω + (X t ω - X ⊥ ω) := by abel
      _ = _ := by rw [← h₇]; abel
  -- the jumps of `N`
  have hN₁s : IsSemimartingale N₁ 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN₁.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN₁_ad
      hN₁_cadlag
  have hN₂s : IsSemimartingale N₂ 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN₂.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN₂_ad
      hN₂_cadlag
  have hN : IsLocallySquareIntegrable N 𝓕 P := hY₁.add hY₂
  have hN_cadlag (ω : Ω) : IsCadlag (N · ω) := (hY₁_cadlag ω).add (hY₂_cadlag ω)
  have h_jump : ∀ᵐ ω ∂P, ∀ s, Δ (N · ω) s = g s ω • Δ (N₁ · ω) s + h s ω • Δ (N₂ · ω) s := by
    filter_upwards [hY₁_eq, hY₂_eq, hN₁s.ae_jump_stochIntegral (B := L)
        (hN₁s.isStochIntegrable_of_bddAbove hg hg_bdd),
      hN₂s.ae_jump_stochIntegral (B := L) (hN₂s.isStochIntegrable_of_bddAbove hh hh_bdd)]
      with ω h₁ h₂ h₃ h₄ s
    have e₁ : (Y₁ · ω) = (stochIntegral L g N₁ 𝓕 P · ω) := funext h₁
    have e₂ : (Y₂ · ω) = (stochIntegral L h N₂ 𝓕 P · ω) := funext h₂
    change Δ ((Y₁ · ω) + (Y₂ · ω)) s = _
    rw [jump_add ((hY₁_cadlag ω).tendsto_nhdsLT s) ((hY₂_cadlag ω).tendsto_nhdsLT s), e₁, e₂,
      h₃ s, h₄ s]
    rfl
  -- the predictable quadratic variation of `N`
  have h_comp := IsLocallySquareIntegrable.ae_monotone_sub_predQuadVariation_add (B := L) hN₁
    hN₁_ad hN₁_cadlag hN₂ hN₂_ad hN₂_cadlag hg hh hg_le hh_le hN hN_cadlag (by
      filter_upwards [hY₁_eq, hY₂_eq] with ω h₁ h₂ t
      simp only [N, Pi.add_apply, h₁ t, h₂ t])
  refine ⟨N, A, hN, hY₁_ad.add hY₂_ad, hN_cadlag, hA_ad, hS₁.add hS₂, hXNA,
    fun U hU hU_le ↦ ⟨?_, ?_⟩⟩
  · -- the bounds on `U` on `G` and on its complement
    have key {x y : E} (hxy : ‖x‖ ≤ 2 * ‖y‖) : ‖x‖ₑ ^ 2 ≤ 4 * ‖y‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg x, norm_nonneg y])
    have hU₁ (s : ι) (ω : Ω) (hs : ‖V₂ s ω‖ ≤ ‖V₁ s ω‖) : ‖U s ω‖ₑ ^ 2 ≤ 4 * ‖V₁ s ω‖ₑ ^ 2 :=
      key (by linarith [hU_le s ω])
    have hU₂ (s : ι) (ω : Ω) (hs : ¬ ‖V₂ s ω‖ ≤ ‖V₁ s ω‖) :
        ‖U s ω‖ₑ ^ 2 ≤ 4 * ‖V₂ s ω‖ₑ ^ 2 :=
      key (by linarith [hU_le s ω, (not_le.1 hs).le])
    have hUg (s : ι) (ω : Ω) : ‖g s ω‖ₑ ^ 2 * ‖U s ω‖ₑ ^ 2 ≤ 4 * ‖V₁ s ω‖ₑ ^ 2 := by
      simp only [g]
      split_ifs with h₁ h₂
      · simp
      · simpa using hU₁ s ω h₂
      · simp
    have hUh (s : ι) (ω : Ω) : ‖h s ω‖ₑ ^ 2 * ‖U s ω‖ₑ ^ 2 ≤ 4 * ‖V₂ s ω‖ₑ ^ 2 := by
      simp only [h]
      split_ifs with h₁ h₂
      · simp
      · simp
      · simpa using hU₂ s ω h₂
    have hUj (s : ι) (ω : Ω) (a b : F) : ‖U s ω‖ₑ ^ 2 * ‖g s ω • a + h s ω • b‖ₑ ^ 2
        ≤ 4 * (‖V₁ s ω‖ₑ ^ 2 * ‖a‖ₑ ^ 2) + 4 * (‖V₂ s ω‖ₑ ^ 2 * ‖b‖ₑ ^ 2) := by
      simp only [g, h]
      split_ifs with h₁ h₂
      · simp
      · simp only [one_smul, zero_smul, add_zero]
        calc ‖U s ω‖ₑ ^ 2 * ‖a‖ₑ ^ 2 ≤ 4 * ‖V₁ s ω‖ₑ ^ 2 * ‖a‖ₑ ^ 2 := by
              gcongr
              exact hU₁ s ω h₂
          _ ≤ _ := by rw [mul_assoc]; exact le_self_add
      · simp only [one_smul, zero_smul, zero_add]
        calc ‖U s ω‖ₑ ^ 2 * ‖b‖ₑ ^ 2 ≤ 4 * ‖V₂ s ω‖ₑ ^ 2 * ‖b‖ₑ ^ 2 := by
              gcongr
              exact hU₂ s ω h₂
          _ ≤ _ := by rw [mul_assoc]; exact le_add_self
    exact ae_lintegral_ne_top_of_monotone_sub_predQuadVariation hN hN₁ hN₂ hg hh hg_le hh_le
      (by positivity) h_comp h_jump hU hUg hUh hUj hV₁N hV₂N
  · -- integrability against `dA`
    have hUg_real (x : ι) (ω : Ω) : ‖‖U x ω‖ * ‖g x ω‖‖ ≤ 2 * ‖V₁ x ω‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [g]
      split_ifs with h₁ h₂
      · simp
      · simpa using (by linarith [hU_le x ω] : ‖U x ω‖ ≤ 2 * ‖V₁ x ω‖)
      · simp
    have hUh_real (x : ι) (ω : Ω) : ‖‖U x ω‖ * ‖h x ω‖‖ ≤ 2 * ‖V₂ x ω‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [h]
      split_ifs with h₁ h₂
      · simp
      · simp
      · simpa using (by linarith [hU_le x ω, (not_le.1 h₂).le] : ‖U x ω‖ ≤ 2 * ‖V₂ x ω‖)
    have hUS₁ : StieltjesIntegrable U S₁ := StieltjesIntegrable.stieltjesIntegralProcess hA₁ hgA₁
      (fun ω t ↦ hU.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA₁ ω t)
      fun ω t ↦ ((show Integrable (V₁ · ω) (stieltjesMeasureIic (A₁ · ω) t).variation from
        hV₁A ω t).norm.const_mul 2).mono'
        ((hU.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA₁ ω t).norm.mul
          (hg.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA₁ ω t).norm)
        (ae_of_all _ fun x ↦ hUg_real x ω)
    have hUS₂ : StieltjesIntegrable U S₂ := StieltjesIntegrable.stieltjesIntegralProcess hA₂ hhA₂
      (fun ω t ↦ hU.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA₂ ω t)
      fun ω t ↦ ((show Integrable (V₂ · ω) (stieltjesMeasureIic (A₂ · ω) t).variation from
        hV₂A ω t).norm.const_mul 2).mono'
        ((hU.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA₂ ω t).norm.mul
          (hh.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA₂ ω t).norm)
        (ae_of_all _ fun x ↦ hUh_real x ω)
    intro ω t
    change (stieltjesMeasureIic ((S₁ · ω) + (S₂ · ω)) t).Integrable (U · ω)
    rw [stieltjesMeasureIic_add (hS₁.locallyBoundedVariationOn ω) (hS₁.isRightContinuous ω)
      (hS₂.locallyBoundedVariationOn ω) (hS₂.isRightContinuous ω)]
    exact (hUS₁ ω t).add_vectorMeasure (hUS₂ ω t)

/-- A process dominated by `‖W‖` inherits the integrability of `‖W‖²` against `d(⟨N⟩ + Σ ‖ΔN‖²)`. -/
lemma ae_lintegral_ne_top_of_norm_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {U : ι → Ω → E₁} {W : ι → Ω → E₂}
    (hW : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖W s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞)
    (h_le : ∀ t ω, ‖U t ω‖ ≤ ‖W t ω‖) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖U s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ :=
  hW.mono fun ω hω t ↦ ne_top_of_le_ne_top (hω t) (lintegral_mono fun s ↦ by
    rw [← ofReal_norm, ← ofReal_norm]
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (h_le s ω)) 2)

/-- **Approximation by bounded integrands**: let `X = X_⊥ + N + A` be a decomposition as in
`IsDecompositionIntegrable`, with `V` integrable against `N` and `A`. For bounded predictable
processes `V' n` with `‖V' n‖ ≤ ‖V‖` converging pointwise to `V`, a subsequence of the integrals
`∫ B (V' n, dX)` converges almost surely, uniformly on every `Iic T`, to
`∫ B (V, dN) + ∫ B (V, dA)`. -/
theorem IsSemimartingale.exists_subseq_tendstoUniformlyOn_stochIntegral_add
    (hX : IsSemimartingale X 𝓕 P) (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hN_ad : StronglyAdapted 𝓕 N) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hA_ad : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hXNA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω) (hVN : IsStochIntegrable B V N 𝓕 P)
    (hVA : StieltjesIntegrable V A) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) (hV'_bdd : ∀ n, ∃ C, ∀ t ω, ‖V' n t ω‖ ≤ C)
    (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ ‖V t ω‖)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ι,
      TendstoUniformlyOn (fun n t ↦ stochIntegral B (V' (φ n)) X 𝓕 P t ω)
        (fun t ↦ stochIntegral B V N 𝓕 P t ω + stieltjesIntegralProcess B V A t ω) atTop
        (Iic T) := by
  obtain ⟨C, hC, hV_int⟩ := hVN
  have hN_rc (ω : Ω) : IsRightContinuous (N · ω) := (hN_cadlag ω).isRightContinuous
  have hN_meas (t : ι) : StronglyMeasurable (N t) := (hN_ad t).mono (𝓕.le t)
  -- the norm of `V` dominates the integrands
  have hΦ : IsControlIntegrable 𝓕 C (fun t ω ↦ ‖V t ω‖) := hV_int.norm
  obtain ⟨-, -, φ, hφ, h_N⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral hN_rc hN_meas hC
    hV' hΦ h_le h_lim
  -- the integrals of the bounded processes `V' n` decompose
  have h_dec (n : ℕ) := ae_stochIntegral_eq_add_stieltjesIntegralProcess (B := B)
    hX.stronglyAdapted hX.isRightContinuous hN hN_ad hN_cadlag hA_ad hA hXNA (hV' n)
    (hV'_bdd n).choose_spec
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h_N, ae_all_iff.2 fun n ↦ h_dec (φ n)] with ω hω_N hω_dec T
  -- the Stieltjes integrals converge by dominated convergence
  have h_A : TendstoUniformlyOn (fun n t ↦ stieltjesIntegralProcess B (V' (φ n)) A t ω)
      (stieltjesIntegralProcess B V A · ω) atTop (Iic T) :=
    tendstoUniformlyOn_stieltjesIntegralProcess_of_dominated_convergence hA ω T
      (fun x ↦ ‖V x ω‖)
      (fun n ↦ (hV' (φ n)).isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω T)
      (show Integrable (V · ω) (stieltjesMeasureIic (A · ω) T).variation from hVA ω T).norm
      (fun n ↦ ae_of_all _ fun x ↦ h_le (φ n) x ω)
      (ae_of_all _ fun x ↦ (h_lim x ω).comp hφ.tendsto_atTop)
  refine ((hω_N T).add h_A).congr ?_
  exact Eventually.of_forall fun n t _ ↦ (hω_dec n t).symm

/-- The truncation `V 1_{‖V‖ ≤ n}` of a process `V`. -/
private noncomputable def truncation (V : ι → Ω → E) (n : ℕ) : ι → Ω → E :=
  fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [NormedSpace ℝ E] [CompleteSpace F]
  [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
private lemma norm_truncation_le (V : ι → Ω → E) (n : ℕ) (t : ι) (ω : Ω) :
    ‖truncation V n t ω‖ ≤ ‖V t ω‖ := by
  unfold truncation
  split_ifs
  · exact le_rfl
  · simp

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [NormedSpace ℝ E] [CompleteSpace F]
  [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
private lemma norm_truncation_le_nat (V : ι → Ω → E) (n : ℕ) (t : ι) (ω : Ω) :
    ‖truncation V n t ω‖ ≤ n := by
  unfold truncation
  split_ifs with h
  · exact h
  · simp

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [NormedSpace ℝ E] [CompleteSpace F]
  [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
private lemma tendsto_truncation (V : ι → Ω → E) (t : ι) (ω : Ω) :
    Tendsto (fun n ↦ truncation V n t ω) atTop (𝓝 (V t ω)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖V t ω‖⌉₊] with n hn
  unfold truncation
  rw [ite_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedSpace ℝ E] [CompleteSpace F] [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [Approximable 𝓕 P] in
private lemma isStronglyPredictable_truncation (hV : IsStronglyPredictable 𝓕 V) (n : ℕ) :
    IsStronglyPredictable 𝓕 (truncation V n) := by
  have h := hV.indicator (measurableSet_le hV.norm.measurable (measurable_const (a := (n : ℝ))))
  have h_eq : uncurry (truncation V n) = {a | ‖uncurry V a‖ ≤ n}.indicator (uncurry V) := by
    ext ⟨t, ω⟩
    simp only [truncation, Set.indicator_apply, Set.mem_ofPred_eq, uncurry_apply_pair]
    by_cases h : ‖V t ω‖ ≤ n <;> simp [h]
  rw [IsStronglyPredictable, h_eq]
  exact h

/-- **The integral does not depend on the decomposition**: for every decomposition `X = X_⊥ + N + A`
as in `IsDecompositionIntegrable`, `∫ B (V, dX) = ∫ B (V, dN) + ∫ B (V, dA)`, up to
indistinguishability. -/
theorem IsSemimartingale.decompositionIntegral_indistinguishable (hX : IsSemimartingale X 𝓕 P)
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hA_ad : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hXNA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω) (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞)
    (hVA : StieltjesIntegrable V A) :
    ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] X) t ω
      = stochIntegral B V N 𝓕 P t ω + stieltjesIntegralProcess B V A t ω := by
  have h : IsDecompositionIntegrable V X 𝓕 P :=
    ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV, hVN, hVA⟩
  obtain ⟨hN₁, hN₁_ad, hN₁_cadlag, hA₁_ad, hA₁, hXNA₁, -, hVN₁, hVA₁⟩ := h.choose_spec.choose_spec
  set V' := truncation V
  obtain ⟨φ₁, hφ₁, h₁⟩ := hX.exists_subseq_tendstoUniformlyOn_stochIntegral_add hN₁ hN₁_ad
    hN₁_cadlag hA₁_ad hA₁ hXNA₁
    (hN₁.isStochIntegrable_of_ae (B := B) hN₁_ad hN₁_cadlag hV hVN₁) hVA₁
    (fun n ↦ isStronglyPredictable_truncation hV n)
    (fun n ↦ ⟨n, norm_truncation_le_nat V n⟩) (norm_truncation_le V) (tendsto_truncation V)
  obtain ⟨φ₂, hφ₂, h₂⟩ := hX.exists_subseq_tendstoUniformlyOn_stochIntegral_add hN hN_ad
    hN_cadlag hA_ad hA hXNA
    (hN.isStochIntegrable_of_ae (B := B) hN_ad hN_cadlag hV hVN) hVA
    (fun n ↦ isStronglyPredictable_truncation hV (φ₁ n))
    (fun n ↦ ⟨φ₁ n, norm_truncation_le_nat V (φ₁ n)⟩) (fun n ↦ norm_truncation_le V (φ₁ n))
    (fun t ω ↦ (tendsto_truncation V t ω).comp hφ₁.tendsto_atTop)
  filter_upwards [h₁, h₂] with ω h₁ h₂ t
  rw [decompositionIntegral, dite_eq_left h, Pi.add_apply, Pi.add_apply]
  exact tendsto_nhds_unique (((h₁ t).tendsto_at (Set.mem_Iic.2 le_rfl)).comp hφ₂.tendsto_atTop)
    ((h₂ t).tendsto_at (Set.mem_Iic.2 le_rfl))

/-- **Agreement with the stochastic integral defined by control processes**: for a process `V` which
is both `X`-integrable (`IsStochIntegrable`) and integrable for a decomposition, the two integrals
are indistinguishable. -/
theorem IsSemimartingale.decompositionIntegral_eq_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hVs : IsDecompositionIntegrable V X 𝓕 P) (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] X) t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hVs
  obtain ⟨φ, hφ, h₁⟩ := hX.exists_subseq_tendstoUniformlyOn_stochIntegral_add hN hN_ad hN_cadlag
    hA_ad hA hXNA (hN.isStochIntegrable_of_ae (B := B) hN_ad hN_cadlag hV_pred hVN) hVA
    (fun n ↦ isStronglyPredictable_truncation hV_pred n)
    (fun n ↦ ⟨n, norm_truncation_le_nat V n⟩) (norm_truncation_le V) (tendsto_truncation V)
  obtain ⟨C, hC, hVC⟩ := hV
  have hΦ : IsControlIntegrable 𝓕 C (fun t ω ↦ ‖V t ω‖) := hVC.norm
  obtain ⟨-, -, φ₂, hφ₂, h₂⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral
    hX.isRightContinuous hX.stronglyMeasurable hC
    (fun n ↦ isStronglyPredictable_truncation hV_pred (φ n)) hΦ
    (fun n ↦ norm_truncation_le V (φ n))
    (fun t ω ↦ (tendsto_truncation V t ω).comp hφ.tendsto_atTop)
  filter_upwards [h₁, h₂, hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag
      hA_ad
    hA hXNA hV_pred hVN hVA] with ω h₁ h₂ h₃ t
  rw [h₃ t]
  exact tendsto_nhds_unique (((h₁ t).tendsto_at (Set.mem_Iic.2 le_rfl)).comp hφ₂.tendsto_atTop)
    ((h₂ t).tendsto_at (Set.mem_Iic.2 le_rfl))

omit [NormedSpace ℝ E] in
/-- **Locally bounded predictable processes are integrable** for a decomposition. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_bddAbove (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    IsDecompositionIntegrable V X 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA⟩ := hX.exists_decomposition
  refine ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV,
    ae_of_all _ fun ω t ↦ (IsControlIntegrable.of_bddAbove (A := fun t ω ↦
      predQuadVariation N P 𝓕 t ω + jumpSqSumReal N t ω) hV h_bdd).lintegral_ne_top ω t,
    hV.isStronglyProgressive.stieltjesIntegrable hA fun ω t ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_bdd ω t
  exact ⟨C, fun s hs ↦ hC ⟨s, hs, rfl⟩⟩

/-- For a locally bounded predictable process, the decomposition integral is the stochastic
integral. -/
theorem IsSemimartingale.decompositionIntegral_eq_stochIntegral_of_bddAbove
    (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, (V ●ᵈ[B; 𝓕, P] X) t ω = stochIntegral B V X 𝓕 P t ω :=
  hX.decompositionIntegral_eq_stochIntegral (hX.isDecompositionIntegrable_of_bddAbove hV h_bdd)
    (hX.isStochIntegrable_of_bddAbove hV h_bdd)

/-- **Dominated convergence theorem** for the decomposition integral: if predictable processes
`V' n` converge pointwise to `V` and are dominated by `‖W‖` for an integrable process `W`, then `V`
and the `V' n` are integrable, and a subsequence of the integrals `∫ B (V' n, dX)` converges to
`∫ B (V, dX)` almost surely, uniformly on every `Iic T`. -/
theorem IsSemimartingale.exists_subseq_tendstoUniformlyOn_decompositionIntegral
    (hX : IsSemimartingale X 𝓕 P) {W : ι → Ω → E} (hW : IsDecompositionIntegrable W X 𝓕 P)
    {V' : ℕ → ι → Ω → E} (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n))
    (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ ‖W t ω‖)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    IsDecompositionIntegrable V X 𝓕 P ∧ (∀ n, IsDecompositionIntegrable (V' n) X 𝓕 P) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ι,
        TendstoUniformlyOn (fun n t ↦ ((V' (φ n)) ●ᵈ[B; 𝓕, P] X) t ω)
          ((V ●ᵈ[B; 𝓕, P] X) · ω) atTop (Iic T) := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hW_pred, hWN, hWA⟩ := hW
  have hN_rc (ω : Ω) : IsRightContinuous (N · ω) := (hN_cadlag ω).isRightContinuous
  have hN_meas (t : ι) : StronglyMeasurable (N t) := (hN_ad t).mono (𝓕.le t)
  obtain ⟨C, hC, hWC⟩ := hN.isStochIntegrable_of_ae (B := B) hN_ad hN_cadlag hW_pred hWN
  have hΦ : IsControlIntegrable 𝓕 C (fun t ω ↦ ‖W t ω‖) := hWC.norm
  obtain ⟨hVC, hV'C, φ, hφ, h_N⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral hN_rc hN_meas
    hC hV' hΦ h_le h_lim
  have hV_pred : IsStronglyPredictable 𝓕 V := hVC.isStronglyPredictable
  have h_le_lim (t : ι) (ω : Ω) : ‖V t ω‖ ≤ ‖W t ω‖ :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp (h_lim t ω)) fun n ↦ h_le n t ω
  have hVN := ae_lintegral_ne_top_of_norm_le hWN h_le_lim
  have hV'N (n : ℕ) := ae_lintegral_ne_top_of_norm_le hWN (h_le n)
  -- integrability against `dA`, by domination
  have h_int {U : ι → Ω → E} (hU : IsStronglyPredictable 𝓕 U)
      (hUW : ∀ t ω, ‖U t ω‖ ≤ ‖W t ω‖) : StieltjesIntegrable U A := fun ω t ↦
    (show Integrable (W · ω) (stieltjesMeasureIic (A · ω) t).variation from hWA ω t).norm.mono'
      (hU.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω t)
      (ae_of_all _ fun x ↦ hUW x ω)
  have hVA := h_int hV_pred h_le_lim
  have hV'A (n : ℕ) := h_int (hV' n) (h_le n)
  have hVs : IsDecompositionIntegrable V X 𝓕 P :=
    ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩
  refine ⟨hVs, fun n ↦ ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV' n, hV'N n, hV'A n⟩,
    φ, hφ, ?_⟩
  filter_upwards [h_N, hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad
      hA
      hXNA hV_pred hVN hVA,
    ae_all_iff.2 fun n ↦ hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag
        hA_ad hA
      hXNA (hV' (φ n)) (hV'N (φ n)) (hV'A (φ n))] with ω hω_N hω_V hω_V' T
  have h_A : TendstoUniformlyOn (fun n t ↦ stieltjesIntegralProcess B (V' (φ n)) A t ω)
      (stieltjesIntegralProcess B V A · ω) atTop (Iic T) :=
    tendstoUniformlyOn_stieltjesIntegralProcess_of_dominated_convergence hA ω T
      (fun x ↦ ‖W x ω‖)
      (fun n ↦ (hV' (φ n)).isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω T)
      (show Integrable (W · ω) (stieltjesMeasureIic (A · ω) T).variation from hWA ω T).norm
      (fun n ↦ ae_of_all _ fun x ↦ h_le (φ n) x ω)
      (ae_of_all _ fun x ↦ (h_lim x ω).comp hφ.tendsto_atTop)
  refine (((hω_N T).add h_A).congr ?_).congr_right ?_
  · exact Eventually.of_forall fun n t _ ↦ (hω_V' n t).symm
  · exact fun t _ ↦ (hω_V t).symm

omit [NormedSpace ℝ E] in
/-- **The class of integrands is stable under addition**: if `V₁` and `V₂` are
integrable with respect to `X`, so is `V₁ + V₂`. -/
theorem IsSemimartingale.isDecompositionIntegrable_add (hX : IsSemimartingale X 𝓕 P)
    {V₁ V₂ : ι → Ω → E} (hV₁ : IsDecompositionIntegrable V₁ X 𝓕 P)
    (hV₂ : IsDecompositionIntegrable V₂ X 𝓕 P) :
    IsDecompositionIntegrable (V₁ + V₂) X 𝓕 P := by
  obtain ⟨-, -, -, -, -, -, -, -, hV₁_pred, -, -⟩ := id hV₁
  obtain ⟨-, -, -, -, -, -, -, -, hV₂_pred, -, -⟩ := id hV₂
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, h⟩ :=
    hX.exists_decomposition_of_isDecompositionIntegrable hV₁ hV₂
  obtain ⟨hN', hA'⟩ := h (V₁ + V₂) (hV₁_pred.add hV₂_pred) fun t ω ↦ norm_add_le _ _
  exact ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV₁_pred.add hV₂_pred, hN', hA'⟩

/-- **Additivity of the integral**: for integrable processes `V₁` and `V₂`,
`∫ B (V₁ + V₂, dX) = ∫ B (V₁, dX) + ∫ B (V₂, dX)`, up to indistinguishability. -/
theorem IsSemimartingale.decompositionIntegral_add (hX : IsSemimartingale X 𝓕 P)
    {V₁ V₂ : ι → Ω → E} (hV₁ : IsDecompositionIntegrable V₁ X 𝓕 P)
    (hV₂ : IsDecompositionIntegrable V₂ X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, ((V₁ + V₂) ●ᵈ[B; 𝓕, P] X) t ω
      = (V₁ ●ᵈ[B; 𝓕, P] X) t ω + (V₂ ●ᵈ[B; 𝓕, P] X) t ω := by
  obtain ⟨-, -, -, -, -, -, -, -, hV₁_pred, -, -⟩ := id hV₁
  obtain ⟨-, -, -, -, -, -, -, -, hV₂_pred, -, -⟩ := id hV₂
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, h⟩ :=
    hX.exists_decomposition_of_isDecompositionIntegrable hV₁ hV₂
  obtain ⟨h₁N, h₁A⟩ := h V₁ hV₁_pred fun t ω ↦ le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨h₂N, h₂A⟩ := h V₂ hV₂_pred fun t ω ↦ le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨hN', hA'⟩ := h (V₁ + V₂) (hV₁_pred.add hV₂_pred) fun t ω ↦ norm_add_le _ _
  filter_upwards [hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA
      hXNA
      (hV₁_pred.add hV₂_pred) hN' hA',
    hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA hV₁_pred
      h₁N h₁A,
    hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA hV₂_pred
      h₂N h₂A,
    hN.stochIntegral_add_of_ae (B := B) hN_ad hN_cadlag hV₁_pred h₁N hV₂_pred h₂N]
    with ω e e₁ e₂ e_add t
  rw [e t, e₁ t, e₂ t, e_add t, stieltjesIntegralProcess_add_left h₁A h₂A]
  simp only [Pi.add_apply]
  abel

/-- **The class of integrands is stable under scalar multiplication**. -/
theorem IsDecompositionIntegrable.smul (hV : IsDecompositionIntegrable V X 𝓕 P) (c : ℝ) :
    IsDecompositionIntegrable (c • V) X 𝓕 P := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  refine ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred.const_smul c,
    hVN.mono fun ω h t ↦ ?_, hVA.smul c⟩
  simp_rw [Pi.smul_apply, eNorm_smul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_ne_top (by finiteness) (h t)

/-- **Homogeneity of the integral**: `∫ B (c V, dX) = c ∫ B (V, dX)`, up to indistinguishability. -/
theorem IsSemimartingale.decompositionIntegral_smul (hX : IsSemimartingale X 𝓕 P)
    (hV : IsDecompositionIntegrable V X 𝓕 P) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, ((c • V) ●ᵈ[B; 𝓕, P] X) t ω = c • (V ●ᵈ[B; 𝓕, P] X) t ω := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  have hcVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖(c • V) s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞ :=
    hVN.mono fun ω h t ↦ by
      simp_rw [Pi.smul_apply, eNorm_smul, mul_pow]
      rw [lintegral_const_mul' _ _ (by finiteness)]
      exact ENNReal.mul_ne_top (by finiteness) (h t)
  have hcVA : StieltjesIntegrable (c • V) A := hVA.smul c
  obtain ⟨C, hC, hVC⟩ := hN.isStochIntegrable_of_ae (B := B) hN_ad hN_cadlag hV_pred hVN
  filter_upwards [hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA
      hXNA
      (hV_pred.const_smul c) hcVN hcVA,
    hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA hXNA hV_pred
      hVN hVA,
    ProbabilityTheory.stochIntegral_smul (fun ω ↦ (hN_cadlag ω).isRightContinuous)
      (fun t ↦ (hN_ad t).mono (𝓕.le t)) hC hVC c] with ω e₁ e₂ e_smul t
  rw [e₁ t, e₂ t, e_smul t, stieltjesIntegralProcess_smul_left]
  simp only [Pi.smul_apply, smul_add]

/-- **Jumps of the integral**: almost surely, for all `t`,
`Δ (∫ B (V, dX))_t = B (V_t, ΔX_t)`. -/
theorem IsSemimartingale.ae_jump_decompositionIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsDecompositionIntegrable V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, Δ ((V ●ᵈ[B; 𝓕, P] X) · ω) t = B (V t ω) (Δ (X · ω) t) := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  have hVN' := hN.isStochIntegrable_of_ae (B := B) hN_ad hN_cadlag hV_pred hVN
  filter_upwards [hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag hA_ad hA
      hXNA
      hV_pred hVN hVA,
    hNs.ae_jump_stochIntegral hVN', hNs.ae_isCadlag_stochIntegral hVN', hXNA]
    with ω h_eq h_jump h_cadlag hω_X t
  have h₁ : (decompositionIntegral B V X 𝓕 P · ω)
      = (stochIntegral B V N 𝓕 P · ω) + (stieltjesIntegralProcess B V A · ω) := funext h_eq
  have h₂ : (X · ω) = ((fun _ ↦ X ⊥ ω) + (N · ω)) + (A · ω) := funext hω_X
  rw [h₁, jump_add (h_cadlag.tendsto_nhdsLT t)
      ((isCadlag_stieltjesIntegralProcess hA hVA ω).tendsto_nhdsLT t), h_jump t,
    jump_stieltjesIntegralProcess hA hVA ω t, h₂,
    jump_add ((IsCadlag.const.add (hN_cadlag ω)).tendsto_nhdsLT t)
      ((hA.isCadlag ω).tendsto_nhdsLT t),
    jump_add ⟨_, tendsto_const_nhds⟩ ((hN_cadlag ω).tendsto_nhdsLT t), jump_const, zero_add,
    map_add]

/-- The decomposition integral is adapted. -/
theorem stronglyAdapted_decompositionIntegral :
    StronglyAdapted 𝓕 ((V ●ᵈ[B; 𝓕, P] X)) := by
  unfold decompositionIntegral
  split_ifs with h
  · obtain ⟨hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV, hVN, hVA⟩ := h.choose_spec.choose_spec
    exact (stronglyAdapted_stochIntegral hN_ad).add
      (stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_ad hA hV hVA)
  · exact fun _ ↦ stronglyMeasurable_const

/-! ### The integral is a semimartingale -/

section IsSemimartingale

/-- **Agreement with the isometric integral** for unbounded integrands: for a square-integrable
martingale `M` and an `M`-integrable predictable process `V` which is square integrable against
the Doléans measure of `⟨M⟩`, `∫ B (V, dM)` is indistinguishable from the isometric integral of
`V`. -/
theorem IsSquareIntegrable.ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable
    {M : ι → Ω → F} (hM : IsSquareIntegrable M 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    (hV_mem : MemLp (uncurry V) 2 (predQuadVariationMeasure M P 𝓕))
    (hVM : IsStochIntegrable B V M 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V M 𝓕 P t ω
      = stochasticIntegralL2 B hM (hV.toL2Predictable hV_mem) t ω := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  set μ := predQuadVariationMeasure M P 𝓕
  -- the truncations of `V` are bounded, hence square integrable against `μ`
  have hW (k : ℕ) := isStronglyPredictable_truncation hV k
  have hW_mem (k : ℕ) : MemLp (uncurry (truncation V k)) 2 μ :=
    MemLp.of_bound ((hW k).mono 𝓕.predictable_le_prod).aestronglyMeasurable k
      (ae_of_all _ fun p ↦ norm_truncation_le_nat V k p.1 p.2)
  -- the truncations converge to `V` in `L²(μ)`
  have h_meas (k : ℕ) : Measurable fun p : ι × Ω ↦ ‖truncation V k p.1 p.2 - V p.1 p.2‖ₑ ^ 2 :=
    (((hW k).sub hV).mono 𝓕.predictable_le_prod).eNorm.pow_const 2
  have hV_meas : AEStronglyMeasurable (uncurry V) μ :=
    (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable
  have hV_fin : ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂μ ≠ ∞ := by
    change ∫⁻ p, ‖uncurry V p‖ₑ ^ 2 ∂μ ≠ ∞
    rw [← eLpNorm_two_sq hV_meas]
    exact ENNReal.pow_ne_top hV_mem.eLpNorm_ne_top
  have h_bound (k : ℕ) (p : ι × Ω) :
      ‖truncation V k p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ≤ 4 * ‖V p.1 p.2‖ₑ ^ 2 := by
    have h1 : ‖truncation V k p.1 p.2 - V p.1 p.2‖ₑ ≤ 2 * ‖V p.1 p.2‖ₑ := by
      refine eNorm_sub_le.trans ?_
      rw [two_mul]
      gcongr
      exact eNorm_le_iff_norm_le.2 (norm_truncation_le V k p.1 p.2)
    calc ‖truncation V k p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ≤ (2 * ‖V p.1 p.2‖ₑ) ^ 2 := by gcongr
      _ = 4 * ‖V p.1 p.2‖ₑ ^ 2 := by rw [mul_pow]; norm_num
  have h_tendsto : Tendsto (fun k ↦ ∫⁻ p, ‖truncation V k p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂μ) atTop
      (𝓝 0) := by
    have h_lim (p : ι × Ω) :
        Tendsto (fun k ↦ ‖truncation V k p.1 p.2 - V p.1 p.2‖ₑ ^ 2) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.pow (n := 2)
        ((tendsto_truncation V p.1 p.2).sub_const (V p.1 p.2)).eNorm
      simpa using h
    have h := tendsto_lintegral_of_dominated_convergence (fun p ↦ 4 * ‖V p.1 p.2‖ₑ ^ 2) h_meas
      (fun k ↦ ae_of_all _ (h_bound k))
      (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_ne_top (by simp) hV_fin)
      (ae_of_all _ h_lim)
    simpa using h
  -- a subsequence converging fast
  have h_sub (k : ℕ) : ∃ m, k ≤ m ∧
      ∫⁻ p, ‖truncation V m p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂μ ≤ 4⁻¹ ^ k := by
    obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.1 h_tendsto (4⁻¹ ^ k)
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k)
    exact ⟨max k m, le_max_left _ _, hm _ (le_max_right _ _)⟩
  choose φ hφ_ge hφ using h_sub
  have hφ_tendsto : Tendsto φ atTop atTop := tendsto_atTop_mono hφ_ge tendsto_id
  -- the isometric integrals of the truncations converge almost surely
  set L := stochasticIntegralL2 B hM (hV.toL2Predictable hV_mem)
  set L' : ℕ → SquareIntegrable G P 𝓕 :=
    fun k ↦ stochasticIntegralL2 B hM ((hW (φ k)).toL2Predictable (hW_mem (φ k)))
  have h_SL : ‖stochasticIntegralL2 B hM‖ₑ ≤ ‖B‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_stochasticIntegralL2_le hM)
  have hL'_le (k : ℕ) :
      ∫⁻ ω, (⨆ t, ‖L' k t ω - L t ω‖ₑ) ^ 2 ∂P ≤ 4 * ‖B‖ₑ ^ 2 * 4⁻¹ ^ k := by
    calc ∫⁻ ω, (⨆ t, ‖L' k t ω - L t ω‖ₑ) ^ 2 ∂P
        ≤ 4 * ‖L' k - L‖ₑ ^ 2 := SquareIntegrable.lintegral_iSup_sq_sub_le _ _
      _ ≤ 4 * (‖B‖ₑ * ‖(hW (φ k)).toL2Predictable (hW_mem (φ k))
          - hV.toL2Predictable hV_mem‖ₑ) ^ 2 := by
          gcongr
          rw [← map_sub]
          exact ((stochasticIntegralL2 B hM).le_opENorm _).trans (mul_le_mul_left h_SL _)
      _ = 4 * ‖B‖ₑ ^ 2 * ∫⁻ p, ‖truncation V (φ k) p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂μ := by
          rw [mul_pow, enorm_toL2Predictable_sub_sq, mul_assoc]
      _ ≤ 4 * ‖B‖ₑ ^ 2 * 4⁻¹ ^ k := by
          gcongr
          exact hφ k
  have hL_lim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k ↦ L' k t ω) atTop (𝓝 (L t ω)) := by
    refine ae_tendsto_of_tsum_lintegral_iSup_sq_ne_top (fun k ↦ ?_) ?_
    · have hD := (L' k).isSquareIntegrable_coe.sub L.isSquareIntegrable_coe
      exact (measurable_iSup_enorm P hD.martingale.stronglyAdapted
        hD.isRightContinuous).aemeasurable
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hL'_le)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt (ENNReal.inv_lt_one.2 (by norm_num))).ne'
  -- the integrals of the truncations converge almost surely to `∫ B (V, dM)`
  obtain ⟨A, hA, hV_int⟩ := hVM
  obtain ⟨-, -, ψ, hψ, h_dct⟩ := exists_subseq_tendstoUniformlyOn_stochIntegral
    (fun ω ↦ (hM.cadlag ω).isRightContinuous)
    (fun t ↦ (hM.martingale.stronglyAdapted t).mono (𝓕.le t)) hA
    (V' := fun k ↦ truncation V (φ k)) (fun k ↦ hW (φ k)) hV_int.norm
    (fun k t ω ↦ norm_truncation_le V (φ k) t ω)
    (fun t ω ↦ (tendsto_truncation V t ω).comp hφ_tendsto)
  have h_agree (k : ℕ) := hM.ae_stochIntegral_eq_stochasticIntegralL2 (B := B) (hW (φ k))
    (norm_truncation_le_nat V (φ k)) (hW_mem (φ k))
  filter_upwards [h_dct, hL_lim, ae_all_iff.2 h_agree] with ω h1 h2 h3 t
  refine tendsto_nhds_unique ((h1 t).tendsto_at (Set.mem_Iic.2 le_rfl)) ?_
  exact ((h2 t).comp hψ.tendsto_atTop).congr fun k ↦ (h3 (ψ k) t).symm

omit [PolishSpace ι] [NormedSpace ℝ E] [𝓕.IsRightContinuous] in
/-- A predictable process `V` with `∫ ‖V‖² dμ < ∞` is in `L²(μ)`. -/
lemma _root_.MeasureTheory.IsStronglyPredictable.memLp_two_of_lintegral_lt_top
    {μ : Measure (ι × Ω)} (hV : IsStronglyPredictable 𝓕 V)
    (h : ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂μ < ∞) : MemLp (uncurry V) 2 μ := by
  have hV_meas := (hV.mono 𝓕.predictable_le_prod).aestronglyMeasurable (μ := μ)
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun h' ↦ h.ne ?_)
  change ∫⁻ p, ‖uncurry V p‖ₑ ^ 2 ∂μ = ∞
  rw [← eLpNorm_two_sq hV_meas, h']
  simp

omit [NormedSpace ℝ E] in
/-- **Localization of `∫ ‖V‖² d⟨N⟩`**: for a locally square-integrable martingale `N` with càdlàg
paths and a predictable process `V` with almost surely `∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` on every
interval `(⊥, t]`, there is a localizing sequence `τ` such that the stopped martingales
`1_{τ n > ⊥} N^{τ n}` are square integrable and `V` is square integrable against the Doléans
measures of their predictable quadratic variations. The sequence is that of `N` together with one
along which the predictable process `∫ ‖V‖² d⟨N⟩` has integrable variation. -/
theorem IsLocallySquareIntegrable.exists_isLocalizingSequence_lintegral_lt_top
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) :
    ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
      IsSquareIntegrable (stopIndicator (τ n) N) 𝓕 P ∧
      ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure (stopIndicator (τ n) N) P 𝓕) < ∞ := by
  set Q := predQuadVariation N P 𝓕 with hQ_def
  have hQ_rc (ω : Ω) : IsRightContinuous (Q · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous
  have hQ_mono (ω : Ω) : Monotone (Q · ω) := monotone_predQuadVariation ω
  have hQ_fv : HasFiniteVariation Q :=
    ⟨hQ_rc, fun ω ↦ ((hQ_mono ω).monotoneOn univ).locallyBoundedVariationOn⟩
  -- the null set outside which `∫ ‖V‖² d⟨N⟩` is finite
  obtain ⟨S₀, hS₀_sub, -, hS₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hVN)
  have hS₀_bot : MeasurableSet[𝓕 ⊥] S₀ := Filtration.IsComplete.measurableSet_of_null hS₀ ⊥
  have h_good (ω : Ω) (hω : ω ∉ S₀) (t : ι) :
      ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (Q · ω)) ≠ ∞ := by
    have h := not_not.1 fun h ↦ hω (hS₀_sub h)
    refine ne_top_of_le_ne_top (h t) (lintegral_mono' (Measure.restrict_mono subset_rfl ?_) le_rfl)
    rw [stieltjesMeasureOfMono_add (hQ_mono ω) (hQ_rc ω) (monotone_jumpSqSumReal ω)
      (isRightContinuous_jumpSqSumReal ω)]
    exact Measure.le_add_right le_rfl
  -- the predictable process `C = ∫ v d⟨N⟩` with `v = 1_{S₀ᶜ} ‖V‖²`
  set v : ι → Ω → ℝ := fun t ↦ S₀ᶜ.indicator (fun ω ↦ ‖V t ω‖ ^ 2) with hv_def
  have hV2 : IsStronglyPredictable 𝓕 (fun t ω ↦ ‖V t ω‖ ^ 2) := hV.norm.pow 2
  have hv : IsStronglyPredictable 𝓕 v := hV2.indicator_of_bot hS₀_bot.compl
  have hv_good (t : ι) (ω : Ω) (hω : ω ∉ S₀) : v t ω = ‖V t ω‖ ^ 2 := indicator_of_mem hω _
  have hv_nonneg (t : ι) (ω : Ω) : 0 ≤ v t ω := indicator_nonneg (fun _ _ ↦ by positivity) _
  have hv_path (ω : Ω) : StronglyMeasurable (v · ω) :=
    (hv.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  have hv_lint (ω : Ω) (t : ι) :
      ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (v s ω) ∂(stieltjesMeasureOfMono (Q · ω)) ≠ ∞ := by
    by_cases hω : ω ∈ S₀
    · simp [v, hω]
    · refine ne_of_eq_of_ne (lintegral_congr fun s ↦ ?_) (h_good ω hω t)
      rw [hv_good s ω hω, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hv_int (ω : Ω) (t : ι) :
      IntegrableOn (v · ω) (Ioc ⊥ t) (stieltjesMeasureOfMono (Q · ω)) :=
    ⟨(hv_path ω).aestronglyMeasurable, (lintegral_congr fun s ↦
      Real.eNorm_of_nonneg (hv_nonneg s ω)).trans_lt (hv_lint ω t).lt_top⟩
  have hQ_var (ω : Ω) : (variationProcess Q ⊥ · ω) = (Q · ω) := funext fun s ↦ by
    rw [variationProcess_of_monotone (hQ_mono ω), hQ_def, predQuadVariation_bot_apply, sub_zero]
  have hvQ : StieltjesIntegrable v Q := fun ω t ↦ by
    change Integrable (v · ω) (stieltjesMeasureIic (Q · ω) t).variation
    rw [hQ_fv.variation_stieltjesMeasureIic_eq ω t, hQ_var ω,
      Measure.restrict_congr_set (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t)]
    exact hv_int ω t
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip v Q with hC_def
  have hC_eq (t : ι) (ω : Ω) : ENNReal.ofReal (C t ω)
      = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (v s ω) ∂(stieltjesMeasureOfMono (Q · ω)) := by
    rw [hC_def, stieltjesIntegralProcess_apply,
      stieltjesIntegral_eq_setIntegral_of_monotone hQ_rc hQ_mono,
      StieltjesFunction.measure_rightContMono,
      ofReal_integral_eq_lintegral_ofReal (hv_int ω t) (ae_of_all _ fun s ↦ hv_nonneg s ω)]
  have hC_pred : IsStronglyPredictable 𝓕 C := hQ_fv.isStronglyPredictable_stieltjesIntegralProcess
    (isStronglyPredictable_predQuadVariation (X := N) (P := P) (𝓕 := 𝓕)) hv hvQ
  have hC_fv : HasFiniteVariation C := hasFiniteVariation_stieltjesIntegralProcess hQ_fv hvQ
  -- `C` has locally integrable variation, being predictable
  obtain ⟨ρ, hρ, hρC⟩ := ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation
    (P := P) hC_pred hC_fv
  obtain ⟨σ, hσ, hσN⟩ := id hN
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hρC hσN
  refine ⟨σ ⊓ ρ, hσ.min hρ, fun n ↦ ?_⟩
  set τ := (σ ⊓ ρ) n
  have hτ_st : IsStoppingTime 𝓕 τ := (hσ.min hρ).isStoppingTime n
  have hτσ : τ ⊓ σ n = τ := funext fun ω ↦ inf_eq_left.2 (min_le_left _ _)
  have hM : IsSquareIntegrable (stopIndicator τ N) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (hσN n) τ hτ_st
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hτσ] at this
  -- `V` is square integrable against the Doléans measure of `⟨N^τ⟩`
  have hV_meas : Measurable fun p : ι × Ω ↦ ‖V p.1 p.2‖ₑ ^ 2 :=
    (hV.mono 𝓕.predictable_le_prod).eNorm.pow_const 2
  set R := {p : ι × Ω | (p.1 : WithTop ι) ≤ ρ n p.2}
  have hR : MeasurableSet R := measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
    ((hρ.isStoppingTime n).measurable'.comp measurable_snd)
  have h_path (ω : Ω) (hω : ω ∉ S₀) :
      ∫⁻ s, R.indicator (fun p ↦ ‖V p.1 p.2‖ₑ ^ 2) (s, ω) ∂(predQuadVariationKernel N P 𝓕 ω)
        ≤ eVariationOn (stopIndicator (ρ n) C · ω) univ := by
    rw [predQuadVariationKernel, StieltjesFunction.kernelOfRightContAdaptedMono_apply,
      StieltjesFunction.measure_rightContMono]
    change ∫⁻ s, {s : ι | (s : WithTop ι) ≤ ρ n ω}.indicator (fun s ↦ ‖V s ω‖ₑ ^ 2) s ∂_ ≤ _
    rw [lintegral_indicator (measurableSet_le WithTop.measurable_coe measurable_const)]
    refine setLIntegral_le_eVariationOn fun t ht ↦ ?_
    rw [stopIndicator_apply]
    split_ifs with h_pos
    · rw [min_eq_left ht, WithTop.untopA_coe, hC_eq]
      exact lintegral_congr fun s ↦ by
        rw [hv_good s ω hω, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · have ht_bot : t = ⊥ := by
        have h_bot : ρ n ω = ⊥ := not_bot_lt_iff.1 h_pos
        rw [h_bot] at ht
        simpa using ht
      simp [ht_bot]
  have hV_fin : ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure (stopIndicator τ N) P 𝓕)
      < ∞ := by
    rw [hN.predQuadVariationMeasure_stopIndicator hN_cadlag hτ_st]
    calc ∫⁻ p in {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2}, ‖V p.1 p.2‖ₑ ^ 2
          ∂(predQuadVariationMeasure N P 𝓕)
        ≤ ∫⁻ p in R, ‖V p.1 p.2‖ₑ ^ 2 ∂(predQuadVariationMeasure N P 𝓕) :=
          lintegral_mono_set fun p (hp : (p.1 : WithTop ι) ≤ τ p.2) ↦
            show (p.1 : WithTop ι) ≤ ρ n p.2 from hp.trans (min_le_right _ _)
      _ = ∫⁻ ω, ∫⁻ s, R.indicator (fun p ↦ ‖V p.1 p.2‖ₑ ^ 2) (s, ω)
          ∂(predQuadVariationKernel N P 𝓕 ω) ∂P := by
          rw [← lintegral_indicator hR, lintegral_predQuadVariationMeasure (hV_meas.indicator hR)]
      _ ≤ ∫⁻ ω, eVariationOn (stopIndicator (ρ n) C · ω) univ ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS₀] with ω hω
          exact h_path ω hω
      _ < ∞ := (hρC n).2
  exact ⟨hM, hV_fin⟩

/-- **The integral against a locally square-integrable martingale is a locally square-integrable
martingale**, for unbounded integrands: for an adapted locally square-integrable martingale `N`
with càdlàg paths and a predictable process `V` with almost surely
`∫ ‖V‖² d(⟨N⟩ + Σ ‖ΔN‖²) < ∞` on every interval `(⊥, t]`, the stochastic integral `∫ B (V, dN)` is
indistinguishable from an adapted locally square-integrable martingale with càdlàg paths,
vanishing at `⊥`. The localizing sequence is that of
`IsLocallySquareIntegrable.exists_isLocalizingSequence_lintegral_lt_top`. -/
theorem IsLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_of_ae
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation N P 𝓕 s ω + jumpSqSumReal N s ω)) ≠ ∞) :
    ∃ Y : ι → Ω → G, IsLocallySquareIntegrable Y 𝓕 P ∧ StronglyAdapted 𝓕 Y ∧
      (∀ ω, IsCadlag (Y · ω)) ∧ Y ⊥ = 0 ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V N 𝓕 P t ω := by
  have hVI : IsStochIntegrable B V N 𝓕 P := hN.isStochIntegrable_of_ae hN_ad hN_cadlag hV hVN
  have hN_rc (ω : Ω) : IsRightContinuous (N · ω) := (hN_cadlag ω).isRightContinuous
  obtain ⟨τ, hτ, hτN⟩ := hN.exists_isLocalizingSequence_lintegral_lt_top hN_cadlag hV hVN
  -- on each stochastic interval `[[⊥, τ n]]`, the integral is the isometric integral
  have h_n (n : ℕ) : ∃ Z : ι → Ω → G, IsSquareIntegrable Z 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stopIndicator (τ n) (stochIntegral B V N 𝓕 P) t ω = Z t ω := by
    obtain ⟨hM, hV_fin⟩ := hτN n
    have hτ_st : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
    have hV_mem := hV.memLp_two_of_lintegral_lt_top hV_fin
    obtain ⟨A, hA, hV_int⟩ := hVI
    have hVτ : IsStochIntegrable B V (stopIndicator (τ n) N) 𝓕 P :=
      ⟨A, hA.stopIndicator (τ n), hV_int⟩
    refine ⟨_, (stochasticIntegralL2 B hM (hV.toL2Predictable hV_mem)).isSquareIntegrable_coe, ?_⟩
    filter_upwards [stochIntegral_stopIndicator hN_rc hN_ad ⟨A, hA, hV_int⟩ hτ_st,
      hM.ae_stochIntegral_eq_stochasticIntegralL2_of_isStochIntegrable hV hV_mem hVτ]
      with ω h1 h2 t
    rw [← h1 t, h2 t]
  choose Z hZ h_eq using h_n
  exact exists_isLocallySquareIntegrable_of_ae_stopIndicator_eq
    (stronglyAdapted_stochIntegral hN_ad) (by ext ω; simp) hτ hZ h_eq

/-- **The integral of a process of `L(X)` is a semimartingale**: for `V` integrable for a
decomposition of `X`, `∫ B (V, dX)` is indistinguishable from a semimartingale `Y + ∫ B (V, dA)`,
where `X = X_⊥ + N + A` is any decomposition as in `IsDecompositionIntegrable` and `Y` is a locally
square-integrable martingale indistinguishable from `∫ B (V, dN)`. -/
theorem IsSemimartingale.exists_isSemimartingale_decompositionIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsDecompositionIntegrable V X 𝓕 P) :
    ∃ Y : ι → Ω → G, IsSemimartingale Y 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = (V ●ᵈ[B; 𝓕, P] X) t ω := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hV_pred, hVN, hVA⟩ := hV
  obtain ⟨Z, hZ, hZ_ad, hZ_cadlag, hZ_bot, hZ_eq⟩ :=
    hN.exists_isLocallySquareIntegrable_stochIntegral_of_ae (B := B) hN_ad hN_cadlag hV_pred hVN
  set S := stieltjesIntegralProcess B V A
  have hS_ad : StronglyAdapted 𝓕 S :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_ad hA hV_pred hVA
  refine ⟨fun t ω ↦ Z t ω + S t ω, ?_, ?_⟩
  · refine IsSemimartingale.of_isLocallySquareIntegrable (hZ_ad.add hS_ad)
      (fun ω ↦ (hZ_cadlag ω).add (isCadlag_stieltjesIntegralProcess hA hVA ω)) hZ hS_ad
      (hasFiniteVariation_stieltjesIntegralProcess hA hVA) (ae_of_all _ fun ω t ↦ ?_)
    simp [S, hZ_bot]
  · filter_upwards [hZ_eq, hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag
      hA_ad hA hXNA hV_pred hVN hVA] with ω h1 h2 t
    rw [h2 t, h1 t]

end IsSemimartingale

end ProbabilityTheory
