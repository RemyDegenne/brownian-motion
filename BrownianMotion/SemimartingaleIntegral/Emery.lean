/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.Real
public import BrownianMotion.SemimartingaleIntegral.MaximalClass

/-! # The Émery topology

The processes `Y n` converge to `Y'` in the *Émery topology*, or topology of semimartingales
(Émery 1979), if `Y n ⊥ → Y' ⊥` in probability and the stochastic integrals `∫ K d(Y n - Y')`
converge to `0` uniformly on compacts in probability, uniformly in the predictable real processes
`K` with `|K| ≤ 1`.

## Main definitions

* `ProbabilityTheory.TendstoEmery 𝓕 P Y Y'`: convergence in the Émery topology.
* `ProbabilityTheory.CauchyEmery 𝓕 P Y`: Cauchy sequences in the Émery topology.

## Main statements

* `ProbabilityTheory.tendstoEmery_stochIntegral`: **dominated convergence in the Émery topology**
  for the integral with respect to a control process `A` of `X`: if `‖V' n‖ ≤ Φ` with `Φ`
  integrable with respect to `A` and `V' n → V` pointwise, then `∫ B (V' n, dX) → ∫ B (V, dX)` in
  the Émery topology.
* `ProbabilityTheory.tendstoEmery_stieltjesIntegralProcess`: the same for Stieltjes integrals
  against a process with finite variation, with `‖V' n‖ ≤ ‖U‖` for `U` integrable against `dA`.
* `ProbabilityTheory.IsSemimartingale.tendstoEmery_decompositionIntegral`: the same for the
  decomposition integral, with `‖V' n‖ ≤ ‖U‖` for `U` integrable for a decomposition of `X`.
* `ProbabilityTheory.TendstoEmery.add`: sums of limits in the Émery topology.
* `ProbabilityTheory.IsSquareIntegrable.lintegral_iSup_stochIntegral_sq_le`: for a
  square-integrable martingale `Z` and `|K| ≤ 1`, `E (sup_t ‖(∫ K dZ)_t‖)² ≤ 4 sup_t E ‖Z_t‖²`.
* `ProbabilityTheory.TendstoEmery.tendstoUcp`: for semimartingales, convergence in the Émery
  topology implies convergence uniformly on compacts in probability.
* `ProbabilityTheory.TendstoEmery.cauchyEmery`: a sequence of semimartingales converging in the
  Émery topology is a Cauchy sequence.
* `ProbabilityTheory.IsSemimartingale.cauchyEmery_of_isDecompositionIntegrable`: the integrals of
  the truncations of a process integrable for a decomposition form a Cauchy sequence.
* `ProbabilityTheory.CauchyEmery.tendsto_measure_iSup_sub` and
  `ProbabilityTheory.exists_subseq_ae_uniformCauchySeqOn`: a Cauchy sequence in the Émery topology
  is Cauchy for the convergence uniformly on compacts in probability, up to the initial values, and
  has a subsequence which is almost surely uniformly Cauchy on compacts.
* `ProbabilityTheory.IsSemimartingale.exists_measure_le_iSup_stochIntegral_le` and
  `ProbabilityTheory.CauchyEmery.exists_measure_le_iSup_stochIntegral_le`: the integrals of the
  predictable processes bounded by `1` against a semimartingale, or along a Cauchy sequence, are
  bounded in probability.

## Implementation notes

The dominated convergence theorem against a control process reduces to the one in ucp
(`tendstoUcp_stochIntegral`): by associativity,
`∫ K d(∫ B (V' n - V, dX)) = ∫ B (K (V' n - V), dX)`, and the supremum over `K` is at most twice
its value at some `K n`, where the integrands `K n (V' n - V)` converge to `0` with the domination
`2 Φ`.

For the decomposition integral, with `X = X_⊥ + N + A`, the integrals against `dN` converge by the
dominated convergence theorem for a control process of `N` for which `U` is integrable
(`IsLocallySquareIntegrable.isControlProcess_ite`). The Stieltjes integrals against `dA` are
handled separately, through their variation: the decomposition class asks for `∫ ‖U‖ d|A| < ∞`,
while the integrability with respect to a control process asks for `∫ ‖U‖² d|A| < ∞`.

## References

* M. Émery, *Une topologie sur l'espace des semimartingales*, Séminaire de Probabilités XIII, 1979.
* P. Protter, *Stochastic Integration and Differential Equations*, chapter IV.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Definition

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {mΩ : MeasurableSpace Ω}

/-- The processes `Y n` converge to `Y'` in the **Émery topology**, or topology of semimartingales:
`Y n ⊥ → Y' ⊥` in probability and, for every `T` and `ε > 0`,
`sup_K P(sup_{t ≤ T} ‖(∫ K d(Y n - Y'))_t‖ ≥ ε) → 0`, the supremum running over the predictable
real processes `K` with `|K| ≤ 1`. -/
def TendstoEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G) (Y' : ι → Ω → G) :
    Prop :=
  TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (Y' ⊥) ∧
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun n ↦ ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ})
      atTop (𝓝 0)

/-- The processes `Y n` form a **Cauchy sequence in the Émery topology**: `Y n ⊥` is Cauchy in
probability and, for every `T` and `ε > 0`, `sup_K P(sup_{t ≤ T} ‖(∫ K d(Y n - Y m))_t‖ ≥ ε) → 0`
as `n, m → ∞`, the supremum running over the predictable real processes `K` with `|K| ≤ 1`.

Contrary to `TendstoEmery`, the definition only involves integrals against the processes
`Y n - Y m`: for semimartingales `Y n`, all of them are meaningful. -/
def CauchyEmery (𝓕 : Filtration ι mΩ) (P : Measure Ω) (Y : ℕ → ι → Ω → G) : Prop :=
  (∀ ε : ℝ≥0∞, 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)}) atTop (𝓝 0)) ∧
  ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε →
    Tendsto (fun p : ℕ × ℕ ↦ ⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K)
      (_ : ∀ t ω, |K t ω| ≤ 1), P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω‖ₑ}) atTop (𝓝 0)

-- TODO: unused
/-- A subsequence (or any reindexing tending to infinity) of a Cauchy sequence in the Émery
topology is Cauchy. -/
lemma CauchyEmery.comp {𝓕 : Filtration ι mΩ} {P : Measure Ω} {Y : ℕ → ι → Ω → G}
    (h : CauchyEmery 𝓕 P Y) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    CauchyEmery 𝓕 P fun n ↦ Y (g n) := by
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

end Definition

/-! ### Dominated convergence against a control process -/

section DominatedConvergence

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- **Dominated convergence theorem in the Émery topology**: let `A` be a control process of `X`
and `V' n` predictable processes converging pointwise to `V`, with `‖V' n‖ ≤ Φ` for a process `Φ`
integrable with respect to `A`. If `Y n` and `Z` are processes with right-continuous paths and
strongly measurable values, indistinguishable from `∫ B (V' n, dX)` and `∫ B (V, dX)`, then
`Y n → Z` in the Émery topology.

By associativity, `∫ K d(Y n - Z) = ∫ B (K (V' n - V), dX)` for `|K| ≤ 1`. The supremum over `K`
of `P(sup_{t ≤ T} ‖(∫ K d(Y n - Z))_t‖ ≥ ε)` is at most twice its value at some `K n`, and the
integrands `K n (V' n - V)`, dominated by `2 Φ`, converge to `0`: the dominated convergence
theorem in ucp (`tendstoUcp_stochIntegral`) concludes. -/
theorem tendstoEmery_stochIntegral
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω)))
    {Y : ℕ → ι → Ω → G} (hY_rc : ∀ n ω, IsRightContinuous (Y n · ω))
    (hY_meas : ∀ n t, StronglyMeasurable (Y n t))
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral B (V' n) X 𝓕 P t ω)
    {Z : ι → Ω → G} (hZ_rc : ∀ ω, IsRightContinuous (Z · ω))
    (hZ_meas : ∀ t, StronglyMeasurable (Z t))
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral B V X 𝓕 P t ω) :
    TendstoEmery 𝓕 P Y Z := by
  obtain ⟨hV_int, hV'_int, -⟩ :=
    exists_subseq_tendstoUniformlyOn_stochIntegral (B := B) hX_rc hX hA hV' hΦ h_le h_lim
  refine ⟨tendstoInMeasure_of_tendsto_ae (fun n ↦ (hY_meas n ⊥).aestronglyMeasurable) ?_,
    fun T ε hε ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 hY_eq, hZ_eq] with ω h₁ h₂
    simp only [h₁ _ ⊥, h₂ ⊥, stochIntegral_bot, Pi.zero_apply]
    exact tendsto_const_nhds
  -- the supremum over `K` is at most twice its value at some `K n`
  set f : ℕ → (ι → Ω → ℝ) → ℝ≥0∞ := fun n K ↦ P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
    ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P t ω‖ₑ}
  have h_choice (n : ℕ) : ∃ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K ∧ (∀ t ω, |K t ω| ≤ 1) ∧
      ⨆ (K' : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K') (_ : ∀ t ω, |K' t ω| ≤ 1), f n K'
        ≤ 2 * f n K := by
    by_contra! h
    have h0 := h 0 (isStronglyPredictable_const 𝓕 0) (by simp)
    refine (ENNReal.half_lt_self (zero_le.trans_lt h0).ne' (ne_top_of_le_ne_top
      (measure_ne_top P univ) (iSup₂_le fun _ _ ↦ iSup_le fun _ ↦ measure_mono (subset_univ _))))
      |>.not_ge (iSup₂_le fun K' hK' ↦ iSup_le fun hK'1 ↦ ?_)
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact (h K' hK' hK'1).le
  choose K hK hK1 hK_le using h_choice
  have hK_norm (n : ℕ) (t : ι) (ω : Ω) : ‖K n t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 n t ω)
  -- `∫ K n d(Y n - Z) = ∫ B (K n (V' n - V), dX)`, by associativity
  have h_assoc (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (K n)
      (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P t ω
        = stochIntegral B (fun t ω ↦ K n t ω • (V' n - V) t ω) X 𝓕 P t ω := by
    have hS : ∀ᵐ ω ∂P, ∀ t, Y n t ω - Z t ω = stochIntegral B (V' n - V) X 𝓕 P t ω := by
      filter_upwards [hY_eq n, hZ_eq, stochIntegral_sub hX_rc hX hA (hV'_int n) hV_int]
        with ω h₁ h₂ h₃ t
      rw [h₁ t, h₂ t, h₃ t]
    exact (ae_stochIntegral_stochIntegral hX_rc hX hA hA (B₁ := ContinuousLinearMap.lsmul ℝ ℝ)
      (B₃ := ContinuousLinearMap.lsmul ℝ ℝ) (fun x y z ↦ by simp) ((hV'_int n).sub hV_int)
      (fun ω ↦ (hY_rc n ω).sub (hZ_rc ω)) (fun t ↦ (hY_meas n t).sub (hZ_meas t)) hS
      (.of_bound (hK n) (hK_norm n))).2
  -- the integrands `K n (V' n - V)` converge to `0`, dominated by `2 Φ`
  have hV_le (t : ι) (ω : Ω) : ‖V t ω‖ ≤ Φ t ω :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp (h_lim t ω)) fun n ↦ h_le n t ω
  have hD_le (n : ℕ) (t : ι) (ω : Ω) : ‖K n t ω • (V' n - V) t ω‖ ≤ 2 * Φ t ω := by
    rw [norm_smul, two_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hK_norm n t ω)).trans
      ((norm_sub_le _ _).trans (add_le_add (h_le n t ω) (hV_le t ω)))
  have hD_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ K n t ω • (V' n - V) t ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 (h_lim t ω))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hK_norm n t ω)
  have h_ucp := tendstoUcp_stochIntegral hX_rc hX hA (V := 0)
    (fun n ↦ (hK n).smul ((hV' n).sub hV_int.isStronglyPredictable)) (hΦ.smul 2) hD_le hD_lim
    T ε hε
  -- `∫ B (0, dX) = 0`
  have h0 := stochIntegral_smul hX_rc hX hA hV_int 0
  simp only [zero_smul] at h0
  have h2 := ENNReal.Tendsto.const_mul h_ucp (Or.inr ENNReal.ofNat_ne_top) (a := 2)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun n ↦ (hK_le n).trans ?_
  gcongr 2 * ?_
  refine measure_mono_ae ?_
  filter_upwards [h_assoc n, h0] with ω h₁ h₂ (hmem : ε ≤ _)
  simpa only [h₁, h₂, sub_zero] using hmem

end DominatedConvergence

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X N A : ι → Ω → F} {V : ι → Ω → E}

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Along a localizing sequence `τ`, `P(τ n ≤ T) → 0`. -/
lemma IsLocalizingSequence.tendsto_measure_le {τ : ℕ → Ω → WithTop ι}
    (hτ : IsLocalizingSequence 𝓕 τ P) (T : ι) :
    Tendsto (fun n ↦ P {ω | τ n ω ≤ T}) atTop (𝓝 0) := by
  have h_meas (n : ℕ) : MeasurableSet {ω | τ n ω ≤ T} :=
    𝓕.le T _ ((hτ.isStoppingTime n) T)
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ ↦ 1)
    (F := fun n ↦ {ω | τ n ω ≤ T}.indicator 1) (f := 0)
    (fun n ↦ measurable_one.indicator (h_meas n))
    (fun n ↦ ae_of_all _ fun ω ↦ by
      by_cases hω : ω ∈ {ω | τ n ω ≤ T} <;> simp [hω])
    (by simp)
    (by
      filter_upwards [hτ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually_const_lt (WithTop.coe_lt_top T)] with n hn
      simp [indicator_of_notMem (show ω ∉ {ω | τ n ω ≤ T} from not_le.2 hn)])
  simpa [lintegral_indicator_one (h_meas _)] using h

/-- The Doléans measure of the predictable quadratic variation of a square-integrable martingale
`Z` has total mass at most `sup_t E ‖Z_t‖²`. -/
lemma IsSquareIntegrable.predQuadVariationMeasure_univ_le {Z : ι → Ω → G}
    (hZ : IsSquareIntegrable Z 𝓕 P) :
    predQuadVariationMeasure Z P 𝓕 univ ≤ ⨆ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P := by
  have h_fin := hZ.iSup_lintegral_sq_lt_top
  simp_rw [ENNReal.rpow_two] at h_fin
  refine (doleansMeasureOfMono_univ_le (adapted_predQuadVariation Z P 𝓕)
    (isRightContinuous_predQuadVariation Z P 𝓕) monotone_predQuadVariation
    hZ.integrable_predQuadVariation
    (C := (⨆ s, ∫⁻ ω, ‖Z s ω‖ₑ ^ 2 ∂P).toReal) fun t ↦ ?_).trans
    (ENNReal.ofReal_toReal h_fin.ne).le
  have h := (hZ.integral_predQuadVariation_le t).trans (hZ.integral_sq_norm_le t)
  simp_rw [ENNReal.rpow_two] at h
  simpa [predQuadVariation_bot_apply] using h

-- TODO: unused
/-- For a square-integrable martingale `Z` and a predictable process `K` with `|K| ≤ 1`,
`E (sup_t ‖(∫ K dZ)_t‖)² ≤ 4 sup_t E ‖Z_t‖²`. -/
lemma IsSquareIntegrable.lintegral_iSup_stochIntegral_sq_le {Z : ι → Ω → G}
    (hZ : IsSquareIntegrable Z 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hK1 : ∀ t ω, |K t ω| ≤ 1) :
    ∫⁻ ω, (⨆ t, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ⨆ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P := by
  have := hZ.isFiniteMeasure_predQuadVariationMeasure
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact hK1 t ω
  have hK_mem : MemLp (uncurry K) 2 (predQuadVariationMeasure Z P 𝓕) :=
    MemLp.of_bound (hK.mono 𝓕.predictable_le_prod).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ hK_le p.1 p.2)
  have hK_norm : ‖hK.toL2Predictable hK_mem‖ₑ ^ 2 ≤ predQuadVariationMeasure Z P 𝓕 univ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hK.coeFn_toL2Predictable hK_mem),
      eLpNorm_trim 𝓕.predictable_le_prod hK,
      eLpNorm_two_sq (hK.mono 𝓕.predictable_le_prod).aestronglyMeasurable,
      ← setLIntegral_univ, ← one_mul (predQuadVariationMeasure Z P 𝓕 univ),
      ← setLIntegral_const]
    refine lintegral_mono fun p ↦ ?_
    rw [← one_pow (M := ℝ≥0∞) 2]
    refine pow_le_pow_left₀ zero_le ?_ 2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hK_le p.1 p.2)
  have h_agree := hZ.ae_stochIntegral_eq_stochasticIntegralL2
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) hK hK_le hK_mem
  have hL_le : ‖stochasticIntegralL2 (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hZ
      (hK.toL2Predictable hK_mem)‖ₑ ≤ ‖hK.toL2Predictable hK_mem‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (((stochasticIntegralL2
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hZ).le_opNorm _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_stochasticIntegralL2_le hZ).trans
      ContinuousLinearMap.opNorm_lsmul_le)
  generalize stochasticIntegralL2 (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) hZ
    (hK.toL2Predictable hK_mem) = L at h_agree hL_le
  calc ∫⁻ ω, (⨆ t, ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ) ^ 2 ∂P
      = ∫⁻ ω, (⨆ t, ‖(L : ι → Ω → G) t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h_agree] with ω hω
        simp_rw [hω]
    _ ≤ 4 * ‖L‖ₑ ^ 2 := L.lintegral_iSup_sq_le
    _ ≤ 4 * ⨆ t, ∫⁻ ω, ‖Z t ω‖ₑ ^ 2 ∂P := by
        gcongr
        calc ‖L‖ₑ ^ 2 ≤ ‖hK.toL2Predictable hK_mem‖ₑ ^ 2 := by gcongr
          _ ≤ _ := hK_norm.trans hZ.predQuadVariationMeasure_univ_le

/-- For a process `S` with finite variation and a real process `K` with `|K| ≤ 1`, the Stieltjes
integral `∫_{(⊥, t]} K dS` is bounded by the variation of `S` on `[⊥, t]`. -/
lemma enorm_stieltjesIntegralProcess_lsmul_le {S : ι → Ω → G} (hS : HasFiniteVariation S)
    {K : ι → Ω → ℝ} (hK1 : ∀ t ω, |K t ω| ≤ 1) (t : ι) (ω : Ω) :
    ‖stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K S t ω‖ₑ
      ≤ ENNReal.ofReal (variationProcess S ⊥ t ω) := by
  rw [stieltjesIntegralProcess_apply, ← hS.variation_stieltjesMeasureIic_univ ω t]
  refine eNorm_stieltjesIntegral_le.trans ?_
  calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ
        * ∫⁻ x in Ioc ⊥ t, ‖K x ω‖ₑ ∂(stieltjesMeasureIic (S · ω) t).variation
      ≤ 1 * ∫⁻ x in Ioc ⊥ t, 1 ∂(stieltjesMeasureIic (S · ω) t).variation := by
        gcongr with x
        · rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
        · rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_one.2 (hK1 x ω)
    _ ≤ (stieltjesMeasureIic (S · ω) t).variation univ := by
        rw [one_mul, setLIntegral_const, one_mul]
        exact measure_mono (subset_univ _)

/-- For a process `S` with finite variation and real processes `W` and `V` with `|W| ≤ |V|`, the
Stieltjes integral `∫_{(⊥, t]} W dS` is bounded by `∫_{(⊥, T]} |V| d|S|` for `t ≤ T`. -/
lemma enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral {S : ι → Ω → G}
    (hS : HasFiniteVariation S) {W V : ι → Ω → ℝ} (hWV : ∀ t ω, |W t ω| ≤ |V t ω|) {t T : ι}
    (htT : t ≤ T) (ω : Ω) :
    ‖stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) W S t ω‖ₑ
      ≤ ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess S ⊥ · ω)) := by
  rw [stieltjesIntegralProcess_apply]
  refine eNorm_stieltjesIntegral_le.trans ?_
  rw [hS.variation_stieltjesMeasureIic_eq ω t, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Iic, min_self]
  calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)‖ₑ
        * ∫⁻ x in Ioc ⊥ t, ‖W x ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess S ⊥ · ω))
      ≤ 1 * ∫⁻ x in Ioc ⊥ T, ‖V x ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess S ⊥ · ω)) := by
        refine mul_le_mul' ?_ ((lintegral_mono fun x ↦ ?_).trans
          (lintegral_mono_set (Ioc_subset_Ioc_right htT)))
        · rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
        · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hWV x ω)
    _ = _ := one_mul _

/-- The variation of `∫ B (W, dA)` on `[⊥, t]` is at most `‖B‖ ∫_{(⊥, T]} ‖W‖ d|A|` for `t ≤ T`. -/
lemma ofReal_variationProcess_stieltjesIntegralProcess_le (hA : HasFiniteVariation A)
    {W : ι → Ω → E} (hWA : StieltjesIntegrable W A) {t T : ι} (htT : t ≤ T) (ω : Ω) :
    ENNReal.ofReal (variationProcess (stieltjesIntegralProcess B W A) ⊥ t ω)
      ≤ ‖B‖ₑ * ∫⁻ x in Ioc ⊥ T, ‖W x ω‖ₑ ∂(stieltjesMeasureIic (A · ω) T).variation := by
  have hS := hasFiniteVariation_stieltjesIntegralProcess (B := B) hA hWA
  rw [← hS.variation_stieltjesMeasureIic_univ ω t,
    variation_stieltjesMeasureIic_univ (hS.locallyBoundedVariationOn ω) (hS.isRightContinuous ω)]
  have h_eq : (stieltjesIntegralProcess B W A · ω) = stieltjesIntegral B (W · ω) (A · ω) :=
    funext fun s ↦ stieltjesIntegralProcess_apply s ω
  rw [h_eq, ← Icc_bot]
  exact (eVariationOn.mono _ (Icc_subset_Icc_right htT)).trans
    (eVariationOn_stieltjesIntegral_Icc_le (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)
      (hWA ω T) le_rfl)

-- TODO: unused
/-- The supremum of the norm of the stochastic integral of a bounded predictable process against a
semimartingale is almost everywhere measurable. -/
lemma IsSemimartingale.aemeasurable_iSup_enorm_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (h_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    AEMeasurable (fun ω ↦ ⨆ t, ‖stochIntegral B V X 𝓕 P t ω‖ₑ) P := by
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral (B := B) hV h_le
  refine (measurable_iSup_enorm P hY.stronglyAdapted hY.isRightContinuous).aemeasurable.congr ?_
  filter_upwards [hY_eq] with ω hω
  simp_rw [hω]

/-- **Sums of limits in the Émery topology.** -/
lemma TendstoEmery.add {Y₁ Y₂ : ℕ → ι → Ω → G} {Z₁ Z₂ : ι → Ω → G}
    (h₁ : TendstoEmery 𝓕 P Y₁ Z₁) (h₂ : TendstoEmery 𝓕 P Y₂ Z₂)
    (hY₁ : ∀ n, IsSemimartingale (Y₁ n) 𝓕 P) (hY₂ : ∀ n, IsSemimartingale (Y₂ n) 𝓕 P)
    (hZ₁ : IsSemimartingale Z₁ 𝓕 P) (hZ₂ : IsSemimartingale Z₂ 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y₁ n + Y₂ n) (Z₁ + Z₂) := by
  refine ⟨h₁.1.add h₂.1, fun T ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_sum := (h₁.2 T (ε / 2) hε2).add (h₂.2 T (ε / 2) hε2)
  rw [add_zero] at h_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum (fun _ ↦ zero_le)
    fun n ↦ iSup₂_le fun K hK ↦ iSup_le fun hK_le ↦ ?_
  have hK_norm (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  have h_eq : (fun t ω ↦ (Y₁ n + Y₂ n) t ω - (Z₁ + Z₂) t ω)
      = (fun t ω ↦ Y₁ n t ω - Z₁ t ω) + fun t ω ↦ Y₂ n t ω - Z₂ t ω := by
    ext t ω
    simp only [Pi.add_apply]
    abel
  have hD₁ : IsSemimartingale (fun t ω ↦ Y₁ n t ω - Z₁ t ω) 𝓕 P := (hY₁ n).sub hZ₁
  have hD₂ : IsSemimartingale (fun t ω ↦ Y₂ n t ω - Z₂ t ω) 𝓕 P := (hY₂ n).sub hZ₂
  have h_add := hD₁.stochIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ) hD₂ hK
    fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_norm s ω⟩
  rw [h_eq]
  refine le_trans ?_ (add_le_add (le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl))
    (le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl)))
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [h_add] with ω hω (hmem : ε ≤ _)
  simp only [mem_union, mem_ofPred_eq]
  by_contra! hlt
  refine (lt_irrefl ε) (hmem.trans_lt ?_)
  calc ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        ((fun t ω ↦ Y₁ n t ω - Z₁ t ω) + fun t ω ↦ Y₂ n t ω - Z₂ t ω) 𝓕 P t ω‖ₑ
      ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y₁ n t ω - Z₁ t ω) 𝓕 P t ω‖ₑ)
        + ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y₂ n t ω - Z₂ t ω) 𝓕 P t ω‖ₑ := by
        refine iSup₂_le fun t ht ↦ ?_
        rw [hω t]
        exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂_of_le t ht le_rfl)
          (le_iSup₂_of_le t ht le_rfl))
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hlt.1 hlt.2
    _ = ε := ENNReal.add_halves ε

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **Dominated convergence theorem in the Émery topology for Stieltjes integrals**: let `A` be an
adapted process with finite variation, `U` integrable against `dA` and `V' n` predictable processes
with `‖V' n‖ ≤ ‖U‖` converging pointwise to `V`. Then `∫ B (V' n, dA) → ∫ B (V, dA)` in the Émery
topology.

For `|K| ≤ 1`, `∫ K d(∫ B (V' n - V, dA))` is a Stieltjes integral, bounded by the variation of
`∫ B (V' n - V, dA)`, which is at most `‖B‖ ∫ ‖V' n - V‖ d|A|` and tends to `0` by dominated
convergence. -/
lemma tendstoEmery_stieltjesIntegralProcess (hA_ad : StronglyAdapted 𝓕 A)
    (hA : HasFiniteVariation A) {U : ι → Ω → E} (hUA : StieltjesIntegrable U A)
    {V' : ℕ → ι → Ω → E} (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n))
    (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ ‖U t ω‖)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    TendstoEmery 𝓕 P (fun n ↦ stieltjesIntegralProcess B (V' n) A)
      (stieltjesIntegralProcess B V A) := by
  have hV : IsStronglyPredictable 𝓕 V :=
    stronglyMeasurable_of_tendsto atTop hV' (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
  have hV_le (t : ι) (ω : Ω) : ‖V t ω‖ ≤ ‖U t ω‖ :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp (h_lim t ω)) fun n ↦ h_le n t ω
  -- the differences `V' n - V`, dominated by `2 ‖U‖`
  have hW (n : ℕ) : IsStronglyPredictable 𝓕 (V' n - V) := (hV' n).sub hV
  have hW_le (n : ℕ) (t : ι) (ω : Ω) : ‖(V' n - V) t ω‖ ≤ 2 * ‖U t ω‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h_le n t ω) (hV_le t ω))
  have hWA (n : ℕ) : StieltjesIntegrable (V' n - V) A :=
    .of_norm_le hA hUA (hW n).isStronglyProgressive 2 (hW_le n)
  have hS_fv (n : ℕ) := hasFiniteVariation_stieltjesIntegralProcess (B := B) hA (hWA n)
  have hS_ad (n : ℕ) : StronglyAdapted 𝓕 (stieltjesIntegralProcess B (V' n - V) A) :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_ad hA (hW n) (hWA n)
  have h_sub (n : ℕ) : (fun t ω ↦ stieltjesIntegralProcess B (V' n) A t ω
      - stieltjesIntegralProcess B V A t ω) = stieltjesIntegralProcess B (V' n - V) A := by
    have h := stieltjesIntegralProcess_add_left (B := B) (hWA n)
      (.of_norm_le hA hUA hV.isStronglyProgressive 1 (by simpa using hV_le))
    rw [sub_add_cancel] at h
    ext t ω
    rw [h, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]
  refine ⟨?_, fun T ε hε ↦ ?_⟩
  · simp only [stieltjesIntegralProcess_bot]
    exact tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  -- the variations `v n` of `∫ B (V' n - V, dA)` on `[⊥, T]` converge to `0`
  set v : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (variationProcess (stieltjesIntegralProcess B (V' n - V) A) ⊥ T ω)
  have hv_lim (ω : Ω) : Tendsto (fun n ↦ v n ω) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (fun x ↦ 2 * ‖U x ω‖ₑ)
      (F := fun n x ↦ ‖(V' n - V) x ω‖ₑ) (f := 0)
      (μ := ((stieltjesMeasureIic (A · ω) T).variation).restrict (Ioc ⊥ T))
      (fun n ↦ ((hW n).isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA ω
        T).restrict.eNorm) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_ (ae_of_all _ fun x ↦ ?_)
    · have h' := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) h (Or.inr eNorm_ne_top)
      simp only [Pi.zero_apply, lintegral_zero, mul_zero] at h'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun n ↦ zero_le)
        fun n ↦ ofReal_variationProcess_stieltjesIntegralProcess_le hA (hWA n) le_rfl ω
    · change ‖(V' n - V) x ω‖ₑ ≤ 2 * ‖U x ω‖ₑ
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (hW_le n x ω)
    · rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_ne_top (by simp)
        (ne_top_of_le_ne_top (hUA ω T).2.ne (setLIntegral_le_lintegral _ _))
    · simpa using ((h_lim x ω).sub_const (V x ω)).eNorm
  have hv_meas (n : ℕ) : Measurable (v n) :=
    (((hS_ad n).measurable_variationProcess_of_continuousWithinAt_Ioi
      (fun ω ↦ (hS_fv n).isRightContinuous ω) bot_le).mono (𝓕.le T) le_rfl).ennreal_ofReal
  have hP : Tendsto (fun n ↦ P {ω | ε ≤ v n ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (L := atTop)
      (A := ∅) (As := fun n ↦ {ω | ε ≤ v n ω}) MeasurableSet.empty
      (fun n ↦ measurableSet_le measurable_const (hv_meas n)) (ae_of_all _ fun ω ↦ ?_)
    · simpa using h
    · filter_upwards [(hv_lim ω).eventually (gt_mem_nhds hε)] with n hn
      simp [not_le.2 hn]
  -- for `|K| ≤ 1`, the integral against `∫ B (V' n - V, dA)` is bounded by `v n`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP (fun _ ↦ zero_le)
    fun n ↦ iSup₂_le fun K hK ↦ iSup_le fun hK1 ↦ ?_
  rw [h_sub n]
  refine measure_mono_ae ?_
  filter_upwards [(hS_fv n).stochIntegral_ae_eq_stieltjesIntegralProcess
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (P := P) (hS_ad n) hK fun ω t ↦
      (IsControlIntegrable.of_bound (A := variationProcess _ ⊥) hK fun t ω ↦
        (Real.norm_eq_abs _).trans_le (hK1 t ω)).lintegral_ne_top ω t] with ω hω (hmem : ε ≤ _)
  refine hmem.trans (iSup₂_le fun t ht ↦ ?_)
  rw [hω t]
  exact (enorm_stieltjesIntegralProcess_lsmul_le (hS_fv n) hK1 t ω).trans
    (ENNReal.ofReal_le_ofReal ((hS_fv n).monotone_variationProcess ω ht))

/-- **Dominated convergence theorem in the Émery topology**: let `U` be integrable for a
decomposition of `X` and let `V' n` be predictable processes with `‖V' n‖ ≤ ‖U‖` converging
pointwise to `V`. If `Y' n` and `Y` are semimartingales indistinguishable from `∫ B (V' n, dX)` and
`∫ B (V, dX)`, then `Y' n → Y` in the Émery topology.

Let `X = X_⊥ + N + A` be a decomposition for `U`. The integrals against `dN` converge by the
dominated convergence theorem for a control process of `N` for which `U` is integrable
(`tendstoEmery_stochIntegral`), and the Stieltjes integrals against `dA` by
`tendstoEmery_stieltjesIntegralProcess`. -/
theorem IsSemimartingale.tendstoEmery_decompositionIntegral (hX : IsSemimartingale X 𝓕 P)
    {U : ι → Ω → E} (hU : IsDecompositionIntegrable U X 𝓕 P) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ ‖U t ω‖)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω)))
    {Y' : ℕ → ι → Ω → G} {Y : ι → Ω → G} (hY' : ∀ n, IsSemimartingale (Y' n) 𝓕 P)
    (hY'_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y' n t ω = ((V' n) ●ᵈ[B; 𝓕, P] X) t ω)
    (hY : IsSemimartingale Y 𝓕 P)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = (V ●ᵈ[B; 𝓕, P] X) t ω) :
    TendstoEmery 𝓕 P Y' Y := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA_ad, hA, hXNA, hU_pred, hUN, hUA⟩ := hU
  have hV : IsStronglyPredictable 𝓕 V :=
    stronglyMeasurable_of_tendsto atTop hV' (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
  have hV_le (t : ι) (ω : Ω) : ‖V t ω‖ ≤ ‖U t ω‖ :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp (h_lim t ω)) fun n ↦ h_le n t ω
  -- for `W` dominated by `U`, `∫ B (W, dA)` is a semimartingale, and subtracting it from a version
  -- of `∫ B (W, dX)` gives a version of `∫ B (W, dN)`
  have h_dec {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W) (hWU : ∀ t ω, ‖W t ω‖ ≤ ‖U t ω‖)
      {Z : ι → Ω → G} (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = (W ●ᵈ[B; 𝓕, P] X) t ω) :
      IsSemimartingale (stieltjesIntegralProcess B W A) 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t,
        (Z - stieltjesIntegralProcess B W A) t ω = stochIntegral B W N 𝓕 P t ω := by
    have hWA : StieltjesIntegrable W A :=
      .of_norm_le hA hUA hW.isStronglyProgressive 1 (by simpa using hWU)
    refine ⟨(hasFiniteVariation_stieltjesIntegralProcess hA hWA).isSemimartingale
      (stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_ad hA hW hWA), ?_⟩
    filter_upwards [hZ_eq, hX.decompositionIntegral_indistinguishable (B := B) hN hN_ad hN_cadlag
      hA_ad hA hXNA hW (ae_lintegral_ne_top_of_norm_le hUN hWU) hWA] with ω h₁ h₂ t
    rw [Pi.sub_apply, Pi.sub_apply, h₁ t, h₂ t, add_sub_cancel_right]
  choose hS' hY'_dec using fun n ↦ h_dec (hV' n) (h_le n) (hY'_eq n)
  obtain ⟨hS, hY_dec⟩ := h_dec hV hV_le hY_eq
  -- a control process of `N` for which `U` is integrable
  obtain ⟨s, hs_sub, -, hs0⟩ := exists_measurable_superset_of_null (ae_iff.1
    (hN.ae_lintegral_predQuadVariation_add_jumpSqSumReal_ne_top hN_cadlag hU_pred hUN))
  have h_mart := tendstoEmery_stochIntegral (fun ω ↦ (hN_cadlag ω).isRightContinuous)
    (fun t ↦ (hN_ad t).mono (𝓕.le t)) (hN.isControlProcess_ite (B := B) hN_ad hN_cadlag hs0) hV'
    (isControlIntegrable_ite (B₀ := B) hU_pred fun ω hω ↦ not_not.1 fun h ↦ hω (hs_sub h)).norm
    h_le h_lim (Y := fun n ↦ Y' n - stieltjesIntegralProcess B (V' n) A)
    (fun n ↦ ((hY' n).sub (hS' n)).isRightContinuous)
    (fun n ↦ ((hY' n).sub (hS' n)).stronglyMeasurable) hY'_dec (hY.sub hS).isRightContinuous
    (hY.sub hS).stronglyMeasurable hY_dec
  simpa only [sub_add_cancel] using h_mart.add
    (tendstoEmery_stieltjesIntegralProcess hA_ad hA hUA hV' h_le h_lim)
    (fun n ↦ (hY' n).sub (hS' n)) hS' (hY.sub hS) hS

/-- **Convergence in the Émery topology implies convergence in ucp**, for semimartingales: the
integral of `K = 1_{(⊥, ∞)}` against `Y n - Y'` is `Y n - Y' - (Y n ⊥ - Y' ⊥)`. -/
lemma TendstoEmery.tendstoUcp {Y : ℕ → ι → Ω → G} {Y' : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Y') (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY' : IsSemimartingale Y' 𝓕 P) :
    TendstoUcp P Y Y' := by
  intro T ε hε
  set K : ι → Ω → ℝ := fun (s : ι) _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hK_def
  have hK : IsStronglyPredictable 𝓕 K :=
    StronglyMeasurable.ite (isStoppingTime_const' 𝓕 ⊥).measurableSet_predictable_setOf_le
      stronglyMeasurable_const stronglyMeasurable_const
  have hK1 (t : ι) (ω : Ω) : |K t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- the bound for each `n`
  have h_le (n : ℕ) : P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Y' t ω‖ₑ}
      ≤ P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ}
        + P {ω | ε / 2 ≤ edist (Y n ⊥ ω) (Y' ⊥ ω)} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [((hY n).sub hY').ae_stochIntegral_const (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (1 : ℝ)] with ω hω hεω
    by_contra h_not
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hεω
    refine (lt_of_le_of_lt (iSup₂_le fun t _ ↦ ?_) (ENNReal.add_lt_add h_not.1 h_not.2)).not_ge
      (hεω.trans_eq' (ENNReal.add_halves ε).symm)
    have h_eq := hω t
    simp only [ContinuousLinearMap.lsmul_apply, one_smul, Pi.sub_apply] at h_eq
    calc ‖Y n t ω - Y' t ω‖ₑ
        = ‖(Y n t ω - Y' t ω - (Y n ⊥ ω - Y' ⊥ ω)) + (Y n ⊥ ω - Y' ⊥ ω)‖ₑ := by
          rw [sub_add_cancel]
      _ ≤ ‖Y n t ω - Y' t ω - (Y n ⊥ ω - Y' ⊥ ω)‖ₑ + ‖Y n ⊥ ω - Y' ⊥ ω‖ₑ := eNorm_add_le _ _
      _ ≤ _ := by
          rw [← h_eq, eDist_eq_eNorm_sub]
          gcongr
          exact le_iSup₂ (f := fun (s : ι) (_ : s ≤ T) ↦ ‖stochIntegral
            (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P s ω‖ₑ) t ‹_›
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) h_le
  have h₁ : Tendsto (fun n ↦ P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T (ε / 2) hε2)
      (fun _ ↦ zero_le) fun n ↦ ?_
    exact le_iSup₂ (f := fun K' (_ : IsStronglyPredictable 𝓕 K') ↦ ⨆ (_ : ∀ t ω, |K' t ω| ≤ 1),
    P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K'
      (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P t ω‖ₑ}) K hK |>.trans' (le_iSup_of_le hK1 le_rfl)
  simpa using h₁.add (h.1 (ε / 2) hε2)

/-- A sequence of semimartingales converging in the Émery topology to a semimartingale is a Cauchy
sequence in the Émery topology. -/
lemma TendstoEmery.cauchyEmery {Y : ℕ → ι → Ω → G} {Y' : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Y') (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY' : IsSemimartingale Y' 𝓕 P) :
    CauchyEmery 𝓕 P Y := by
  have h_prod {g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun p : ℕ × ℕ ↦ g p.1 + g p.2) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa using (hg.comp tendsto_fst).add (hg.comp tendsto_snd)
  have h_half {a b ε : ℝ≥0∞} (h : ε ≤ a + b) : ε / 2 ≤ a ∨ ε / 2 ≤ b := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have := h.trans_lt (ENNReal.add_lt_add hcon.1 hcon.2)
    rw [ENNReal.add_halves] at this
    exact lt_irrefl ε this
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h_prod (h.1 (ε / 2) (ENNReal.half_pos hε.ne'))) (fun _ ↦ zero_le) fun p ↦ ?_
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    exact h_half ((show ε ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω) from hω).trans
      (edist_triangle_right _ _ _))
  have hD (n : ℕ) : IsSemimartingale (fun t ω ↦ Y n t ω - Y' t ω) 𝓕 P := (hY n).sub hY'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h_prod (h.2 T (ε / 2) (ENNReal.half_pos hε.ne'))) (fun _ ↦ zero_le) fun p ↦ ?_
  refine iSup₂_le fun K hK ↦ iSup_le fun hK1 ↦ ?_
  -- `∫ K d(Y n - Y m) = ∫ K d(Y n - Y') - ∫ K d(Y m - Y')`
  obtain ⟨C₁, hC₁⟩ := (hD p.1).exists_isControlProcess
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  obtain ⟨C₂, hC₂⟩ := (hD p.2).exists_isControlProcess
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  have h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) := fun ω t ↦
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK1 s ω)⟩
  have h_sub := (ProbabilityTheory.stochIntegral_sub_right (hD p.1).isRightContinuous
    (hD p.1).stronglyMeasurable (hD p.2).isRightContinuous (hD p.2).stronglyMeasurable hC₁ hC₂
    (.of_bddAbove hK h_bdd) (.of_bddAbove hK h_bdd)).2
  have h_eq : (fun t ω ↦ Y p.1 t ω - Y' t ω) - (fun t ω ↦ Y p.2 t ω - Y' t ω)
      = fun t ω ↦ Y p.1 t ω - Y p.2 t ω := by
    ext t ω
    simp
  rw [h_eq] at h_sub
  set S₁ := {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
    (fun t ω ↦ Y p.1 t ω - Y' t ω) 𝓕 P t ω‖ₑ}
  set S₂ := {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
    (fun t ω ↦ Y p.2 t ω - Y' t ω) 𝓕 P t ω‖ₑ}
  refine (measure_mono_ae (t := S₁ ∪ S₂) ?_).trans
    ((measure_union_le S₁ S₂).trans (add_le_add ?_ ?_))
  · filter_upwards [h_sub] with ω hω h_mem
    refine h_half ((show ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      K (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω‖ₑ from h_mem).trans
      (iSup₂_le fun t ht ↦ ?_))
    rw [hω t]
    exact eNorm_sub_le.trans (add_le_add
      (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ Y p.1 t ω - Y' t ω) 𝓕 P t ω‖ₑ) t ht)
      (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ Y p.2 t ω - Y' t ω) 𝓕 P t ω‖ₑ) t ht))
  · apply le_iSup₂_of_le K hK
    apply le_iSup_of_le hK1
    exact le_rfl
  · apply le_iSup₂_of_le K hK
    apply le_iSup_of_le hK1
    exact le_rfl

-- TODO: unused
/-- **The integrals of the truncations of an integrable process form a Cauchy sequence in the Émery
topology**, for a semimartingale with values in a Hilbert space: they converge to `∫ V dX`
(`IsSemimartingale.tendstoEmery_decompositionIntegral`). -/
theorem IsSemimartingale.cauchyEmery_of_isDecompositionIntegrable (hX : IsSemimartingale X 𝓕 P)
    {V : ι → Ω → ℝ} (hVX : IsDecompositionIntegrable V X 𝓕 P) {Y : ℕ → ι → Ω → F}
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    CauchyEmery 𝓕 P Y := by
  have hV := hVX.isStronglyPredictable
  obtain ⟨Z, hZ, hZ_eq⟩ := hX.exists_isSemimartingale_decompositionIntegral
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) hVX
  refine (hX.tendstoEmery_decompositionIntegral hVX
    (V' := fun n t ω ↦ if |V t ω| ≤ n then V t ω else 0) (fun n ↦ hV.ite_abs_le n)
    (fun n t ω ↦ ?_) (fun t ω ↦ ?_) hY (fun n ↦ ?_) hZ hZ_eq).cauchyEmery hY hZ
  · split_ifs <;> simp
  · obtain ⟨N, hN⟩ := exists_nat_ge |V t ω|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [hN.trans (Nat.cast_le.2 hn)]
  · filter_upwards [hY_eq n, hX.decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (hV.ite_abs_le n)
      fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ Real.norm_ite_abs_le_le n.cast_nonneg⟩] with ω h1 h2 t
    rw [h1 t, h2 t]

/-! ### Boundedness and Cauchy sequences in ucp -/

/-- **Boundedness of the integrals against a semimartingale**: for every `T` and `δ > 0` there is
`a < ∞` such that `P(sup_{t ≤ T} ‖(∫ K dZ)_t‖ ≥ a) ≤ δ` for every predictable real process `K`
with `|K| ≤ 1`. This follows from the inequality of Lenglart type
`ProbabilityTheory.measure_le_iSup_stochIntegral_le` for a control process of `Z`. -/
lemma IsSemimartingale.exists_measure_le_iSup_stochIntegral_le {Z : ι → Ω → G}
    (hZ : IsSemimartingale Z 𝓕 P) (T : ι) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K → (∀ t ω, |K t ω| ≤ 1) →
      P {ω | a ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ} ≤ δ := by
  obtain ⟨C, hC⟩ := hZ.exists_isControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- the control at time `T` is finite, so `P(n ≤ C_T²) → 0`
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (C T ω) ^ 2
  have hf_meas : Measurable f :=
    (((hC.adapted T).mono (𝓕.le T) le_rfl).ennreal_ofReal).pow_const 2
  have h_lim : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ≥0∞) ≤ f ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ ↦ {ω | (n : ℝ≥0∞) ≤ f ω})
      (fun n ↦ (measurableSet_le measurable_const hf_meas).nullMeasurableSet)
      (fun n m hnm ω (hω : (m : ℝ≥0∞) ≤ f ω) ↦ (Nat.cast_le.2 hnm).trans hω)
      ⟨0, measure_ne_top _ _⟩
    have h_empty : (⋂ n : ℕ, {ω | (n : ℝ≥0∞) ≤ f ω}) = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top :
        f ω ≠ ∞)
      exact absurd (mem_iInter.1 hω n) (not_le.2 hn)
    rw [h_empty, measure_empty] at h
    exact h
  obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_atTop_zero.1 h_lim) (δ / 2) hδ2
  -- the first term of the inequality of Lenglart type
  obtain ⟨m₀, hm₀⟩ := (ENNReal.tendsto_atTop_zero.1 (ENNReal.tendsto_div_natCast_sq_nhds_zero
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n₀) (measure_ne_top P univ)))) (δ / 2) hδ2
  refine ⟨(max m₀ 1 : ℕ), ENNReal.natCast_ne_top _, fun K hK hK1 ↦ ?_⟩
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have h_pos : ((max m₀ 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  refine (ProbabilityTheory.measure_le_iSup_stochIntegral_le hZ.isRightContinuous
    hZ.stronglyMeasurable hC (IsControlIntegrable.of_bound hK hK_le) T h_pos
    (ENNReal.natCast_ne_top _) n₀).trans ?_
  calc (n₀ : ℝ≥0∞) * P univ / ((max m₀ 1 : ℕ) : ℝ≥0∞) ^ 2
        + P {ω | (n₀ : ℝ≥0∞) ≤ ENNReal.ofReal (C T ω) *
          ∫⁻ s in Ioc ⊥ T, ‖K s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (C · ω))}
      ≤ δ / 2 + δ / 2 := by
        refine add_le_add (hm₀ _ (le_max_left _ _)) ?_
        · refine (measure_mono fun ω hω ↦ ?_).trans (hn₀ n₀ le_rfl)
          refine (show (n₀ : ℝ≥0∞) ≤ _ from hω).trans ?_
          change _ ≤ ENNReal.ofReal (C T ω) ^ 2
          rw [sq]
          gcongr
          calc ∫⁻ s in Ioc ⊥ T, ‖K s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (C · ω))
              ≤ ∫⁻ s in Ioc ⊥ T, 1 ∂(stieltjesMeasureOfMono (C · ω)) := by
                refine lintegral_mono fun s ↦ ?_
                rw [← one_pow (M := ℝ≥0∞) 2]
                refine pow_le_pow_left₀ zero_le ?_ 2
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_one.2 (hK_le s ω)
            _ ≤ ENNReal.ofReal (C T ω) := by
                rw [setLIntegral_const, one_mul,
                  stieltjesMeasureOfMono_Ioc (hC.monotone ω) (hC.isRightContinuous ω)]
                exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hC.nonneg ⊥ ω))
    _ = δ := ENNReal.add_halves δ

-- TODO: unused
/-- **Boundedness along a Cauchy sequence in the Émery topology**: if the semimartingales `Y n`
form a Cauchy sequence in the Émery topology, then for every `T` and `δ > 0` there is `a < ∞` such
that `P(sup_{t ≤ T} ‖(∫ K dY n)_t‖ ≥ a) ≤ δ` for every `n` and every predictable real process `K`
with `|K| ≤ 1`. -/
lemma CauchyEmery.exists_measure_le_iSup_stochIntegral_le {Y : ℕ → ι → Ω → G}
    (h : CauchyEmery 𝓕 P Y) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (T : ι) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ n, ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K →
      (∀ t ω, |K t ω| ≤ 1) → P {ω | a ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ} ≤ δ := by
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- a rank after which the integrals against the differences are small
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.2 T 1 one_pos).eventually (ge_mem_nhds hδ2))
  set N₀ := max N.1 N.2
  -- bounds for each process
  choose a ha_top ha using fun n ↦ (hY n).exists_measure_le_iSup_stochIntegral_le T hδ2
  set A := (Finset.range (N₀ + 1)).sup a
  have hA_top : A ≠ ∞ :=
    ((Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).2
      fun n _ ↦ (ha_top n).lt_top).ne
  refine ⟨A + 1, ENNReal.add_ne_top.2 ⟨hA_top, ENNReal.one_ne_top⟩, fun n K hK hK1 ↦ ?_⟩
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  have ha_le {m : ℕ} (hm : m ≤ N₀) : a m ≤ A := Finset.le_sup (Finset.mem_range.2 (by omega))
  by_cases hn : n ≤ N₀
  · refine (measure_mono ?_).trans ((ha n K hK hK1).trans ENNReal.half_le_self)
    intro ω hω
    exact ((ha_le hn).trans le_self_add).trans hω
  rw [not_le] at hn
  -- the integral against `Y n` is the sum of the integrals against `Y n - Y N₀` and `Y N₀`
  have h_diff : P {ω | 1 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
      (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ} ≤ δ / 2 := by
    have := hN (n, N₀) ⟨(le_max_left _ _).trans hn.le, le_max_right _ _⟩
    simp only at this
    refine le_trans ?_ this
    apply le_iSup₂_of_le K hK
    apply le_iSup_of_le hK1
    exact le_rfl
  have hD : IsSemimartingale (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P := (hY n).sub (hY N₀)
  have h_add := hD.stochIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ) (hY N₀) hK hK_bdd
  have h_eq : (fun t ω ↦ Y n t ω - Y N₀ t ω) + Y N₀ = Y n := by
    ext t ω
    simp
  rw [h_eq] at h_add
  have h_sub : ∀ᵐ ω ∂P, ω ∈ {ω | A + 1 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ} →
      ω ∈ {ω | 1 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ}
        ∪ {ω | a N₀ ≤ ⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ} := by
    filter_upwards [h_add] with ω hω hmem
    by_contra h_not
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hmem
    refine absurd hmem (not_le.2 ?_)
    calc ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ
        ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
            (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ)
          + ⨆ (t : ι) (_ : t ≤ T),
            ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ := by
          refine iSup₂_le fun t ht ↦ ?_
          rw [hω t]
          exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂ (f := fun t (_ : t ≤ T) ↦
            ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
              (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ) t ht)
            (le_iSup₂ (f := fun t (_ : t ≤ T) ↦
              ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ) t ht))
      _ < 1 + a N₀ := ENNReal.add_lt_add h_not.1 h_not.2
      _ ≤ A + 1 := by
          rw [add_comm]
          exact add_le_add_left (ha_le (le_refl _)) _
  calc P {ω | A + 1 ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ}
      ≤ δ / 2 + δ / 2 := (measure_mono_ae h_sub).trans ((measure_union_le _ _).trans
        (add_le_add h_diff (ha N₀ K hK hK1)))
    _ = δ := ENNReal.add_halves δ

/-- Along a Cauchy sequence of semimartingales in the Émery topology, the increments
`Y n - Y n ⊥` form a Cauchy sequence for the convergence uniformly on compacts in probability. -/
lemma CauchyEmery.tendsto_measure_iSup_sub {Y : ℕ → ι → Ω → G} (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖(Y p.1 t ω - Y p.1 ⊥ ω) - (Y p.2 t ω - Y p.2 ⊥ ω)‖ₑ}) atTop (𝓝 0) := by
  set K₁ : ι → Ω → ℝ := fun s _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hK₁_def
  have h_eq : uncurry K₁ = (({⊥} : Set ι) ×ˢ (univ : Set Ω))ᶜ.indicator 1 := by
    ext ⟨s, ω⟩
    by_cases hs : s = ⊥ <;> simp [hK₁_def, hs]
  have hK₁ : IsStronglyPredictable 𝓕 K₁ := by
    rw [IsStronglyPredictable, h_eq]
    exact stronglyMeasurable_one.indicator
      (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).compl
  have hK₁1 (t : ι) (ω : Ω) : |K₁ t ω| ≤ 1 := by
    simp only [hK₁_def]
    split_ifs <;> simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T ε hε)
    (fun _ ↦ zero_le) fun p ↦ ?_
  refine (measure_mono_ae ?_).trans (le_iSup₂_of_le K₁ hK₁ (le_iSup_of_le hK₁1 le_rfl))
  filter_upwards [((hY p.1).sub (hY p.2)).ae_stochIntegral_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (1 : ℝ)] with ω hω hmem
  refine (show ε ≤ _ from hmem).trans (le_of_eq (iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_))
  have hω' : stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K₁
      (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω
      = ContinuousLinearMap.lsmul ℝ ℝ (1 : ℝ) ((Y p.1 - Y p.2) t ω - (Y p.1 - Y p.2) ⊥ ω) :=
    hω t
  rw [hω']
  simp only [Pi.sub_apply, ContinuousLinearMap.lsmul_apply, one_smul]
  congr 1
  abel

omit [MeasurableSpace ι] [BorelSpace ι] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- A sequence of processes which is Cauchy for the convergence uniformly on compacts in
probability has a subsequence which is almost surely uniformly Cauchy on every `Iic T`. -/
lemma exists_subseq_ae_uniformCauchySeqOn {Z : ℕ → ι → Ω → G}
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Z p.1 t ω - Z p.2 t ω‖ₑ}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun k t ↦ Z (φ k) t ω) atTop (Iic T) := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set e : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 / 2) ^ k) with he_def
  have he_pos (k : ℕ) : 0 < e k := ENNReal.ofReal_pos.2 (by positivity)
  -- ranks after which the processes are close on `Iic (u k)` with high probability
  have hN (k : ℕ) : ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      P {ω | e k ≤ ⨆ (t : ι) (_ : t ≤ u k), ‖Z n t ω - Z m t ω‖ₑ} ≤ e k := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((h (u k) (e k) (he_pos k)).eventually (ge_mem_nhds (he_pos k)))
    exact ⟨max N.1 N.2, fun n m hn hm ↦
      hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩⟩
  choose N hN using hN
  set φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun k φk ↦ max (N (k + 1)) (φk + 1)) k
  have hφ_succ (k : ℕ) : φ (k + 1) = max (N (k + 1)) (φ k + 1) := rfl
  have hφ_ge (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hφ_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  -- Borel-Cantelli
  set E : ℕ → Set Ω :=
    fun k ↦ {ω | e k ≤ ⨆ (t : ι) (_ : t ≤ u k), ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ}
  have hE (k : ℕ) : P (E k) ≤ e k :=
    hN k _ _ ((hφ_ge k).trans (hφ_mono.monotone (Nat.le_succ k))) (hφ_ge k)
  have h_sum : ∑' k, P (E k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
    rw [he_def, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero h_sum)]
    with ω hω T
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hω.and (hu.eventually_ge_atTop T))
  -- the increments are small after `k₀`
  have h_step (k : ℕ) (hk : k₀ ≤ k) (t : ι) (ht : t ≤ T) :
      dist (Z (φ k) t ω) (Z (φ (k + 1)) t ω) < (1 / 2) ^ k := by
    obtain ⟨hk_E, hk_T⟩ := hk₀ k hk
    have h_lt : ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ < e k :=
      lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ u k) ↦
        ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ) t (ht.trans hk_T)) (not_le.1 hk_E)
    rw [dist_comm, ← edist_lt_ofReal, eDist_eq_eNorm_sub]
    exact h_lt
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have h_bound {m n : ℕ} (hmn : m ≤ n) (hm : max k₀ n₀ ≤ m) (t : ι) (ht : t ≤ T) :
      dist (Z (φ m) t ω) (Z (φ n) t ω) < ε := by
    calc dist (Z (φ m) t ω) (Z (φ n) t ω)
        ≤ ∑ i ∈ Finset.Ico m n, dist (Z (φ i) t ω) (Z (φ (i + 1)) t ω) :=
          dist_le_Ico_sum_dist (fun k ↦ Z (φ k) t ω) hmn
      _ ≤ ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i hi ↦
          (h_step i ((le_max_left _ _).trans (hm.trans (Finset.mem_Ico.1 hi).1)) t ht).le
      _ ≤ 2 * (1 / 2) ^ m := sum_Ico_geometric_two_le m n
      _ ≤ 2 * (1 / 2) ^ n₀ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) ((le_max_right _ _).trans hm)) (by norm_num)
      _ < ε := by linarith
  refine ⟨max k₀ n₀, fun m hm n hn t ht ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact h_bound hmn hm t ht
  · rw [dist_comm]
    exact h_bound hnm hn t ht

end ProbabilityTheory
