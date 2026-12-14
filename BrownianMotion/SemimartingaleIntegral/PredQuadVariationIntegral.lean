/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.Decomposition
public import BrownianMotion.SemimartingaleIntegral.MaximalClass
public import BrownianMotion.SemimartingaleIntegral.WeightedBessel

/-!
# Predictable quadratic variation of integrals of unbounded integrands

Let `M` be a locally square-integrable martingale with values in a Hilbert space and `V` a
predictable process with `∫_{(⊥, t]} ‖V‖² d⟨M⟩ < ∞` almost surely for every `t` (the class
`L²_loc(M)`). Then `V ∈ L(M)` for every bilinear map `B`, the integral `∫ B (V, dM)` is a locally
square-integrable martingale, and `⟨∫ B (V, dM)⟩ = ∫ ‖V‖² d⟨M⟩` when `‖B v x‖ = ‖v‖ ‖x‖`.

This extends `IsLocallySquareIntegrable.ae_stieltjesIntegralProcess_eq_predQuadVariation` from
bounded to unbounded integrands.

## Main statements

* `IsLocallySquareIntegrable.ae_ofReal_predQuadVariation_semimartIntegral_le`: for a bounded
  predictable `W`, `⟨∫ B (W, dM)⟩_t ≤ 2 ‖B‖² ∫_{(⊥, t]} ‖W‖² d⟨M⟩`.
* `IsLocallySquareIntegrable.isSemimartIntegrable_of_lintegral_predQuadVariation_ne_top`:
  `V ∈ L(M)` and `∫ B (V, dM)` is a locally square-integrable martingale, for every `B`.
* `IsLocallySquareIntegrable.ae_ofReal_predQuadVariation_semimartIntegral`:
  `⟨∫ B (V, dM)⟩_t = ∫_{(⊥, t]} ‖V‖² d⟨M⟩` when `‖B v x‖ = ‖v‖ ‖x‖`.
* `IsLocallySquareIntegrable.predQuadVariation_semimartIntegral`: the three statements for a real
  integrand `V` and the scalar multiplication, `⟨∫ V dM⟩_t = ∫_{(⊥, t]} V² d⟨M⟩`.

## Implementation notes

The integrability is `IsLocallySquareIntegrable.isSemimartIntegrable`, whose condition
`∫ ‖V‖² d⟨M⟩ < ∞` implies `∫ ‖V‖² d(⟨M⟩ + ∑ ‖ΔM‖²) < ∞` by the weighted Bessel inequality
(`WeightedBessel.lean`).

The identity `⟨Y⟩ = ∫ ‖V‖² d⟨M⟩` for `Y = ∫ B (V, dM)` does not go through limits of martingales.
By associativity, the integral of the truncation `V 1_{‖V‖ ≤ n}` against `M` is the integral of the
bounded process `1_{‖V‖ ≤ n}` against `Y`. The bounded case, applied to `M` and to `Y`, computes its
predictable quadratic variation in two ways:
`∫_{(⊥, t]} 1_{‖V‖ ≤ n} d⟨Y⟩ = ∫_{(⊥, t]} ‖V‖² 1_{‖V‖ ≤ n} d⟨M⟩`. Monotone convergence in `n`
concludes, on both sides.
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
  {B : E →L[ℝ] F →L[ℝ] G} {N : ι → Ω → F} {V : ι → Ω → E}

/-! ### Auxiliary lemmas -/

/-- For a real number `x`, `‖x‖ₑ ^ 2 = ofReal (x ^ 2)`. -/
private lemma enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- **The predictable quadratic variation of the integral of a truncation is dominated**: for an
adapted locally square-integrable martingale `N` with càdlàg paths and a bounded predictable process
`W`, almost surely `⟨∫ B (W, dN)⟩_t ≤ 2 ‖B‖² ∫_{(⊥, t]} ‖W‖² d⟨N⟩` for every `t`. This is
`IsLocallySquareIntegrable.ae_monotone_sub_predQuadVariation_add`, with a zero second integral. -/
-- TODO: unused
lemma IsLocallySquareIntegrable.ae_ofReal_predQuadVariation_semimartIntegral_le
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W)
    {C : ℝ} (hW_le : ∀ t ω, ‖W t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (predQuadVariation (W ●[B; 𝓕, P] N) P 𝓕 t ω)
      ≤ 2 * ‖B‖ₑ ^ 2 * ∫⁻ s in Ioc ⊥ t, ‖W s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) := by
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  have hYs : IsSemimartingale (W ●[B; 𝓕, P] N) 𝓕 P := isSemimartingale_semimartIntegral
  have hY : IsLocallySquareIntegrable (W ●[B; 𝓕, P] N) 𝓕 P :=
    hN.isLocallySquareIntegrable_semimartIntegral hN_ad hN_cadlag hW hW_le
  have hW_le' (t : ι) (ω : Ω) : ‖W t ω‖ ≤ max C 0 := (hW_le t ω).trans (le_max_left _ _)
  -- the second integral, of `0` against `0`
  have h₀ : IsLocallySquareIntegrable (fun _ _ ↦ (0 : F)) 𝓕 P :=
    isLocallySquareIntegrable_const_of_stronglyMeasurable stronglyMeasurable_const
  have h_mono := hN.ae_monotone_sub_predQuadVariation_add (B := B) hN_ad hN_cadlag h₀
    (stronglyAdapted_zero F 𝓕) (fun _ ↦ IsCadlag.const) hW
    (V₂ := fun _ _ ↦ (0 : E)) stronglyMeasurable_const hW_le'
    (fun _ _ ↦ by simp) hY hYs.isCadlag (by
      filter_upwards [hNs.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hW
        fun ω t ↦ ⟨C, by rintro _ ⟨s, -, rfl⟩; exact hW_le s ω⟩] with ω hω t
      rw [hω t, stochIntegral_const_right, Pi.zero_apply, Pi.zero_apply, add_zero])
  obtain ⟨-, -, hS_eq, -, -⟩ :=
    isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) N hW hW_le
  filter_upwards [h_mono] with ω hω t
  have h := hω (bot_le (a := t))
  simp only [stieltjesIntegralProcess_apply, stieltjesIntegral_bot, predQuadVariation_bot_apply,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    sub_zero] at h
  rw [show (fun _ : ι ↦ (0 : ℝ)) = 0 from rfl, stieltjesIntegral_zero_left, add_zero,
    sub_nonneg] at h
  rw [← hS_eq t ω, stieltjesIntegralProcess_apply, ← ofReal_norm, ← ENNReal.ofReal_pow
    (norm_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- **Integrands against a locally square-integrable martingale**: for an adapted locally
square-integrable martingale `N` with càdlàg paths and a predictable process `V` with almost surely
`∫ ‖V‖² d⟨N⟩ < ∞` on every interval `(⊥, t]`, `V ∈ L(N)` and `∫ B (V, dN)` is a locally
square-integrable martingale. This combines `IsLocallySquareIntegrable.isSemimartIntegrable` and
`IsLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_of_ae`. -/
theorem IsLocallySquareIntegrable.isSemimartIntegrable_of_lintegral_predQuadVariation_ne_top
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞) :
    IsSemimartIntegrable B V N 𝓕 P ∧ IsLocallySquareIntegrable (V ●[B; 𝓕, P] N) 𝓕 P := by
  obtain ⟨hVI, hV_eq⟩ := hN.isSemimartIntegrable (B := B) hN_ad hN_cadlag hV hVN
  obtain ⟨Y, hY, -, -, -, hY_eq⟩ :=
    hN.exists_isLocallySquareIntegrable_stochIntegral_of_ae (B := B) hN_ad hN_cadlag hV hVN
  have hVs : IsSemimartingale (V ●[B; 𝓕, P] N) 𝓕 P := isSemimartingale_semimartIntegral
  refine ⟨hVI, hY.congr_of_ae hVs.stronglyAdapted hVs.isCadlag ?_⟩
  filter_upwards [hY_eq, hV_eq] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]

/-- **Predictable quadratic variation of the integral of an unbounded integrand**: for a bilinear
map `B` with `‖B v x‖ = ‖v‖ ‖x‖` (for example the scalar multiplication), an adapted locally
square-integrable martingale `N` with càdlàg paths and a predictable process `V` with almost surely
`∫ ‖V‖² d⟨N⟩ < ∞` on every interval `(⊥, t]`, almost surely
`⟨∫ B (V, dN)⟩_t = ∫_{(⊥, t]} ‖V‖² d⟨N⟩` for every `t`.

The integral of the truncation `V 1_{‖V‖ ≤ n}` is, by associativity, the integral of
`1_{‖V‖ ≤ n}` against `Y = ∫ B (V, dN)`. The bounded case
(`IsLocallySquareIntegrable.ae_stieltjesIntegralProcess_eq_predQuadVariation`) computes its
predictable quadratic variation in two ways, as `∫ ‖V‖² 1_{‖V‖ ≤ n} d⟨N⟩` and as
`∫ 1_{‖V‖ ≤ n} d⟨Y⟩`, and the monotone convergence theorem concludes. -/
theorem IsLocallySquareIntegrable.ae_ofReal_predQuadVariation_semimartIntegral
    (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖) (hN : IsLocallySquareIntegrable N 𝓕 P)
    (hN_ad : StronglyAdapted 𝓕 N) (hN_cadlag : ∀ ω, IsCadlag (N · ω))
    (hV : IsStronglyPredictable 𝓕 V)
    (hVN : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (predQuadVariation (V ●[B; 𝓕, P] N) P 𝓕 t ω)
      = ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) := by
  obtain ⟨hVI, hY⟩ :=
    hN.isSemimartIntegrable_of_lintegral_predQuadVariation_ne_top (B := B) hN_ad hN_cadlag hV hVN
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = (V ●[B; 𝓕, P] N) := ⟨_, rfl⟩
  rw [← hY_def] at hY ⊢
  have hYs : IsSemimartingale Y 𝓕 P := hY_def ▸ isSemimartingale_semimartIntegral
  set K : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 else 0 with hK_def
  set T : ℕ → ι → Ω → E := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0 with hT_def
  have hK (n : ℕ) : IsStronglyPredictable 𝓕 (K n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  have hK_le (n : ℕ) (t : ι) (ω : Ω) : ‖K n t ω‖ ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hT (n : ℕ) : IsStronglyPredictable 𝓕 (T n) := hV.ite_norm_le n
  have hT_le (n : ℕ) (t : ι) (ω : Ω) : ‖T n t ω‖ ≤ n := norm_ite_norm_le_le n.cast_nonneg
  have hKV (n : ℕ) : (fun t ω ↦ K n t ω • V t ω) = T n := by
    ext t ω
    simp only [hK_def, hT_def]
    split_ifs <;> simp
  have hK_enorm (n : ℕ) (s : ι) (ω : Ω) :
      ‖K n s ω‖ₑ ^ 2 = if ‖V s ω‖ ≤ n then 1 else 0 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hT_enorm (n : ℕ) (s : ι) (ω : Ω) :
      ‖T n s ω‖ₑ ^ 2 = if ‖V s ω‖ ≤ n then ‖V s ω‖ₑ ^ 2 else 0 := by
    simp only [hT_def]
    split_ifs <;> simp
  -- the predictable quadratic variation of `∫ B (V 1_{‖V‖ ≤ n}, dN)`, computed in two ways
  have h_n (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖K n s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation Y P 𝓕 · ω))
      = ∫⁻ s in Ioc ⊥ t, ‖T n s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) := by
    have hT_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖T n s ω‖) '' Iic t) :=
      ⟨n, by rintro _ ⟨s, -, rfl⟩; exact hT_le n s ω⟩
    have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K n s ω‖) '' Iic t) :=
      ⟨1, by rintro _ ⟨s, -, rfl⟩; exact hK_le n s ω⟩
    have hTI : IsSemimartIntegrable B (T n) N 𝓕 P :=
      hNs.isSemimartIntegrable_of_bddAbove (hT n) hT_bdd
    obtain ⟨Z, hZ_def⟩ : ∃ Z, Z = (T n ●[B; 𝓕, P] N) := ⟨_, rfl⟩
    have hZs : IsSemimartingale Z 𝓕 P := hZ_def ▸ isSemimartingale_semimartIntegral
    have hZ : IsLocallySquareIntegrable Z 𝓕 P :=
      hZ_def ▸ hN.isLocallySquareIntegrable_semimartIntegral hN_ad hN_cadlag (hT n) (hT_le n)
    have h_assoc := (hVI.isSemimartIntegrable_semimartIntegral hNs (hK n) (by
      rw [hKV n]
      exact hTI)).2
    rw [hKV n, ← hZ_def, ← hY_def] at h_assoc
    have h₁ := hN.ae_stieltjesIntegralProcess_eq_predQuadVariation hB hN_ad hN_cadlag (hT n)
      (hT_le n) hZ hZs.isCadlag (by
        filter_upwards [hNs.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) (hT n) hT_bdd]
          with ω hω t
        rw [hZ_def, hω t])
    have h₂ := hY.ae_stieltjesIntegralProcess_eq_predQuadVariation
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (fun v x ↦ norm_smul v x)
      hYs.stronglyAdapted hYs.isCadlag (hK n) (hK_le n) hZ hZs.isCadlag (by
        filter_upwards [h_assoc, hYs.semimartIntegral_eq_stochIntegral_of_bddAbove
          (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (hK n) hK_bdd]
          with ω e₁ e₂ t
        rw [← e₁ t, e₂ t])
    obtain ⟨-, -, hK_eq, -, -⟩ :=
      isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) Y (hK n) (hK_le n)
    obtain ⟨-, -, hT_eq, -, -⟩ :=
      isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) N (hT n) (hT_le n)
    filter_upwards [h₁, h₂] with ω h₁ h₂ t
    rw [← hK_eq, ← hT_eq, h₁ t, h₂ t]
  -- letting `n → ∞`, by monotone convergence
  filter_upwards [ae_all_iff.2 h_n] with ω hω t
  have h_meas {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W) :
      Measurable fun s ↦ ‖W s ω‖ₑ ^ 2 :=
    ((hW.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).eNorm.pow_const 2
  have hK_meas (n : ℕ) : Measurable fun s ↦ ‖K n s ω‖ₑ ^ 2 :=
    (((hK n).mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).eNorm.pow_const 2
  calc ENNReal.ofReal (predQuadVariation Y P 𝓕 t ω)
      = ∫⁻ s in Ioc ⊥ t, ⨆ n : ℕ, ‖K n s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation Y P 𝓕 · ω)) := by
        simp_rw [hK_enorm, iSup_ite_le_natCast]
        rw [setLIntegral_const, one_mul, stieltjesMeasureOfMono_Ioc
          (monotone_predQuadVariation (X := Y) (P := P) (𝓕 := 𝓕) ω)
          (isCadlag_predQuadVariation (X := Y) (P := P) (𝓕 := 𝓕) ω).isRightContinuous,
          predQuadVariation_bot_apply, sub_zero]
    _ = ⨆ n : ℕ, ∫⁻ s in Ioc ⊥ t, ‖T n s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) := by
        rw [lintegral_iSup hK_meas fun m n hmn s ↦ ?_]
        · simp_rw [hω _ t]
        · simp only [hK_enorm]
          exact monotone_ite_le_natCast _ _ bot_le hmn
    _ = ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (predQuadVariation N P 𝓕 · ω)) := by
        rw [← lintegral_iSup (fun n ↦ h_meas (hT n)) fun m n hmn s ↦ ?_]
        · simp_rw [hT_enorm, iSup_ite_le_natCast]
        · simp only [hT_enorm]
          exact monotone_ite_le_natCast _ _ bot_le hmn

/-- **Predictable quadratic variation of the integral, for real integrands in `L²_loc(M)`**: for an
adapted locally square-integrable martingale `M` with values in a Hilbert space and càdlàg paths,
and a real predictable process `V` with almost surely `∫_{(⊥, t]} V² d⟨M⟩ < ∞` for every `t`,
`V ∈ L(M)`, `∫ V dM` is a locally square-integrable martingale, and almost surely
`⟨∫ V dM⟩_t = ∫_{(⊥, t]} V² d⟨M⟩` for every `t`. -/
theorem IsLocallySquareIntegrable.predQuadVariation_semimartIntegral {M : ι → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {V : ι → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V)
    (hVM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (V s ω ^ 2)
      ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) ≠ ∞) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V M 𝓕 P ∧
      IsLocallySquareIntegrable (V ●[𝓕, P] M) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (predQuadVariation (V ●[𝓕, P] M) P 𝓕 t ω)
        = ∫⁻ s in Ioc ⊥ t, ENNReal.ofReal (V s ω ^ 2)
          ∂(stieltjesMeasureOfMono (predQuadVariation M P 𝓕 · ω)) := by
  simp_rw [← enorm_sq_eq_ofReal_sq] at hVM ⊢
  obtain ⟨hVI, hY⟩ := hM.isSemimartIntegrable_of_lintegral_predQuadVariation_ne_top
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) hM_ad hM_cadlag hV hVM
  exact ⟨hVI, hY, hM.ae_ofReal_predQuadVariation_semimartIntegral (fun v x ↦ norm_smul v x) hM_ad
    hM_cadlag hV hVM⟩

end ProbabilityTheory
