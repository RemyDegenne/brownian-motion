/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.PredictableJumpPart
public import BrownianMotion.SquareIntegrable.Stopping

/-! # Maximal inequality strictly before a stopping time

For a square-integrable martingale `M` with values in a Hilbert space with `M_⊥ = 0` and a stopping
time `τ`, Doob's inequality gives `E sup_{t ≤ τ} ‖M_t‖² ≤ 4 E⟨M⟩_τ`. The supremum strictly before
`τ` can be bounded by the values of the increasing processes strictly before `τ`
(Métivier 19.4, Métivier-Pellaumail):
`E sup_{t < τ} ‖M_t‖² ≤ 4 E(⟨M⟩_{τ-} + Σ_{s < τ} ‖ΔM_s‖²)`.
Since `Σ_{s < τ} ‖ΔM_s‖² ≤ [M]_{τ-}`, this implies the inequality
`E sup_{t < τ} ‖M_t‖² ≤ 4 E(⟨M⟩_{τ-} + [M]_{τ-})` of Métivier.

The proof follows Métivier 19.5. Write `M = N + M̌` where `M̌` is the sum of the jumps of `M` at
predictable times. Then `N` does not jump at predictable times, hence `⟨N⟩` is continuous, and `N`
is strongly orthogonal to `M̌`. The single jumps `ΔM_{S n} 1_{[[S n, ∞[[}` of `M̌` are replaced by
centered single jumps `W n` which coincide with them strictly before `τ` and whose squared norms
are bounded by `E[1_{S n < τ} (‖ΔM_{S n}‖² + Δ⟨M⟩_{S n})]`. Doob's inequality applied to the
martingale `N + Σ W n`, which coincides with `M` strictly before `τ`, gives the result.

## Main statements

* `ProbabilityTheory.condExp_mul_sq_le`, `ProbabilityTheory.norm_condExp_smul_sq_le`: the
  conditional Cauchy-Schwarz inequality.
* `ProbabilityTheory.exists_centered_indicator_add`: the conditional construction of Métivier 19.5.
* `ProbabilityTheory.IsSquareIntegrable.exists_modified_predictableJumpPart`: the modified
  predictable-jump part of Métivier 19.5.
* `ProbabilityTheory.IsSquareIntegrable.lintegral_iSup_lt_le`: the maximal inequality strictly
  before a stopping time.
* `ProbabilityTheory.IsSquareIntegrable.lintegral_iSup_le_le`: Doob's inequality at a stopping
  time, `E sup_{t ≤ τ} ‖M_t‖² ≤ 4 E⟨M⟩_τ` (Métivier 19.1).

See `ProbabilityTheory.IsSquareIntegrable.lintegral_iSup_lt_le_quadVariation` in
`BrownianMotion.MartingaleStructure.QuadraticVariation` for the version with the quadratic
variation `[M]`, and `ProbabilityTheory.IsLocallySquareIntegrable.lintegral_iSup_lt_le` in
`BrownianMotion.MartingaleStructure.Local` for locally square-integrable martingales.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 19.4, 19.5 and 20.6.
* M. Métivier, J. Pellaumail, *Stochastic Integration*, 1980.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### The conditional Cauchy-Schwarz inequality -/

section ConditionalCauchySchwarz

variable {Ω F : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [IsFiniteMeasure P] in
-- TODO: move to `Mathlib/MeasureTheory/Function/ConditionalExpectation/Real.lean`
/-- **Conditional Cauchy-Schwarz inequality** for real random variables:
`E[u v | m]² ≤ E[u² | m] E[v² | m]`. -/
lemma condExp_mul_sq_le {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∀ᵐ ω ∂P, P[u * v | m] ω ^ 2 ≤ P[u ^ 2 | m] ω * P[v ^ 2 | m] ω := by
  have h_uv : Integrable (u * v) P := hu.integrable_mul hv
  have h_u2 : Integrable (u ^ 2) P := hu.integrable_sq
  have h_v2 : Integrable (v ^ 2) P := hv.integrable_sq
  have h_q (q : ℚ) : ∀ᵐ ω ∂P,
      0 ≤ P[u ^ 2 | m] ω - 2 * q * P[u * v | m] ω + q ^ 2 * P[v ^ 2 | m] ω := by
    have h_eq : (fun ω ↦ (u ω - q * v ω) ^ 2)
        = u ^ 2 - (2 * q : ℝ) • (u * v) + (q ^ 2 : ℝ) • v ^ 2 := by
      ext ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h_nonneg := condExp_nonneg (m := m) (μ := P)
      (f := fun ω ↦ (u ω - q * v ω) ^ 2) (ae_of_all _ fun ω ↦ sq_nonneg _)
    rw [h_eq] at h_nonneg
    filter_upwards [h_nonneg, condExp_add (h_u2.sub (h_uv.smul (2 * q : ℝ)))
      (h_v2.smul (q ^ 2 : ℝ)) m,
      condExp_sub h_u2 (h_uv.smul (2 * q : ℝ)) m, condExp_smul (μ := P) (2 * q : ℝ) (u * v) m,
      condExp_smul (μ := P) (q ^ 2 : ℝ) (v ^ 2) m] with ω h1 h2 h3 h4 h5
    rw [h2, Pi.add_apply, h3, Pi.sub_apply, h4, h5] at h1
    simpa [smul_eq_mul, mul_assoc] using h1
  filter_upwards [ae_all_iff.2 h_q] with ω hω
  set α := P[u ^ 2 | m] ω
  set β := P[u * v | m] ω
  set γ := P[v ^ 2 | m] ω
  have h_all (x : ℝ) : 0 ≤ γ * (x * x) + (-2 * β) * x + α := by
    have hcont : Continuous fun x : ℝ ↦ γ * (x * x) + (-2 * β) * x + α := by fun_prop
    have hx : x ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast x
    refine (isClosed_le continuous_const hcont).closure_subset_iff.2 ?_ hx
    rintro _ ⟨q, rfl⟩
    have := hω q
    simp only [mem_ofPred_eq]
    nlinarith [this]
  have h_disc := discrim_le_zero h_all
  rw [discrim] at h_disc
  nlinarith [h_disc]

omit [IsFiniteMeasure P] [CompleteSpace F] [InnerProductSpace ℝ F] in
-- TODO: move to `Mathlib/MeasureTheory/Function/ConditionalExpectation/Real.lean`
/-- **Conditional Cauchy-Schwarz inequality**: `‖E[u f | m]‖² ≤ E[u² | m] E[‖f‖² | m]` for a real
random variable `u` and a random variable `f` with values in a Banach space. -/
lemma norm_condExp_smul_sq_le [NormedSpace ℝ F] [CompleteSpace F] {u : Ω → ℝ} {f : Ω → F}
    (hu : MemLp u 2 P) (hf : MemLp f 2 P) :
    ∀ᵐ ω ∂P, ‖P[fun ω ↦ u ω • f ω | m] ω‖ ^ 2
      ≤ P[u ^ 2 | m] ω * P[fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  have h_abs : (fun ω ↦ ‖u ω • f ω‖) = (fun ω ↦ ‖u ω‖) * fun ω ↦ ‖f ω‖ := by
    ext ω
    simp [norm_smul]
  have h_sq_u : (fun ω ↦ ‖u ω‖) ^ 2 = u ^ 2 := by
    ext ω
    simp [Real.norm_eq_abs, sq_abs]
  have h_sq_f : (fun ω ↦ ‖f ω‖) ^ 2 = fun ω ↦ ‖f ω‖ ^ 2 := rfl
  have h_cs := condExp_mul_sq_le (m := m) hu.norm hf.norm
  rw [h_sq_u, h_sq_f] at h_cs
  have h_nonneg := condExp_nonneg (m := m) (μ := P)
    (f := (fun ω ↦ ‖u ω‖) * fun ω ↦ ‖f ω‖)
    (ae_of_all _ fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  filter_upwards [norm_condExp_le (μ := P) (m := m) (fun ω ↦ u ω • f ω), h_cs, h_nonneg]
    with ω h1 h2 h3
  rw [h_abs] at h1
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

omit [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- If `ζ` is `m`-measurable and `E[1_B | m] ‖ζ‖² ≤ h` almost surely for an integrable `h`, then
`E ‖1_B ζ‖² ≤ E h`. -/
lemma lintegral_indicator_sq_le_of_condExp_mul_le (hm : m ≤ mΩ) {B : Set Ω} (hB : MeasurableSet B)
    {ζ : Ω → F} (hζ : StronglyMeasurable[m] ζ) {h : Ω → ℝ} (hh : Integrable h P)
    (h_le : ∀ᵐ ω ∂P, P[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω * ‖ζ ω‖ ^ 2 ≤ h ω) :
    ∫⁻ ω, ‖B.indicator ζ ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (∫ ω, h ω ∂P) := by
  set one : Ω → ℝ := fun _ ↦ 1 with hone
  have h1B : Integrable (B.indicator one) P := (integrable_const 1).indicator hB
  have hb_nonneg : 0 ≤ᵐ[P] P[B.indicator one | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  -- truncations of `ζ`
  set ζK : ℕ → Ω → F := fun K ↦ {ω | ‖ζ ω‖ ≤ K}.indicator ζ with hζK_def
  have hζK_meas (K : ℕ) : StronglyMeasurable[m] (ζK K) :=
    hζ.indicator (measurableSet_le hζ.norm.measurable measurable_const)
  have hζK_bdd (K : ℕ) (ω : Ω) : ‖ζK K ω‖ ≤ K := by
    simp only [hζK_def, indicator_apply, mem_ofPred_eq]
    split_ifs with h
    · exact h
    · simp
  have h_bound_K (K : ℕ) : ∫ ω, ‖B.indicator (ζK K) ω‖ ^ 2 ∂P ≤ ∫ ω, h ω ∂P := by
    have hh_meas : StronglyMeasurable[m] (fun ω ↦ ‖ζK K ω‖ ^ 2) := (hζK_meas K).norm.pow 2
    have hh_int : Integrable (fun ω ↦ ‖ζK K ω‖ ^ 2) P :=
      Integrable.of_bound (hh_meas.mono hm).aestronglyMeasurable ((K : ℝ) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hζK_bdd K ω) 2)
    have h_eq : (fun ω ↦ ‖B.indicator (ζK K) ω‖ ^ 2)
        = B.indicator one * fun ω ↦ ‖ζK K ω‖ ^ 2 := by
      ext ω
      by_cases hω : ω ∈ B <;> simp [hω, hone]
    have h_int1 : Integrable (B.indicator one * fun ω ↦ ‖ζK K ω‖ ^ 2) P :=
      hh_int.bdd_mul (c := 1) h1B.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ B <;> simp [hω, hone])
    rw [h_eq, ← integral_condExp hm]
    refine integral_mono_ae integrable_condExp hh ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_right hh_meas h_int1 h1B, h_le,
      hb_nonneg] with ω h1 h2 h3
    simp only [Pi.zero_apply] at h3
    rw [h1, Pi.mul_apply]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h3) h2
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2
  -- monotone convergence in the truncation level
  have h_sup (ω : Ω) : ‖B.indicator ζ ω‖ₑ ^ 2 = ⨆ K : ℕ, ‖B.indicator (ζK K) ω‖ₑ ^ 2 := by
    refine le_antisymm ?_ (iSup_le fun K ↦ ?_)
    · obtain ⟨K, hK⟩ := exists_nat_ge ‖ζ ω‖
      refine le_iSup_of_le K (le_of_eq ?_)
      congr 2
      by_cases hω : ω ∈ B
      · simp [hω, hζK_def, indicator_of_mem (show ω ∈ {ω | ‖ζ ω‖ ≤ K} from hK)]
      · simp [hω]
    · gcongr
      by_cases hω : ω ∈ B
      · simp only [hω, indicator_of_mem]
        exact eNorm_indicator_le_eNorm_self _ _
      · simp [hω]
  simp_rw [h_sup]
  rw [lintegral_iSup']
  · refine iSup_le fun K ↦ ?_
    have hK_int : Integrable (fun ω ↦ ‖B.indicator (ζK K) ω‖ ^ 2) P := by
      refine Integrable.of_bound ((((hζK_meas K).mono hm).indicator
        hB).aestronglyMeasurable.norm.pow 2) ((K : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_indicator_le_norm_self _ _).trans (hζK_bdd K ω)) 2
    calc ∫⁻ ω, ‖B.indicator (ζK K) ω‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (∫ ω, ‖B.indicator (ζK K) ω‖ ^ 2 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ fun ω ↦ by positivity)]
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (∫ ω, h ω ∂P) := ENNReal.ofReal_le_ofReal (h_bound_K K)
  · exact fun K ↦ ((((hζK_meas K).mono hm).indicator hB).aestronglyMeasurable.eNorm.pow_const 2)
  · refine ae_of_all _ fun ω K L hKL ↦ ?_
    dsimp only
    gcongr
    by_cases hω : ω ∈ B
    · simp only [hω, indicator_of_mem, hζK_def, indicator_apply, mem_ofPred_eq]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans (by exact_mod_cast hKL)) h2
      · simp only [eNorm_zero]
        exact zero_le
      · exact le_rfl
    · simp [hω]

/-- **Centering a jump on a set** (Métivier 19.5). Let `f` be a square-integrable random variable
with `E[f | m] = 0`, `A` a measurable set, and `g` an `m`-measurable version of `E[‖f‖² | m]`.
There is an `m`-measurable `ζ` such that `1_A f + 1_{Aᶜ} ζ` has zero conditional expectation given
`m`, with `E‖1_{Aᶜ} ζ‖² ≤ E[1_A g]`. The random variable `1_A f + 1_{Aᶜ} ζ` coincides with `f` on
`A`, and its second moment is at most `E[1_A ‖f‖²] + E[1_A g]`. -/
theorem exists_centered_indicator_add (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → F} (hf : MemLp f 2 P) (hf_cond : P[f | m] =ᵐ[P] 0) {g : Ω → ℝ}
    (hg_meas : StronglyMeasurable[m] g) (hg_int : Integrable g P)
    (hg : ∀ G, MeasurableSet[m] G → ∫ ω in G, g ω ∂P = ∫ ω in G, ‖f ω‖ ^ 2 ∂P) :
    ∃ ζ : Ω → F, StronglyMeasurable[m] ζ ∧ MemLp (Aᶜ.indicator ζ) 2 P ∧
      P[A.indicator f + Aᶜ.indicator ζ | m] =ᵐ[P] 0 ∧
      ∫ ω, ‖Aᶜ.indicator ζ ω‖ ^ 2 ∂P ≤ ∫ ω in A, g ω ∂P := by
  set one : Ω → ℝ := fun _ ↦ 1 with hone
  set a := P[A.indicator one | m] with ha_def
  set b := P[Aᶜ.indicator one | m] with hb_def
  set c := P[A.indicator f | m] with hc_def
  set G := P[fun ω ↦ ‖f ω‖ ^ 2 | m] with hG_def
  have h1A : Integrable (A.indicator one) P := (integrable_const 1).indicator hA
  have h1Ac : Integrable (Aᶜ.indicator one) P := (integrable_const 1).indicator hA.compl
  have hf_int : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := hf.integrable_norm_pow two_ne_zero
  have ha_meas : StronglyMeasurable[m] a := stronglyMeasurable_condExp
  have hb_meas : StronglyMeasurable[m] b := stronglyMeasurable_condExp
  have hc_meas : StronglyMeasurable[m] c := stronglyMeasurable_condExp
  -- `0 ≤ a ≤ 1` and `a + b = 1`
  have ha_nonneg : 0 ≤ᵐ[P] a :=
    condExp_nonneg (ae_of_all _ fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hb_nonneg : 0 ≤ᵐ[P] b :=
    condExp_nonneg (ae_of_all _ fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hab : ∀ᵐ ω ∂P, a ω + b ω = 1 := by
    have h_sum : A.indicator one + Aᶜ.indicator one = one := indicator_self_add_compl A one
    have h := condExp_add h1A h1Ac m
    rw [h_sum, hone, condExp_const hm] at h
    filter_upwards [h] with ω hω
    exact hω.symm
  have ha_le : ∀ᵐ ω ∂P, a ω ≤ 1 := by
    filter_upwards [hab, hb_nonneg] with ω h1 h2
    simp only [Pi.zero_apply] at h2
    linarith
  -- `E[‖f‖² | m] = g`
  have hG_eq : G =ᵐ[P] g := (ae_eq_condExp_of_forall_setIntegral_eq hm hf2
    (fun _ _ _ ↦ hg_int.integrableOn) (fun G hG _ ↦ hg G hG)
    hg_meas.aestronglyMeasurable).symm
  have hG_nonneg : 0 ≤ᵐ[P] G := condExp_nonneg (ae_of_all _ fun ω ↦ by positivity)
  have hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω := by
    filter_upwards [hG_nonneg, hG_eq] with ω h1 h2
    rw [← h2]
    exact h1
  have ha_aesm : AEStronglyMeasurable a P := (ha_meas.mono hm).aestronglyMeasurable
  have ha_bdd : ∀ᵐ ω ∂P, ‖a ω‖ ≤ 1 := by
    filter_upwards [ha_nonneg, ha_le] with ω h0 h1
    simp only [Pi.zero_apply] at h0
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- `c = E[Y f | m]` for `Y = 1_A - a`
  set Y : Ω → ℝ := A.indicator one - a with hY_def
  have hY_bdd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ 1 := by
    filter_upwards [ha_nonneg, ha_le] with ω h0 h1
    simp only [Pi.zero_apply] at h0
    simp only [hY_def, Pi.sub_apply, hone, Real.norm_eq_abs, abs_le]
    by_cases hω : ω ∈ A <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true]
      <;> constructor <;> linarith
  have hY : MemLp Y 2 P := MemLp.of_bound (h1A.aestronglyMeasurable.sub ha_aesm) 1 hY_bdd
  have haf : Integrable (a • f) P := hf_int.bdd_smul 1 ha_aesm ha_bdd
  have hAf : Integrable (A.indicator f) P := hf_int.indicator hA
  have hYf_eq : (fun ω ↦ Y ω • f ω) = A.indicator f - a • f := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hY_def, sub_smul, hω, hone]
  have hc_Y : c =ᵐ[P] P[fun ω ↦ Y ω • f ω | m] := by
    rw [hYf_eq]
    filter_upwards [condExp_sub hAf haf m,
      condExp_smul_of_aestronglyMeasurable_left ha_meas.aestronglyMeasurable haf hf_int, hf_cond]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2]
    simp [hc_def, h3]
  -- `E[Y² | m] = a b`
  have hY2 : P[Y ^ 2 | m] =ᵐ[P] a * b := by
    have h_eq : Y ^ 2 = A.indicator one - (2 : ℝ) • (a * A.indicator one) + a * a := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hY_def, hω, hone] <;> ring
    have haA : Integrable (a * A.indicator one) P := h1A.bdd_mul ha_aesm ha_bdd
    have haa : Integrable (a * a) P :=
      (integrable_condExp (μ := P) (m := m) (f := A.indicator one)).bdd_mul ha_aesm ha_bdd
    rw [h_eq]
    filter_upwards [condExp_add (h1A.sub (haA.smul (2 : ℝ))) haa m,
      condExp_sub h1A (haA.smul (2 : ℝ)) m, condExp_smul (μ := P) (2 : ℝ) (a * A.indicator one) m,
      condExp_mul_of_stronglyMeasurable_left ha_meas haA h1A, hab] with ω h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4,
      condExp_of_stronglyMeasurable hm (ha_meas.mul ha_meas) haa]
    simp only [Pi.mul_apply, smul_eq_mul]
    rw [← ha_def]
    have hb : b ω = 1 - a ω := by linarith
    rw [hb]
    ring
  -- the conditional Cauchy-Schwarz inequality: `‖c‖² ≤ a b g`
  have h_cs : ∀ᵐ ω ∂P, ‖c ω‖ ^ 2 ≤ a ω * b ω * g ω := by
    filter_upwards [hc_Y, norm_condExp_smul_sq_le (m := m) hY hf, hY2, hG_eq] with ω h1 h2 h3 h4
    rw [h1]
    refine h2.trans (le_of_eq ?_)
    rw [h3, Pi.mul_apply]
    exact congrArg _ h4
  -- on `{b = 0}`, `c = 0`
  have hc_zero : ∀ᵐ ω ∂P, ¬ 0 < b ω → c ω = 0 := by
    filter_upwards [h_cs, hb_nonneg] with ω h1 h2 hb
    simp only [Pi.zero_apply] at h2
    have hb0 : b ω = 0 := le_antisymm (not_lt.1 hb) h2
    rw [hb0, mul_zero, zero_mul] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  -- the correction `ζ = -c / b`
  set ζ : Ω → F := fun ω ↦ if 0 < b ω then -((b ω)⁻¹ • c ω) else 0 with hζ_def
  have hζ_meas : StronglyMeasurable[m] ζ :=
    StronglyMeasurable.ite (measurableSet_lt stronglyMeasurable_const.measurable hb_meas.measurable)
      (hb_meas.measurable.inv.stronglyMeasurable.smul hc_meas).neg stronglyMeasurable_const
  -- the key bound: `b ‖ζ‖² ≤ a g`
  have h_key : ∀ᵐ ω ∂P, b ω * ‖ζ ω‖ ^ 2 ≤ a ω * g ω := by
    filter_upwards [h_cs, ha_nonneg, hg_nonneg] with ω h1 h2 h3
    simp only [Pi.zero_apply] at h2
    by_cases hb : 0 < b ω
    · simp only [hζ_def, hb, ite_true, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hb]
      rw [mul_pow, ← mul_assoc, inv_pow, sq (b ω), mul_inv, ← mul_assoc, mul_inv_cancel₀ hb.ne',
        one_mul]
      rw [inv_mul_le_iff₀ hb]
      calc ‖c ω‖ ^ 2 ≤ a ω * b ω * g ω := h1
        _ = b ω * (a ω * g ω) := by ring
    · simp only [hζ_def, hb, ite_false, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg h2 h3
  have h_int_ag : ∫ ω, a ω * g ω ∂P = ∫ ω in A, g ω ∂P := by
    rw [← integral_indicator hA, ← integral_condExp hm (f := A.indicator g)]
    refine integral_congr_ae ?_
    have h := condExp_mul_of_stronglyMeasurable_right (μ := P) (m := m) hg_meas
      (show Integrable (A.indicator one * g) P from hg_int.bdd_mul (c := 1)
        h1A.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω, hone])) h1A
    have h_eq : A.indicator one * g = A.indicator g := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω, hone]
    rw [h_eq] at h
    filter_upwards [h] with ω hω
    rw [hω]
    rfl
  have hζA_meas : AEStronglyMeasurable (Aᶜ.indicator ζ) P :=
    ((hζ_meas.mono hm).indicator hA.compl).aestronglyMeasurable
  have h_lint : ∫⁻ ω, ‖Aᶜ.indicator ζ ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (∫ ω in A, g ω ∂P) := by
    rw [← h_int_ag]
    exact lintegral_indicator_sq_le_of_condExp_mul_le hm hA.compl hζ_meas
      (hg_int.bdd_mul (c := 1) ha_aesm ha_bdd) h_key
  have h_int_sq : Integrable (fun ω ↦ ‖Aᶜ.indicator ζ ω‖ ^ 2) P := by
    refine ⟨hζA_meas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_congr fun ω ↦ ?_).trans_lt (h_lint.trans_lt ENNReal.ofReal_lt_top)
    rw [eNorm_pow, eNorm_norm]
  have hζA : MemLp (Aᶜ.indicator ζ) 2 P := (memLp_two_iff_integrable_sq_norm hζA_meas).2 h_int_sq
  refine ⟨ζ, hζ_meas, hζA, ?_, ?_⟩
  · -- `E[1_A f + 1_{Aᶜ} ζ | m] = c + b ζ = 0`
    have h_smul : Aᶜ.indicator ζ = Aᶜ.indicator one • ζ := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω, hone]
    have hζA_int : Integrable (Aᶜ.indicator ζ) P := hζA.integrable one_le_two
    filter_upwards [condExp_add hAf hζA_int m,
      condExp_smul_of_aestronglyMeasurable_right h1Ac (h_smul ▸ hζA_int)
        hζ_meas.aestronglyMeasurable, hc_zero] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h_smul, h2, Pi.smul_apply', Pi.zero_apply]
    change c ω + b ω • ζ ω = 0
    by_cases hb : 0 < b ω
    · simp only [hζ_def, hb, ite_true, smul_neg, smul_smul, mul_inv_cancel₀ hb.ne', one_smul,
        add_neg_cancel]
    · simp [hζ_def, hb, h3 hb]
  · rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae hg_nonneg)),
      ofReal_integral_eq_lintegral_ofReal h_int_sq (ae_of_all _ fun ω ↦ by positivity)]
    refine (lintegral_congr fun ω ↦ ?_).trans_le h_lint
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end ConditionalCauchySchwarz

/-! ### Pathwise lemmas on increasing functions -/

section Pathwise

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {g : ι → ℝ}

/-- For a monotone function with no jump at `u`, `g u` is the supremum of the values of `g` strictly
before `u` (with the convention that this supremum is `0` if `u = ⊥`, in which case `g ⊥ ≤ 0`). -/
lemma ofReal_le_iSup_lt_of_jump_eq_zero (hg : Monotone g) (hg0 : g ⊥ ≤ 0) {u : ι}
    (hu : Δ g u = 0) :
    ENNReal.ofReal (g u) ≤ ⨆ (s : ι) (_ : s < u), ENNReal.ofReal (g s) := by
  by_cases h_cov : ∃ s, s ⋖ u
  · obtain ⟨s, hs⟩ := h_cov
    rw [jump_of_covBy hs, sub_eq_zero] at hu
    rw [hu]
    exact le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal (g s)) s hs.lt
  push Not at h_cov
  rcases isBot_or_nhdsLT_neBot_of_not_covBy h_cov with hb | hne
  · rw [hb.eq_bot, ENNReal.ofReal_of_nonpos hg0]
    exact zero_le
  rw [jump_of_not_covBy h_cov, sub_eq_zero] at hu
  rw [hu]
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (hg.tendsto_leftLim u)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal (g s)) s hs

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- The left value of a nonnegative monotone function is nonnegative. -/
lemma sub_jump_nonneg_of_monotone (hg : Monotone g) (hg0 : 0 ≤ g ⊥) (a : ι) :
    0 ≤ g a - Δ g a := by
  rcases eq_or_ne a ⊥ with rfl | ha
  · by_cases h_cov : ∃ s, s ⋖ (⊥ : ι)
    · obtain ⟨s, hs⟩ := h_cov
      exact absurd hs.lt (not_lt_bot)
    push Not at h_cov
    rw [jump_of_not_covBy h_cov, sub_sub_cancel, leftLim_bot]
    exact hg0
  · exact hg0.trans (le_sub_jump_of_monotone hg (bot_lt_iff_ne_bot.2 ha))

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- **The jumps of a monotone function are bounded by its increments**: for a nonnegative monotone
function `g` and a finite set `s` of points at most `b`, `∑_{x ∈ s} Δ g x ≤ g b`. -/
lemma sum_ofReal_jump_le_of_monotone (hg : Monotone g) (hg0 : 0 ≤ g ⊥) (s : Finset ι) :
    ∀ b, (∀ x ∈ s, x ≤ b) → ∑ x ∈ s, ENNReal.ofReal (Δ g x) ≤ ENNReal.ofReal (g b) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h_lt ih =>
    intro b hb
    rw [Finset.sum_insert (fun ha ↦ lt_irrefl a (h_lt a ha))]
    have h_rest : ∑ x ∈ s, ENNReal.ofReal (Δ g x) ≤ ENNReal.ofReal (g a - Δ g a) := by
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (ih (s.max' h) fun x hx ↦ s.le_max' x hx).trans
          (ENNReal.ofReal_le_ofReal (le_sub_jump_of_monotone hg (h_lt _ (s.max'_mem h))))
    calc ENNReal.ofReal (Δ g a) + ∑ x ∈ s, ENNReal.ofReal (Δ g x)
        ≤ ENNReal.ofReal (Δ g a) + ENNReal.ofReal (g a - Δ g a) := by gcongr
      _ = ENNReal.ofReal (g a) := by
        rw [← ENNReal.ofReal_add (jump_nonneg_of_monotone hg)
          (sub_jump_nonneg_of_monotone hg hg0 a), add_sub_cancel]
      _ ≤ ENNReal.ofReal (g b) := ENNReal.ofReal_le_ofReal (hg (hb a (Finset.mem_insert_self _ _)))

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- **The jumps of a monotone function strictly before `u` are bounded by its left value at `u`**:
for a nonnegative monotone function `g` and distinct random times `p n`,
`∑_{n, p n < u} Δ g (p n) ≤ sup_{s < u} g s`. -/
lemma tsum_ofReal_jump_le_iSup_lt (hg : Monotone g) (hg0 : 0 ≤ g ⊥) {p : ℕ → WithTop ι}
    (hp : ∀ n m, p n = p m → p n ≠ ⊤ → n = m) (u : WithTop ι) :
    ∑' n, (if p n < u then ENNReal.ofReal (Δ g (p n).untopA) else 0)
      ≤ ⨆ (s : ι) (_ : (s : WithTop ι) < u), ENNReal.ofReal (g s) := by
  classical
  refine ENNReal.tsum_le_of_sum_range_le fun k ↦ ?_
  set I := (Finset.range k).filter fun n ↦ p n < u
  rw [← Finset.sum_filter]
  have h_inj : Set.InjOn (fun n ↦ (p n).untopA) I := by
    intro n hn m hm h
    have hn' : p n ≠ ⊤ := (Finset.mem_filter.1 hn).2.ne_top
    have hm' : p m ≠ ⊤ := (Finset.mem_filter.1 hm).2.ne_top
    refine hp n m ?_ hn'
    rw [← WithTop.coe_untopA hn', ← WithTop.coe_untopA hm']
    exact congrArg _ h
  rw [← Finset.sum_image (f := fun x ↦ ENNReal.ofReal (Δ g x)) h_inj]
  set J := I.image fun n ↦ (p n).untopA
  have hJ (x : ι) (hx : x ∈ J) : (x : WithTop ι) < u := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have h := (Finset.mem_filter.1 hn).2
    rwa [WithTop.coe_untopA h.ne_top]
  rcases J.eq_empty_or_nonempty with h | h
  · simp [h]
  · refine (sum_ofReal_jump_le_of_monotone hg hg0 J (J.max' h) fun x hx ↦ J.le_max' x hx).trans ?_
    exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) < u) ↦ ENNReal.ofReal (g s))
      (J.max' h) (hJ _ (J.max'_mem h))

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- A sum over distinct random times strictly before `u` is bounded by the sum over all the times
strictly before `u`. -/
lemma tsum_ite_lt_le_tsum {p : ℕ → WithTop ι} (hp : ∀ n m, p n = p m → p n ≠ ⊤ → n = m)
    (u : WithTop ι) (h : ι → ℝ≥0∞) :
    ∑' n, (if p n < u then h (p n).untopA else 0)
      ≤ ∑' s : {s : ι // (s : WithTop ι) < u}, h s := by
  classical
  have h_eq : (fun n ↦ if p n < u then h (p n).untopA else 0)
      = {n | p n < u}.indicator fun n ↦ h (p n).untopA := by
    ext n
    simp [indicator_apply]
  rw [h_eq, ← tsum_subtype]
  set f : {n // p n < u} → {s : ι // (s : WithTop ι) < u} := fun n ↦
    ⟨(p n).untopA, by rw [WithTop.coe_untopA n.property.ne_top]; exact n.property⟩
  have hf : Injective f := by
    intro n m hnm
    have h1 : (p n).untopA = (p m).untopA := congrArg Subtype.val hnm
    refine Subtype.ext (hp n m ?_ n.property.ne_top)
    rw [← WithTop.coe_untopA n.property.ne_top, ← WithTop.coe_untopA m.property.ne_top, h1]
  exact tsum_comp_le_tsum_of_injective hf fun s ↦ h s

/-- For a monotone function without jumps, the values of the function stopped at `τ` are bounded
by the supremum of its values strictly before `τ`. -/
lemma iSup_ofReal_stopped_le_iSup_lt (hg : Monotone g) (hg0 : g ⊥ ≤ 0) (hg_jump : ∀ u, Δ g u = 0)
    (τ : WithTop ι) :
    ⨆ t : ι, ENNReal.ofReal (g (min (t : WithTop ι) τ).untopA)
      ≤ ⨆ (s : ι) (_ : (s : WithTop ι) < τ), ENNReal.ofReal (g s) := by
  refine iSup_le fun t ↦ ?_
  by_cases ht : (t : WithTop ι) < τ
  · rw [min_eq_left ht.le, WithTop.untopA_coe]
    exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) < τ) ↦ ENNReal.ofReal (g s)) t ht
  · rw [not_lt] at ht
    obtain ⟨u, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
    rw [min_eq_right ht, WithTop.untopA_coe]
    refine (ofReal_le_iSup_lt_of_jump_eq_zero hg hg0 (hg_jump u)).trans ?_
    exact iSup₂_mono' fun s hs ↦ ⟨s, WithTop.coe_lt_coe.2 hs, le_rfl⟩

end Pathwise

/-! ### Square-integrable martingales -/

section SquareIntegrable

-- TODO: move to `Mathlib/Analysis/InnerProductSpace/Subspace.lean`
/-- The squared norm of the sum of a summable family of pairwise orthogonal vectors is the sum of
the squared norms. -/
lemma hasSum_norm_sq_of_pairwise_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : ℕ → H} (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0)
    (h : Summable v) :
    HasSum (fun n ↦ ‖v n‖ ^ 2) (‖∑' n, v n‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _)]
  simp_rw [← norm_sum_sq_of_pairwise_inner_eq_zero hv]
  exact ((continuous_norm.pow 2).tendsto _).comp h.hasSum.tendsto_sum_nat

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Doob's `L²` inequality** for square-integrable martingales:
`E (sup_t ‖X_t‖)² ≤ 4 E ‖X_∞‖²`. -/
lemma IsSquareIntegrable.lintegral_iSup_sq_le (hX : IsSquareIntegrable X 𝓕 P) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖𝓕.limitProcess X P ω‖ₑ ^ 2 ∂P := by
  have h := integral_iSup_norm_rpow_le hX.martingale hX.isRightContinuous (p := 2) (by norm_num)
  have h4 : ENNReal.ofReal ((2 / (2 - 1)) ^ (2 : ℝ)) = 4 := by norm_num
  rw [← hX.iSup_lintegral_pow_two_eq]
  simpa only [ENNReal.rpow_ofNat, h4] using h

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

/-- For a square-integrable martingale `X` with `X_⊥ = 0`, `E ‖X_∞‖² = E ⟨X⟩_∞`. -/
lemma IsSquareIntegrable.lintegral_enorm_limitProcess_sq_eq (hX : IsSquareIntegrable X 𝓕 P)
    (h0 : X ⊥ =ᵐ[P] 0) :
    ∫⁻ ω, ‖𝓕.limitProcess X P ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ⨆ t, ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) ∂P := by
  rw [← hX.iSup_lintegral_pow_two_eq]
  have h_bot : ∫ ω, ‖X ⊥ ω‖ ^ 2 ∂P = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [h0] with ω hω; simp [hω])
  have h_t (t : ι) : ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_predQuadVariation t)
      (ae_of_all _ fun ω ↦ predQuadVariation_nonneg t ω), hX.integral_predQuadVariation t, h_bot,
      sub_zero, ofReal_integral_eq_lintegral_ofReal (hX.integrable_sq t)
        (ae_of_all _ fun ω ↦ by positivity)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [h_t]
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_mono (ω : Ω) : Monotone fun t ↦ ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) :=
    fun _ _ h ↦ ENNReal.ofReal_le_ofReal (monotone_predQuadVariation ω h)
  have h_meas (t : ι) : Measurable fun ω ↦ ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) :=
    ((isStronglyPredictable_predQuadVariation.stronglyAdapted t).mono
      (𝓕.le t)).measurable.ennreal_ofReal
  have h_lmono : Monotone fun t ↦ ∫⁻ ω, ENNReal.ofReal (⟨X; P, 𝓕⟩ₘ t ω) ∂P :=
    fun _ _ hst ↦ lintegral_mono fun ω ↦ h_mono ω hst
  rw [← h_lmono.iSup_comp_tendsto_atTop hu]
  simp_rw [← fun ω ↦ (h_mono ω).iSup_comp_tendsto_atTop hu]
  rw [lintegral_iSup (fun n ↦ h_meas (u n)) fun n m hnm ω ↦ h_mono ω (hu_mono hnm)]

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [MeasurableSpace ι] [BorelSpace ι] in
/-- Stopping a square-integrable martingale does not increase its norm in the Hilbert space of
square-integrable martingales. -/
lemma IsSquareIntegrable.norm_mk_stoppedProcess_le (hX : IsSquareIntegrable X 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ‖SquareIntegrable.mk (stoppedProcess X τ) (hX.stoppedProcess hτ).isAESquareIntegrable‖
      ≤ ‖SquareIntegrable.mk X hX.isAESquareIntegrable‖ := by
  rw [← eNorm_le_iff_norm_le, SquareIntegrable.enorm_def, SquareIntegrable.enorm_def,
    eLpNorm_congr_ae (𝓕.limitProcess_congr (SquareIntegrable.mk_indist _)),
    eLpNorm_congr_ae (𝓕.limitProcess_congr (SquareIntegrable.mk_indist _)),
    eLpNorm_congr_ae ((hX.limitProcess_stoppedProcess hτ).trans
      (hX.condExp_limitProcess_ae_eq' hτ).symm)]
  exact eLpNorm_condExp_le_eLpNorm _ (by simp)

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P] [MeasurableSpace ι]
  [BorelSpace ι] in
/-- The second moment of the terminal value of a square-integrable martingale is its squared norm
in the Hilbert space of square-integrable martingales. -/
lemma IsSquareIntegrable.lintegral_enorm_limitProcess_sq (hX : IsSquareIntegrable X 𝓕 P) :
    ∫⁻ ω, ‖𝓕.limitProcess X P ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (‖SquareIntegrable.mk X hX.isAESquareIntegrable‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq,
    ← IsAESquareIntegrable.inner_limitProcess_eq hX.isAESquareIntegrable hX.isAESquareIntegrable,
    ofReal_integral_eq_lintegral_ofReal
      (hX.memLp_limitProcess.integrable_inner hX.memLp_limitProcess)
      (ae_of_all _ fun ω ↦ real_inner_self_nonneg)]
  refine lintegral_congr fun ω ↦ ?_
  rw [real_inner_self_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {M : ι → Ω → F}

/-- The jump of the predictable quadratic variation of a square-integrable martingale at a stopping
time is integrable. -/
lemma IsSquareIntegrable.integrable_jumpAt_predQuadVariation (hM : IsSquareIntegrable M 𝓕 P)
    {σ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ) :
    Integrable (jumpAt ⟨M; P, 𝓕⟩ₘ σ) P := by
  refine ⟨(((isStronglyPredictable_predQuadVariation.isStronglyPredictable_jump
      fun ω ↦ (isCadlag_predQuadVariation (X := M) (P := P) (𝓕 := 𝓕) ω).tendsto_nhdsLT
      ).stronglyMeasurable_indicator_stoppedValue_left).mono
    hσ.leftMeasurableSpace_le_ambient).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun ω ↦ enorm_jumpAt_le isCadlag_predQuadVariation σ ω).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  refine ENNReal.mul_lt_top (by simp) ((lintegral_mono fun ω ↦ iSup_mono fun t ↦ ?_).trans_lt
    hM.lintegral_iSup_predQuadVariation_lt_top)
  rw [Real.eNorm_of_nonneg (predQuadVariation_nonneg t ω)]


/-- **Métivier 19.5 for one predictable jump.** Let `M` be a square-integrable martingale, `σ` a
predictable time and `τ` a stopping time. There is a centered jump `ξ'` at `σ` which coincides with
the jump `ΔM_σ` on `{σ < τ}` and satisfies
`E ‖ξ' 1_{σ < ∞}‖² ≤ E[1_{σ < τ} (‖ΔM_σ‖² + Δ⟨M⟩_σ)]`. -/
lemma IsSquareIntegrable.exists_isCenteredJump_eq_on_lt (hM : IsSquareIntegrable M 𝓕 P)
    {σ : Ω → WithTop ι} (hσ : IsPredictableTime 𝓕 σ) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∃ ξ' : Ω → F, IsCenteredJump σ ξ' 𝓕 P ∧ (∀ ω, σ ω < τ ω → ξ' ω = jumpAt M σ ω) ∧
      ∫ ω, ‖{ω | σ ω ≠ ⊤}.indicator ξ' ω‖ ^ 2 ∂P
        ≤ ∫ ω in {ω | σ ω < τ ω}, (‖jumpAt M σ ω‖ ^ 2 + jumpAt ⟨M; P, 𝓕⟩ₘ σ ω) ∂P := by
  classical
  set A := {ω | σ ω < τ ω} with hA_def
  set f := jumpAt M σ with hf_def
  set g := jumpAt ⟨M; P, 𝓕⟩ₘ σ with hg_def
  have hσ' := hσ.isStoppingTime
  have hm := hσ'.leftMeasurableSpace_le_ambient
  have hA_σ : MeasurableSet[hσ'.measurableSpace] A := by
    have h := (hτ.measurableSet_stopping_time_le hσ').compl
    convert h using 1
    ext ω
    simp [hA_def]
  have hA : MeasurableSet A := hσ'.measurableSpace_le _ hA_σ
  have hf_jump := hM.isCenteredJump_jumpAt hσ
  have hf : MemLp f 2 P := hf_jump.memLp
  have hf_cond : P[f | leftMeasurableSpace 𝓕 σ] =ᵐ[P] 0 := by
    have := hf_jump.condExp_eq_zero
    rwa [indicator_jumpAt] at this
  have hg_meas : StronglyMeasurable[leftMeasurableSpace 𝓕 σ] g :=
    (isStronglyPredictable_predQuadVariation.isStronglyPredictable_jump
      fun ω ↦ (isCadlag_predQuadVariation (X := M) (P := P) (𝓕 := 𝓕) ω).tendsto_nhdsLT
      ).stronglyMeasurable_indicator_stoppedValue_left
  have hg_int : Integrable g P := by
    refine ⟨(hg_meas.mono hm).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun ω ↦ enorm_jumpAt_le isCadlag_predQuadVariation σ ω).trans_lt ?_
    rw [lintegral_const_mul' _ _ (by simp)]
    refine ENNReal.mul_lt_top (by simp) ((lintegral_mono fun ω ↦ iSup_mono fun t ↦ ?_).trans_lt
      hM.lintegral_iSup_predQuadVariation_lt_top)
    rw [Real.eNorm_of_nonneg (predQuadVariation_nonneg t ω)]
  obtain ⟨ζ, hζ_meas, hζ, hζ_cond, hζ_bound⟩ := exists_centered_indicator_add hm hA hf
    hf_cond hg_meas hg_int fun G hG ↦ hM.setIntegral_jumpAt_predQuadVariation hσ hG
  set ξ' := A.indicator f + Aᶜ.indicator ζ with hξ'_def
  have hAf : MemLp (A.indicator f) 2 P := hf.indicator hA.nullMeasurableSet
  have hξ' : MemLp ξ' 2 P := hAf.add hζ
  have h_norm (ω : Ω) :
      ‖ξ' ω‖ ^ 2 = A.indicator (fun ω ↦ ‖f ω‖ ^ 2) ω + ‖Aᶜ.indicator ζ ω‖ ^ 2 := by
    by_cases hω : ω ∈ A <;> simp [hξ'_def, hω]
  refine ⟨ξ', ⟨hσ', ?_, hξ', fun B hB ↦ ?_⟩, fun ω hω ↦ by simp [hξ'_def, show ω ∈ A from hω],
    ?_⟩
  · exact (hf_jump.stronglyMeasurable.indicator hA_σ).add
      ((hζ_meas.mono hσ'.leftMeasurableSpace_le).indicator hA_σ.compl)
  · have hS_top : MeasurableSet[leftMeasurableSpace 𝓕 σ] {ω | σ ω ≠ ⊤} :=
      measurable_leftMeasurableSpace 𝓕 σ (measurableSet_singleton ⊤).compl
    rw [setIntegral_indicator (hm _ hS_top), ← setIntegral_condExp hm (hξ'.integrable one_le_two)
      (hB.inter hS_top)]
    refine (setIntegral_congr_ae (g := fun _ ↦ (0 : F)) (hm _ (hB.inter hS_top)) ?_).trans
      (by simp)
    filter_upwards [hζ_cond] with ω hω _
    simpa using hω
  · calc ∫ ω, ‖{ω | σ ω ≠ ⊤}.indicator ξ' ω‖ ^ 2 ∂P ≤ ∫ ω, ‖ξ' ω‖ ^ 2 ∂P := by
          refine integral_mono (hξ'.indicator (hσ'.measurableSpace_le _
            (by simpa [lt_top_iff_ne_top] using hσ'.measurableSet_lt_top)).nullMeasurableSet
            |>.integrable_norm_pow two_ne_zero) (hξ'.integrable_norm_pow two_ne_zero) fun ω ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2
      _ = ∫ ω in A, ‖f ω‖ ^ 2 ∂P + ∫ ω, ‖Aᶜ.indicator ζ ω‖ ^ 2 ∂P := by
          simp_rw [h_norm]
          rw [integral_add ((hf.integrable_norm_pow two_ne_zero).indicator hA)
            (hζ.integrable_norm_pow two_ne_zero), integral_indicator hA]
      _ ≤ ∫ ω in A, ‖f ω‖ ^ 2 ∂P + ∫ ω in A, g ω ∂P := by gcongr
      _ = ∫ ω in A, (‖f ω‖ ^ 2 + g ω) ∂P := by
          rw [integral_add (hf.integrable_norm_pow two_ne_zero).integrableOn hg_int.integrableOn]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- A convergent series of single jumps vanishes at `⊥`, almost surely. -/
lemma ae_coe_tsum_toSquareIntegrable_bot {S : ℕ → Ω → WithTop ι} {ξ : ℕ → Ω → F}
    (hξ : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (h_sum : Summable fun n ↦ (hξ n).toSquareIntegrable) :
    ∀ᵐ ω ∂P, (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕) ⊥ ω = 0 := by
  obtain ⟨φ, -, h_unif⟩ := exists_subseq_ae_tendstoUniformly_of_hasSum
    (fun n ↦ (hξ n).isSquareIntegrable) h_sum.hasSum
  filter_upwards [h_unif, ae_all_iff.2 fun n ↦ (hξ n).ae_eq_zero_of_eq_bot] with ω hω h_bot
  refine tendsto_nhds_unique (hω.tendsto_at ⊥) (tendsto_const_nhds.congr fun k ↦ ?_)
  refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
  rw [singleJump_apply]
  split_ifs with h
  · exact h_bot n (le_bot_iff.1 (by simpa using h))
  · rfl

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- Two convergent series of single jumps at the same times `S n`, whose jumps coincide on
`{S n < τ}`, coincide strictly before `τ`, almost surely. -/
lemma ae_coe_tsum_toSquareIntegrable_eq_of_lt {S : ℕ → Ω → WithTop ι} {ξ ξ' : ℕ → Ω → F}
    (hξ : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P) (hξ' : ∀ n, IsCenteredJump (S n) (ξ' n) 𝓕 P)
    (h_sum : Summable fun n ↦ (hξ n).toSquareIntegrable)
    (h_sum' : Summable fun n ↦ (hξ' n).toSquareIntegrable) {τ : Ω → WithTop ι}
    (h_eq : ∀ n ω, S n ω < τ ω → ξ' n ω = ξ n ω) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      (∑' n, (hξ' n).toSquareIntegrable : SquareIntegrable F P 𝓕) t ω
        = (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕) t ω := by
  set w := (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕)
  set W := (∑' n, (hξ' n).toSquareIntegrable : SquareIntegrable F P 𝓕)
  have hY (n : ℕ) : IsSquareIntegrable (singleJump (S n) (ξ' n) - singleJump (S n) (ξ n)) 𝓕 P :=
    (hξ' n).isSquareIntegrable.sub (hξ n).isSquareIntegrable
  have h_has : HasSum (fun n ↦ SquareIntegrable.mk _ (hY n).isAESquareIntegrable) (W - w) := by
    convert h_sum'.hasSum.sub h_sum.hasSum using 1
    ext1 n
    exact SquareIntegrable.mk_sub
  obtain ⟨φ, -, h_unif⟩ := exists_subseq_ae_tendstoUniformly_of_hasSum hY h_has
  filter_upwards [h_unif, SquareIntegrable.coe_sub W w] with ω hω hsub t ht
  have h0 : (W - w : SquareIntegrable F P 𝓕) t ω = 0 := by
    refine tendsto_nhds_unique (hω.tendsto_at t) (tendsto_const_nhds.congr fun k ↦ ?_)
    refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
    simp only [Pi.sub_apply, singleJump_apply]
    split_ifs with h
    · rw [h_eq n ω (h.trans_lt ht), sub_self]
    · exact sub_zero 0
  have := hsub t
  rw [h0, Pi.sub_apply] at this
  exact (sub_eq_zero.1 this.symm)

/-- **The modified predictable-jump part** (Métivier 19.5). Let `M` be a square-integrable
martingale, `S n` predictable times with pairwise disjoint graphs and `τ` a stopping time. There is
a square-integrable martingale `W` which coincides with the series
`M̌ = Σ_n ΔM_{S n} 1_{[[S n, ∞[[}` strictly before `τ`, is strongly orthogonal to every
square-integrable martingale `L` which does not jump at the times `S n` (with
`E⟪L_⊥, W_⊥⟫ = 0`), and satisfies
`E ‖W_∞‖² ≤ E Σ_n 1_{S n < τ} (‖ΔM_{S n}‖² + Δ⟨M⟩_{S n})`. -/
theorem IsSquareIntegrable.exists_modified_predictableJumpPart (hM : IsSquareIntegrable M 𝓕 P)
    {S : ℕ → Ω → WithTop ι} (hS : ∀ n, IsPredictableTime 𝓕 (S n))
    (hS_disj : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m)))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∃ W : SquareIntegrable F P 𝓕,
      (∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → W t ω
        = (∑' n, (hM.isCenteredJump_jumpAt (hS n)).toSquareIntegrable :
            SquareIntegrable F P 𝓕) t ω) ∧
      (∀ L : ι → Ω → F, IsSquareIntegrable L 𝓕 P → (∀ n, jumpAt L (S n) =ᵐ[P] 0) →
        IsStronglyOrthogonal L W 𝓕 P ∧ ∫ ω, ⟪L ⊥ ω, W ⊥ ω⟫ ∂P = 0) ∧
      ENNReal.ofReal (‖W‖ ^ 2) ≤ ∫⁻ ω, ∑' n, {ω | S n ω < τ ω}.indicator
        (fun ω ↦ ENNReal.ofReal (‖jumpAt M (S n) ω‖ ^ 2 + jumpAt ⟨M; P, 𝓕⟩ₘ (S n) ω)) ω ∂P := by
  have hξ (n : ℕ) := hM.isCenteredJump_jumpAt (hS n)
  have hw_sum := hM.summable_toSquareIntegrable_jumpAt hS hS_disj
  -- the modified jumps
  choose ξ' hξ' hξ'_eq hξ'_bound using fun n ↦ hM.exists_isCenteredJump_eq_on_lt (hS n) hτ
  have hv_orth : Pairwise fun i j ↦
      ⟪(hξ i).toSquareIntegrable, (hξ j).toSquareIntegrable⟫ = 0 := fun i j hij ↦
    (hξ i).inner_toSquareIntegrable_eq_zero (hξ j) (hS_disj hij)
  have hv'_orth : Pairwise fun i j ↦
      ⟪(hξ' i).toSquareIntegrable, (hξ' j).toSquareIntegrable⟫ = 0 := fun i j hij ↦
    (hξ' i).inner_toSquareIntegrable_eq_zero (hξ' j) (hS_disj hij)
  have hv'_bound (n : ℕ) : ‖(hξ' n).toSquareIntegrable‖ ^ 2
      ≤ ∫ ω in {ω | S n ω < τ ω}, (‖jumpAt M (S n) ω‖ ^ 2 + jumpAt ⟨M; P, 𝓕⟩ₘ (S n) ω) ∂P := by
    rw [(hξ' n).norm_toSquareIntegrable_sq]
    exact hξ'_bound n
  have hjump_nonneg (n : ℕ) (ω : Ω) : 0 ≤ jumpAt ⟨M; P, 𝓕⟩ₘ (S n) ω := by
    simp only [jumpAt_def, indicator_apply]
    split_ifs
    · exact jump_nonneg_of_monotone (monotone_predQuadVariation ω)
    · exact le_rfl
  have h_int (n : ℕ) : Integrable
      (fun ω ↦ ‖jumpAt M (S n) ω‖ ^ 2 + jumpAt ⟨M; P, 𝓕⟩ₘ (S n) ω) P :=
    ((hξ n).memLp.integrable_norm_pow two_ne_zero).add
      (hM.integrable_jumpAt_predQuadVariation (hS n).isStoppingTime)
  have hv'_bound' (n : ℕ) :
      ‖(hξ' n).toSquareIntegrable‖ ^ 2 ≤ 2 * ‖(hξ n).toSquareIntegrable‖ ^ 2 := by
    have hg_eq := hM.setIntegral_jumpAt_predQuadVariation (hS n) (B := univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hg_eq
    rw [(hξ n).norm_toSquareIntegrable_sq, indicator_jumpAt]
    refine (hv'_bound n).trans ((setIntegral_le_integral (h_int n)
      (ae_of_all _ fun ω ↦ add_nonneg (sq_nonneg _) (hjump_nonneg n ω))).trans (le_of_eq ?_))
    rw [integral_add ((hξ n).memLp.integrable_norm_pow two_ne_zero)
      (hM.integrable_jumpAt_predQuadVariation (hS n).isStoppingTime), hg_eq]
    ring
  have hv_sq := hasSum_norm_sq_of_pairwise_inner_eq_zero hv_orth hw_sum
  have hv'_sq_sum : Summable fun n ↦ ‖(hξ' n).toSquareIntegrable‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hv'_bound' (hv_sq.summable.mul_left 2)
  have hW_sum := summable_toSquareIntegrable hξ' hS_disj hv'_sq_sum
  have hA (n : ℕ) : MeasurableSet {ω | S n ω < τ ω} := by
    have h := (hτ.measurableSet_stopping_time_le (hS n).isStoppingTime).compl
    refine (hS n).isStoppingTime.measurableSpace_le _ ?_
    convert h using 1
    ext ω
    simp
  refine ⟨∑' n, (hξ' n).toSquareIntegrable,
    ae_coe_tsum_toSquareIntegrable_eq_of_lt hξ hξ' hw_sum hW_sum hξ'_eq,
    fun L hL hL_jump ↦ ⟨isStronglyOrthogonal_tsum_toSquareIntegrable hξ' hW_sum hL hL_jump, ?_⟩,
    ?_⟩
  · have := integral_inner_stoppedValue_tsum_toSquareIntegrable_eq_zero hξ' hW_sum hL hL_jump
      (isStoppingTime_const 𝓕 ⊥) (τ := fun _ ↦ ((⊥ : ι) : WithTop ι)) (N := ⊥) fun _ ↦ le_rfl
    simpa only [stoppedValue, WithTop.untopA_coe] using this
  calc ENNReal.ofReal (‖∑' n, (hξ' n).toSquareIntegrable‖ ^ 2)
      = ENNReal.ofReal (∑' n, ‖(hξ' n).toSquareIntegrable‖ ^ 2) := by
        rw [(hasSum_norm_sq_of_pairwise_inner_eq_zero hv'_orth hW_sum).tsum_eq]
    _ = ∑' n, ENNReal.ofReal (‖(hξ' n).toSquareIntegrable‖ ^ 2) :=
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hv'_sq_sum
    _ ≤ ∑' n, ENNReal.ofReal (∫ ω in {ω | S n ω < τ ω},
          (‖jumpAt M (S n) ω‖ ^ 2 + jumpAt ⟨M; P, 𝓕⟩ₘ (S n) ω) ∂P) :=
        tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hv'_bound n)
    _ = ∑' n, ∫⁻ ω, {ω | S n ω < τ ω}.indicator
          (fun ω ↦ ENNReal.ofReal (‖jumpAt M (S n) ω‖ ^ 2 + jumpAt ⟨M; P, 𝓕⟩ₘ (S n) ω)) ω ∂P := by
        congr 1
        ext n
        rw [ofReal_integral_eq_lintegral_ofReal (h_int n).integrableOn
          (ae_of_all _ fun ω ↦ add_nonneg (sq_nonneg _) (hjump_nonneg n ω)),
          lintegral_indicator (hA n)]
    _ = _ := (lintegral_tsum fun n ↦
        ((h_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal.indicator (hA n))).symm

/-- **Maximal inequality strictly before a stopping time** (Métivier 19.4 and 20.6, Métivier and
Pellaumail). Let `M` be a square-integrable martingale with values in a Hilbert space, with
`M_⊥ = 0`, and let `τ` be a stopping time. Then
`E sup_{t < τ} ‖M_t‖² ≤ 4 E(⟨M⟩_{τ-} + Σ_{s < τ} ‖ΔM_s‖²)`, where `⟨M⟩_{τ-} = sup_{t < τ} ⟨M⟩_t`
(which is `0` on `{τ = ⊥}`). Both sides can be infinite. -/
theorem IsSquareIntegrable.lintegral_iSup_lt_le (hM : IsSquareIntegrable M 𝓕 P)
    (hM0 : M ⊥ =ᵐ[P] 0) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ι // (s : WithTop ι) < τ ω}, ‖Δ (M · ω) s‖ₑ ^ 2) ∂P := by
  classical
  -- the jumps of `M` are covered by predictable and totally inaccessible times
  obtain ⟨S, T, hS, hT, hS_disj, -, -, -, h_cover⟩ :=
    exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet P hM.martingale.stronglyAdapted
      hM.cadlag
  have hS_inj : ∀ n m ω, S n ω = S m ω → S n ω ≠ ⊤ → n = m := by
    intro n m ω h h_top
    by_contra hnm
    exact h_top (eq_top_of_disjoint_stochGraph (hS_disj hnm) h)
  -- the predictable-jump part `w` of `M` and `N = M - w`
  have hξ (n : ℕ) := hM.isCenteredJump_jumpAt (hS n)
  have hw_sum := hM.summable_toSquareIntegrable_jumpAt hS hS_disj
  set w := (∑' n, (hξ n).toSquareIntegrable : SquareIntegrable F P 𝓕) with hw_def
  have hw := w.isSquareIntegrable_coe
  set N : ι → Ω → F := fun t ω ↦ M t ω - w t ω with hN_def
  have hN : IsSquareIntegrable N 𝓕 P := hM.sub hw
  have hN_jump (R : Ω → WithTop ι) (hR : IsPredictableTime 𝓕 R) : jumpAt N R =ᵐ[P] 0 :=
    hM.jumpAt_sub_tsum_eq_zero hS hS_disj hT h_cover hR
  have hN_cont := hN.ae_jump_predQuadVariation_eq_zero hN_jump
  have h_qv : ∀ᵐ ω ∂P, ∀ t,
      ⟨M; P, 𝓕⟩ₘ t ω = ⟨N; P, 𝓕⟩ₘ t ω + ⟨(w : ι → Ω → F); P, 𝓕⟩ₘ t ω := by
    have h := (isStronglyOrthogonal_tsum_toSquareIntegrable hξ hw_sum hN
      fun n ↦ hN_jump _ (hS n)).predQuadVariation_add hN hw
    have h_eq : N + (w : ι → Ω → F) = M := by
      ext t ω
      simp [hN_def]
    rwa [h_eq] at h
  have hw0 : ∀ᵐ ω ∂P, w ⊥ ω = 0 := ae_coe_tsum_toSquareIntegrable_bot hξ hw_sum
  have hN0 : N ⊥ =ᵐ[P] 0 := by
    filter_upwards [hM0, hw0] with ω h1 h2
    simp [hN_def, h1, h2]
  -- the modified predictable-jump part `W`
  obtain ⟨W, hWw, hNW, hW_norm⟩ := hM.exists_modified_predictableJumpPart hS hS_disj hτ
  obtain ⟨hNW, hNW_bot⟩ := hNW N hN fun n ↦ hN_jump _ (hS n)
  have hW := W.isSquareIntegrable_coe
  set G : ℕ → Ω → ℝ≥0∞ := fun n ↦ {ω | S n ω < τ ω}.indicator
    (fun ω ↦ ENNReal.ofReal (‖jumpAt M (S n) ω‖ ^ 2 + jumpAt ⟨M; P, 𝓕⟩ₘ (S n) ω)) with hG_def
  -- the martingale `X = N + W` coincides with `M` strictly before `τ`
  set X : ι → Ω → F := N + W with hX_def
  have hXτ := (hN.add hW).stoppedProcess hτ
  have hNτ := hN.stoppedProcess hτ
  have hWτ := hW.stoppedProcess hτ
  have h_bot_stop {Y : ι → Ω → F} (ω : Ω) : stoppedProcess Y τ ⊥ ω = Y ⊥ ω := by
    have h : min ((⊥ : ι) : WithTop ι) (τ ω) = ((⊥ : ι) : WithTop ι) :=
      min_eq_left (by rw [WithTop.coe_bot]; exact bot_le)
    simp only [stoppedProcess, h, WithTop.untopA_coe]
  -- step 1: the supremum strictly before `τ`
  have h1 : ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (⨆ t, ‖stoppedProcess X τ t ω‖ₑ) ^ 2 ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hWw] with ω hω
    refine iSup₂_le fun t ht ↦ ?_
    have h_eq : M t ω = stoppedProcess X τ t ω := by
      simp only [stoppedProcess, min_eq_left ht.le, WithTop.untopA_coe, hX_def, Pi.add_apply,
        hN_def, hω t ht, ← hw_def, sub_add_cancel]
    rw [h_eq]
    exact pow_le_pow_left' (le_iSup (fun t ↦ ‖stoppedProcess X τ t ω‖ₑ) t) 2
  -- step 2: Doob's inequality and orthogonality
  have h_mk : SquareIntegrable.mk _ hXτ.isAESquareIntegrable
      = SquareIntegrable.mk _ hNτ.isAESquareIntegrable
        + SquareIntegrable.mk _ hWτ.isAESquareIntegrable := by
    rw [← SquareIntegrable.mk_add, SquareIntegrable.mk_eq_mk, stoppedProcess_add]
  have h_inner : ⟪SquareIntegrable.mk _ hNτ.isAESquareIntegrable,
      SquareIntegrable.mk _ hWτ.isAESquareIntegrable⟫ = 0 :=
    (hNW.stoppedProcess hN hW hτ).inner_mk_eq_zero hNτ hWτ (by simpa [h_bot_stop] using hNW_bot)
  have h2 : ∫⁻ ω, ‖𝓕.limitProcess (stoppedProcess X τ) P ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (‖SquareIntegrable.mk _ hNτ.isAESquareIntegrable‖ ^ 2)
        + ENNReal.ofReal (‖SquareIntegrable.mk _ hWτ.isAESquareIntegrable‖ ^ 2) := by
    rw [hXτ.lintegral_enorm_limitProcess_sq, h_mk, norm_add_sq_real, h_inner, mul_zero,
      add_zero, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  -- step 3: the part `N` without predictable jumps
  have h3 : ENNReal.ofReal (‖SquareIntegrable.mk _ hNτ.isAESquareIntegrable‖ ^ 2)
      ≤ ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨N; P, 𝓕⟩ₘ t ω) ∂P := by
    rw [← hNτ.lintegral_enorm_limitProcess_sq, hNτ.lintegral_enorm_limitProcess_sq_eq
      (by filter_upwards [hN0] with ω hω; rw [h_bot_stop]; exact hω)]
    refine lintegral_mono_ae ?_
    filter_upwards [predQuadVariation_stoppedProcess hN.isLocallySquareIntegrable hN.cadlag
      hN.martingale.stronglyAdapted hτ, hN_cont] with ω h1 h2
    simp_rw [h1]
    exact iSup_ofReal_stopped_le_iSup_lt (monotone_predQuadVariation ω) (by simp) h2 (τ ω)
  -- step 4: the modified jumps `W`
  have h4 : ENNReal.ofReal (‖SquareIntegrable.mk _ hWτ.isAESquareIntegrable‖ ^ 2)
      ≤ ∫⁻ ω, ∑' n, G n ω ∂P := by
    have h_le := hW.norm_mk_stoppedProcess_le hτ
    have hW_mk : SquareIntegrable.mk (W : ι → Ω → F) hW.isAESquareIntegrable = W := by
      ext
      exact SquareIntegrable.mk_indist _
    rw [hW_mk] at h_le
    exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h_le 2)).trans hW_norm
  -- step 5: pathwise comparison
  have h5 : ∀ᵐ ω ∂P, (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨N; P, 𝓕⟩ₘ t ω))
      + ∑' n, G n ω ≤ (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ι // (s : WithTop ι) < τ ω}, ‖Δ (M · ω) s‖ₑ ^ 2 := by
    filter_upwards [h_qv, hN_cont] with ω h_qvω h_cont
    set wp : ι → Ω → F := (w : ι → Ω → F)
    have h_path : (⟨M; P, 𝓕⟩ₘ · ω) = (⟨N; P, 𝓕⟩ₘ · ω) + (⟨wp; P, 𝓕⟩ₘ · ω) := funext h_qvω
    have h_jump_eq (t : ι) : Δ (⟨M; P, 𝓕⟩ₘ · ω) t = Δ (⟨wp; P, 𝓕⟩ₘ · ω) t := by
      rw [h_path, jump_add ((isCadlag_predQuadVariation ω).tendsto_nhdsLT t)
        ((isCadlag_predQuadVariation ω).tendsto_nhdsLT t), h_cont t, zero_add]
    have h_split : ∑' n, G n ω
        = (∑' n, if S n ω < τ ω then ‖Δ (M · ω) (S n ω).untopA‖ₑ ^ 2 else 0)
          + ∑' n, if S n ω < τ ω then ENNReal.ofReal (Δ (⟨wp; P, 𝓕⟩ₘ · ω) (S n ω).untopA)
            else 0 := by
      rw [← tsum_add]
      congr 1
      ext n
      by_cases hn : S n ω < τ ω
      · have h_coe : S n ω = ((S n ω).untopA : WithTop ι) := (WithTop.coe_untopA hn.ne_top).symm
        simp only [hG_def, indicator_of_mem (show ω ∈ {ω | S n ω < τ ω} from hn), hn, ite_true]
        rw [jumpAt_of_eq_coe h_coe, jumpAt_of_eq_coe h_coe, h_jump_eq,
          ENNReal.ofReal_add (sq_nonneg _) (jump_nonneg_of_monotone (monotone_predQuadVariation ω)),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · simp [hG_def, hn]
    rw [h_split]
    have hp : ∀ n m, S n ω = S m ω → S n ω ≠ ⊤ → n = m := fun n m h h_top ↦ hS_inj n m ω h h_top
    have hJ := tsum_ite_lt_le_tsum hp (τ ω) (fun s ↦ ‖Δ (M · ω) s‖ₑ ^ 2)
    have hQ := tsum_ofReal_jump_le_iSup_lt (monotone_predQuadVariation (X := wp) (P := P)
      (𝓕 := 𝓕) ω) (predQuadVariation_nonneg _ _) hp (τ ω)
    have hC : (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨N; P, 𝓕⟩ₘ t ω))
        + (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨wp; P, 𝓕⟩ₘ t ω))
        ≤ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω) := by
      simp_rw [iSup_subtype']
      rcases isEmpty_or_nonempty {t : ι // (t : WithTop ι) < τ ω} with h | h
      · simp
      refine ENNReal.iSup_add_iSup_le fun i j ↦ ?_
      set k : {t : ι // (t : WithTop ι) < τ ω} := if i.val ≤ j.val then j else i with hk
      have hik : i.val ≤ k.val := by
        simp only [hk]
        split_ifs with h
        · exact h
        · exact le_rfl
      have hjk : j.val ≤ k.val := by
        simp only [hk]
        split_ifs with h
        · exact le_rfl
        · exact (not_le.1 h).le
      refine le_trans ?_ (le_iSup (fun t : {t : ι // (t : WithTop ι) < τ ω} ↦
        ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω)) k)
      rw [h_qvω k, ENNReal.ofReal_add (predQuadVariation_nonneg _ _)
        (predQuadVariation_nonneg _ _)]
      exact add_le_add (ENNReal.ofReal_le_ofReal (monotone_predQuadVariation ω hik))
        (ENNReal.ofReal_le_ofReal (monotone_predQuadVariation ω hjk))
    calc (⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨N; P, 𝓕⟩ₘ t ω))
          + ((∑' n, if S n ω < τ ω then ‖Δ (M · ω) (S n ω).untopA‖ₑ ^ 2 else 0)
            + ∑' n, if S n ω < τ ω then ENNReal.ofReal (Δ (⟨wp; P, 𝓕⟩ₘ · ω) (S n ω).untopA)
              else 0)
        = ((⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨N; P, 𝓕⟩ₘ t ω))
            + ∑' n, if S n ω < τ ω then ENNReal.ofReal (Δ (⟨wp; P, 𝓕⟩ₘ · ω) (S n ω).untopA)
              else 0)
          + ∑' n, if S n ω < τ ω then ‖Δ (M · ω) (S n ω).untopA‖ₑ ^ 2 else 0 := by ring
      _ ≤ _ := add_le_add ((add_le_add le_rfl hQ).trans hC) hJ
  calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (⨆ t, ‖stoppedProcess X τ t ω‖ₑ) ^ 2 ∂P := h1
    _ ≤ 4 * ∫⁻ ω, ‖𝓕.limitProcess (stoppedProcess X τ) P ω‖ₑ ^ 2 ∂P :=
        hXτ.lintegral_iSup_sq_le
    _ ≤ 4 * ((∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨N; P, 𝓕⟩ₘ t ω) ∂P)
        + ∫⁻ ω, ∑' n, G n ω ∂P) := by
        rw [h2]
        gcongr
    _ ≤ 4 * ∫⁻ ω, ((⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (⟨N; P, 𝓕⟩ₘ t ω))
        + ∑' n, G n ω) ∂P := by
        gcongr
        exact le_lintegral_add _ _
    _ ≤ _ := mul_le_mul_right (lintegral_mono_ae h5) 4

/-- **Doob's inequality at a stopping time** (Métivier 19.1 and 20.6). Let `M` be a
square-integrable martingale with values in a Hilbert space, with `M_⊥ = 0`, and let `τ` be a
stopping time. Then `E sup_{t ≤ τ} ‖M_t‖² ≤ 4 E⟨M⟩_τ`, where `⟨M⟩_τ = sup_{t ≤ τ} ⟨M⟩_t` (which is
`⟨M⟩_∞` on `{τ = ∞}`). -/
theorem IsSquareIntegrable.lintegral_iSup_le_le (hM : IsSquareIntegrable M 𝓕 P)
    (hM0 : M ⊥ =ᵐ[P] 0) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) ≤ τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) ≤ τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω) ∂P := by
  have hMτ := hM.stoppedProcess hτ
  have h_bot_stop (ω : Ω) : stoppedProcess M τ ⊥ ω = M ⊥ ω := by
    have h : min ((⊥ : ι) : WithTop ι) (τ ω) = ((⊥ : ι) : WithTop ι) :=
      min_eq_left (by rw [WithTop.coe_bot]; exact bot_le)
    simp only [stoppedProcess, h, WithTop.untopA_coe]
  calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) ≤ τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (⨆ t, ‖stoppedProcess M τ t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_
        have h_eq : M t ω = stoppedProcess M τ t ω := by
          simp only [stoppedProcess, min_eq_left ht, WithTop.untopA_coe]
        rw [h_eq]
        exact pow_le_pow_left' (le_iSup (fun t ↦ ‖stoppedProcess M τ t ω‖ₑ) t) 2
    _ ≤ 4 * ∫⁻ ω, ‖𝓕.limitProcess (stoppedProcess M τ) P ω‖ₑ ^ 2 ∂P := hMτ.lintegral_iSup_sq_le
    _ = 4 * ∫⁻ ω, ⨆ t, ENNReal.ofReal (⟨stoppedProcess M τ; P, 𝓕⟩ₘ t ω) ∂P := by
        rw [hMτ.lintegral_enorm_limitProcess_sq_eq
          (by filter_upwards [hM0] with ω hω; rw [h_bot_stop]; exact hω)]
    _ ≤ 4 * ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) ≤ τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω) ∂P := by
        gcongr 4 * ?_
        refine lintegral_mono_ae ?_
        filter_upwards [predQuadVariation_stoppedProcess hM.isLocallySquareIntegrable hM.cadlag
          hM.martingale.stronglyAdapted hτ] with ω hω
        refine iSup_le fun t ↦ ?_
        rw [hω t]
        by_cases ht : (t : WithTop ι) ≤ τ ω
        · simp only [stoppedProcess, min_eq_left ht, WithTop.untopA_coe]
          exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) ≤ τ ω) ↦
            ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ s ω)) t ht
        · rw [not_le] at ht
          obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt ht)
          have h_min : min (t : WithTop ι) (τ ω) = u := (min_eq_right ht.le).trans hu.symm
          simp only [stoppedProcess, h_min, WithTop.untopA_coe]
          exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) ≤ τ ω) ↦
            ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ s ω)) u hu.le

end SquareIntegrable

end ProbabilityTheory

section Examples

/-! The maximal inequalities apply to discrete and continuous time. On `ℕ`, a predictable time
`τ ≥ 1` is announced by `τ - 1`, and `sup_{t < τ} ‖M_t‖ = sup_{t ≤ τ - 1} ‖M_t‖`. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℕ) (_ : (t : WithTop ℕ) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ℕ) (_ : (t : WithTop ℕ) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ℕ // (s : WithTop ℕ) < τ ω}, ‖Function.jump (M · ω) s‖ₑ ^ 2) ∂P :=
  hM.lintegral_iSup_lt_le hM0 hτ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ((⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) < τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω))
        + ∑' s : {s : ℝ≥0 // (s : WithTop ℝ≥0) < τ ω}, ‖Function.jump (M · ω) s‖ₑ ^ 2) ∂P :=
  hM.lintegral_iSup_lt_le hM0 hτ

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℕ) (_ : (t : WithTop ℕ) ≤ τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ⨆ (t : ℕ) (_ : (t : WithTop ℕ) ≤ τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω) ∂P :=
  hM.lintegral_iSup_le_le hM0 hτ

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hM0 : M 0 =ᵐ[P] 0) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω), ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ t ω) ∂P :=
  hM.lintegral_iSup_le_le hM0 hτ

end Examples

