/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.ControlMeasure
public import BrownianMotion.SquareIntegrable.Density

/-! # Construction of the stochastic integral against a process with a control process

Let `X : ι → Ω → F` be a process with right-continuous paths and `A` a control process for `X`
(for a continuous bilinear map `B : E →L[ℝ] F →L[ℝ] G`, `G` a Banach space). Let `V` be a
predictable process with `∫_{(⊥, t]} ‖V‖² dA < ∞` for all `t` and `ω`. Following Métivier (24.1,
Lemmas 1 to 3, and 26.1), we build the stochastic integral `∫_{(⊥, t]} B (V, dX)`.

Let `τ_k = inf {t | k ≤ A_t ∨ ∫_{(⊥, t]} ‖V‖² dA}` (`controlTime A V k`). The squared seminorm
`controlNormSq P A τ_k W = E[A_{τ_k-} ∫_{(⊥, τ_k)} ‖W‖² dA]` is the squared `L²` norm for a finite
measure `ν_k` on `ι × Ω` with respect to which `V` is square integrable. Since simple processes are
dense in `L²(ν)` for any finite measure `ν`, there are simple processes `Wₙ` with
`controlNormSq P A τ_k (Wₙ - V) ≤ C_k 4⁻ⁿ` for all `k` and `n` (an *approximating sequence*,
`IsApproxSeq`). The control inequality and the Borel-Cantelli argument then show that almost
surely, the elementary integrals `Wₙ ●[B] X` converge uniformly on each `{t | t < τ_k}`.
The stochastic integral is defined as the pointwise limit `limUnder atTop (fun n ↦ (Wₙ ●[B] X) t ω)`
for an approximating sequence chosen once and for all. No gluing is needed, and the limit does not
depend on the choice of the control process or of the approximating sequence, up to
indistinguishability.

## Main definitions

* `ProbabilityTheory.IsControlIntegrable 𝓕 A V`: `V` is predictable and
  `∫_{(⊥, t]} ‖V‖² dA < ∞` for all `t` and `ω`.
* `ProbabilityTheory.IsApproxSeq B X A V W P`: `W` is an approximating sequence of simple processes
  for `V`, with respect to the control process `A` of `X`.
* `ProbabilityTheory.IsStochIntegrable B V X 𝓕 P`: `V` is `X`-integrable, i.e. it has an
  approximating sequence for some control process of `X`.
* `ProbabilityTheory.stochIntegral B V X 𝓕 P`: the stochastic integral of `V` against `X`.

## Main statements

* `ProbabilityTheory.exists_isApproxSeq`: approximating sequences exist.
* `ProbabilityTheory.IsApproxSeq.ae_tendstoUniformlyOn`: the elementary integrals of an
  approximating sequence converge almost surely, uniformly on `{t | t < τ_k}` for every `k`.
* `ProbabilityTheory.IsApproxSeq.ae_tendsto_stochIntegral`: for every control process and every
  approximating sequence, the elementary integrals converge almost surely to the stochastic
  integral, for all `t`. In particular the stochastic integral does not depend on the choices made
  in its definition, up to indistinguishability.
* `ProbabilityTheory.ae_stochIntegral_comp_linearIsometryEquiv`: for a linear isometry equivalence
  `φ`, the integral of `V` for `B ∘ φ` is the integral of `φ ∘ V` for `B`.

## Implementation notes

We avoid the space of processes on `[0, τ)` used by Métivier as a type: the uniform convergence on
`{t | t < τ_k}` is obtained directly from the summability of the seminorms of the increments of the
approximating sequence.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §24.1 and §26.1.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter IX, §1-2.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

-- TODO: move to `Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean`
lemma _root_.MeasureTheory.eLpNorm_two_sq {α ε : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact h

section Norm

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] {A : ι → Ω → ℝ} {τ : Ω → WithTop ι}

/-- A triangle inequality for the squared control seminorm:
`‖U + W‖²_τ ≤ 2 ‖U‖²_τ + 2 ‖W‖²_τ`. -/
lemma controlNormSq_add_le (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hτ : IsStoppingTime 𝓕 τ) {U W : ι → Ω → E}
    (hU : StronglyMeasurable (uncurry U)) (hW : StronglyMeasurable (uncurry W)) :
    controlNormSq P A τ (fun t ω ↦ U t ω + W t ω) ≤
      2 * controlNormSq P A τ U + 2 * controlNormSq P A τ W := by
  have h_meas {V : ι → Ω → E} (hV : StronglyMeasurable (uncurry V)) :
      Measurable fun p : ι × Ω ↦ ‖V p.1 p.2‖ₑ ^ 2 :=
    hV.eNorm.pow_const 2
  rw [← lintegral_controlMeasure_eq_controlNormSq hA hA_rc hA_mono hτ (h_meas hU),
    ← lintegral_controlMeasure_eq_controlNormSq hA hA_rc hA_mono hτ (h_meas hW),
    ← lintegral_controlMeasure_eq_controlNormSq hA hA_rc hA_mono hτ
      (h_meas (V := fun t ω ↦ U t ω + W t ω) (hU.add hW)),
    ← lintegral_const_mul _ (h_meas hU), ← lintegral_const_mul _ (h_meas hW),
    ← lintegral_add_left ((h_meas hU).const_mul 2)]
  exact lintegral_mono fun p ↦ eNorm_add_sq_le _ _

/-- A triangle inequality for the squared control seminorm:
`‖U - W‖²_τ ≤ 2 ‖U - V‖²_τ + 2 ‖W - V‖²_τ`. -/
lemma controlNormSq_sub_le (hA : Adapted 𝓕 A) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA_mono : ∀ ω, Monotone (A · ω)) (hτ : IsStoppingTime 𝓕 τ) {U V W : ι → Ω → E}
    (hU : StronglyMeasurable (uncurry U)) (hV : StronglyMeasurable (uncurry V))
    (hW : StronglyMeasurable (uncurry W)) :
    controlNormSq P A τ (fun t ω ↦ U t ω - W t ω) ≤
      2 * controlNormSq P A τ (fun t ω ↦ U t ω - V t ω) +
        2 * controlNormSq P A τ (fun t ω ↦ W t ω - V t ω) := by
  have h := controlNormSq_add_le (P := P) hA hA_rc hA_mono hτ (U := fun t ω ↦ U t ω - V t ω)
    (W := fun t ω ↦ V t ω - W t ω) (hU.sub hV) (hV.sub hW)
  simp only [sub_add_sub_cancel] at h
  refine h.trans_eq ?_
  simp_rw [controlNormSq, eNorm_sub_rev (V _ _)]

end Norm


section Approx

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- **Density of simple processes**: a predictable process which is square integrable with respect
to a finite measure `ν` on `ι × Ω` is approximated in `L²(ν)` by simple processes. -/
lemma SimpleProcess.exists_lintegral_sub_lt {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : MemLp (uncurry V) 2 ν) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : SimpleProcess E 𝓕, ∫⁻ p, ‖W p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂ν < ε := by
  obtain ⟨r, hr0, hr_pos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr_pos
  obtain ⟨W, hW⟩ := (SimpleProcess.denseRange_toL2Predictable (E := E) (𝓕 := 𝓕)
    (ν := ν)).exists_dist_lt (hV.toL2Predictable hV_mem) (Real.sqrt_pos.2 hr)
  refine ⟨W, ?_⟩
  have h_meas : StronglyMeasurable[𝓕.predictable] (fun p : ι × Ω ↦ W p.1 p.2 - V p.1 p.2) :=
    W.isStronglyPredictable.sub hV
  have h_ae : ⇑(hV.toL2Predictable hV_mem) - ⇑(SimpleProcess.toL2Predictable E 𝓕 ν W)
      =ᵐ[ν.trim 𝓕.predictable_le_prod] -(fun p : ι × Ω ↦ W p.1 p.2 - V p.1 p.2) := by
    filter_upwards [hV.coeFn_toL2Predictable hV_mem, W.coeFn_toL2Predictable (ν := ν)]
      with p h1 h2
    simp [h1, h2, uncurry]
  rw [Lp.dist_def, eLpNorm_congr_ae h_ae, eLpNorm_neg,
    eLpNorm_trim 𝓕.predictable_le_prod h_meas] at hW
  have h_fin : eLpNorm (fun p : ι × Ω ↦ W p.1 p.2 - V p.1 p.2) 2 ν ≠ ∞ :=
    ((W.memLp_two ν).sub hV_mem).eLpNorm_ne_top
  rw [← eLpNorm_two_sq (h_meas.mono 𝓕.predictable_le_prod).aestronglyMeasurable]
  calc eLpNorm (fun p : ι × Ω ↦ W p.1 p.2 - V p.1 p.2) 2 ν ^ 2
      < ENNReal.ofReal (√r) ^ 2 :=
        (ENNReal.pow_lt_pow_left_iff two_ne_zero).2 ((ENNReal.lt_ofReal_iff_toReal_lt h_fin).2 hW)
    _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg r), Real.sq_sqrt hr0]
    _ < ε := hrε

variable (𝓕) in
/-- A process `V` is integrable with respect to a process `A` with monotone paths if it is
predictable and `∫_{(⊥, t]} ‖V‖² dA < ∞` for all `t` and `ω`. -/
structure IsControlIntegrable (A : ι → Ω → ℝ) (V : ι → Ω → E) : Prop where
  isStronglyPredictable : IsStronglyPredictable 𝓕 V
  lintegral_ne_top (ω : Ω) (t : ι) :
    ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞

/-- A sequence `W` of simple processes is an **approximating sequence** for `V` with respect to the
control process `A` of `X` if `V` is integrable with respect to `A` and for every `k`, the squared
control seminorms at the localizing time `τ_k = controlTime A V k` satisfy
`E[A_{τ_k-} ∫_{(⊥, τ_k)} ‖Wₙ - V‖² dA] ≤ C_k 4⁻ⁿ` for some constant `C_k < ∞`. -/
structure IsApproxSeq (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (A : ι → Ω → ℝ) (V : ι → Ω → E)
    {𝓕 : Filtration ι mΩ} (W : ℕ → SimpleProcess E 𝓕) (P : Measure Ω) : Prop
    extends IsControlIntegrable 𝓕 A V where
  isControlProcess : IsControlProcess B X A 𝓕 P
  exists_controlNormSq_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
    controlNormSq P A (controlTime A V k) (fun t ω ↦ W n t ω - V t ω) ≤ C * 4⁻¹ ^ n

lemma IsControlIntegrable.isStoppingTime_controlTime (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) (k : ℕ) :
    IsStoppingTime 𝓕 (controlTime A V k) :=
  ProbabilityTheory.isStoppingTime_controlTime hA.adapted hA.monotone hA.isRightContinuous
    hV.isStronglyPredictable.isStronglyProgressive hV.lintegral_ne_top k

/-- **Existence of approximating sequences** (Métivier, 24.1, Lemma 1): every process which is
integrable with respect to a control process `A` of `X` has an approximating sequence. -/
theorem exists_isApproxSeq [IsFiniteMeasure P] (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) :
    ∃ W : ℕ → SimpleProcess E 𝓕, IsApproxSeq B X A V W P := by
  set τ := controlTime A V
  have hτ := hV.isStoppingTime_controlTime hA
  set ν : ℕ → Measure (ι × Ω) := fun k ↦ controlMeasure P A (τ k)
  have hV_meas : Measurable fun p : ι × Ω ↦ ‖V p.1 p.2‖ₑ ^ 2 :=
    (hV.isStronglyPredictable.mono 𝓕.predictable_le_prod).eNorm.pow_const 2
  -- the weights of the measures `ν k`
  set c : ℕ → ℝ≥0∞ := fun k ↦ (2 ^ k * ((k : ℝ≥0∞) ^ 2 * P univ + 1))⁻¹
  have hx (k : ℕ) : (k : ℝ≥0∞) ^ 2 * P univ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)) (measure_ne_top P univ)
  have hc_ne_zero (k : ℕ) : c k ≠ 0 :=
    ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hx k, by simp⟩))
  have hc_ne_top (k : ℕ) : c k ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
  have hc_le (k : ℕ) : c k * ((k : ℝ≥0∞) ^ 2 * P univ) ≤ 2⁻¹ ^ k := by
    have h1 : (k : ℝ≥0∞) ^ 2 * P univ + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hx k, by simp⟩
    calc c k * ((k : ℝ≥0∞) ^ 2 * P univ) ≤ c k * ((k : ℝ≥0∞) ^ 2 * P univ + 1) :=
          mul_le_mul_right le_self_add _
      _ = 2⁻¹ ^ k := by
        change (2 ^ k * ((k : ℝ≥0∞) ^ 2 * P univ + 1))⁻¹ * _ = _
        rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc, ENNReal.inv_mul_cancel (by simp) h1,
          mul_one, ENNReal.inv_pow]
  -- the finite measure `μ = ∑ c k ν k`
  set μ : Measure (ι × Ω) := Measure.sum fun k ↦ c k • ν k
  have h_lintegral {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ p, f p ∂μ = ∑' k, c k * ∫⁻ p, f p ∂(ν k) := by
    rw [lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
  have h_sum_lt : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k < ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [← setLIntegral_one, Measure.restrict_univ, h_lintegral measurable_const]
    refine (tsum_le_tsum fun k ↦ ?_).trans_lt h_sum_lt
    refine (mul_le_mul_right ?_ _).trans (hc_le k)
    rw [lintegral_one]
    refine (controlMeasure_univ_le hA.adapted hA.isRightContinuous hA.monotone (hτ k)
      hA.nonneg).trans ?_
    rw [← lintegral_const]
    exact lintegral_mono fun ω ↦ pow_le_pow_left₀ zero_le (leftValue_controlTime_le ω) 2
  have hV_mem : MemLp (uncurry V) 2 μ := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hV.isStronglyPredictable.mono 𝓕.predictable_le_prod).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    change ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂μ < ∞
    rw [h_lintegral hV_meas]
    refine (tsum_le_tsum fun k ↦ ?_).trans_lt h_sum_lt
    refine (mul_le_mul_right ?_ _).trans (hc_le k)
    rw [lintegral_controlMeasure_eq_controlNormSq hA.adapted hA.isRightContinuous hA.monotone
      (hτ k) hV_meas]
    exact controlNormSq_controlTime_le
  -- choose the approximations
  have h_W (n : ℕ) := SimpleProcess.exists_lintegral_sub_lt hV.isStronglyPredictable hV_mem
    (ε := 4⁻¹ ^ n) (ENNReal.pow_pos (by norm_num) n)
  choose W hW using h_W
  refine ⟨W, hV, hA, fun k ↦ ⟨(c k)⁻¹, ENNReal.inv_ne_top.2 (hc_ne_zero k), fun n ↦ ?_⟩⟩
  have hWV_meas : Measurable fun p : ι × Ω ↦ ‖W n p.1 p.2 - V p.1 p.2‖ₑ ^ 2 :=
    (((W n).isStronglyPredictable.sub hV.isStronglyPredictable).mono
      𝓕.predictable_le_prod).eNorm.pow_const 2
  have h_le := (hW n).le
  rw [h_lintegral hWV_meas] at h_le
  have hk := (le_tsum _ k).trans h_le
  rw [lintegral_controlMeasure_eq_controlNormSq hA.adapted hA.isRightContinuous hA.monotone
    (hτ k) (V := fun t ω ↦ W n t ω - V t ω) hWV_meas] at hk
  calc controlNormSq P A (τ k) (fun t ω ↦ W n t ω - V t ω)
      = (c k)⁻¹ * (c k * controlNormSq P A (τ k) (fun t ω ↦ W n t ω - V t ω)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (hc_ne_zero k) (hc_ne_top k), one_mul]
    _ ≤ (c k)⁻¹ * 4⁻¹ ^ n := by gcongr

end Approx


section Convergence

/-! ### Almost sure uniform convergence of the elementary integrals -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}
  {τ : Ω → WithTop ι}

omit [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace G] in
/-- The supremum over `t < τ` of the norm of the elementary integral of a simple process against a
process with right-continuous paths and strongly measurable values is measurable. -/
lemma SimpleProcess.measurable_iSup_lt_eNorm_integral (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (W : SimpleProcess E 𝓕) (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(W ●[B] X) t ω‖ₑ :=
  measurable_iSup_lt (f := fun t ω ↦ ‖(W ●[B] X) t ω‖ₑ)
    (fun ω ↦ (SimpleProcess.isRightContinuous_integral hX_rc W ω).continuous_comp continuous_eNorm)
    (fun t ↦ (W.stronglyMeasurable_integral hX t).eNorm) hτ

-- TODO: move to `Mathlib/Data/ENNReal/Inv.lean`
/-- `x ≤ 2⁻ⁿ + 2ⁿ x²`: used to deduce the summability of a sequence from the summability of the
weighted squares `2ⁿ xₙ²`. -/
lemma _root_.ENNReal.le_inv_two_pow_add_two_pow_mul_sq (x : ℝ≥0∞) (n : ℕ) :
    x ≤ 2⁻¹ ^ n + 2 ^ n * x ^ 2 := by
  rcases le_or_gt x (2⁻¹ ^ n) with h | h
  · exact h.trans le_self_add
  · refine le_add_left ?_
    have h1 : 1 ≤ 2 ^ n * x := by
      calc (1 : ℝ≥0∞) = 2 ^ n * 2⁻¹ ^ n := by
            rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
        _ ≤ 2 ^ n * x := by gcongr
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (2 ^ n * x) := by gcongr
      _ = 2 ^ n * x ^ 2 := by ring

/-- **Almost sure uniform convergence** of the elementary integrals (Métivier, 24.1, Lemma 1): if
the squared control seminorms at a stopping time `τ` of the increments of a sequence `W` of simple
processes decrease geometrically, then the elementary integrals `W n ●[B] X` converge almost
surely, uniformly on `{t | t < τ}`. -/
lemma ae_tendstoUniformlyOn_of_controlNormSq_le (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) {W : ℕ → SimpleProcess E 𝓕} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hW : ∀ n, controlNormSq P A τ (fun t ω ↦ W (n + 1) t ω - W n t ω) ≤ C * 4⁻¹ ^ n) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω)
      (fun t ↦ (W 0 ●[B] X) t ω + ∑' j, ((W (j + 1) - W j) ●[B] X) t ω) atTop
      {t | (t : WithTop ι) < τ ω} := by
  set S : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖((W (n + 1) - W n) ●[B] X) t ω‖ₑ
  have hS_meas (n : ℕ) : Measurable (S n) :=
    (W (n + 1) - W n).measurable_iSup_lt_eNorm_integral hX_rc hX hτ
  have hS_sq (n : ℕ) : ∫⁻ ω, S n ω ^ 2 ∂P ≤ C * 4⁻¹ ^ n := by
    have h := hA.lintegral_iSup_le (W (n + 1) - W n) hτ
    simp_rw [SimpleProcess.coe_sub, Pi.sub_apply] at h
    refine le_trans ?_ (h.trans (hW n))
    simp_rw [S, ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    exact le_rfl
  -- the series `∑ 2ⁿ Sₙ²` is integrable
  have h_tsum : ∫⁻ ω, ∑' n, 2 ^ n * S n ω ^ 2 ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (((hS_meas n).pow_const 2).const_mul _).aemeasurable]
    simp_rw [lintegral_const_mul _ ((hS_meas _).pow_const 2)]
    refine ne_top_of_le_ne_top (b := ∑' n, C * 2⁻¹ ^ n) ?_ (tsum_le_tsum fun n ↦ ?_)
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_ne_top hC ENNReal.ofNat_ne_top
    · calc 2 ^ n * ∫⁻ ω, S n ω ^ 2 ∂P ≤ 2 ^ n * (C * 4⁻¹ ^ n) := by gcongr; exact hS_sq n
        _ = C * 2⁻¹ ^ n := by
          rw [mul_left_comm, ← mul_pow, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  filter_upwards [ae_lt_top' (Measurable.tsum fun n ↦
    ((hS_meas n).pow_const 2).const_mul _).aemeasurable h_tsum] with ω hω
  -- for such `ω`, the series `∑ Sₙ` converges
  have h_sum : ∑' n, S n ω ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n, (2⁻¹ ^ n + 2 ^ n * S n ω ^ 2)) ?_
      (tsum_le_tsum fun n ↦ ENNReal.le_inv_two_pow_add_two_pow_mul_sq _ n)
    rw [tsum_add, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top, hω.ne⟩
  have hS_ne_top (n : ℕ) : S n ω ≠ ∞ :=
    ne_top_of_le_ne_top h_sum (le_tsum (fun n ↦ S n ω) n)
  -- the Weierstrass M-test
  have h_M := tendstoUniformlyOn_tsum_nat (f := fun j t ↦ ((W (j + 1) - W j) ●[B] X) t ω)
    (ENNReal.summable_toReal h_sum) (s := {t | (t : WithTop ι) < τ ω}) fun n t ht ↦ by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono (hS_ne_top n) (le_iSup₂ (f := fun (t : ι)
        (_ : (t : WithTop ι) < τ ω) ↦ ‖((W (n + 1) - W n) ●[B] X) t ω‖ₑ) t ht)
  have h_const : TendstoUniformlyOn (fun (_ : ℕ) t ↦ (W 0 ●[B] X) t ω)
      (fun t ↦ (W 0 ●[B] X) t ω) atTop {t | (t : WithTop ι) < τ ω} :=
    fun u hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu
  refine (h_const.add h_M).congr (Eventually.of_forall fun n t _ ↦ ?_)
  simp only [Pi.add_apply]
  have h_tele := Finset.sum_range_sub (fun j ↦ (W j ●[B] X) t ω) n
  simp_rw [SimpleProcess.integral_sub_left, Pi.sub_apply, h_tele]
  abel

/-- The elementary integrals of an approximating sequence converge almost surely, uniformly on
`{t | t < τ_k}` for all `k`. -/
theorem IsApproxSeq.ae_tendstoUniformlyOn [SFinite P] {W : ℕ → SimpleProcess E 𝓕}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (h : IsApproxSeq B X A V W P) :
    ∀ᵐ ω ∂P, ∀ k, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω)
      (fun t ↦ (W 0 ●[B] X) t ω + ∑' j, ((W (j + 1) - W j) ●[B] X) t ω) atTop
      {t | (t : WithTop ι) < controlTime A V k ω} := by
  have hA := h.isControlProcess
  refine ae_all_iff.2 fun k ↦ ?_
  have hτ := h.isStoppingTime_controlTime hA k
  obtain ⟨C, hC, hW⟩ := h.exists_controlNormSq_le k
  refine ae_tendstoUniformlyOn_of_controlNormSq_le hX_rc hX hA hτ
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC) (C := 4 * C) fun n ↦ ?_
  have hV := h.isStronglyPredictable.mono 𝓕.predictable_le_prod
  refine (controlNormSq_sub_le hA.adapted hA.isRightContinuous hA.monotone hτ
    ((W (n + 1)).isStronglyPredictable.mono 𝓕.predictable_le_prod) hV
    ((W n).isStronglyPredictable.mono 𝓕.predictable_le_prod)).trans ?_
  calc 2 * controlNormSq P A (controlTime A V k) (fun t ω ↦ W (n + 1) t ω - V t ω) +
        2 * controlNormSq P A (controlTime A V k) (fun t ω ↦ W n t ω - V t ω)
      ≤ 2 * (C * 4⁻¹ ^ (n + 1)) + 2 * (C * 4⁻¹ ^ n) := by gcongr <;> exact hW _
    _ ≤ 2 * (C * 4⁻¹ ^ n) + 2 * (C * 4⁻¹ ^ n) := by
        have h4 : (4 : ℝ≥0∞)⁻¹ ^ (n + 1) ≤ 4⁻¹ ^ n := by
          rw [pow_succ]
          exact mul_le_of_le_one_right zero_le (by norm_num)
        gcongr
    _ = 4 * C * 4⁻¹ ^ n := by ring

/-- The elementary integrals of an approximating sequence converge almost surely, for all `t`. -/
theorem IsApproxSeq.ae_tendsto [SFinite P] {W : ℕ → SimpleProcess E 𝓕}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (h : IsApproxSeq B X A V W P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop
      (𝓝 ((W 0 ●[B] X) t ω + ∑' j, ((W (j + 1) - W j) ●[B] X) t ω)) := by
  have hA := h.isControlProcess
  filter_upwards [h.ae_tendstoUniformlyOn hX_rc hX] with ω hω t
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous h.lintegral_ne_top ω t
  exact (hω k).tendsto_at hk

end Convergence


section Fatou

variable {ι Ω G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup G]

/-- If processes `Y n` converge pointwise to `Y'` before a random time `τ` and the expectations of
`sup_{t < τ} ‖Y n t - Z t‖²` tend to `0`, then `Y' = Z` before `τ`, almost surely. -/
lemma ae_eq_of_tendsto_lintegral_iSup {Y : ℕ → ι → Ω → G} {Y' Z : ι → Ω → G}
    {τ : Ω → WithTop ι}
    (h_meas : ∀ n, AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
      ‖Y n t ω - Z t ω‖ₑ ^ 2) P)
    (hY : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (Y' t ω)))
    (h : Tendsto (fun n ↦ ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
      ‖Y n t ω - Z t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Y' t ω = Z t ω := by
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖Y n t ω - Z t ω‖ₑ ^ 2
  have hg : ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    refine (lintegral_liminf_le' h_meas).trans ?_
    rw [h.liminf_eq]
  filter_upwards [(lintegral_eq_zero_iff' (AEMeasurable.liminf h_meas)).1 hg, hY]
    with ω hω hY t ht
  have h_lim : Tendsto (fun n ↦ ‖Y n t ω - Z t ω‖ₑ ^ 2) atTop (𝓝 (‖Y' t ω - Z t ω‖ₑ ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp ((hY t ht).sub tendsto_const_nhds))
  have h_le : ‖Y' t ω - Z t ω‖ₑ ^ 2 ≤ liminf (fun n ↦ f n ω) atTop := by
    rw [← h_lim.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ le_iSup₂ (f := fun (t : ι)
      (_ : (t : WithTop ι) < τ ω) ↦ ‖Y n t ω - Z t ω‖ₑ ^ 2) t ht)
  rwa [hω, Pi.zero_apply, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero,
    sub_eq_zero] at h_le

end Fatou

section Uniqueness

/-! ### Uniqueness of the limit -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A A' : ι → Ω → ℝ} {V : ι → Ω → E}
  {τ : Ω → WithTop ι}

omit [NormedSpace ℝ E] in
/-- The squared control seminorm is monotone in the random time and in the control process. -/
lemma controlNormSq_le_of_le {σ : Ω → WithTop ι} (hτσ : ∀ ω, τ ω ≤ σ ω)
    (h_le : ∀ t ω, A t ω ≤ A' t ω)
    (h_meas : ∀ ω, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω))
    (V : ι → Ω → E) :
    controlNormSq P A τ V ≤ controlNormSq P A' σ V :=
  (controlNormSq_mono_right hτσ V).trans (controlNormSq_mono_left h_le h_meas V)

/-- **Uniqueness of the limit** of the elementary integrals: if two sequences of simple processes
`W` and `W'` are close for the squared control seminorm at a stopping time `τ`, and their elementary
integrals converge almost surely to `Y` and `Y'` on `{t | t < τ}`, then `Y = Y'` on `{t | t < τ}`,
almost surely. -/
lemma ae_eq_of_tendsto_controlNormSq (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) {W W' : ℕ → SimpleProcess E 𝓕} {Y Y' : ι → Ω → G}
    (hY : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (W' n ●[B] X) t ω) atTop (𝓝 (Y' t ω)))
    (h : Tendsto (fun n ↦ controlNormSq P A τ (fun t ω ↦ W n t ω - W' n t ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Y t ω = Y' t ω := by
  have h_lim := ae_eq_of_tendsto_lintegral_iSup (P := P) (τ := τ)
    (Y := fun n ↦ (W n - W' n) ●[B] X) (Y' := Y - Y') (Z := 0) (fun n ↦ ?_) ?_ ?_
  · filter_upwards [h_lim] with ω hω t ht
    simpa [sub_eq_zero] using hω t ht
  · have h := (W n - W' n).measurable_iSup_lt_eNorm_integral (B := B) hX_rc hX hτ
    simp_rw [Pi.zero_apply, sub_zero, ← ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    exact (h.pow_const 2).aemeasurable
  · filter_upwards [hY, hY'] with ω h1 h2 t ht
    simp_rw [SimpleProcess.integral_sub_left, Pi.sub_apply]
    exact (h1 t ht).sub (h2 t ht)
  · simp_rw [Pi.zero_apply, sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    have h_le := hA.lintegral_iSup_le (W n - W' n) hτ
    simp_rw [SimpleProcess.coe_sub, Pi.sub_apply] at h_le
    exact h_le

/-- Two approximating sequences for `V`, with respect to control processes `A ≤ A'` with
`dA ≤ dA'`, give the same limit, up to indistinguishability. -/
lemma IsApproxSeq.ae_eq_of_le [SFinite P] (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) {W W' : ℕ → SimpleProcess E 𝓕}
    (h : IsApproxSeq B X A V W P) (h' : IsApproxSeq B X A' V W' P)
    (h_le : ∀ t ω, A t ω ≤ A' t ω)
    (h_meas : ∀ ω, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω))
    {Y Y' : ι → Ω → G}
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W' n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Y' t ω := by
  have hA := h.isControlProcess
  have hA' := h'.isControlProcess
  -- the comparison at the stopping times `ρ k j = τ_k ∧ τ'_j`
  have h_ρ (k j : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι,
      (t : WithTop ι) < min (controlTime A V k ω) (controlTime A' V j ω) → Y t ω = Y' t ω := by
    have hρ := (h.isStoppingTime_controlTime hA k).min (h'.isStoppingTime_controlTime hA' j)
    obtain ⟨C, hC, hW⟩ := h.exists_controlNormSq_le k
    obtain ⟨C', hC', hW'⟩ := h'.exists_controlNormSq_le j
    refine ae_eq_of_tendsto_controlNormSq hX_rc hX hA hρ (W := W) (W' := W')
      (hY.mono fun ω hω t _ ↦ hω t) (hY'.mono fun ω hω t _ ↦ hω t) ?_
    have hV := h.isStronglyPredictable.mono 𝓕.predictable_le_prod
    have h_upper : Tendsto (fun n : ℕ ↦ (2 * C + 2 * C') * (4 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
      rw [← mul_zero (2 * C + 2 * C')]
      exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num)) (Or.inr (by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine (controlNormSq_sub_le hA.adapted hA.isRightContinuous hA.monotone hρ
      ((W n).isStronglyPredictable.mono 𝓕.predictable_le_prod) hV
      ((W' n).isStronglyPredictable.mono 𝓕.predictable_le_prod)).trans ?_
    calc 2 * controlNormSq P A _ (fun t ω ↦ W n t ω - V t ω) +
          2 * controlNormSq P A _ (fun t ω ↦ W' n t ω - V t ω)
        ≤ 2 * controlNormSq P A (controlTime A V k) (fun t ω ↦ W n t ω - V t ω) +
          2 * controlNormSq P A' (controlTime A' V j) (fun t ω ↦ W' n t ω - V t ω) := by
          gcongr
          · exact controlNormSq_mono_right (fun ω ↦ min_le_left _ _) _
          · exact controlNormSq_le_of_le (fun ω ↦ min_le_right _ _) h_le h_meas _
      _ ≤ 2 * (C * 4⁻¹ ^ n) + 2 * (C' * 4⁻¹ ^ n) := by gcongr <;> simp_all
      _ = (2 * C + 2 * C') * 4⁻¹ ^ n := by ring
  have h_all : ∀ᵐ ω ∂P, ∀ k j (t : ι),
      (t : WithTop ι) < min (controlTime A V k ω) (controlTime A' V j ω) → Y t ω = Y' t ω :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ h_ρ k j
  filter_upwards [h_all] with ω hω t
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous h.lintegral_ne_top ω t
  obtain ⟨j, hj⟩ :=
    exists_lt_controlTime hA'.monotone hA'.isRightContinuous h'.lintegral_ne_top ω t
  exact hω k j t (lt_min hk hj)

end Uniqueness


section Definition

/-! ### Definition of the stochastic integral -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A A₁ A₂ : ι → Ω → ℝ} {V : ι → Ω → E}

omit [NormedSpace ℝ E]
  [CompleteSpace G] in
/-- A process integrable with respect to `A₁` and to `A₂` is integrable with respect to
`A₁ + A₂`. -/
lemma IsControlIntegrable.add_control (hV₁ : IsControlIntegrable 𝓕 A₁ V)
    (hV₂ : IsControlIntegrable 𝓕 A₂ V) (hA₁_mono : ∀ ω, Monotone (A₁ · ω))
    (hA₁_rc : ∀ ω, IsRightContinuous (A₁ · ω)) (hA₂_mono : ∀ ω, Monotone (A₂ · ω))
    (hA₂_rc : ∀ ω, IsRightContinuous (A₂ · ω)) :
    IsControlIntegrable 𝓕 (A₁ + A₂) V where
  isStronglyPredictable := hV₁.isStronglyPredictable
  lintegral_ne_top ω t := by
    simp only [Pi.add_apply]
    rw [stieltjesMeasureOfMono_add (hA₁_mono ω) (hA₁_rc ω) (hA₂_mono ω) (hA₂_rc ω),
      Measure.restrict_add, lintegral_add_measure]
    exact ENNReal.add_ne_top.2 ⟨hV₁.lintegral_ne_top ω t, hV₂.lintegral_ne_top ω t⟩

/-- Two approximating sequences for `V`, with respect to two control processes of `X`, give the
same limit, up to indistinguishability (Métivier, 24.1, Lemmas 2 and 3). -/
lemma IsApproxSeq.ae_eq [IsFiniteMeasure P] (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) {W₁ W₂ : ℕ → SimpleProcess E 𝓕}
    (h₁ : IsApproxSeq B X A₁ V W₁ P) (h₂ : IsApproxSeq B X A₂ V W₂ P) {Y₁ Y₂ : ι → Ω → G}
    (hY₁ : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₁ n ●[B] X) t ω) atTop (𝓝 (Y₁ t ω)))
    (hY₂ : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W₂ n ●[B] X) t ω) atTop (𝓝 (Y₂ t ω))) :
    ∀ᵐ ω ∂P, ∀ t, Y₁ t ω = Y₂ t ω := by
  have hA₁ := h₁.isControlProcess
  have hA₂ := h₂.isControlProcess
  -- compare both sequences to an approximating sequence for `A₁ + A₂`
  have hA₃ : IsControlProcess B X (A₁ + A₂) 𝓕 P :=
    hA₁.add_right hA₂.adapted hA₂.nonneg hA₂.monotone hA₂.isRightContinuous
  obtain ⟨W₃, h₃⟩ := exists_isApproxSeq hA₃ (h₁.toIsControlIntegrable.add_control
    h₂.toIsControlIntegrable hA₁.monotone hA₁.isRightContinuous hA₂.monotone
    hA₂.isRightContinuous)
  have h_meas₁ (ω : Ω) :
      stieltjesMeasureOfMono (A₁ · ω) ≤ stieltjesMeasureOfMono ((A₁ + A₂) · ω) := by
    simp only [Pi.add_apply]
    rw [stieltjesMeasureOfMono_add (hA₁.monotone ω) (hA₁.isRightContinuous ω) (hA₂.monotone ω)
      (hA₂.isRightContinuous ω)]
    exact Measure.le_add_right le_rfl
  have h_meas₂ (ω : Ω) :
      stieltjesMeasureOfMono (A₂ · ω) ≤ stieltjesMeasureOfMono ((A₁ + A₂) · ω) := by
    simp only [Pi.add_apply]
    rw [stieltjesMeasureOfMono_add (hA₁.monotone ω) (hA₁.isRightContinuous ω) (hA₂.monotone ω)
      (hA₂.isRightContinuous ω)]
    exact Measure.le_add_left le_rfl
  have hY₃ := h₃.ae_tendsto hX_rc hX
  filter_upwards [h₁.ae_eq_of_le hX_rc hX h₃ (fun t ω ↦ le_add_of_nonneg_right (hA₂.nonneg t ω))
      h_meas₁ hY₁ hY₃,
    h₂.ae_eq_of_le hX_rc hX h₃ (fun t ω ↦ le_add_of_nonneg_left (hA₁.nonneg t ω))
      h_meas₂ hY₂ hY₃] with ω h1 h2 t
  rw [h1 t, h2 t]

/-- A process `V` is **`X`-integrable** if it is integrable (in the sense of
`IsControlIntegrable`) with respect to some control process of `X`. -/
def IsStochIntegrable (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ A : ι → Ω → ℝ, IsControlProcess B X A 𝓕 P ∧ IsControlIntegrable 𝓕 A V

omit [CompleteSpace G] in
lemma IsStochIntegrable.exists_isApproxSeq [IsFiniteMeasure P]
    (hV : IsStochIntegrable B V X 𝓕 P) :
    ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), IsApproxSeq B X A V W P := by
  obtain ⟨A, hA, hV⟩ := hV
  obtain ⟨W, hW⟩ := ProbabilityTheory.exists_isApproxSeq hA hV
  exact ⟨A, W, hW⟩

omit [CompleteSpace G] in
lemma IsApproxSeq.isStochIntegrable {W : ℕ → SimpleProcess E 𝓕}
    (h : IsApproxSeq B X A V W P) :
    IsStochIntegrable B V X 𝓕 P :=
  ⟨A, h.isControlProcess, h.toIsControlIntegrable⟩

open scoped Classical in
/-- The **stochastic integral** `t ↦ ∫_{(⊥, t]} B (V_s, dX_s)` of a process `V` against a process
`X` (Métivier, 24.1 and 26.1). If `V` has an approximating sequence `W` with respect to some
control process of `X` (which is the case for every `X`-integrable process `V` if `P` is finite),
it is the pointwise limit of the elementary integrals `W n ●[B] X`, for a choice of control process
and approximating sequence. It is `0` otherwise.

The limit exists almost surely and does not depend on the choices, up to indistinguishability: see
`IsApproxSeq.ae_tendsto_stochIntegral`. -/
noncomputable def stochIntegral (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : ι → Ω → G :=
  if h : ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), IsApproxSeq B X A V W P then
    fun t ω ↦ limUnder atTop fun n ↦ (h.choose_spec.choose n ●[B] X) t ω
  else 0

omit [CompleteSpace G] in
/-- The stochastic integral vanishes at `⊥`. -/
@[simp]
lemma stochIntegral_bot : stochIntegral B V X 𝓕 P ⊥ = 0 := by
  unfold stochIntegral
  split_ifs with h
  · ext ω
    simp only [SimpleProcess.integral_bot, Pi.zero_apply]
    exact tendsto_const_nhds.limUnder_eq
  · rfl

omit [CompleteSpace G] in
/-- The stochastic integral against a process which is constant in time vanishes. -/
@[simp]
lemma stochIntegral_const_right (c : Ω → F) : stochIntegral B V (fun _ ↦ c) 𝓕 P = 0 := by
  unfold stochIntegral
  split_ifs with h
  · ext t ω
    simp only [SimpleProcess.integral_const_right, Pi.zero_apply]
    exact tendsto_const_nhds.limUnder_eq
  · rfl

/-- **Characterization of the stochastic integral**: for every control process of `X` and every
approximating sequence `W` of `V`, the elementary integrals `W n ●[B] X` converge almost surely to
the stochastic integral, for all `t`. -/
theorem IsApproxSeq.ae_tendsto_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    {W : ℕ → SimpleProcess E 𝓕} (h : IsApproxSeq B X A V W P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop
      (𝓝 (stochIntegral B V X 𝓕 P t ω)) := by
  have hex : ∃ (A : ι → Ω → ℝ) (W : ℕ → SimpleProcess E 𝓕), IsApproxSeq B X A V W P :=
    ⟨A, W, h⟩
  have h₀ : IsApproxSeq B X hex.choose V hex.choose_spec.choose P := hex.choose_spec.choose_spec
  have h_def : stochIntegral B V X 𝓕 P =
      fun t ω ↦ limUnder atTop fun n ↦ (hex.choose_spec.choose n ●[B] X) t ω := by
    rw [stochIntegral, dite_eq_left hex]
  have h₀_tendsto : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (hex.choose_spec.choose n ●[B] X) t ω)
      atTop (𝓝 (stochIntegral B V X 𝓕 P t ω)) := by
    filter_upwards [h₀.ae_tendsto hX_rc hX] with ω hω t
    rw [h_def]
    exact tendsto_nhds_limUnder ⟨_, hω t⟩
  filter_upwards [h.ae_tendsto hX_rc hX, h.ae_eq hX_rc hX h₀ (h.ae_tendsto hX_rc hX)
    h₀_tendsto] with ω h1 h2 t
  rw [← h2 t]
  exact h1 t

/-- **Change of integrands by a linear isometry equivalence**: for a linear isometry equivalence
`φ : E' ≃ₗᵢ[ℝ] E`, the integral of `V` for the bilinear map `B ∘ φ` is the integral of `φ ∘ V` for
`B`, up to indistinguishability. -/
theorem ae_stochIntegral_comp_linearIsometryEquiv [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (φ : E' ≃ₗᵢ[ℝ] E) {V : ι → Ω → E'}
    (hV : IsStochIntegrable (B.comp (φ : E' →L[ℝ] E)) V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (B.comp (φ : E' →L[ℝ] E)) V X 𝓕 P t ω
      = stochIntegral B (fun t ω ↦ φ (V t ω)) X 𝓕 P t ω := by
  obtain ⟨A, hA, hVA⟩ := hV
  obtain ⟨W, hW⟩ := exists_isApproxSeq hA hVA
  have h_enorm (t : ι) (ω : Ω) : ‖φ (V t ω)‖ₑ = ‖V t ω‖ₑ := φ.eNorm_map _
  -- `A` is a control process for `B`, and `W n` mapped by `φ` approximate `φ ∘ V`
  have hA' : IsControlProcess B X A 𝓕 P := by
    have h := hA.comp_left (φ.symm : E →L[ℝ] E') fun e ↦ (φ.symm.norm_map e).le
    convert h using 1
    ext e
    simp
  have hW' : IsApproxSeq B X A (fun t ω ↦ φ (V t ω)) (fun n ↦ (W n).map (φ : E' →L[ℝ] E)) P :=
    { isStronglyPredictable := hVA.isStronglyPredictable.continuous_comp φ.continuous
      lintegral_ne_top := fun ω t ↦ by simpa only [h_enorm] using hVA.lintegral_ne_top ω t
      isControlProcess := hA'
      exists_controlNormSq_le := fun k ↦ by
        obtain ⟨C, hC, hCW⟩ := hW.exists_controlNormSq_le k
        refine ⟨C, hC, fun n ↦ ?_⟩
        rw [controlTime_congr_enorm (W := V) h_enorm, controlNormSq_congr_enorm
          (W := fun t ω ↦ W n t ω - V t ω) fun t ω ↦ ?_]
        · exact hCW n
        · rw [SimpleProcess.coe_map]
          change ‖φ (W n t ω) - φ (V t ω)‖ₑ = _
          rw [← map_sub]
          exact φ.eNorm_map _ }
  filter_upwards [hW.ae_tendsto_stochIntegral hX_rc hX, hW'.ae_tendsto_stochIntegral hX_rc hX]
    with ω h₁ h₂ t
  refine tendsto_nhds_unique (h₁ t) ((h₂ t).congr fun n ↦ ?_)
  rw [SimpleProcess.integral_map]

omit [CompleteSpace G] in
/-- An approximating sequence for `V` is an approximating sequence for every predictable process
which agrees with `V` at all times `t > ⊥`. -/
lemma IsApproxSeq.congr_of_bot_lt {V' : ι → Ω → E} {W : ℕ → SimpleProcess E 𝓕}
    (h : IsApproxSeq B X A V W P)
    (hV' : IsStronglyPredictable 𝓕 V') (hVV' : ∀ t, ⊥ < t → ∀ ω, V' t ω = V t ω) :
    IsApproxSeq B X A V' W P := by
  have h_int (ω : Ω) (t : ι) : ∫⁻ s in Set.Ioc ⊥ t, ‖V' s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
      = ∫⁻ s in Set.Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hVV' s hs.1]
  have h_time : controlTime A V' = controlTime A V := by
    ext k ω
    simp only [controlTime, controlBound, h_int]
  refine ⟨⟨hV', fun ω t ↦ by rw [h_int]; exact h.lintegral_ne_top ω t⟩, h.isControlProcess,
    fun k ↦ ?_⟩
  obtain ⟨C, hC, hle⟩ := h.exists_controlNormSq_le k
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [h_time]
  convert hle n using 1
  refine lintegral_congr fun ω ↦ congr_arg (_ * ·) ?_
  exact setLIntegral_congr_fun (measurableSet_setOf_bot_lt_coe_lt _) fun s hs ↦ by
    simp only [hVV' s hs.1]

/-- **The stochastic integral does not depend on the value of the integrand at `⊥`**: if `V` is
`X`-integrable and `V'` is a predictable process which agrees with `V` at all times `t > ⊥`, then
`V'` is `X`-integrable and the integrals of `V` and `V'` are indistinguishable. -/
theorem stochIntegral_congr_of_bot_lt [IsFiniteMeasure P] {V' : ι → Ω → E}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hV : IsStochIntegrable B V X 𝓕 P)
    (hV' : IsStronglyPredictable 𝓕 V') (hVV' : ∀ t, ⊥ < t → ∀ ω, V' t ω = V t ω) :
    IsStochIntegrable B V' X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B V' X 𝓕 P t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨A, W, hW⟩ := hV.exists_isApproxSeq
  have hW' := hW.congr_of_bot_lt hV' hVV'
  refine ⟨⟨A, hW'.isControlProcess, hW'.toIsControlIntegrable⟩, ?_⟩
  filter_upwards [hW.ae_tendsto_stochIntegral hX_rc hX, hW'.ae_tendsto_stochIntegral hX_rc hX]
    with ω h h' t
  exact tendsto_nhds_unique (h' t) (h t)

end Definition

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory
open scoped ProbabilityTheory.SimpleProcess

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {A : ℕ → Ω → ℝ} {V : ℕ → Ω → E}
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (stochIntegral B V X 𝓕 P t ω)) := by
  obtain ⟨W, hW⟩ := exists_isApproxSeq hA hV
  exact ⟨W, hW.ae_tendsto_stochIntegral
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX⟩

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (stochIntegral B V X 𝓕 P t ω)) := by
  obtain ⟨W, hW⟩ := exists_isApproxSeq hA hV
  exact ⟨W, hW.ae_tendsto_stochIntegral hX_rc hX⟩

end Examples
