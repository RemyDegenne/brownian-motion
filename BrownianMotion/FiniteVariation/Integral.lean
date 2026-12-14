/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.FiniteVariation.Process
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# The Stieltjes integral against a process with finite variation

Let `A : ι → Ω → F` be an adapted process with finite variation (right-continuous paths of locally
bounded variation) and `V : ι → Ω → E` a progressively measurable process such that, for all `ω`
and `t`, `V · ω` is integrable on `(⊥, t]` against the variation of `d(A · ω)`. For a continuous
bilinear map `B : E →L[ℝ] F →L[ℝ] G`, the process `stieltjesIntegralProcess B V A` is defined
pathwise by `t ↦ ∫_{(⊥, t]} B (V s ω) (d(A · ω) s)`.

## Main definitions

* `ProbabilityTheory.StieltjesIntegrable V A`: for all `ω` and `t`, the path `V · ω` is integrable
  against the Stieltjes measure of `A · ω` on `Iic t`.
* `ProbabilityTheory.stieltjesIntegralProcess B V A`: the pathwise Stieltjes integral process.

## Main statements

* `MeasureTheory.StronglyMeasurable.integral_vectorMeasure_prod_left`: the integral of a jointly
  strongly measurable function against a measurable family of vector measures depends measurably
  on the parameter.
* `ProbabilityTheory.HasFiniteVariation.stronglyMeasurable_stieltjesMeasureIic_apply`: the mass
  that the Stieltjes measure of a path gives to a measurable set depends measurably on `ω`.
* `ProbabilityTheory.stronglyAdapted_stieltjesIntegralProcess`: the integral process is adapted.
* `ProbabilityTheory.hasFiniteVariation_stieltjesIntegralProcess`: the integral process has finite
  variation, and `eVariationOn_stieltjesIntegralProcess_Icc_le` bounds its variation.
* `ProbabilityTheory.jump_stieltjesIntegralProcess`: its jumps are `B (V t ω) (Δ (A · ω) t)`.
* `ProbabilityTheory.stopIndicator_stieltjesIntegralProcess`,
  `ProbabilityTheory.stoppedProcess_stieltjesIntegralProcess`: stopping the integral is the same as
  stopping the integrator, and `ProbabilityTheory.stieltjesIntegralProcess_indicator_le`: it is the
  same as restricting the integrand to the stochastic interval `{(t, ω) | t ≤ τ ω}`.
* `MeasureTheory.IsStronglyProgressive.stieltjesIntegrable`: a progressively measurable process
  with paths bounded on each `Iic t` is integrable against any process with finite variation.
* `ProbabilityTheory.eVariationOn_stieltjesIntegralProcess_le`,
  `HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_stieltjesIntegralProcess`:
  the integral of a process bounded by `1` has variation at most `‖B‖` times that of the
  integrator, hence (locally) integrable variation when the integrator has.
* `ProbabilityTheory.stieltjesIntegralProcess_assoc`: associativity of the integral.
* Linearity in `V`, `A` and `B`, and dominated convergence
  (`tendstoUniformlyOn_stieltjesIntegralProcess_of_dominated_convergence`).

The agreement with the elementary integral of simple processes is in
`BrownianMotion/FiniteVariation/SimpleProcess.lean`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §15.1 and §23.2.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.
-/

@[expose] public section

open MeasureTheory Filter Set Function VectorMeasure
open scoped ENNReal Topology

namespace MeasureTheory

variable {X Ω E F G : Type*} {mX : MeasurableSpace X} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ F] in
/-- If `ω ↦ μ ω s` is strongly measurable for every measurable set `s`, then so is
`ω ↦ μ ω C_ω` for every measurable set `C ⊆ X × Ω`, where `C_ω` is the section of `C` at `ω`. -/
lemma stronglyMeasurable_vectorMeasure_preimage_prodMk_right {μ : Ω → VectorMeasure X F}
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s) {C : Set (X × Ω)}
    (hC : MeasurableSet C) :
    StronglyMeasurable fun ω ↦ μ ω ((fun x ↦ (x, ω)) ⁻¹' C) := by
  induction C, hC using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    with
  | empty => simp [stronglyMeasurable_const]
  | basic C hC =>
    obtain ⟨s, hs, A, hA, rfl⟩ := hC
    have : (fun ω ↦ μ ω ((fun x ↦ (x, ω)) ⁻¹' (s ×ˢ A))) = A.indicator (fun ω ↦ μ ω s) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [hω, Set.indicator, mk_preimage_prod_left]
    rw [this]
    exact (hμ s hs).indicator hA
  | compl C hC ih =>
    have : (fun ω ↦ μ ω ((fun x ↦ (x, ω)) ⁻¹' Cᶜ)) =
        fun ω ↦ μ ω univ - μ ω ((fun x ↦ (x, ω)) ⁻¹' C) := by
      ext ω
      rw [preimage_compl, of_compl (measurable_prodMk_right hC)]
    rw [this]
    exact (hμ univ MeasurableSet.univ).sub ih
  | iUnion C hCd hCm ih =>
    have h (ω : Ω) : HasSum (fun n ↦ μ ω ((fun x ↦ (x, ω)) ⁻¹' C n))
        (μ ω ((fun x ↦ (x, ω)) ⁻¹' ⋃ n, C n)) := by
      rw [preimage_iUnion]
      exact hasSum_of_disjoint_iUnion (fun n ↦ measurable_prodMk_right (hCm n))
        fun i j hij ↦ (hCd hij).preimage _
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun ω ↦ (h ω).tendsto_sum_nat)
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ih i

/-- The integral of a simple function against a vector measure with finite variation, written as
a sum over a finite set containing its range. -/
lemma VectorMeasure.integral_simpleFunc_eq_sum_of_subset [CompleteSpace G] {μ : VectorMeasure X F}
    [IsFiniteMeasure μ.variation] {B : E →L[ℝ] F →L[ℝ] G} (s : SimpleFunc X E) {t : Finset E}
    (ht : s.range ⊆ t) :
    ∫ᵛ x, s x ∂[B; μ] = ∑ y ∈ t, B y (μ (s ⁻¹' {y})) := by
  have h_eq : (⇑s) = fun x ↦ ∑ y ∈ t, (s ⁻¹' {y}).indicator (fun _ ↦ y) x := by
    ext x
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro y _ hy
      simp [Set.indicator, Ne.symm hy]
    · intro h
      exact absurd (ht (s.mem_range_self x)) h
  conv_lhs => rw [h_eq]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun y _ ↦ integral_indicator_const y (s.measurableSet_fiber y)
  · exact fun y _ ↦ (integrable_const y).indicator (s.measurableSet_fiber y)

/-- Let `μ : Ω → VectorMeasure X F` be a family of vector measures with finite variation such that
`ω ↦ μ ω s` is strongly measurable for every measurable set `s`, and `W : X × Ω → E` be strongly
measurable with `W (·, ω)` integrable against `μ ω` for all `ω`. Then
`ω ↦ ∫ᵛ x, W (x, ω) ∂[B; μ ω]` is strongly measurable. No separability is assumed on `E`. -/
theorem StronglyMeasurable.integral_vectorMeasure_prod_left {μ : Ω → VectorMeasure X F}
    [∀ ω, IsFiniteMeasure (μ ω).variation]
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s)
    {W : X × Ω → E} (hW : StronglyMeasurable W)
    (hW_int : ∀ ω, (μ ω).Integrable fun x ↦ W (x, ω)) (B : E →L[ℝ] F →L[ℝ] G) :
    StronglyMeasurable fun ω ↦ ∫ᵛ x, W (x, ω) ∂[B; μ ω] := by
  classical
  by_cases hG : CompleteSpace G; swap
  · simp [VectorMeasure.integral_of_not_completeSpace hG, stronglyMeasurable_const]
  borelize E
  have : TopologicalSpace.SeparableSpace (range W ∪ {0} : Set E) :=
    hW.separableSpace_range_union_singleton
  let s : ℕ → SimpleFunc (X × Ω) E :=
    SimpleFunc.approxOn _ hW.measurable (range W ∪ {0}) 0 (by simp)
  let s' : ℕ → Ω → SimpleFunc X E := fun n ω ↦ (s n).comp (fun x ↦ (x, ω)) measurable_prodMk_right
  have hf' (n : ℕ) : StronglyMeasurable fun ω ↦ ∫ᵛ x, s' n ω x ∂[B; μ ω] := by
    have h_eq (ω : Ω) : ∫ᵛ x, s' n ω x ∂[B; μ ω] =
        ∑ y ∈ (s n).range, B y (μ ω ((fun x ↦ (x, ω)) ⁻¹' ((s n) ⁻¹' {y}))) := by
      rw [VectorMeasure.integral_simpleFunc_eq_sum_of_subset (s' n ω)
        (SimpleFunc.range_comp_subset_range _ _)]
      rfl
    simp_rw [h_eq]
    refine Finset.stronglyMeasurable_fun_sum _ fun y _ ↦ ?_
    exact (B y).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_vectorMeasure_preimage_prodMk_right hμ ((s n).measurableSet_fiber y))
  refine stronglyMeasurable_of_tendsto atTop hf' (tendsto_pi_nhds.2 fun ω ↦ ?_)
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun x ↦ ‖W (x, ω)‖ + ‖W (x, ω)‖)
    (fun n ↦ (s' n ω).aestronglyMeasurable) ((hW_int ω).norm.add (hW_int ω).norm)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · exact SimpleFunc.norm_approxOn_zero_le hW.measurable (by simp) (x, ω) n
  · exact SimpleFunc.tendsto_approxOn hW.measurable (by simp) (subset_closure (by simp))

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B C : E →L[ℝ] F →L[ℝ] G} {V W : ι → Ω → E} {A A' : ι → Ω → F}

/-- `V` is integrable against `dA` on every interval `(⊥, t]`, for every `ω`: for all `ω` and `t`,
the path `V · ω` is integrable against the Stieltjes measure of `A · ω` on `Iic t`. -/
def StieltjesIntegrable (V : ι → Ω → E) (A : ι → Ω → F) : Prop :=
  ∀ ω t, (stieltjesMeasureIic (A · ω) t).Integrable (V · ω)

/-- The pathwise Stieltjes integral process `t ↦ ∫_{(⊥, t]} B (V s ω) (d(A · ω) s)` of `V`
against a process `A` with finite variation. -/
noncomputable def stieltjesIntegralProcess (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E)
    (A : ι → Ω → F) : ι → Ω → G :=
  fun t ω ↦ stieltjesIntegral B (V · ω) (A · ω) t

lemma stieltjesIntegralProcess_apply (t : ι) (ω : Ω) :
    stieltjesIntegralProcess B V A t ω = stieltjesIntegral B (V · ω) (A · ω) t := rfl

@[simp] lemma stieltjesIntegralProcess_bot : stieltjesIntegralProcess B V A ⊥ = 0 := by
  ext ω
  simp [stieltjesIntegralProcess]

section Linearity

omit [OrderBot ι] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma StieltjesIntegrable.add (hV : StieltjesIntegrable V A) (hW : StieltjesIntegrable W A) :
    StieltjesIntegrable (V + W) A :=
  fun ω t ↦ (hV ω t).add (hW ω t)

omit [OrderBot ι] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma StieltjesIntegrable.neg (hV : StieltjesIntegrable V A) : StieltjesIntegrable (-V) A :=
  fun ω t ↦ (hV ω t).neg

omit [OrderBot ι] [NormedSpace ℝ F] in
lemma StieltjesIntegrable.smul (c : ℝ) (hV : StieltjesIntegrable V A) :
    StieltjesIntegrable (c • V) A :=
  fun ω t ↦ (hV ω t).smul c

lemma stieltjesIntegralProcess_add_left (hV : StieltjesIntegrable V A)
    (hW : StieltjesIntegrable W A) :
    stieltjesIntegralProcess B (V + W) A =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess B W A := by
  ext t ω
  exact stieltjesIntegral_add (hV ω t) (hW ω t)

lemma stieltjesIntegralProcess_neg_left :
    stieltjesIntegralProcess B (-V) A = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg

lemma stieltjesIntegralProcess_smul_left (c : ℝ) :
    stieltjesIntegralProcess B (c • V) A = c • stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_smul c

lemma stieltjesIntegralProcess_add_right (hA : HasFiniteVariation A) (hA' : HasFiniteVariation A')
    (hVA : StieltjesIntegrable V A) (hVA' : StieltjesIntegrable V A') :
    stieltjesIntegralProcess B V (A + A') =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess B V A' := by
  ext t ω
  exact stieltjesIntegral_add_right (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)
    (hA'.locallyBoundedVariationOn ω) (hA'.isRightContinuous ω) (hVA ω t) (hVA' ω t)

/-- Adding a process which is constant in time to `A` does not change the Stieltjes integrals
against `A`. -/
lemma stieltjesIntegralProcess_add_const (hA : HasFiniteVariation A) (c : Ω → F) :
    stieltjesIntegralProcess B V (fun t ω ↦ A t ω + c ω) = stieltjesIntegralProcess B V A := by
  ext t ω
  simp only [stieltjesIntegralProcess_apply, stieltjesIntegral,
    stieltjesMeasureIic_add_const (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Integrability against `dA` does not change when a process constant in time is added to `A`. -/
lemma stieltjesIntegrable_add_const_iff (hA : HasFiniteVariation A) (c : Ω → F) :
    StieltjesIntegrable V (fun t ω ↦ A t ω + c ω) ↔ StieltjesIntegrable V A := by
  simp only [StieltjesIntegrable,
    stieltjesMeasureIic_add_const (hA.locallyBoundedVariationOn _) (hA.isRightContinuous _)]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Every process is integrable against a process which is constant in time. -/
lemma stieltjesIntegrable_const (c : Ω → F) : StieltjesIntegrable V (fun _ ω ↦ c ω) := by
  intro ω t
  change Integrable _ (stieltjesMeasureIic (fun _ ↦ c ω) t).variation
  rw [stieltjesMeasureIic_const, variation_zero]
  exact integrable_zero_measure

lemma stieltjesIntegralProcess_neg_right (hA : HasFiniteVariation A) :
    stieltjesIntegralProcess B V (-A) = -stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_neg_right (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)

lemma stieltjesIntegralProcess_smul_right (c : ℝ) (hA : HasFiniteVariation A) :
    stieltjesIntegralProcess B V (c • A) = c • stieltjesIntegralProcess B V A := by
  ext t ω
  exact stieltjesIntegral_smul_right c (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)

lemma stieltjesIntegralProcess_add_cbm (hV : StieltjesIntegrable V A) :
    stieltjesIntegralProcess (B + C) V A =
      stieltjesIntegralProcess B V A + stieltjesIntegralProcess C V A := by
  ext t ω
  exact stieltjesIntegral_add_cbm (hV ω t)

end Linearity

section PathProperties

variable (hA : HasFiniteVariation A) (hVA : StieltjesIntegrable V A)
include hA hVA

/-- The Stieltjes integral process has finite variation. -/
lemma hasFiniteVariation_stieltjesIntegralProcess :
    HasFiniteVariation (stieltjesIntegralProcess B V A) where
  isRightContinuous ω := isRightContinuous_stieltjesIntegral (hA.locallyBoundedVariationOn ω)
    (hA.isRightContinuous ω) (hVA ω)
  locallyBoundedVariationOn ω := locallyBoundedVariationOn_stieltjesIntegral
    (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω) (hVA ω)

/-- The Stieltjes integral process has càdlàg paths. -/
lemma isCadlag_stieltjesIntegralProcess (ω : Ω) :
    IsCadlag (stieltjesIntegralProcess B V A · ω) :=
  isCadlag_stieltjesIntegral (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω) (hVA ω)

/-- The variation of the Stieltjes integral process on `[a, b]` is bounded by `‖B‖` times the
integral of `‖V‖` on `(a, b]` against the variation of `dA`. -/
lemma eVariationOn_stieltjesIntegralProcess_Icc_le (ω : Ω) (a b : ι) :
    eVariationOn (stieltjesIntegralProcess B V A · ω) (Icc a b) ≤
      ‖B‖ₑ * ∫⁻ x in Ioc a b, ‖V x ω‖ₑ ∂(stieltjesMeasureIic (A · ω) b).variation :=
  eVariationOn_stieltjesIntegral_Icc_le (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)
    (hVA ω b) le_rfl

omit hVA in
/-- **Dominated convergence theorem** for the Stieltjes integral process, uniformly on `Iic T`
for each `ω`. -/
lemma tendstoUniformlyOn_stieltjesIntegralProcess_of_dominated_convergence {V' : ℕ → ι → Ω → E}
    (ω : Ω) (T : ι) (bound : ι → ℝ)
    (hV_meas : ∀ n, AEStronglyMeasurable (V' n · ω) (stieltjesMeasureIic (A · ω) T).variation)
    (h_bound : Integrable bound (stieltjesMeasureIic (A · ω) T).variation)
    (h_le : ∀ n, ∀ᵐ x ∂(stieltjesMeasureIic (A · ω) T).variation, ‖V' n x ω‖ ≤ bound x)
    (h_lim : ∀ᵐ x ∂(stieltjesMeasureIic (A · ω) T).variation,
      Tendsto (fun n ↦ V' n x ω) atTop (𝓝 (V x ω))) :
    TendstoUniformlyOn (fun n ↦ (stieltjesIntegralProcess B (V' n) A · ω))
      (stieltjesIntegralProcess B V A · ω) atTop (Iic T) :=
  tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence (hA.locallyBoundedVariationOn ω)
    (hA.isRightContinuous ω) bound hV_meas h_bound h_le h_lim

end PathProperties

section Adapted

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The paths of a progressively measurable process are almost everywhere strongly measurable with
respect to the variation of `d(A · ω)` on `Iic t`. -/
lemma _root_.MeasureTheory.IsStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic
    (hA : HasFiniteVariation A) (hV : IsStronglyProgressive 𝓕 V) (ω : Ω) (t : ι) :
    AEStronglyMeasurable (V · ω) (stieltjesMeasureIic (A · ω) t).variation := by
  have hmeas : StronglyMeasurable fun x ↦ V (min x t) ω := by
    have hg : Measurable[_, Subtype.instMeasurableSpace.prod (𝓕 t)]
        (fun x : ι ↦ ((⟨min x t, min_le_right _ _⟩ : Iic t), ω)) :=
      (measurable_id.min measurable_const).subtype_mk.prodMk measurable_const
    exact (hV t).comp_measurable hg
  refine hmeas.aestronglyMeasurable.congr ?_
  have := measure_eq_zero_iff_ae_notMem.1 (variation_stieltjesMeasureIic_Ioi (t := t)
    (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω))
  filter_upwards [this] with x hx
  simp only [mem_Ioi, not_lt] at hx
  simp [min_eq_left hx]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A progressively measurable process dominated by `c ‖V‖`, for a process `V` integrable against
`dA`, is integrable against `dA`. -/
lemma StieltjesIntegrable.of_norm_le (hA : HasFiniteVariation A) (hVA : StieltjesIntegrable V A)
    {E' : Type*} [NormedAddCommGroup E'] {U : ι → Ω → E'} (hU : IsStronglyProgressive 𝓕 U)
    (c : ℝ) (hUV : ∀ t ω, ‖U t ω‖ ≤ c * ‖V t ω‖) :
    StieltjesIntegrable U A := fun ω t ↦
  ((show Integrable (V · ω) (stieltjesMeasureIic (A · ω) t).variation from
    hVA ω t).norm.const_mul c).mono' (hU.aestronglyMeasurable_stieltjesMeasureIic hA ω t)
    (ae_of_all _ fun x ↦ hUV x ω)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A progressively measurable process whose paths are bounded on each `Iic t` is integrable
against any process with finite variation. -/
lemma _root_.MeasureTheory.IsStronglyProgressive.stieltjesIntegrable (hA : HasFiniteVariation A)
    (hV : IsStronglyProgressive 𝓕 V) (hV_bdd : ∀ ω t, ∃ C, ∀ s ≤ t, ‖V s ω‖ ≤ C) :
    StieltjesIntegrable V A := by
  intro ω t
  obtain ⟨C, hC⟩ := hV_bdd ω t
  refine (integrable_const C).mono' (hV.aestronglyMeasurable_stieltjesMeasureIic hA ω t) ?_
  have := measure_eq_zero_iff_ae_notMem.1 (variation_stieltjesMeasureIic_Ioi (t := t)
    (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω))
  filter_upwards [this] with x hx
  simp only [mem_Ioi, not_lt] at hx
  exact hC x hx

omit [NormedSpace ℝ F] in
/-- For a process `A` with finite variation whose values up to `T` are strongly measurable for a
σ-algebra `m` on `Ω`, the mass that the Stieltjes measure of the path on `Iic T` gives to a
measurable set depends `m`-measurably on `ω`. -/
lemma HasFiniteVariation.stronglyMeasurable_stieltjesMeasureIic_apply {m : MeasurableSpace Ω}
    (hA_fv : HasFiniteVariation A) (T : ι) (hA : ∀ u ≤ T, StronglyMeasurable[m] (A u))
    {s : Set ι} (hs : MeasurableSet s) :
    StronglyMeasurable[m] fun ω ↦ stieltjesMeasureIic (A · ω) T s := by
  have hf (ω : Ω) := hA_fv.locallyBoundedVariationOn ω
  have hf_rc (ω : Ω) := hA_fv.isRightContinuous ω
  have h_univ : (fun ω ↦ stieltjesMeasureIic (A · ω) T univ) = fun ω ↦ A T ω - A ⊥ ω := by
    ext ω
    rw [← restrict_Ioc_bot_stieltjesMeasureIic (hf ω) (hf_rc ω),
      restrict_apply _ measurableSet_Ioc MeasurableSet.univ, univ_inter,
      stieltjesMeasureIic_Ioc (hf ω) (hf_rc ω) bot_le, min_self, min_eq_left bot_le]
  induction s, hs using MeasurableSpace.induction_on_inter
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ι)) (isPiSystem_Ioc id id) with
  | empty => simp [stronglyMeasurable_const]
  | basic s hs =>
    obtain ⟨l, u, hlu, rfl⟩ := hs
    have : (fun ω ↦ stieltjesMeasureIic (A · ω) T (Ioc l u)) =
        fun ω ↦ A (min u T) ω - A (min l T) ω :=
      funext fun ω ↦ stieltjesMeasureIic_Ioc (hf ω) (hf_rc ω) hlu.le
    rw [this]
    exact (hA _ (min_le_right _ _)).sub (hA _ (min_le_right _ _))
  | compl s hs ih =>
    simp_rw [of_compl hs]
    rw [show (fun ω ↦ stieltjesMeasureIic (A · ω) T univ - stieltjesMeasureIic (A · ω) T s) =
      (fun ω ↦ stieltjesMeasureIic (A · ω) T univ) - fun ω ↦ stieltjesMeasureIic (A · ω) T s
      from rfl, h_univ]
    exact ((hA T le_rfl).sub (hA ⊥ bot_le)).sub ih
  | iUnion s hsd hsm ih =>
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦
      (hasSum_of_disjoint_iUnion hsm hsd).tendsto_sum_nat)
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ih i

/-- The Stieltjes integral of a progressively measurable process against an adapted process with
finite variation is adapted. No separability is assumed on the space `E` of the integrand. -/
theorem stronglyAdapted_stieltjesIntegralProcess (hA_adapt : StronglyAdapted 𝓕 A)
    (hA : HasFiniteVariation A) (hV : IsStronglyProgressive 𝓕 V) (hVA : StieltjesIntegrable V A) :
    StronglyAdapted 𝓕 (stieltjesIntegralProcess B V A) := by
  intro t
  have hf (ω : Ω) := hA.locallyBoundedVariationOn ω
  have hf_rc (ω : Ω) := hA.isRightContinuous ω
  -- the measures `d(A · ω)` on `Iic t` depend measurably on `ω`
  have hμ (s : Set ι) (hs : MeasurableSet s) :
      StronglyMeasurable[𝓕 t] fun ω ↦ stieltjesMeasureIic (A · ω) t s :=
    hA.stronglyMeasurable_stieltjesMeasureIic_apply t
      (fun u hu ↦ (hA_adapt u).mono (𝓕.mono hu)) hs
  -- the integrand, extended to `ι × Ω`
  let W' : ι × Ω → E := fun p ↦ V (min p.1 t) p.2
  have hW' : StronglyMeasurable[(inferInstance : MeasurableSpace ι).prod (𝓕 t)] W' := by
    have hg : Measurable[(inferInstance : MeasurableSpace ι).prod (𝓕 t),
        Subtype.instMeasurableSpace.prod (𝓕 t)]
        (fun p : ι × Ω ↦ ((⟨min p.1 t, min_le_right _ _⟩ : Iic t), p.2)) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact (hV t).comp_measurable hg
  have h_ae (ω : Ω) : (fun x ↦ W' (x, ω)) =ᵐ[(stieltjesMeasureIic (A · ω) t).variation]
      (V · ω) := by
    have := measure_eq_zero_iff_ae_notMem.1
      (variation_stieltjesMeasureIic_Ioi (t := t) (hf ω) (hf_rc ω))
    filter_upwards [this] with x hx
    simp only [mem_Ioi, not_lt] at hx
    simp [W', min_eq_left hx]
  have h_eq : stieltjesIntegralProcess B V A t =
      fun ω ↦ ∫ᵛ x, W' (x, ω) ∂[B; stieltjesMeasureIic (A · ω) t] := by
    ext ω
    rw [stieltjesIntegralProcess_apply, stieltjesIntegral_eq_integral (hf ω) (hf_rc ω),
      VectorMeasure.integral_congr_ae (h_ae ω).symm]
  rw [h_eq]
  exact StronglyMeasurable.integral_vectorMeasure_prod_left (mΩ := 𝓕 t) hμ hW'
    (fun ω ↦ ((hVA ω t).congr (h_ae ω).symm)) B

/-- The Stieltjes integral of a predictable process against an adapted process with finite
variation is adapted. -/
theorem stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable
    (hA_adapt : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A) (hV : IsStronglyPredictable 𝓕 V)
    (hVA : StieltjesIntegrable V A) :
    StronglyAdapted 𝓕 (stieltjesIntegralProcess B V A) :=
  stronglyAdapted_stieltjesIntegralProcess hA_adapt hA hV.isStronglyProgressive hVA

end Adapted

end ProbabilityTheory

namespace ProbabilityTheory

section Stopping

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {V : ι → Ω → E} {A : ι → Ω → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A process integrable against `dA` is integrable against `d(1_{τ > ⊥} A^τ)`. -/
lemma StieltjesIntegrable.stopIndicator (hVA : StieltjesIntegrable V A) (τ : Ω → WithTop ι) :
    StieltjesIntegrable V (stopIndicator τ A) := by
  intro ω t
  rcases stopIndicator_path_cases τ A ω with h | h | ⟨a, h⟩ <;> rw [h]
  · change Integrable _ (stieltjesMeasureIic (fun _ ↦ (0 : F)) t).variation
    rw [stieltjesMeasureIic_const, variation_zero]
    exact integrable_zero_measure
  · exact hVA ω t
  · convert hVA ω (min t a) using 1
    exact stieltjesMeasureIic_comp_min (A · ω) a t

variable (hA : HasFiniteVariation A)
include hA

/-- Stopping the Stieltjes integral process at a random time `τ` is the same as stopping the
integrator. -/
lemma stoppedProcess_stieltjesIntegralProcess (τ : Ω → WithTop ι) :
    stoppedProcess (stieltjesIntegralProcess B V A) τ =
      stieltjesIntegralProcess B V (stoppedProcess A τ) := by
  ext t ω
  induction h : τ ω with
  | top => simp [stieltjesIntegralProcess_apply, h]
  | coe a =>
    have hpath : (fun x ↦ stoppedProcess A τ x ω) = fun x ↦ A (min x a) ω :=
      funext fun x ↦ stoppedProcess_of_eq_coe x h
    rw [stoppedProcess_of_eq_coe t h, stieltjesIntegralProcess_apply,
      stieltjesIntegralProcess_apply, hpath,
      stieltjesIntegral_comp_min (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)]

/-- Stopping the Stieltjes integral process with `stopIndicator τ` is the same as stopping the
integrator. -/
lemma stopIndicator_stieltjesIntegralProcess (τ : Ω → WithTop ι) :
    stopIndicator τ (stieltjesIntegralProcess B V A) =
      stieltjesIntegralProcess B V (stopIndicator τ A) := by
  ext t ω
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · have hpath : (fun x ↦ stopIndicator τ A x ω) = fun _ ↦ 0 :=
      funext fun x ↦ stopIndicator_apply_of_eq_bot h A x
    rw [stopIndicator_apply_of_eq_bot h, stieltjesIntegralProcess_apply, hpath,
      stieltjesIntegral_const_right]
  induction h' : τ ω with
  | top =>
    have hpath : (fun x ↦ stopIndicator τ A x ω) = (A · ω) :=
      funext fun x ↦ stopIndicator_apply_of_eq_top h' A x
    rw [stopIndicator_apply_of_eq_top h', stieltjesIntegralProcess_apply,
      stieltjesIntegralProcess_apply, hpath]
  | coe a =>
    rw [h'] at h
    have ha : ⊥ < a := WithTop.coe_lt_coe.1 h
    have hpath : (fun x ↦ stopIndicator τ A x ω) = fun x ↦ A (min x a) ω :=
      funext fun x ↦ stopIndicator_apply_of_eq_coe h' ha A x
    rw [stopIndicator_apply_of_eq_coe h' ha, stieltjesIntegralProcess_apply,
      stieltjesIntegralProcess_apply, hpath,
      stieltjesIntegral_comp_min (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)]

/-- Stopping the Stieltjes integral process with `stopIndicator τ` is the same as integrating the
integrand restricted to the stochastic interval `{(t, ω) | t ≤ τ ω}`. -/
lemma stieltjesIntegralProcess_indicator_le (τ : Ω → WithTop ι) :
    stieltjesIntegralProcess B (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) A =
      stopIndicator τ (stieltjesIntegralProcess B V A) := by
  ext t ω
  induction h : τ ω with
  | top => simp [stieltjesIntegralProcess_apply, h, stopIndicator_apply_of_eq_top h]
  | coe a =>
    have h_ind : (fun (s : ι) ↦ if (s : WithTop ι) ≤ τ ω then V s ω else 0) =
        (Iic a).indicator (V · ω) := by
      ext s
      simp [Set.indicator, h]
    rw [stieltjesIntegralProcess_apply, h_ind,
      stieltjesIntegral_indicator_Iic (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)]
    rcases eq_bot_or_bot_lt a with rfl | ha
    · rw [stopIndicator_apply_of_eq_bot (by simpa using h), min_bot_right, stieltjesIntegral_bot]
    · rw [stopIndicator_apply_of_eq_coe h ha, stieltjesIntegralProcess_apply]

end Stopping

section VariationBound

/-! ### Integrals of processes bounded by `1` -/

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {V : ι → Ω → E} {A : ι → Ω → F}

omit [OrderBot ι] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A process `V` with strongly measurable paths bounded by `1` is integrable against any
process. -/
lemma stieltjesIntegrable_of_norm_le_one (hV : ∀ ω, StronglyMeasurable (V · ω))
    (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) :
    StieltjesIntegrable V A :=
  fun ω _ ↦ (integrable_const (1 : ℝ)).mono' (hV ω).aestronglyMeasurable
    (ae_of_all _ fun s ↦ hV_le s ω)

/-- The total variation of a path of the integral of a process bounded by `1` is at most `‖B‖ₑ`
times the total variation of the path of the integrator. -/
lemma eVariationOn_stieltjesIntegralProcess_le (hA : HasFiniteVariation A)
    (hV : ∀ ω, StronglyMeasurable (V · ω)) (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) (ω : Ω) :
    eVariationOn (stieltjesIntegralProcess B V A · ω) univ ≤ ‖B‖ₑ * eVariationOn (A · ω) univ := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p hp ↦ ?_
  rw [univ_inter]
  refine (eVariationOn_stieltjesIntegralProcess_Icc_le hA
    (stieltjesIntegrable_of_norm_le_one hV hV_le) ω p.1 p.2).trans ?_
  gcongr
  calc ∫⁻ x in Ioc p.1 p.2, ‖V x ω‖ₑ ∂(stieltjesMeasureIic (A · ω) p.2).variation
      ≤ ∫⁻ _ in Ioc p.1 p.2, 1 ∂(stieltjesMeasureIic (A · ω) p.2).variation :=
        lintegral_mono fun x ↦ by simpa [← ofReal_norm] using hV_le x ω
    _ = (stieltjesMeasureIic (A · ω) p.2).variation (Ioc p.1 p.2) := setLIntegral_one _
    _ = eVariationOn (A · ω) (Icc (min p.1 p.2) (min p.2 p.2)) :=
        variation_stieltjesMeasureIic_Ioc (hA.locallyBoundedVariationOn ω)
          (hA.isRightContinuous ω) hp.2.2
    _ ≤ eVariationOn (A · ω) univ := eVariationOn.mono _ (subset_univ _)

/-- The Stieltjes integral of a process bounded by `1` is bounded by `‖B‖ₑ` times the total
variation of the integrator. -/
lemma HasFiniteVariation.enorm_stieltjesIntegral_le (hA : HasFiniteVariation A)
    (hV : ∀ ω, StronglyMeasurable (V · ω)) (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) (ω : Ω) (t : ι) :
    ‖stieltjesIntegral B (V · ω) (A · ω) t‖ₑ ≤ ‖B‖ₑ * eVariationOn (A · ω) univ := by
  have h := eVariationOn.edist_le (fun s ↦ stieltjesIntegralProcess B V A s ω) (mem_univ t)
    (mem_univ ⊥)
  simp only [stieltjesIntegralProcess_bot, Pi.zero_apply, edist_zero_right] at h
  exact h.trans (eVariationOn_stieltjesIntegralProcess_le hA hV hV_le ω)

/-- The integral of a process bounded by `1` against a process with locally integrable variation
has locally integrable variation. -/
lemma HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_stieltjesIntegralProcess
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : HasFiniteVariation A)
    (hV : ∀ ω, StronglyMeasurable (V · ω)) (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) :
    HasLocallyIntegrableVariation (stieltjesIntegralProcess B V A) 𝓕 P := by
  obtain ⟨σ, hσ, h⟩ := locally_iff_stopIndicator.1 hA_int
  refine locally_iff_stopIndicator.2 ⟨σ, hσ, fun n ↦ ?_⟩
  rw [stopIndicator_stieltjesIntegralProcess hA]
  refine ⟨hasFiniteVariation_stieltjesIntegralProcess (h n).1
    (stieltjesIntegrable_of_norm_le_one hV hV_le), ?_⟩
  calc ∫⁻ ω, eVariationOn (stieltjesIntegralProcess B V (stopIndicator (σ n) A) · ω) univ ∂P
      ≤ ∫⁻ ω, ‖B‖ₑ * eVariationOn (stopIndicator (σ n) A · ω) univ ∂P :=
        lintegral_mono fun ω ↦ eVariationOn_stieltjesIntegralProcess_le (h n).1 hV hV_le ω
    _ = ‖B‖ₑ * ∫⁻ ω, eVariationOn (stopIndicator (σ n) A · ω) univ ∂P :=
        lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) (h n).2

/-- The integral of a process bounded by `1` against a process with integrable variation has
integrable variation. -/
lemma HasIntegrableVariation.hasIntegrableVariation_stieltjesIntegralProcess
    (hA_iv : HasIntegrableVariation A P) (hV : ∀ ω, StronglyMeasurable (V · ω))
    (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) :
    HasIntegrableVariation (stieltjesIntegralProcess B V A) P := by
  refine ⟨hasFiniteVariation_stieltjesIntegralProcess hA_iv.1
    (stieltjesIntegrable_of_norm_le_one hV hV_le), ?_⟩
  calc ∫⁻ ω, eVariationOn (stieltjesIntegralProcess B V A · ω) univ ∂P
      ≤ ∫⁻ ω, ‖B‖ₑ * eVariationOn (A · ω) univ ∂P :=
        lintegral_mono fun ω ↦ eVariationOn_stieltjesIntegralProcess_le hA_iv.1 hV hV_le ω
    _ = ‖B‖ₑ * ∫⁻ ω, eVariationOn (A · ω) univ ∂P := lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) hA_iv.2

end VariationBound

section Jump

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {V : ι → Ω → E} {A : ι → Ω → F}

/-- The jumps of the Stieltjes integral process are `B (V t ω) (Δ (A · ω) t)`. In particular, if
`A` has no jumps, then neither does the integral. -/
lemma jump_stieltjesIntegralProcess (hA : HasFiniteVariation A) (hVA : StieltjesIntegrable V A)
    (ω : Ω) (t : ι) :
    Δ (stieltjesIntegralProcess B V A · ω) t = B (V t ω) (Δ (A · ω) t) :=
  jump_stieltjesIntegral (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω) (hVA ω) t

end Jump

end ProbabilityTheory

namespace ProbabilityTheory

section Assoc

variable {ι Ω E F G H I J : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
  {B₄ : J →L[ℝ] G →L[ℝ] I} {W : ι → Ω → E} {V : ι → Ω → F} {A : ι → Ω → G}

omit [NormedSpace ℝ E] in
/-- If `‖W‖ ‖V‖` is integrable against the variation of `dA`, then `W` is integrable against
`d(∫ B₂ (V, dA))`. -/
lemma StieltjesIntegrable.stieltjesIntegralProcess (hA : HasFiniteVariation A)
    (hVA : StieltjesIntegrable V A)
    (hW : ∀ ω t, AEStronglyMeasurable (W · ω) (stieltjesMeasureIic (A · ω) t).variation)
    (hWV : ∀ ω t, Integrable (fun x ↦ ‖W x ω‖ * ‖V x ω‖)
      (stieltjesMeasureIic (A · ω) t).variation) :
    StieltjesIntegrable W (stieltjesIntegralProcess B₂ V A) := fun ω t ↦
  integrable_stieltjesMeasureIic_stieltjesIntegral (hA.locallyBoundedVariationOn ω)
    (hA.isRightContinuous ω) (hVA ω) (hW ω t) (hWV ω t)

/-- **Associativity of the Stieltjes integral process**: if `B₁ x (B₂ y z) = B₄ (B₃ x y) z`, then
`∫ B₁ (W, d(∫ B₂ (V, dA))) = ∫ B₄ (B₃ (W, V), dA)`. -/
theorem stieltjesIntegralProcess_assoc (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    (hA : HasFiniteVariation A) (hVA : StieltjesIntegrable V A)
    (hW : ∀ ω t, AEStronglyMeasurable (W · ω) (stieltjesMeasureIic (A · ω) t).variation)
    (hWV : ∀ ω t, Integrable (fun x ↦ ‖W x ω‖ * ‖V x ω‖)
      (stieltjesMeasureIic (A · ω) t).variation) :
    stieltjesIntegralProcess B₁ W (stieltjesIntegralProcess B₂ V A) =
      stieltjesIntegralProcess B₄ (fun t ω ↦ B₃ (W t ω) (V t ω)) A := by
  ext t ω
  exact stieltjesIntegral_assoc hB (hA.locallyBoundedVariationOn ω) (hA.isRightContinuous ω)
    (hVA ω) (hW ω t) (hWV ω t)

end Assoc

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {V : ℕ → Ω → E} {A : ℕ → Ω → F} (hA_adapt : StronglyAdapted 𝓕 A)
    (hA : HasFiniteVariation A) (hV : IsStronglyProgressive 𝓕 V) (hVA : StieltjesIntegrable V A) :
    StronglyAdapted 𝓕 (stieltjesIntegralProcess B V A) ∧
      HasFiniteVariation (stieltjesIntegralProcess B V A) :=
  ⟨stronglyAdapted_stieltjesIntegralProcess hA_adapt hA hV hVA,
    hasFiniteVariation_stieltjesIntegralProcess hA hVA⟩

example {𝓕 : Filtration ℝ≥0 mΩ} {V : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → F}
    (hA_adapt : StronglyAdapted 𝓕 A) (hA : HasFiniteVariation A)
    (hV : IsStronglyPredictable 𝓕 V) (hVA : StieltjesIntegrable V A) :
    StronglyAdapted 𝓕 (stieltjesIntegralProcess B V A) ∧
      HasFiniteVariation (stieltjesIntegralProcess B V A) :=
  ⟨stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA_adapt hA hV hVA,
    hasFiniteVariation_stieltjesIntegralProcess hA hVA⟩

example {V : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → F} (hA : HasFiniteVariation A)
    (hVA : StieltjesIntegrable V A) (ω : Ω) (t : ℝ≥0) :
    Δ (stieltjesIntegralProcess B V A · ω) t = B (V t ω) (Δ (A · ω) t) :=
  jump_stieltjesIntegralProcess hA hVA ω t

example {V : ℕ → Ω → E} {A : ℕ → Ω → F} (hA : HasFiniteVariation A)
    (hVA : StieltjesIntegrable V A) (ω : Ω) (n : ℕ) :
    Δ (stieltjesIntegralProcess B V A · ω) n = B (V n ω) (A n ω - A (n - 1) ω) := by
  rw [jump_stieltjesIntegralProcess hA hVA, jump_nat]

example {V : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → F} (hA : HasFiniteVariation A)
    (τ : Ω → WithTop ℝ≥0) :
    stopIndicator τ (stieltjesIntegralProcess B V A) =
      stieltjesIntegralProcess B V (stopIndicator τ A) :=
  stopIndicator_stieltjesIntegralProcess hA τ

example {V : ℕ → Ω → E} {A : ℕ → Ω → F} (hA : HasFiniteVariation A) (τ : Ω → WithTop ℕ) :
    stieltjesIntegralProcess B (fun (t : ℕ) ω ↦ if (t : WithTop ℕ) ≤ τ ω then V t ω else 0) A =
      stopIndicator τ (stieltjesIntegralProcess B V A) :=
  stieltjesIntegralProcess_indicator_le hA τ

example [CompleteSpace E] {W : ℝ≥0 → Ω → E} {V : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ}
    (hA : HasFiniteVariation A)
    (hVA : StieltjesIntegrable V A)
    (hW : ∀ ω t, AEStronglyMeasurable (W · ω) (stieltjesMeasureIic (A · ω) t).variation)
    (hWV : ∀ ω t, Integrable (fun x ↦ ‖W x ω‖ * ‖V x ω‖)
      (stieltjesMeasureIic (A · ω) t).variation) (L : E →L[ℝ] E →L[ℝ] G) :
    stieltjesIntegralProcess L W (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip V A)
      = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ L (W t ω) (V t ω)) A :=
  stieltjesIntegralProcess_assoc (fun x y z ↦ by simp) hA hVA hW hWV

end Examples
