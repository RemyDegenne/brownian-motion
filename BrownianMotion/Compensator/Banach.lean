/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.HasRadonNikodymProp
public import BrownianMotion.Compensator.FiniteVariation
public import BrownianMotion.Semimartingale.Special

/-! # Compensator of a process with values in a Banach space

Let `A` be an adapted process with finite variation and locally integrable variation (a process of
the class `𝒜_loc`), with values in a Banach space `F` with the Radon-Nikodym property. A
**compensator** (or dual predictable projection) of `A` is a predictable process `Aᵖ` with finite
variation and locally integrable variation, vanishing at `⊥`, such that `A - Aᵖ` is a local
martingale. We prove that it exists (Métivier 15.8).

## Main statements

* `MeasureTheory.VectorMeasure.exists_eq_integral_preimage_prodMk_right_inter`: the vector measure
  `S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S ∩ R} ∂P` associated with a family of vector measures dominated by
  a kernel.
* `MeasureTheory.exists_forall_setIntegral_eq_of_monotone`: gluing of densities defined on an
  increasing sequence of sets.
* `ProbabilityTheory.HasFiniteVariation.exists_isStronglyPredictable_density`: a predictable density
  of `A` with respect to its variation process, on the predictable σ-algebra.
* `ProbabilityTheory.HasLocallyIntegrableVariation.exists_isCompensator`: existence of the
  compensator.
* `ProbabilityTheory.HasLocallyIntegrableVariation.isCompensator_compensator`,
  `ProbabilityTheory.HasLocallyIntegrableVariation.isLocalMartingale_sub_compensator`:
  `compensator A 𝓕 P` is a compensator of `A`.
* `ProbabilityTheory.compensator_add`, `ProbabilityTheory.compensator_const_smul`,
  `ProbabilityTheory.compensator_continuousLinearMap_comp`, ...: linearity.

The compensator `ProbabilityTheory.compensator` and the predicate `ProbabilityTheory.IsCompensator`
are defined in `BrownianMotion.Compensator.Basic`, and the uniqueness of the compensator
(`ProbabilityTheory.IsCompensator.ae_eq`) is proved in
`BrownianMotion.Compensator.PredictableVariation`.

## Implementation notes

The construction follows Métivier (15.8). Let `V` be the variation process of `A` and `W` a
(real) compensator of `V` with increasing paths, whose Doléans measure agrees with that of `V` on
the predictable σ-algebra. Localize with an everywhere monotone localizing sequence `τ n` such
that `A^{τ n}` has integrable variation, and an increasing sequence of times `T n`, on the
predictable sets
`R n = ((⊥, T n] × Ω) ∩ {(t, ω) | t ≤ τ n ω}`. On `R n`, the vector measure
`S ↦ E[dA_ω(S_ω)]` is dominated by the finite Doléans measure of `V`, hence has a predictable
density `g n` with `‖g n‖ ≤ 1` by the Radon-Nikodym property of `F`. The densities are glued into
a single predictable `g`, and `Aᵖ = ∫ g dW` is the pathwise Stieltjes integral. That `A - Aᵖ` is a
local martingale follows from the computation of the expectations of the increments of `A` and
`Aᵖ` on the predictable rectangles.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 15.8.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter V, §2.
-/

@[expose] public section

open MeasureTheory Filter Set Function StieltjesFunction
open scoped ENNReal Topology

section VectorMeasureOfFamily

namespace MeasureTheory.VectorMeasure

variable {X Ω F : Type*} {mX : MeasurableSpace X} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {μ : Ω → VectorMeasure X F}
  {κ : ProbabilityTheory.Kernel Ω X} [ProbabilityTheory.IsSFiniteKernel κ] {R : Set (X × Ω)}

-- TODO: move to `Mathlib/MeasureTheory/VectorMeasure/`
/-- Countable additivity of `S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S ∩ R} ∂P`, for a family of vector
measures `μ ω` dominated by an s-finite kernel `κ` such that the `κ`-measures of the sections of
`R` are integrable. -/
lemma hasSum_integral_preimage_prodMk_right_inter
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s)
    (hμκ : ∀ ω s, MeasurableSet s → ‖μ ω s‖ₑ ≤ κ ω s) (hR : MeasurableSet R)
    (hκR : ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' R) ∂P ≠ ∞) {S : ℕ → Set (X × Ω)}
    (hS : ∀ i, MeasurableSet (S i)) (hS_disj : Pairwise (Disjoint on S)) :
    HasSum (fun i ↦ ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S i ∩ R)) ∂P)
      (∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' ((⋃ i, S i) ∩ R)) ∂P) := by
  have hmeas {C : Set (X × Ω)} (hC : MeasurableSet C) :
      Measurable fun ω ↦ κ ω ((fun x ↦ (x, ω)) ⁻¹' C) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (measurable_swap hC)
  have hfin : ∀ᵐ ω ∂P, κ ω ((fun x ↦ (x, ω)) ⁻¹' R) < ∞ := ae_lt_top (hmeas hR) hκR
  have hSR : ∀ i, MeasurableSet (S i ∩ R) := fun i ↦ (hS i).inter hR
  have hSR_disj (ω : Ω) :
      Pairwise (Disjoint on fun i ↦ (fun x ↦ (x, ω)) ⁻¹' (S i ∩ R)) := fun i j hij ↦
    ((hS_disj hij).mono inter_subset_left inter_subset_left).preimage _
  have hsum (ω : Ω) : ∑' i, κ ω ((fun x ↦ (x, ω)) ⁻¹' (S i ∩ R))
      = κ ω ((fun x ↦ (x, ω)) ⁻¹' ((⋃ i, S i) ∩ R)) := by
    rw [iUnion_inter, preimage_iUnion,
      measure_iUnion (hSR_disj ω) fun i ↦ measurable_prodMk_right (hSR i)]
  have hsum_le (ω : Ω) : κ ω ((fun x ↦ (x, ω)) ⁻¹' ((⋃ i, S i) ∩ R))
      ≤ κ ω ((fun x ↦ (x, ω)) ⁻¹' R) := measure_mono (preimage_mono inter_subset_right)
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun i ω ↦ (κ ω ((fun x ↦ (x, ω)) ⁻¹' (S i ∩ R))).toReal)
    (fun i ↦
      (stronglyMeasurable_vectorMeasure_preimage_prodMk_right hμ (hSR i)).aestronglyMeasurable)
    (fun i ↦ ?_) ?_ ?_ (ae_of_all _ fun ω ↦ ?_)
  · filter_upwards [hfin] with ω hω
    have hle : κ ω ((fun x ↦ (x, ω)) ⁻¹' (S i ∩ R)) ≠ ∞ :=
      ((measure_mono (preimage_mono inter_subset_right)).trans_lt hω).ne
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal hle]
    exact hμκ ω _ (measurable_prodMk_right (hSR i))
  · filter_upwards [hfin] with ω hω
    exact ENNReal.summable_toReal (hsum ω ▸ ((hsum_le ω).trans_lt hω).ne)
  · have h_int :
        Integrable (fun ω ↦ (κ ω ((fun x ↦ (x, ω)) ⁻¹' ((⋃ i, S i) ∩ R))).toReal) P :=
      integrable_toReal_of_lintegral_ne_top
        (hmeas ((MeasurableSet.iUnion hS).inter hR)).aemeasurable
        (ne_top_of_le_ne_top hκR (lintegral_mono hsum_le))
    refine h_int.congr ?_
    filter_upwards [hfin] with ω hω
    rw [← hsum ω, ENNReal.tsum_toReal_eq fun i ↦ ?_]
    exact ((measure_mono (preimage_mono inter_subset_right)).trans_lt hω).ne
  · rw [iUnion_inter, preimage_iUnion]
    exact hasSum_of_disjoint_iUnion (fun i ↦ measurable_prodMk_right (hSR i)) (hSR_disj ω)

-- TODO: move to `Mathlib/MeasureTheory/VectorMeasure/`
/-- For a family of vector measures `μ ω` on `X`, depending measurably on `ω` and dominated by an
s-finite kernel `κ`, and a measurable set `R ⊆ X × Ω` such that the `κ`-measures of the sections
of `R` are integrable, the map `S ↦ ∫ ω, μ ω {x | (x, ω) ∈ S ∩ R} ∂P` is a vector measure on
`X × Ω`, dominated by `S ↦ ∫⁻ ω, κ ω {x | (x, ω) ∈ S ∩ R} ∂P`. -/
theorem exists_eq_integral_preimage_prodMk_right_inter
    (hμ : ∀ s, MeasurableSet s → StronglyMeasurable fun ω ↦ μ ω s)
    (hμκ : ∀ ω s, MeasurableSet s → ‖μ ω s‖ₑ ≤ κ ω s) (hR : MeasurableSet R)
    (hκR : ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' R) ∂P ≠ ∞) :
    ∃ ν : VectorMeasure (X × Ω) F,
      (∀ S, MeasurableSet S → ν S = ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P) ∧
      ∀ S, MeasurableSet S → ‖ν S‖ₑ ≤ ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P := by
  classical
  let ν : VectorMeasure (X × Ω) F :=
    { measureOf' S := if MeasurableSet S then ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P else 0
      empty' := by simp
      not_measurable' S hS := ite_eq_right hS
      m_iUnion' S hS hS_disj := by
        rw [ite_eq_left (MeasurableSet.iUnion hS)]
        convert hasSum_integral_preimage_prodMk_right_inter hμ hμκ hR hκR hS hS_disj using 1
        ext i
        rw [ite_eq_left (hS i)] }
  have hν (S : Set (X × Ω)) (hS : MeasurableSet S) :
      ν S = ∫ ω, μ ω ((fun x ↦ (x, ω)) ⁻¹' (S ∩ R)) ∂P := ite_eq_left hS
  refine ⟨ν, hν, fun S hS ↦ ?_⟩
  rw [hν S hS]
  exact (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun ω ↦ hμκ ω _ (measurable_prodMk_right (hS.inter hR)))

end MeasureTheory.VectorMeasure

end VectorMeasureOfFamily

section Gluing

namespace MeasureTheory

variable {α E : Type*} {mα : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Measure α} {R : ℕ → Set α} {g : ℕ → α → E} {C : ℝ}

-- TODO: move to `Mathlib/MeasureTheory/Integral/Bochner/Set.lean`
/-- **Gluing of local densities**: let `R n` be an increasing sequence of measurable sets of finite
measure and `g n` uniformly bounded measurable functions such that `g j` and `g n` have the same
integrals on the measurable subsets of `R j`, for `j ≤ n`. Then a single bounded measurable
function has the same integrals as `g n` on the measurable subsets of `R n`, for all `n`. -/
lemma exists_forall_setIntegral_eq_of_monotone (hR : ∀ n, MeasurableSet (R n))
    (hR_mono : Monotone R) (hρR : ∀ n, ρ (R n) ≠ ∞) (hg : ∀ n, StronglyMeasurable (g n))
    (hC : 0 ≤ C) (hgC : ∀ n x, ‖g n x‖ ≤ C)
    (h : ∀ j n, j ≤ n → ∀ S, MeasurableSet S → S ⊆ R j →
      ∫ x in S, g j x ∂ρ = ∫ x in S, g n x ∂ρ) :
    ∃ g' : α → E, StronglyMeasurable g' ∧ (∀ x, ‖g' x‖ ≤ C) ∧
      ∀ n S, MeasurableSet S → S ⊆ R n → ∫ x in S, g' x ∂ρ = ∫ x in S, g n x ∂ρ := by
  classical
  set D := disjointed R with hD_def
  have hD_meas (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hR n
  have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed R
  have hD_sub (n : ℕ) : D n ⊆ R n := disjointed_subset R n
  have hR_eq (n : ℕ) : R n = ⋃ j ∈ Finset.range (n + 1), D j := by
    rw [biUnion_range_succ_disjointed, hR_mono.partialSups_eq]
  set g' : α → E := fun x ↦ ∑' n, (D n).indicator (g n) x with hg'_def
  have h_single {n : ℕ} {x : α} (hx : x ∈ D n) (m : ℕ) (hm : m ≠ n) :
      (D m).indicator (g m) x = 0 :=
    indicator_of_notMem (fun hxm ↦ (hD_disj hm).ne_of_mem hxm hx rfl) _
  have hg'_eq {n : ℕ} {x : α} (hx : x ∈ D n) : g' x = g n x := by
    change ∑' m, (D m).indicator (g m) x = g n x
    rw [tsum_eq_single n (h_single hx), indicator_of_mem hx]
  have hg'_zero {x : α} (hx : ∀ n, x ∉ D n) : g' x = 0 := by
    change ∑' m, (D m).indicator (g m) x = 0
    simp [indicator_of_notMem (hx _)]
  have h_hasSum (x : α) : HasSum (fun n ↦ (D n).indicator (g n) x) (g' x) := by
    by_cases hx : ∃ n, x ∈ D n
    · obtain ⟨n, hn⟩ := hx
      rw [hg'_eq hn, ← indicator_of_mem hn (g n)]
      exact hasSum_single n (h_single hn)
    · simp only [not_exists] at hx
      rw [hg'_zero hx]
      simp [indicator_of_notMem (hx _), hasSum_zero]
  have hg'_le (x : α) : ‖g' x‖ ≤ C := by
    by_cases hx : ∃ n, x ∈ D n
    · obtain ⟨n, hn⟩ := hx
      rw [hg'_eq hn]
      exact hgC n x
    · simp only [not_exists] at hx
      rw [hg'_zero hx, norm_zero]
      exact hC
  have hg'_meas : StronglyMeasurable g' :=
    stronglyMeasurable_of_tendsto atTop (fun N ↦ Finset.stronglyMeasurable_fun_sum
      (Finset.range N) fun n _ ↦ (hg n).indicator (hD_meas n))
      (tendsto_pi_nhds.2 fun x ↦ (h_hasSum x).tendsto_sum_nat)
  refine ⟨g', hg'_meas, hg'_le, fun n S hS hSR ↦ ?_⟩
  have hρS : ρ S ≠ ∞ := ne_top_of_le_ne_top (hρR n) (measure_mono hSR)
  have hS_eq : S = ⋃ j ∈ Finset.range (n + 1), S ∩ D j := by
    rw [← inter_iUnion₂, ← hR_eq, inter_eq_left.2 hSR]
  have h_int {f : α → E} (hf : StronglyMeasurable f) (hfC : ∀ x, ‖f x‖ ≤ C) (j : ℕ) :
      IntegrableOn f (S ∩ D j) ρ :=
    Measure.integrableOn_of_bounded (ne_top_of_le_ne_top hρS (measure_mono inter_subset_left))
      hf.aestronglyMeasurable (ae_of_all _ hfC)
  have h_disj : Set.Pairwise ↑(Finset.range (n + 1)) (Disjoint on fun j ↦ S ∩ D j) :=
    fun i _ j _ hij ↦ (hD_disj hij).mono inter_subset_right inter_subset_right
  rw [hS_eq, integral_biUnion_finset _ (fun j _ ↦ hS.inter (hD_meas j)) h_disj
      fun j _ ↦ h_int hg'_meas hg'_le j,
    integral_biUnion_finset _ (fun j _ ↦ hS.inter (hD_meas j)) h_disj
      fun j _ ↦ h_int (hg n) (hgC n) j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [setIntegral_congr_fun (hS.inter (hD_meas j)) fun x hx ↦ hg'_eq hx.2]
  exact h j n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _ (hS.inter (hD_meas j))
    (inter_subset_right.trans (hD_sub j))

end MeasureTheory

end Gluing

namespace ProbabilityTheory

section Pathwise

variable {ι F : Type*} [ConditionallyCompleteLinearOrderBot ι]

-- TODO: move to `Mathlib/Order/Interval/Set/WithBotTop.lean`
/-- The interval `(⊥, t]` intersected with `{u | u ≤ c}` is the interval `(⊥, min t c]`. -/
lemma Ioc_bot_inter_setOf_coe_le (t : ι) (c : WithTop ι) :
    Ioc ⊥ t ∩ {u : ι | (u : WithTop ι) ≤ c} = Ioc ⊥ (min (t : WithTop ι) c).untopA := by
  induction c with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_min, WithTop.untopA_coe]
    ext u
    simp [le_min_iff, and_assoc]

-- TODO: move to `Mathlib/Order/Interval/Set/Basic.lean`
/-- The difference of `(⊥, t] ∩ L` and `(⊥, s] ∩ L` is `(s, t] ∩ L`. -/
lemma Ioc_bot_inter_sdiff_Ioc_bot_inter (s t : ι) (L : Set ι) :
    (Ioc ⊥ t ∩ L) \ (Ioc ⊥ s ∩ L) = Ioc s t ∩ L := by
  ext u
  simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hu, hut⟩, huL⟩, h⟩
    exact ⟨⟨lt_of_not_ge fun hus ↦ h ⟨⟨hu, hus⟩, huL⟩, hut⟩, huL⟩
  · rintro ⟨⟨hsu, hut⟩, huL⟩
    exact ⟨⟨⟨bot_le.trans_lt hsu, hut⟩, huL⟩, fun h ↦ absurd h.1.2 (not_le.2 hsu)⟩

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup F] [CompleteSpace F] {f : ι → F}

omit [SecondCountableTopology ι] in
lemma measurableSet_setOf_coe_le (c : WithTop ι) : MeasurableSet {u : ι | (u : WithTop ι) ≤ c} := by
  induction c with
  | top => simp
  | coe a =>
    have : {u : ι | (u : WithTop ι) ≤ a} = Iic a := by ext; simp
    rw [this]
    exact measurableSet_Iic

-- TODO: move to `BrownianMotion/FiniteVariation/StieltjesIntegral.lean`
/-- The Stieltjes measure of `f` on `Iic T` gives mass `f (min t c) - f ⊥` to `(⊥, t] ∩ {u ≤ c}`,
for `t ≤ T`. -/
lemma stieltjesMeasureIic_Ioc_bot_inter (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) {t T : ι} (htT : t ≤ T) (c : WithTop ι) :
    stieltjesMeasureIic f T (Ioc ⊥ t ∩ {u | (u : WithTop ι) ≤ c})
      = f (min (t : WithTop ι) c).untopA - f ⊥ := by
  rw [Ioc_bot_inter_setOf_coe_le, stieltjesMeasureIic_Ioc hf hf_rc bot_le, min_eq_left bot_le,
    min_eq_left ((WithTop.untopA_le (min_le_left _ _)).trans htT)]

-- TODO: move to `BrownianMotion/FiniteVariation/StieltjesIntegral.lean`
/-- The Stieltjes measure of `f` on `Iic T` gives mass `f (min t c) - f (min s c)` to
`(s, t] ∩ {u ≤ c}`, for `s ≤ t ≤ T`. -/
lemma stieltjesMeasureIic_Ioc_inter (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T) (c : WithTop ι) :
    stieltjesMeasureIic f T (Ioc s t ∩ {u | (u : WithTop ι) ≤ c})
      = f (min (t : WithTop ι) c).untopA - f (min (s : WithTop ι) c).untopA := by
  have hL := measurableSet_setOf_coe_le c
  rw [← Ioc_bot_inter_sdiff_Ioc_bot_inter s t,
    VectorMeasure.of_sdiff (measurableSet_Ioc.inter hL) (measurableSet_Ioc.inter hL)
      (inter_subset_inter_left _ (Ioc_subset_Ioc_right hst)),
    stieltjesMeasureIic_Ioc_bot_inter hf hf_rc htT, stieltjesMeasureIic_Ioc_bot_inter hf hf_rc
      (hst.trans htT), sub_sub_sub_cancel_right]

end Pathwise

section VariationProcess

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] {A : ι → Ω → F}

-- TODO: move to `BrownianMotion/FiniteVariation/Process.lean`
/-- The variation process of a process with integrable variation has integrable variation. -/
lemma HasIntegrableVariation.hasIntegrableVariation_variationProcess
    (hA : HasIntegrableVariation A P) : HasIntegrableVariation (variationProcess A ⊥) P := by
  refine ⟨hA.1.hasFiniteVariation_variationProcess, (lintegral_mono fun ω ↦ ?_).trans_lt hA.2⟩
  refine (eVariationOn_univ_le_iSup_enorm_of_monotone (hA.1.monotone_variationProcess ω)
    (variationProcess_self _ _ _)).trans (iSup_le fun t ↦ ?_)
  rw [Real.eNorm_of_nonneg (variationProcess_nonneg _ bot_le _),
    variationProcess_eq_toReal_eVariationOn_Icc _ bot_le]
  exact ENNReal.ofReal_toReal_le.trans (eVariationOn.mono _ (subset_univ _))

-- TODO: move to `BrownianMotion/FiniteVariation/Process.lean`
/-- The variation process of a process with locally integrable variation has locally integrable
variation. -/
lemma HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_variationProcess
    (hA : HasLocallyIntegrableVariation A 𝓕 P) :
    HasLocallyIntegrableVariation (variationProcess A ⊥) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hA
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h ⊢
  rw [← variationProcess_stopIndicator]
  exact (h n).hasIntegrableVariation_variationProcess

end VariationProcess

section Process

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [CompleteSpace F] {A : ι → Ω → F}

variable (hV : Adapted 𝓕 (variationProcess A ⊥))
  (hV_rc : ∀ ω, IsRightContinuous (variationProcess A ⊥ · ω))
  (hV_mono : ∀ ω, Monotone (variationProcess A ⊥ · ω))

include hV in
-- TODO: move to `BrownianMotion/FiniteVariation/Process.lean`
/-- The variation of the Stieltjes measure of a path of `A` on `Iic T` is the restriction to
`Iic T` of the Stieltjes measure of the path of the variation process of `A`. -/
lemma HasFiniteVariation.variation_stieltjesMeasureIic_eq_kernel (hA_fv : HasFiniteVariation A)
    (ω : Ω) (T : ι) :
    (stieltjesMeasureIic (A · ω) T).variation
      = (kernelOfRightContAdaptedMono hV hV_rc hV_mono ω).restrict (Iic T) := by
  have hf := hA_fv.locallyBoundedVariationOn ω
  have hf_rc := hA_fv.isRightContinuous ω
  refine Measure.ext_of_Ioc_finite _ _ ?_ fun a b hab ↦ ?_
  · rw [_root_.variation_stieltjesMeasureIic_univ hf hf_rc, Measure.restrict_apply_univ,
      kernelOfRightContAdaptedMono_Iic,
      (eVariationOn_Icc_eq_ofReal_variationProcess_sub hf ⊥ bot_le).symm, Icc_bot]
  · rw [variation_stieltjesMeasureIic_Ioc hf hf_rc hab.le, Measure.restrict_apply measurableSet_Ioc,
      Ioc_inter_Iic, kernelOfRightContAdaptedMono_Ioc]
    rcases le_or_gt a T with haT | hTa
    · rw [min_eq_left haT,
        (eVariationOn_Icc_eq_ofReal_variationProcess_sub hf ⊥ (le_min hab.le haT)).symm]
    · rw [min_eq_right hTa.le, min_eq_right (hTa.trans hab).le, Icc_self,
        eVariationOn.subsingleton _ subsingleton_singleton,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (hV_mono ω hTa.le))]

include hV in
-- TODO: move to `BrownianMotion/FiniteVariation/Process.lean`
/-- The Stieltjes measure of a path of `A` on `Iic T` is dominated by the Stieltjes measure of the
path of the variation process of `A`. -/
lemma HasFiniteVariation.eNorm_stieltjesMeasureIic_le (hA_fv : HasFiniteVariation A) (ω : Ω)
    (T : ι) (s : Set ι) :
    ‖stieltjesMeasureIic (A · ω) T s‖ₑ ≤ kernelOfRightContAdaptedMono hV hV_rc hV_mono ω s := by
  refine (VectorMeasure.eNorm_measure_le_variation _ s).trans ?_
  rw [hA_fv.variation_stieltjesMeasureIic_eq_kernel hV hV_rc hV_mono]
  exact Measure.restrict_le_self s

omit [PolishSpace ι] in
-- TODO: move to `BrownianMotion/FiniteVariation/Integral.lean`, and use it in the proof of
-- `ProbabilityTheory.stronglyAdapted_stieltjesIntegralProcess`
/-- For a process with finite variation and strongly measurable values, the mass that the
Stieltjes measure of the path on `Iic T` gives to a measurable set depends measurably on `ω`. -/
lemma HasFiniteVariation.stronglyMeasurable_stieltjesMeasureIic_apply [SecondCountableTopology ι]
    (hA_fv : HasFiniteVariation A) (hA : ∀ t, StronglyMeasurable (A t)) (T : ι) {s : Set ι}
    (hs : MeasurableSet s) :
    StronglyMeasurable fun ω ↦ stieltjesMeasureIic (A · ω) T s := by
  have hf (ω : Ω) := hA_fv.locallyBoundedVariationOn ω
  have hf_rc (ω : Ω) := hA_fv.isRightContinuous ω
  have h_univ : (fun ω ↦ stieltjesMeasureIic (A · ω) T univ) = fun ω ↦ A T ω - A ⊥ ω := by
    ext ω
    rw [← restrict_Ioc_bot_stieltjesMeasureIic (hf ω) (hf_rc ω),
      VectorMeasure.restrict_apply _ measurableSet_Ioc MeasurableSet.univ, univ_inter,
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
    exact (hA _).sub (hA _)
  | compl s hs ih =>
    simp_rw [VectorMeasure.of_compl hs]
    rw [show (fun ω ↦ stieltjesMeasureIic (A · ω) T univ - stieltjesMeasureIic (A · ω) T s) =
      (fun ω ↦ stieltjesMeasureIic (A · ω) T univ) - fun ω ↦ stieltjesMeasureIic (A · ω) T s
      from rfl, h_univ]
    exact ((hA T).sub (hA ⊥)).sub ih
  | iUnion s hsd hsm ih =>
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦
      (VectorMeasure.hasSum_of_disjoint_iUnion hsm hsd).tendsto_sum_nat)
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ih i

end Process

section Doleans

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W : ι → Ω → ℝ}
  (hW : Adapted 𝓕 W) (hW_rc : ∀ ω, IsRightContinuous (W · ω)) (hW_mono : ∀ ω, Monotone (W · ω))

include hW in
-- TODO: move to `BrownianMotion/StochasticIntegral/DoleansMeasureOfMono.lean`
/-- The Doléans measure of a set is the expectation of the Stieltjes measures of its sections. -/
lemma doleansMeasureOfMono_apply [SFinite P] {C : Set (ι × Ω)} (hC : MeasurableSet C) :
    doleansMeasureOfMono P W hW hW_rc hW_mono C
      = ∫⁻ ω, kernelOfRightContAdaptedMono hW hW_rc hW_mono ω ((fun x ↦ (x, ω)) ⁻¹' C) ∂P := by
  rw [doleansMeasureOfMono, Measure.map_apply measurable_swap hC,
    Measure.compProd_apply (measurable_swap hC)]
  rfl

end Doleans

section Density

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : ι → Ω → F}

omit [PolishSpace ι] [NormedSpace ℝ F] in
-- TODO: move to `BrownianMotion/FiniteVariation/StieltjesIntegral.lean`
/-- The Stieltjes measures of `f` on `Iic a` and on `Iic b` agree on the subsets of
`Iic a ∩ Iic b`. -/
lemma stieltjesMeasureIic_eq_of_subset [SecondCountableTopology ι] {f : ι → F}
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) {a b : ι} {s : Set ι}
    (hs : MeasurableSet s) (hsa : s ⊆ Iic a) (hsb : s ⊆ Iic b) :
    stieltjesMeasureIic f a s = stieltjesMeasureIic f b s := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hsb hsa (le_of_not_ge hab)).symm
  rw [← restrict_stieltjesMeasureIic hf hf_rc hab,
    VectorMeasure.restrict_apply _ measurableSet_Iic hs, inter_eq_left.2 hsa]

variable (hV : Adapted 𝓕 (variationProcess A ⊥))
  (hV_rc : ∀ ω, IsRightContinuous (variationProcess A ⊥ · ω))
  (hV_mono : ∀ ω, Monotone (variationProcess A ⊥ · ω))

/-- **Predictable density of an adapted process with finite variation** with respect to its
variation process. Let `R n` be an increasing sequence of predictable sets with
`R n ⊆ Iic (T n) × Ω`, of finite measure for the Doléans measure of the variation process `V` of
`A`. Then there is a predictable `g` with `‖g‖ ≤ 1` such that `E[∫ 1_S g dV] = E[∫ 1_S dA]` for
every predictable `S ⊆ R n`. This is where the Radon-Nikodym property of `F` is used. -/
theorem HasFiniteVariation.exists_isStronglyPredictable_density [HasRadonNikodymProp F]
    [SFinite P] (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A)
    {R : ℕ → Set (ι × Ω)} (hR : ∀ n, MeasurableSet[𝓕.predictable] (R n)) (hR_mono : Monotone R)
    {T : ℕ → ι} (hRT : ∀ n, R n ⊆ Iic (T n) ×ˢ univ)
    (hfin : ∀ n, doleansMeasureOfMono P (variationProcess A ⊥) hV hV_rc hV_mono (R n) ≠ ∞) :
    ∃ g : ι × Ω → F, StronglyMeasurable[𝓕.predictable] g ∧ (∀ p, ‖g p‖ ≤ 1) ∧
      ∀ n S, MeasurableSet[𝓕.predictable] S → S ⊆ R n →
        ∫ p in S, g p ∂(doleansMeasureOfMono P (variationProcess A ⊥) hV hV_rc hV_mono)
          = ∫ ω, stieltjesMeasureIic (A · ω) (T n) ((fun x ↦ (x, ω)) ⁻¹' S) ∂P := by
  set κ := kernelOfRightContAdaptedMono hV hV_rc hV_mono with hκ_def
  set μV := doleansMeasureOfMono P (variationProcess A ⊥) hV hV_rc hV_mono with hμV_def
  have hle := 𝓕.predictable_le_prod
  set ρ : @Measure (ι × Ω) 𝓕.predictable := μV.trim hle with hρ_def
  have hR' (n : ℕ) : MeasurableSet (R n) := hle _ (hR n)
  -- the vector measures `S ↦ E[dA(S ∩ R n)]`
  have hκR (n : ℕ) : ∫⁻ ω, κ ω ((fun x ↦ (x, ω)) ⁻¹' R n) ∂P ≠ ∞ := by
    rw [← doleansMeasureOfMono_apply hV hV_rc hV_mono (hR' n)]
    exact hfin n
  have hμ (n : ℕ) (s : Set ι) (hs : MeasurableSet s) :
      StronglyMeasurable fun ω ↦ stieltjesMeasureIic (A · ω) (T n) s :=
    hA_fv.stronglyMeasurable_stieltjesMeasureIic_apply (fun t ↦ (hA t).mono (𝓕.le t)) _ hs
  choose ν hν_eq hν_le using fun n ↦ VectorMeasure.exists_eq_integral_preimage_prodMk_right_inter
    (P := P) (hμ n) (fun ω s _ ↦ hA_fv.eNorm_stieltjesMeasureIic_le hV hV_rc hV_mono ω (T n) s)
    (hR' n) (hκR n)
  -- the densities given by the Radon-Nikodym property
  have hρR (n : ℕ) : ρ (R n) ≠ ∞ := by
    rw [hρ_def, trim_measurableSet_eq hle (hR n)]
    exact hfin n
  have h_fin (n : ℕ) : IsFiniteMeasure (ρ.restrict (R n)) := isFiniteMeasure_restrict.2 (hρR n)
  have hdom (n : ℕ) (S : Set (ι × Ω)) (hS : MeasurableSet[𝓕.predictable] S) :
      ‖(ν n).trim hle S‖ₑ ≤ ρ.restrict (R n) S := by
    rw [VectorMeasure.trim_measurableSet_eq _ hS, Measure.restrict_apply hS, hρ_def,
      trim_measurableSet_eq hle (hS.inter (hR n)), hμV_def,
      doleansMeasureOfMono_apply hV hV_rc hV_mono (hle _ (hS.inter (hR n)))]
    exact hν_le n S (hle _ hS)
  choose g hg_meas hg_le hg_eq using fun n ↦
    HasRadonNikodymProp.exists_withDensityᵥ_eq_of_forall_enorm_le (mΩ := 𝓕.predictable)
      (ρ.restrict (R n)) ((ν n).trim hle) (hdom n)
  have hg_set (n : ℕ) (S : Set (ι × Ω)) (hS : MeasurableSet[𝓕.predictable] S) (hSR : S ⊆ R n) :
      ∫ p in S, g n p ∂ρ = ∫ ω, stieltjesMeasureIic (A · ω) (T n) ((fun x ↦ (x, ω)) ⁻¹' S) ∂P := by
    have h_int : Integrable (g n) (ρ.restrict (R n)) :=
      Integrable.of_bound (hg_meas n).aestronglyMeasurable 1 (ae_of_all _ (hg_le n))
    have h := congrArg (fun ν' ↦ ν' S) (hg_eq n)
    rw [withDensityᵥ_apply h_int hS, VectorMeasure.trim_measurableSet_eq _ hS,
      hν_eq n S (hle _ hS), Measure.restrict_restrict hS, inter_eq_left.2 hSR] at h
    exact h
  -- gluing the densities
  have h_cons (j n : ℕ) (hjn : j ≤ n) (S : Set (ι × Ω)) (hS : MeasurableSet[𝓕.predictable] S)
      (hSR : S ⊆ R j) : ∫ p in S, g j p ∂ρ = ∫ p in S, g n p ∂ρ := by
    rw [hg_set j S hS hSR, hg_set n S hS (hSR.trans (hR_mono hjn))]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have h_sub (k : ℕ) (hk : S ⊆ R k) : (fun x ↦ (x, ω)) ⁻¹' S ⊆ Iic (T k) :=
      fun x hx ↦ (hRT k (hk hx)).1
    exact stieltjesMeasureIic_eq_of_subset (hA_fv.locallyBoundedVariationOn ω)
      (hA_fv.isRightContinuous ω) (measurable_prodMk_right (hle _ hS)) (h_sub j hSR)
      (h_sub n (hSR.trans (hR_mono hjn)))
  obtain ⟨g', hg'_meas, hg'_le, hg'⟩ :=
    exists_forall_setIntegral_eq_of_monotone (mα := 𝓕.predictable) hR hR_mono hρR hg_meas
      zero_le_one hg_le h_cons
  refine ⟨g', hg'_meas, hg'_le, fun n S hS hSR ↦ ?_⟩
  rw [setIntegral_trim hle hg'_meas hS, ← hρ_def, hg' n S hS hSR, hg_set n S hS hSR]

end Density

section Increments

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : ι → Ω → F}

variable (hV : Adapted 𝓕 (variationProcess A ⊥))
  (hV_rc : ∀ ω, IsRightContinuous (variationProcess A ⊥ · ω))
  (hV_mono : ∀ ω, Monotone (variationProcess A ⊥ · ω))

omit [PolishSpace ι] [NormedSpace ℝ F] [CompleteSpace F] in
/-- The Stieltjes measure of the path of the variation process of `A` on `(⊥, T] ∩ {u ≤ τ ω}` is
at most the total variation of the path of `1_{τ > ⊥} A^τ`. -/
lemma kernelOfRightContAdaptedMono_variationProcess_le [SecondCountableTopology ι]
    (τ : Ω → WithTop ι) (T : ι) (ω : Ω) :
    kernelOfRightContAdaptedMono hV hV_rc hV_mono ω (Ioc ⊥ T ∩ {u | (u : WithTop ι) ≤ τ ω})
      ≤ eVariationOn (stopIndicator τ A · ω) univ := by
  rw [Ioc_bot_inter_setOf_coe_le, kernelOfRightContAdaptedMono_Ioc, variationProcess_self,
    sub_zero]
  rcases eq_bot_or_bot_lt (τ ω) with h | h
  · rw [h, min_eq_right bot_le, ← WithTop.coe_bot, WithTop.untopA_coe, variationProcess_self,
      ENNReal.ofReal_zero]
    exact bot_le
  · have h_eq := congr_fun (congr_fun (variationProcess_stopIndicator τ A) T) ω
    rw [stopIndicator_apply, ite_eq_left h] at h_eq
    rw [← h_eq, variationProcess_eq_toReal_eVariationOn_Icc _ bot_le]
    exact ENNReal.ofReal_toReal_le.trans (eVariationOn.mono _ (subset_univ _))

omit [PolishSpace ι] in
/-- The increment of `A^τ` between `s` and `t`, integrated on a measurable set `G`, is the
expectation of the Stieltjes measures of the sections of `((s, t] × G) ∩ {(u, ω) | u ≤ τ ω}`. -/
lemma HasFiniteVariation.setIntegral_stoppedProcess_sub [SecondCountableTopology ι]
    (hA_fv : HasFiniteVariation A) (τ : Ω → WithTop ι) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    {G : Set Ω} (hG : MeasurableSet G) :
    ∫ ω in G, (stoppedProcess A τ t ω - stoppedProcess A τ s ω) ∂P
      = ∫ ω, stieltjesMeasureIic (A · ω) T
          ((fun x ↦ (x, ω)) ⁻¹' ((Ioc s t ×ˢ G) ∩ {p | (p.1 : WithTop ι) ≤ τ p.2})) ∂P := by
  rw [← integral_indicator hG]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ G
  · have h_sec : (fun x ↦ (x, ω)) ⁻¹' ((Ioc s t ×ˢ G) ∩ {p | (p.1 : WithTop ι) ≤ τ p.2})
        = Ioc s t ∩ {u | (u : WithTop ι) ≤ τ ω} := by
      ext u
      simp [hω]
    rw [indicator_of_mem hω]
    dsimp only
    rw [h_sec, stieltjesMeasureIic_Ioc_inter
      (hA_fv.locallyBoundedVariationOn ω) (hA_fv.isRightContinuous ω) hst htT]
    rfl
  · have h_sec : (fun x ↦ (x, ω)) ⁻¹' ((Ioc s t ×ˢ G) ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}) = ∅ := by
      ext u
      simp [hω]
    rw [indicator_of_notMem hω]
    dsimp only
    rw [h_sec, VectorMeasure.empty]

end Increments

section StieltjesIntegral

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W : ι → Ω → ℝ}
  (hW : Adapted 𝓕 W) (hW_rc : ∀ ω, IsRightContinuous (W · ω)) (hW_mono : ∀ ω, Monotone (W · ω))
  {g : ι × Ω → F}

include hW in
/-- The integral of `g` against a monotone process `W`, stopped at `τ`, is the integral of `g` on
`(⊥, t] ∩ {u ≤ τ ω}` against the Stieltjes measure of the path of `W`. -/
lemma stoppedProcess_stieltjesIntegralProcess_eq_setIntegral (τ : Ω → WithTop ι) (t : ι)
    (ω : Ω) :
    stoppedProcess (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ g (t, ω)) W) τ t ω
      = ∫ u in Ioc ⊥ t ∩ {u | (u : WithTop ι) ≤ τ ω}, g (u, ω)
          ∂(kernelOfRightContAdaptedMono hW hW_rc hW_mono ω) := by
  rw [Ioc_bot_inter_setOf_coe_le, kernelOfRightContAdaptedMono_apply, stoppedProcess,
    stieltjesIntegralProcess_apply, stieltjesIntegral_eq_setIntegral_of_monotone hW_rc hW_mono]

include hW in
/-- The increment of the stopped integral process `(∫ g dW)^τ` between `s` and `t`, integrated on a
measurable set `G`, is the integral of `g` on `((s, t] × G) ∩ {(u, ω) | u ≤ τ ω}` against the
Doléans measure of `W`. -/
lemma setIntegral_stoppedProcess_stieltjesIntegralProcess_sub [SFinite P]
    (hg : StronglyMeasurable g) (hg_le : ∀ p, ‖g p‖ ≤ 1) {τ : Ω → WithTop ι} (hτ : Measurable τ)
    {s t : ι} (hst : s ≤ t) {G : Set Ω} (hG : MeasurableSet G)
    (hfin : doleansMeasureOfMono P W hW hW_rc hW_mono
      ((Ioc s t ×ˢ G) ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}) ≠ ∞) :
    ∫ ω in G, (stoppedProcess (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (fun t ω ↦ g (t, ω)) W) τ t ω - stoppedProcess (stieltjesIntegralProcess
        (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ g (t, ω)) W) τ s ω) ∂P
      = ∫ p in (Ioc s t ×ˢ G) ∩ {p | (p.1 : WithTop ι) ≤ τ p.2}, g p
          ∂(doleansMeasureOfMono P W hW hW_rc hW_mono) := by
  set S := (Ioc s t ×ˢ G) ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ p.2} with hS_def
  have hS : MeasurableSet S := (measurableSet_Ioc.prod hG).inter
    (measurableSet_le (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd))
  have h_int : IntegrableOn g S (doleansMeasureOfMono P W hW hW_rc hW_mono) :=
    Measure.integrableOn_of_bounded hfin hg.aestronglyMeasurable (ae_of_all _ hg_le)
  rw [← integral_indicator hS, integral_doleansMeasureOfMono_of_integrable hW hW_rc hW_mono
    ((integrable_indicator_iff hS).2 h_int), ← integral_indicator hG]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  set κ := kernelOfRightContAdaptedMono hW hW_rc hW_mono
  have hL := measurableSet_setOf_coe_le (τ ω)
  have h_int' : IntegrableOn (fun u ↦ g (u, ω)) (Ioc ⊥ t ∩ {u | (u : WithTop ι) ≤ τ ω}) (κ ω) := by
    refine Measure.integrableOn_of_bounded ?_
      (hg.comp_measurable measurable_prodMk_right).aestronglyMeasurable
      (ae_of_all _ fun u ↦ hg_le _)
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
    rw [kernelOfRightContAdaptedMono_Ioc]
    exact ENNReal.ofReal_ne_top
  by_cases hω : ω ∈ G
  · rw [indicator_of_mem hω,
      stoppedProcess_stieltjesIntegralProcess_eq_setIntegral hW hW_rc hW_mono,
      stoppedProcess_stieltjesIntegralProcess_eq_setIntegral hW hW_rc hW_mono,
      ← setIntegral_sdiff (measurableSet_Ioc.inter hL) h_int'
        (inter_subset_inter_left _ (Ioc_subset_Ioc_right hst)),
      Ioc_bot_inter_sdiff_Ioc_bot_inter, ← integral_indicator (measurableSet_Ioc.inter hL)]
    congr 1
    ext u
    simp [S, indicator, hω]
  · rw [indicator_of_notMem hω]
    symm
    refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
    simp [S, hω]

end StieltjesIntegral

section VariationIntegral

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {V : ι → Ω → E} {A : ι → Ω → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
-- TODO: move to `BrownianMotion/FiniteVariation/Integral.lean`
/-- A process `V` with strongly measurable paths bounded by `1` is integrable against any
process. -/
lemma stieltjesIntegrable_of_norm_le_one (hV : ∀ ω, StronglyMeasurable (V · ω))
    (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) :
    StieltjesIntegrable V A :=
  fun ω _ ↦ (integrable_const (1 : ℝ)).mono' (hV ω).aestronglyMeasurable
    (ae_of_all _ fun s ↦ hV_le s ω)

-- TODO: move to `BrownianMotion/FiniteVariation/Integral.lean`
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

-- TODO: move to `BrownianMotion/FiniteVariation/Integral.lean`
/-- The Stieltjes integral of a process bounded by `1` is bounded by `‖B‖ₑ` times the total
variation of the integrator. -/
lemma HasFiniteVariation.enorm_stieltjesIntegral_le (hA : HasFiniteVariation A)
    (hV : ∀ ω, StronglyMeasurable (V · ω)) (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) (ω : Ω) (t : ι) :
    ‖stieltjesIntegral B (V · ω) (A · ω) t‖ₑ ≤ ‖B‖ₑ * eVariationOn (A · ω) univ := by
  have h := eVariationOn.edist_le (fun s ↦ stieltjesIntegralProcess B V A s ω) (mem_univ t)
    (mem_univ ⊥)
  simp only [stieltjesIntegralProcess_bot, Pi.zero_apply, edist_zero_right] at h
  exact h.trans (eVariationOn_stieltjesIntegralProcess_le hA hV hV_le ω)

-- TODO: move to `BrownianMotion/FiniteVariation/Integral.lean`
/-- The integral of a process bounded by `1` against a process with locally integrable variation
has locally integrable variation. -/
lemma HasLocallyIntegrableVariation.hasLocallyIntegrableVariation_stieltjesIntegralProcess
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : HasFiniteVariation A)
    (hV : ∀ ω, StronglyMeasurable (V · ω)) (hV_le : ∀ t ω, ‖V t ω‖ ≤ 1) :
    HasLocallyIntegrableVariation (stieltjesIntegralProcess B V A) 𝓕 P := by
  obtain ⟨σ, hσ, h⟩ := hA_int
  refine ⟨σ, hσ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h ⊢
  rw [stopIndicator_stieltjesIntegralProcess hA]
  refine ⟨hasFiniteVariation_stieltjesIntegralProcess (h n).1
    (stieltjesIntegrable_of_norm_le_one hV hV_le), ?_⟩
  calc ∫⁻ ω, eVariationOn (stieltjesIntegralProcess B V (stopIndicator (σ n) A) · ω) univ ∂P
      ≤ ∫⁻ ω, ‖B‖ₑ * eVariationOn (stopIndicator (σ n) A · ω) univ ∂P :=
        lintegral_mono fun ω ↦ eVariationOn_stieltjesIntegralProcess_le (h n).1 hV hV_le ω
    _ = ‖B‖ₑ * ∫⁻ ω, eVariationOn (stopIndicator (σ n) A · ω) univ ∂P :=
        lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) (h n).2

-- TODO: move to `BrownianMotion/FiniteVariation/Integral.lean`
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

end VariationIntegral

section Existence

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HasRadonNikodymProp F] {A : ι → Ω → F}

omit [Approximable 𝓕 P] [NormedSpace ℝ F] [HasRadonNikodymProp F] in
/-- An adapted process with integrable variation, vanishing at `⊥`, is integrable at each time. -/
lemma HasIntegrableVariation.integrable_of_bot_eq_zero (hA_iv : HasIntegrableVariation A P)
    (hA : StronglyAdapted 𝓕 A) (hA_bot : A ⊥ = 0) (t : ι) :
    Integrable (A t) P :=
  (hA_iv.hasIntegrableSup (hA.isStronglyProgressive_of_rightContinuous
    hA_iv.hasFiniteVariation.isRightContinuous) hA_bot).integrable
    (fun t ↦ ((hA t).mono (𝓕.le t)).aestronglyMeasurable) t

/-- **Existence of the compensator**, for a process vanishing at `⊥`. See
`ProbabilityTheory.HasLocallyIntegrableVariation.exists_isCompensator`. -/
theorem HasLocallyIntegrableVariation.exists_isLocalMartingale_sub_of_bot_eq_zero
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hA_bot : A ⊥ = 0) :
    ∃ C : ι → Ω → F, IsStronglyPredictable 𝓕 C ∧ HasFiniteVariation C ∧
      HasLocallyIntegrableVariation C 𝓕 P ∧ C ⊥ = 0 ∧ IsLocalMartingale (A - C) 𝓕 P := by
  have := HasRadonNikodymProp.completeSpace F
  have hle := 𝓕.predictable_le_prod
  -- the variation process `V` of `A` and its compensator `W`
  set V := variationProcess A ⊥ with hV_def
  have hV : StronglyAdapted 𝓕 V := hA_fv.stronglyAdapted_variationProcess hA
  have hV_fv : HasFiniteVariation V := hA_fv.hasFiniteVariation_variationProcess
  have hV_rc : ∀ ω, IsRightContinuous (V · ω) := hV_fv.isRightContinuous
  have hV_mono : ∀ ω, Monotone (V · ω) := hA_fv.monotone_variationProcess
  have hV_int : HasLocallyIntegrableVariation V 𝓕 P :=
    hA_int.hasLocallyIntegrableVariation_variationProcess
  have hV_sub := hV_int.isLocalSubmartingale hV hV_rc hV_mono
  have hV_cadlag (ω : Ω) : IsCadlag (V · ω) := hV_fv.isCadlag ω
  obtain ⟨W, hW, hW_mono⟩ : ∃ W, IsCompensator V W 𝓕 P ∧ ∀ ω, Monotone (W · ω) :=
    ⟨_, hV_sub.isCompensator_predictablePart hV_cadlag, hV_sub.monotone_predictablePart hV_cadlag⟩
  have hW_pred : IsStronglyPredictable 𝓕 W := hW.isStronglyPredictable
  have hW_ad : Adapted 𝓕 W := hW_pred.stronglyAdapted.adapted
  have hW_rc : ∀ ω, IsRightContinuous (W · ω) := hW.hasFiniteVariation.isRightContinuous
  have hW_fv : HasFiniteVariation W := hW.hasFiniteVariation
  have hW_int : HasLocallyIntegrableVariation W 𝓕 P := hW.hasLocallyIntegrableVariation
  set μV := doleansMeasureOfMono P V hV.adapted hV_rc hV_mono with hμV_def
  set μW := doleansMeasureOfMono P W hW_ad hW_rc hW_mono with hμW_def
  have hμ_eq (S : Set (ι × Ω)) (hS : MeasurableSet[𝓕.predictable] S) : μV S = μW S :=
    hV_int.doleansMeasureOfMono_compensator hV hV_rc hV_mono hW hW_mono hS
  have h_trim : μV.trim hle = μW.trim hle :=
    hV_int.trim_doleansMeasureOfMono_compensator hV hV_rc hV_mono hW hW_mono
  -- a localizing sequence, monotone everywhere, and the localizing sets `R n`
  obtain ⟨τ, hτ, hτ_mono, hτA⟩ := isStable_hasIntegrableVariation.exists_monotone_localSeq hA_int
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτA
  have hτ_st (n : ℕ) : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
  obtain ⟨T, hT_mono, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set R : ℕ → Set (ι × Ω) :=
    fun n ↦ (Ioc ⊥ (T n) ×ˢ univ) ∩ {p | (p.1 : WithTop ι) ≤ τ n p.2} with hR_def
  have hR (n : ℕ) : MeasurableSet[𝓕.predictable] (R n) :=
    (measurableSet_predictable_Ioc_prod ⊥ (T n) MeasurableSet.univ).inter
      (hτ_st n).measurableSet_predictable_setOf_le
  have hR_mono : Monotone R := fun m n hmn p hp ↦
    ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans (hT_mono hmn)⟩, trivial⟩, hp.2.trans (hτ_mono p.2 hmn)⟩
  have hRT (n : ℕ) : R n ⊆ Iic (T n) ×ˢ univ := fun p hp ↦ ⟨hp.1.1.2, trivial⟩
  have hfin (n : ℕ) : μV (R n) ≠ ∞ := by
    rw [hμV_def, doleansMeasureOfMono_apply hV.adapted hV_rc hV_mono (hle _ (hR n))]
    refine ne_top_of_le_ne_top (hτA n).2.ne (lintegral_mono fun ω ↦ ?_)
    have h_sec : (fun x ↦ (x, ω)) ⁻¹' R n = Ioc ⊥ (T n) ∩ {u | (u : WithTop ι) ≤ τ n ω} := by
      ext u
      simp [R]
    rw [h_sec]
    exact kernelOfRightContAdaptedMono_variationProcess_le hV.adapted hV_rc hV_mono (τ n) (T n) ω
  -- the predictable density `g` of `A` with respect to `V`
  obtain ⟨g, hg_meas, hg_le, hg⟩ := hA_fv.exists_isStronglyPredictable_density hV.adapted hV_rc
    hV_mono hA hR hR_mono hRT hfin
  -- the candidate `C = ∫ g dW`
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun t ω ↦ g (t, ω)) W
    with hC_def
  have hg_pred : IsStronglyPredictable 𝓕 (fun t ω ↦ g (t, ω)) := hg_meas
  have hg_path (ω : Ω) : StronglyMeasurable fun t ↦ g (t, ω) :=
    (hg_meas.mono hle).comp_measurable measurable_prodMk_right
  have hgW : StieltjesIntegrable (fun t ω ↦ g (t, ω)) W :=
    stieltjesIntegrable_of_norm_le_one hg_path fun t ω ↦ hg_le _
  have hC_pred : IsStronglyPredictable 𝓕 C :=
    hW_fv.isStronglyPredictable_stieltjesIntegralProcess hW_pred hg_pred hgW
  have hC_fv : HasFiniteVariation C := hasFiniteVariation_stieltjesIntegralProcess hW_fv hgW
  have hC_bot : C ⊥ = 0 := stieltjesIntegralProcess_bot
  refine ⟨C, hC_pred, hC_fv,
    hW_int.hasLocallyIntegrableVariation_stieltjesIntegralProcess hW_fv hg_path
      fun t ω ↦ hg_le _, hC_bot, ?_⟩
  -- the local martingale property, along the localizing sequence `τ`
  have hAC_bot : (A - C) ⊥ = 0 := by rw [Pi.sub_apply, hA_bot, hC_bot, sub_zero]
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator,
    ← stoppedProcess_eq_stopIndicator_of_bot_eq_zero hAC_bot]
  have hk (t : ι) : ∃ k, n ≤ k ∧ t ≤ T k :=
    ((hT.eventually_ge_atTop t).and (eventually_ge_atTop n)).exists.imp fun _ hk ↦ ⟨hk.2, hk.1⟩
  have hSR {s t : ι} {k : ℕ} (hk : n ≤ k ∧ t ≤ T k) (G : Set Ω) :
      (Ioc s t ×ˢ G) ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ n p.2} ⊆ R k := fun p hp ↦
    ⟨⟨⟨bot_le.trans_lt hp.1.1.1, hp.1.1.2.trans hk.2⟩, trivial⟩, hp.2.trans (hτ_mono p.2 hk.1)⟩
  -- integrability of the stopped processes
  have hAτ_int (t : ι) : Integrable (stoppedProcess A (τ n) t) P := by
    rw [stoppedProcess_eq_stopIndicator_of_bot_eq_zero hA_bot]
    have hZ : StronglyAdapted 𝓕 (stopIndicator (τ n) A) :=
      stronglyAdapted_stopIndicator hA hA_fv.isRightContinuous (hτ_st n)
    refine ((hτA n).hasIntegrableSup
      (hZ.isStronglyProgressive_of_rightContinuous (hτA n).1.isRightContinuous) ?_).integrable
      (fun t ↦ ((hZ t).mono (𝓕.le t)).aestronglyMeasurable) t
    rw [stopIndicator_bot, hA_bot]
    simp
  have hCτ_int (t : ι) : Integrable (stoppedProcess C (τ n) t) P := by
    obtain ⟨k, hk⟩ := hk t
    refine ⟨?_, ?_⟩
    · rw [stoppedProcess_eq_stopIndicator_of_bot_eq_zero hC_bot]
      exact ((stronglyAdapted_stopIndicator hC_pred.stronglyAdapted hC_fv.isRightContinuous
        (hτ_st n) t).mono (𝓕.le t)).aestronglyMeasurable
    set S' := (Ioc ⊥ t ×ˢ univ) ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ n p.2} with hS'_def
    have hS' : MeasurableSet[𝓕.predictable] S' :=
      (measurableSet_predictable_Ioc_prod ⊥ t MeasurableSet.univ).inter
        (hτ_st n).measurableSet_predictable_setOf_le
    have hS'R : S' ⊆ R k := fun p hp ↦
      ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hk.2⟩, trivial⟩, hp.2.trans (hτ_mono p.2 hk.1)⟩
    have h_le (ω : Ω) : ‖stoppedProcess C (τ n) t ω‖ₑ
        ≤ kernelOfRightContAdaptedMono hW_ad hW_rc hW_mono ω ((fun x ↦ (x, ω)) ⁻¹' S') := by
      have h_sec : (fun x ↦ (x, ω)) ⁻¹' S' = Ioc ⊥ t ∩ {u | (u : WithTop ι) ≤ τ n ω} := by
        ext u
        simp [S']
      rw [hC_def, stoppedProcess_stieltjesIntegralProcess_eq_setIntegral hW_ad hW_rc hW_mono, h_sec]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      calc ∫⁻ u in Ioc ⊥ t ∩ {u | (u : WithTop ι) ≤ τ n ω}, ‖g (u, ω)‖ₑ
            ∂(kernelOfRightContAdaptedMono hW_ad hW_rc hW_mono ω)
          ≤ ∫⁻ u in Ioc ⊥ t ∩ {u | (u : WithTop ι) ≤ τ n ω}, 1
            ∂(kernelOfRightContAdaptedMono hW_ad hW_rc hW_mono ω) :=
            lintegral_mono fun u ↦ by simpa [← ofReal_norm] using hg_le (u, ω)
        _ = _ := setLIntegral_one _
    calc ∫⁻ ω, ‖stoppedProcess C (τ n) t ω‖ₑ ∂P
        ≤ ∫⁻ ω, kernelOfRightContAdaptedMono hW_ad hW_rc hW_mono ω ((fun x ↦ (x, ω)) ⁻¹' S') ∂P :=
          lintegral_mono h_le
      _ = μW S' := (doleansMeasureOfMono_apply hW_ad hW_rc hW_mono (hle _ hS')).symm
      _ = μV S' := (hμ_eq S' hS').symm
      _ ≤ μV (R k) := measure_mono hS'R
      _ < ∞ := (hfin k).lt_top
  have hX_int (u : ι) : Integrable (stoppedProcess (A - C) (τ n) u) P := (hAτ_int u).sub (hCτ_int u)
  have hX : StronglyAdapted 𝓕 (stoppedProcess (A - C) (τ n)) := by
    rw [stoppedProcess_eq_stopIndicator_of_bot_eq_zero hAC_bot]
    exact stronglyAdapted_stopIndicator (hA.sub hC_pred.stronglyAdapted)
      (hA_fv.sub hC_fv).isRightContinuous (hτ_st n)
  refine ⟨⟨hX, fun s t hst ↦ ?_⟩, fun ω ↦ ?_⟩
  swap
  · rw [stoppedProcess_eq_stopIndicator_of_bot_eq_zero hAC_bot]
    exact isCadlag_stopIndicator (hA_fv.sub hC_fv).isCadlag (hτ_st n) ω
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hX_int t)
    (fun G _ _ ↦ (hX_int s).integrableOn) (fun G hG _ ↦ ?_)
    (hX s).aestronglyMeasurable).symm
  -- the increments of `A^τ` and `C^τ` have the same integrals on `G`
  have hG' : MeasurableSet G := 𝓕.le s _ hG
  have key : ∫ ω in G, (stoppedProcess A (τ n) t ω - stoppedProcess A (τ n) s ω) ∂P
      = ∫ ω in G, (stoppedProcess C (τ n) t ω - stoppedProcess C (τ n) s ω) ∂P := by
    obtain ⟨k, hk⟩ := hk t
    set S := (Ioc s t ×ˢ G) ∩ {p : ι × Ω | (p.1 : WithTop ι) ≤ τ n p.2} with hS_def
    have hS : MeasurableSet[𝓕.predictable] S := (measurableSet_predictable_Ioc_prod s t hG).inter
      (hτ_st n).measurableSet_predictable_setOf_le
    rw [hA_fv.setIntegral_stoppedProcess_sub (τ n) hst hk.2 hG', ← hg k S hS (hSR hk G), hC_def,
      setIntegral_stoppedProcess_stieltjesIntegralProcess_sub hW_ad hW_rc hW_mono
        (hg_meas.mono hle) hg_le (hτ_st n).measurable' hst hG', setIntegral_trim hle hg_meas hS,
      h_trim, ← setIntegral_trim hle hg_meas hS]
    rw [← hμ_eq S hS]
    exact ne_top_of_le_ne_top (hfin k) (measure_mono (hSR hk G))
  have h_sub : ∫ ω in G, stoppedProcess (A - C) (τ n) t ω ∂P
      - ∫ ω in G, stoppedProcess (A - C) (τ n) s ω ∂P = 0 := by
    rw [← integral_sub (hX_int t).integrableOn (hX_int s).integrableOn]
    have h_eq (ω : Ω) : stoppedProcess (A - C) (τ n) t ω - stoppedProcess (A - C) (τ n) s ω
        = (stoppedProcess A (τ n) t ω - stoppedProcess A (τ n) s ω)
          - (stoppedProcess C (τ n) t ω - stoppedProcess C (τ n) s ω) := by
      simp only [stoppedProcess, Pi.sub_apply]
      abel
    simp_rw [h_eq]
    have hIA : IntegrableOn (fun ω ↦ stoppedProcess A (τ n) t ω - stoppedProcess A (τ n) s ω) G P :=
      ((hAτ_int t).sub (hAτ_int s)).integrableOn
    have hIC : IntegrableOn (fun ω ↦ stoppedProcess C (τ n) t ω - stoppedProcess C (τ n) s ω) G P :=
      ((hCτ_int t).sub (hCτ_int s)).integrableOn
    rw [integral_sub hIA hIC, key, sub_self]
  exact (sub_eq_zero.1 h_sub).symm

end Existence

section IsCompensator

variable {ι Ω F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A B C D : ι → Ω → F}

/-- A scalar multiple of a compensator is a compensator of the scalar multiple. -/
lemma IsCompensator.const_smul [CompleteSpace F] (hC : IsCompensator A C 𝓕 P) (c : ℝ) :
    IsCompensator (c • A) (c • C) 𝓕 P where
  isStronglyPredictable := hC.isStronglyPredictable.const_smul c
  hasFiniteVariation := hC.hasFiniteVariation.smul c
  hasLocallyIntegrableVariation := hC.hasLocallyIntegrableVariation.const_smul c
  bot_eq_zero := by simp [hC.bot_eq_zero]
  isLocalMartingale_sub := by
    rw [← smul_sub]
    exact hC.isLocalMartingale_sub.const_smul c

/-- The negation of a compensator is a compensator of the negation. -/
lemma IsCompensator.neg [CompleteSpace F] (hC : IsCompensator A C 𝓕 P) :
    IsCompensator (-A) (-C) 𝓕 P := by
  simpa using hC.const_smul (-1)

/-- The image of a compensator by a continuous linear map is a compensator of the image. -/
lemma IsCompensator.continuousLinearMap_comp [CompleteSpace F] [CompleteSpace G]
    (hC : IsCompensator A C 𝓕 P) (L : F →L[ℝ] G) :
    IsCompensator (fun t ω ↦ L (A t ω)) (fun t ω ↦ L (C t ω)) 𝓕 P where
  isStronglyPredictable := L.continuous.comp_stronglyMeasurable hC.isStronglyPredictable
  hasFiniteVariation :=
    ⟨fun ω ↦ (hC.hasFiniteVariation.isRightContinuous ω).continuous_comp L.continuous,
      fun ω ↦ L.lipschitzWith.comp_locallyBoundedVariationOn
        (hC.hasFiniteVariation.locallyBoundedVariationOn ω)⟩
  hasLocallyIntegrableVariation := hC.hasLocallyIntegrableVariation.continuousLinearMap_comp L
  bot_eq_zero := by
    ext ω
    simp [hC.bot_eq_zero]
  isLocalMartingale_sub := by
    have h := hC.isLocalMartingale_sub.continuousLinearMap_comp L
    convert h using 1
    ext t ω
    simp

variable [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]

section Algebra

variable [IsFiniteMeasure P] [Approximable 𝓕 P] [CompleteSpace F]

/-- The sum of compensators is a compensator of the sum. -/
lemma IsCompensator.add (hC : IsCompensator A C 𝓕 P) (hD : IsCompensator B D 𝓕 P) :
    IsCompensator (A + B) (C + D) 𝓕 P where
  isStronglyPredictable := hC.isStronglyPredictable.add hD.isStronglyPredictable
  hasFiniteVariation := hC.hasFiniteVariation.add hD.hasFiniteVariation
  hasLocallyIntegrableVariation := hC.hasLocallyIntegrableVariation.add
    hD.hasLocallyIntegrableVariation hC.isStronglyPredictable.stronglyAdapted
    hC.hasFiniteVariation.isRightContinuous
  bot_eq_zero := by simp [hC.bot_eq_zero, hD.bot_eq_zero]
  isLocalMartingale_sub := by
    have h_eq : A + B - (C + D) = (A - C) + (B - D) := by abel
    exact h_eq ▸ hC.isLocalMartingale_sub.add hD.isLocalMartingale_sub

/-- The difference of compensators is a compensator of the difference. -/
lemma IsCompensator.sub (hC : IsCompensator A C 𝓕 P) (hD : IsCompensator B D 𝓕 P) :
    IsCompensator (A - B) (C - D) 𝓕 P := by
  simpa [sub_eq_add_neg] using hC.add hD.neg

omit [Approximable 𝓕 P] [CompleteSpace F] in
/-- A predictable process with finite variation and locally integrable variation has the
compensator `A - A ⊥`. -/
lemma IsStronglyPredictable.isCompensator_sub_bot (hA : IsStronglyPredictable 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hA_int : HasLocallyIntegrableVariation A 𝓕 P) :
    IsCompensator A (A - fun _ ↦ A ⊥) 𝓕 P where
  isStronglyPredictable := hA.sub (isStronglyPredictable_const_bot (hA.stronglyAdapted ⊥))
  hasFiniteVariation := hA_fv.sub_bot
  hasLocallyIntegrableVariation := hA_int.sub (hasLocallyIntegrableVariation_const_fun _)
    hA.stronglyAdapted hA_fv.isRightContinuous
  bot_eq_zero := by simp
  isLocalMartingale_sub := by
    rw [sub_sub_cancel]
    exact isLocalMartingale_const_of_stronglyMeasurable (hA.stronglyAdapted ⊥)

end Algebra

section Existence

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]

/-- **Existence of the compensator** (Métivier 15.8): an adapted process with finite variation and
locally integrable variation, with values in a space with the Radon-Nikodym property, has a
compensator. -/
theorem HasLocallyIntegrableVariation.exists_isCompensator [HasRadonNikodymProp F]
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    ∃ C, IsCompensator A C 𝓕 P := by
  have := HasRadonNikodymProp.completeSpace F
  have hA₀ : StronglyAdapted 𝓕 (A - fun _ ↦ A ⊥) := hA.sub fun _ ↦ (hA ⊥).mono (𝓕.mono bot_le)
  obtain ⟨C, hC_pred, hC_fv, hC_int, hC_bot, hC_mart⟩ :=
    (hA_int.sub (hasLocallyIntegrableVariation_const_fun _) hA hA_fv.isRightContinuous
      ).exists_isLocalMartingale_sub_of_bot_eq_zero hA₀ hA_fv.sub_bot (by simp)
  refine ⟨C, hC_pred, hC_fv, hC_int, hC_bot, ?_⟩
  have h_eq : A - C = (A - (fun _ ↦ A ⊥) - C) + fun _ ↦ A ⊥ := by abel
  rw [h_eq]
  exact hC_mart.add (isLocalMartingale_const_of_stronglyMeasurable (hA ⊥))

end Existence

end IsCompensator

section Compensator

variable {ι Ω F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] [NormedAddCommGroup F] [NormedSpace ℝ F] [HasRadonNikodymProp F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {A B : ι → Ω → F}

/-- **Existence of the compensator** (Métivier 15.8): the process `compensator A 𝓕 P` is a
compensator of an adapted process `A` with finite variation and locally integrable variation, with
values in a space with the Radon-Nikodym property. -/
theorem HasLocallyIntegrableVariation.isCompensator_compensator
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    IsCompensator A (compensator A 𝓕 P) 𝓕 P :=
  isCompensator_compensator_of_exists (hA_int.exists_isCompensator hA hA_fv)

/-- For an adapted process `A` with finite variation and locally integrable variation, with values
in a space with the Radon-Nikodym property, `A - Aᵖ` is a local martingale. -/
theorem HasLocallyIntegrableVariation.isLocalMartingale_sub_compensator
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    IsLocalMartingale (A - compensator A 𝓕 P) 𝓕 P :=
  (hA_int.isCompensator_compensator hA hA_fv).isLocalMartingale_sub

section Linearity

variable (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
  (hA_fv : HasFiniteVariation A)
include hA_int hA hA_fv

/-- The compensator is additive, up to indistinguishability. -/
theorem compensator_add (hB_int : HasLocallyIntegrableVariation B 𝓕 P)
    (hB : StronglyAdapted 𝓕 B) (hB_fv : HasFiniteVariation B) :
    ∀ᵐ ω ∂P, ∀ t, compensator (A + B) 𝓕 P t ω
      = compensator A 𝓕 P t ω + compensator B 𝓕 P t ω := by
  have := HasRadonNikodymProp.completeSpace F
  exact ((hA_int.isCompensator_compensator hA hA_fv).add
    (hB_int.isCompensator_compensator hB hB_fv)).compensator_ae_eq

/-- The compensator commutes with scalar multiplication, up to indistinguishability. -/
theorem compensator_const_smul (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, compensator (c • A) 𝓕 P t ω = c • compensator A 𝓕 P t ω := by
  have := HasRadonNikodymProp.completeSpace F
  exact ((hA_int.isCompensator_compensator hA hA_fv).const_smul c).compensator_ae_eq

/-- The compensator commutes with negation, up to indistinguishability. -/
theorem compensator_neg :
    ∀ᵐ ω ∂P, ∀ t, compensator (-A) 𝓕 P t ω = -compensator A 𝓕 P t ω := by
  have := HasRadonNikodymProp.completeSpace F
  exact (hA_int.isCompensator_compensator hA hA_fv).neg.compensator_ae_eq

/-- The compensator is additive, up to indistinguishability. -/
theorem compensator_sub (hB_int : HasLocallyIntegrableVariation B 𝓕 P)
    (hB : StronglyAdapted 𝓕 B) (hB_fv : HasFiniteVariation B) :
    ∀ᵐ ω ∂P, ∀ t, compensator (A - B) 𝓕 P t ω
      = compensator A 𝓕 P t ω - compensator B 𝓕 P t ω := by
  have := HasRadonNikodymProp.completeSpace F
  exact ((hA_int.isCompensator_compensator hA hA_fv).sub
    (hB_int.isCompensator_compensator hB hB_fv)).compensator_ae_eq

/-- The compensator commutes with continuous linear maps, up to indistinguishability. -/
theorem compensator_continuousLinearMap_comp [HasRadonNikodymProp G] (L : F →L[ℝ] G) :
    ∀ᵐ ω ∂P, ∀ t, compensator (fun t ω ↦ L (A t ω)) 𝓕 P t ω
      = L (compensator A 𝓕 P t ω) := by
  have := HasRadonNikodymProp.completeSpace F
  have := HasRadonNikodymProp.completeSpace G
  exact ((hA_int.isCompensator_compensator hA hA_fv).continuousLinearMap_comp
    L).compensator_ae_eq

end Linearity

end Compensator

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HasRadonNikodymProp F]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℕ → Ω → F}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    IsCompensator A (compensator A 𝓕 P) 𝓕 P :=
  hA_int.isCompensator_compensator hA hA_fv

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℝ≥0 → Ω → F}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    IsLocalMartingale (A - compensator A 𝓕 P) 𝓕 P :=
  hA_int.isLocalMartingale_sub_compensator hA hA_fv

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A : ℕ → Ω → ℝ}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) :
    IsLocalMartingale (A - compensator A 𝓕 P) 𝓕 P ∧
      IsStronglyPredictable 𝓕 (compensator A 𝓕 P) :=
  ⟨hA_int.isLocalMartingale_sub_compensator hA hA_fv, isStronglyPredictable_compensator⟩

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {A B : ℝ≥0 → Ω → F}
    (hA_int : HasLocallyIntegrableVariation A 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hB_int : HasLocallyIntegrableVariation B 𝓕 P)
    (hB : StronglyAdapted 𝓕 B) (hB_fv : HasFiniteVariation B) :
    ∀ᵐ ω ∂P, ∀ t, compensator (A + B) 𝓕 P t ω
      = compensator A 𝓕 P t ω + compensator B 𝓕 P t ω :=
  compensator_add hA_int hA hA_fv hB_int hB hB_fv

end Examples
