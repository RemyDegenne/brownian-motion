/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.L2M
public import BrownianMotion.StochasticIntegral.SimpleProcess
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! # Density of simple processes in `L²` spaces of predictable processes

For a finite measure `ν` on `ι × Ω`, the simple processes are dense in the space
`L2Predictable E 𝓕 ν` of predictable processes which are square integrable with respect to `ν`.
This is the density result used to extend the elementary stochastic integral to the space
`L2M E M P 𝓕` of integrands of a square-integrable martingale `M`.

## Main definitions

* `ProbabilityTheory.SimpleProcess.toL2Predictable ν`: the linear map sending a simple process to
  its class in `L2Predictable E 𝓕 ν`.

## Main statements

* `MeasureTheory.Filtration.generateFrom_predictableRectangles`: the predictable rectangles
  generate the predictable σ-algebra.
* `ProbabilityTheory.SimpleProcess.exists_eq_indicator_of_mem_supClosure`: the indicator of a
  finite union of predictable rectangles is a simple process.
* `ProbabilityTheory.SimpleProcess.denseRange_toL2Predictable`: the simple processes are dense in
  `L2Predictable E 𝓕 ν`.

## Implementation notes

The proof only uses the strong measurability of the approximated process: we approximate indicator
functions of predictable sets by indicators of finite unions of predictable rectangles, which form a
ring of sets generating the predictable σ-algebra, and then use `MemLp.induction_dense`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §20.
-/

@[expose] public section

open MeasureTheory Filter Function
open scoped ENNReal

section Generate

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}

/-- The predictable rectangles generate the predictable σ-algebra. We require the time domain to
have a countably generated `atTop` filter, so that each `(t, ∞) × A` is a countable union of
predictable rectangles. -/
lemma MeasureTheory.Filtration.generateFrom_predictableRectangles
    [(atTop : Filter ι).IsCountablyGenerated] (𝓕 : Filtration ι mΩ) :
    MeasurableSpace.generateFrom 𝓕.predictableRectangles = 𝓕.predictable := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ (⟨A, hA, rfl⟩ | ⟨i, j, -, A, hA, rfl⟩)
    · exact measurableSet_predictable_singleton_bot_prod hA
    · exact measurableSet_predictable_Ioc_prod i j hA
  · refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun t A hA ↦ ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        (𝓕.singletonBot_prod_mem_predictableRectangles hA)
    · obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
      have h_eq : Set.Ioi t ×ˢ A = ⋃ n, Set.Ioc t (u n) ×ˢ A := by
        rw [← Set.iUnion_prod_const]
        congr 1
        ext s
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc, exists_and_left, iff_self_and]
        exact fun _ ↦ (hu.eventually_ge_atTop s).exists
      rw [h_eq]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
        (𝓕.Ioc_prod_mem_predictableRectangles t (u n) hA)

end Generate

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓕 : Filtration ι mΩ}

namespace SimpleProcess

/-- The indicator function of a predictable rectangle is a simple process. -/
lemma exists_eq_indicator_of_mem_predictableRectangles {R : Set (ι × Ω)}
    (hR : R ∈ 𝓕.predictableRectangles) (c : E) :
    ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = R.indicator fun _ ↦ c := by
  rcases hR with ⟨A, hA, rfl⟩ | ⟨i, j, -, A, hA, rfl⟩
  · refine ⟨(ElementaryPredictableSet.singletonBotProd hA).indicator c, ?_⟩
    rw [ElementaryPredictableSet.coe_indicator, uncurry_curry,
      ElementaryPredictableSet.coe_singletonBotProd]
  · refine ⟨(ElementaryPredictableSet.IocProd i j hA).indicator c, ?_⟩
    rw [ElementaryPredictableSet.coe_indicator, uncurry_curry,
      ElementaryPredictableSet.coe_IocProd]

/-- The indicator function of a finite disjoint union of predictable rectangles is a simple
process. -/
lemma exists_eq_indicator_sUnion {S : Finset (Set (ι × Ω))} (hS : ↑S ⊆ 𝓕.predictableRectangles)
    (hS_disj : (S : Set (Set (ι × Ω))).PairwiseDisjoint id) (c : E) :
    ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = (⋃₀ (S : Set (Set (ι × Ω)))).indicator fun _ ↦ c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by rw [coe_zero]; simp; rfl⟩
  | insert R S hRS ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hS
    rw [Finset.coe_insert] at hS_disj
    obtain ⟨W₁, hW₁⟩ := exists_eq_indicator_of_mem_predictableRectangles hS.1 c
    obtain ⟨W₂, hW₂⟩ := ih hS.2 (hS_disj.subset (Set.subset_insert _ _))
    refine ⟨W₁ + W₂, ?_⟩
    have h_disj : Disjoint R (⋃₀ (S : Set (Set (ι × Ω)))) := by
      rw [Set.disjoint_sUnion_right]
      intro R' hR'
      exact hS_disj (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hR')
        (ne_of_mem_of_not_mem hR' hRS).symm
    rw [Finset.coe_insert, Set.sUnion_insert, Set.indicator_union_of_disjoint h_disj, coe_add,
      ← hW₁, ← hW₂]
    rfl

/-- The indicator function of a finite union of predictable rectangles is a simple process. -/
lemma exists_eq_indicator_of_mem_supClosure {t : Set (ι × Ω)}
    (ht : t ∈ supClosure 𝓕.predictableRectangles) (c : E) :
    ∃ W : SimpleProcess E 𝓕, uncurry ⇑W = t.indicator fun _ ↦ c := by
  obtain ⟨Q, hQ⟩ := (𝓕.isSetSemiring_predictableRectangles).mem_supClosure_iff.1 ht
  obtain ⟨W, hW⟩ := exists_eq_indicator_sUnion hQ
    (fun _ hR _ hR' h ↦ Q.disjoint hR hR' h) c
  refine ⟨W, ?_⟩
  rw [hW, ← Finset.sup_id_set_eq_sUnion, Q.sup_parts]

variable [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {ν : Measure (ι × Ω)}

/-- A simple process is square integrable with respect to any finite measure. -/
lemma memLp_two (V : SimpleProcess E 𝓕) (ν : Measure (ι × Ω)) [IsFiniteMeasure ν] :
    MemLp (uncurry ⇑V) 2 ν := by
  obtain ⟨C, hC⟩ := V.coe_bounded
  exact MemLp.of_bound ((V.isStronglyPredictable.mono 𝓕.predictable_le_prod).aestronglyMeasurable)
    C (ae_of_all _ fun p ↦ hC p.1 p.2)

variable (E 𝓕 ν) in
/-- The linear map sending a simple process to its class in `L2Predictable E 𝓕 ν`, for a finite
measure `ν`. -/
noncomputable def toL2Predictable [IsFiniteMeasure ν] :
    SimpleProcess E 𝓕 →ₗ[ℝ] L2Predictable E 𝓕 ν where
  toFun V := V.isStronglyPredictable.toL2Predictable (V.memLp_two ν)
  map_add' V W := by
    simp only [IsStronglyPredictable.toL2Predictable]
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun p ↦ by simp [uncurry])
  map_smul' c V := by
    simp only [IsStronglyPredictable.toL2Predictable, RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun p ↦ by simp [uncurry])

lemma coeFn_toL2Predictable [IsFiniteMeasure ν] (V : SimpleProcess E 𝓕) :
    toL2Predictable E 𝓕 ν V =ᵐ[ν.trim 𝓕.predictable_le_prod] uncurry ⇑V :=
  V.isStronglyPredictable.coeFn_toL2Predictable (V.memLp_two ν)

/-- **Density of simple processes**: for a finite measure `ν` on `ι × Ω`, the simple processes
are dense in the space `L2Predictable E 𝓕 ν` of predictable processes which are square integrable
with respect to `ν`. -/
theorem denseRange_toL2Predictable [IsFiniteMeasure ν] [(atTop : Filter ι).IsCountablyGenerated] :
    DenseRange (toL2Predictable E 𝓕 ν) := by
  let μ : Measure[𝓕.predictable] (ι × Ω) := ν.trim 𝓕.predictable_le_prod
  -- the predictable rectangles cover `ι × Ω`, up to a countable union
  have h_cover : ∃ D : Set (Set (ι × Ω)), D.Countable ∧ D ⊆ 𝓕.predictableRectangles ∧
      μ (⋃₀ D)ᶜ = 0 := by
    obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    refine ⟨insert ({⊥} ×ˢ Set.univ) (Set.range fun n ↦ Set.Ioc ⊥ (u n) ×ˢ Set.univ),
      (Set.countable_range _).insert _, ?_, ?_⟩
    · rw [Set.insert_subset_iff, Set.range_subset_iff]
      exact ⟨𝓕.singletonBot_prod_mem_predictableRectangles MeasurableSet.univ,
        fun n ↦ 𝓕.Ioc_prod_mem_predictableRectangles _ _ MeasurableSet.univ⟩
    · convert measure_empty (μ := μ)
      rw [Set.compl_empty_iff, Set.eq_univ_iff_forall]
      rintro ⟨s, ω⟩
      simp only [Set.sUnion_insert, Set.sUnion_range, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_Ioc]
      rcases eq_or_ne s ⊥ with rfl | hs
      · exact Or.inl rfl
      · obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop s).exists
        exact Or.inr ⟨n, bot_lt_iff_ne_bot.2 hs, hn⟩
  -- indicators of predictable sets are approximated by simple processes
  have h_ind (c : E) ⦃s : Set (ι × Ω)⦄ (hs : MeasurableSet[𝓕.predictable] s) (_ : μ s < ∞)
      {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ g : ι × Ω → E,
        eLpNorm (g - s.indicator fun _ ↦ c) 2 μ ≤ ε ∧ ∃ W : SimpleProcess E 𝓕, g = uncurry ⇑W := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, by simp, 0, by rw [coe_zero]; rfl⟩
    have hc' : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.2 hc
    -- approximate `s` by a finite union of predictable rectangles `t`
    obtain ⟨t, ht, hts⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
      (mα := 𝓕.predictable) (μ := μ) 𝓕.isSetSemiring_predictableRectangles h_cover
      (𝓕.generateFrom_predictableRectangles).symm hs
      (ε := (ε / ‖c‖ₑ) ^ 2) (ENNReal.pow_pos (ENNReal.div_pos hε eNorm_ne_top) 2)
    obtain ⟨W, hW⟩ := exists_eq_indicator_of_mem_supClosure ht c
    have ht_meas : MeasurableSet[𝓕.predictable] t := by
      rw [← 𝓕.generateFrom_predictableRectangles]
      exact measurableSet_generateFrom_of_mem_supClosure ht
    refine ⟨uncurry ⇑W, ?_, W, rfl⟩
    have h_norm (p : ι × Ω) : ‖(t.indicator (fun _ ↦ c) - s.indicator fun _ ↦ c) p‖
        = (symmDiff t s).indicator (fun _ ↦ ‖c‖) p := by
      by_cases hpt : p ∈ t <;> by_cases hps : p ∈ s <;> simp [hpt, hps, Set.mem_symmDiff]
    rw [hW]
    refine (eLpNorm_mono_real (((stronglyMeasurable_const.indicator ht_meas).sub
      (stronglyMeasurable_const.indicator hs)).aestronglyMeasurable) fun p ↦ (h_norm p).le).trans
      ?_
    rw [eLpNorm_indicator_const (ht_meas.symmDiff hs).nullMeasurableSet two_ne_zero
      ENNReal.ofNat_ne_top, eNorm_norm]
    have h_le : μ (symmDiff t s) ^ (1 / (2 : ℝ≥0∞).toReal) ≤ ε / ‖c‖ₑ := by
      calc μ (symmDiff t s) ^ (1 / (2 : ℝ≥0∞).toReal)
          ≤ ((ε / ‖c‖ₑ) ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) :=
            ENNReal.rpow_le_rpow hts.le (by positivity)
        _ = ε / ‖c‖ₑ := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
    exact (mul_le_mul_right h_le _).trans ENNReal.mul_div_le
  -- conclusion, by `MemLp.induction_dense`
  rw [Metric.denseRange_iff]
  intro f r hr
  obtain ⟨g, hfg, W, rfl⟩ : ∃ g : ι × Ω → E, eLpNorm (⇑f - g) 2 μ ≤ ENNReal.ofReal (r / 2) ∧
      ∃ W : SimpleProcess E 𝓕, g = uncurry ⇑W := by
    let _ : MeasurableSpace (ι × Ω) := 𝓕.predictable
    exact (Lp.memLp f).induction_dense (μ := μ) ENNReal.ofNat_ne_top
      (fun g ↦ ∃ W : SimpleProcess E 𝓕, g = uncurry ⇑W) h_ind
      (fun _ _ ⟨V, hV⟩ ⟨W, hW⟩ ↦ ⟨V + W, by rw [hV, hW, coe_add]; rfl⟩)
      (ENNReal.ofReal_pos.2 (half_pos hr)).ne'
  refine ⟨W, ?_⟩
  have h_ae : ⇑f - ⇑(toL2Predictable E 𝓕 ν W) =ᵐ[μ] ⇑f - uncurry ⇑W :=
    (coeFn_toL2Predictable W).mono fun p hp ↦ by simp only [Pi.sub_apply, hp]
  rw [Lp.dist_def, eLpNorm_congr_ae h_ae]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hfg).trans_lt (by linarith)

end SimpleProcess

section Examples

/-! The density of simple processes holds in discrete and continuous time. -/

open scoped NNReal

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

example {𝓕 : Filtration ℕ mΩ} {ν : Measure (ℕ × Ω)} [IsFiniteMeasure ν] :
    DenseRange (SimpleProcess.toL2Predictable E 𝓕 ν) :=
  SimpleProcess.denseRange_toL2Predictable

example {𝓕 : Filtration ℝ≥0 mΩ} {ν : Measure (ℝ≥0 × Ω)} [IsFiniteMeasure ν] :
    DenseRange (SimpleProcess.toL2Predictable E 𝓕 ν) :=
  SimpleProcess.denseRange_toL2Predictable

end Examples

end ProbabilityTheory
