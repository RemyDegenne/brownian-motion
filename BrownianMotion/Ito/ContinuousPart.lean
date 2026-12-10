/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.FunctionSemimartingale
public import BrownianMotion.GeneralTheory.JumpTimes
public import BrownianMotion.MartingaleStructure.LocalQuadVariation

/-!
# The continuous martingale part of a semimartingale

Let `X` be a semimartingale with values in a Hilbert space. Its covariation with an adapted process
`A` of finite variation is the sum of the products of the jumps, `[X, A]_t = ∑_{s ≤ t} ⟪ΔX_s, ΔA_s⟫`
(Métivier, 26.5 and 25.7). The pathwise statement behind it: for a càdlàg function `f` and a
right-continuous function `g` of locally bounded variation, the sums
`∑_{d} B (f d - f d⁻, g d - g d⁻)` along the partitions `partitionIic n t` converge to
`∑_{s ≤ t} B (Δf s, Δg s)`.

## Main statements

* `IsCadlag.tendsto_sum_partitionIic_apply_sub`: the pathwise convergence of the sums.
* `IsSemimartingale.ae_semimartCovariation_eq_tsum`: `[X, A]_t = ∑_{s ≤ t} ⟪ΔX_s, ΔA_s⟫` almost
  surely, for an adapted process `A` of finite variation.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.7, 25.2, 26.5.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

section Variation

variable {ι F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [CompleteSpace F] {g : ι → F}

/-- The sum of the norms of the increments of a right-continuous function `g` of locally bounded
variation over the cells of a finite set of times in `Iic t` is at most the variation of `g` on
`Iic t`. -/
lemma sum_enorm_sub_leftStep_le_eVariationOn (hg : LocallyBoundedVariationOn g Set.univ)
    (hg_rc : IsRightContinuous g) {t : ι} {D : Finset ι} (hD : ∀ d ∈ D, d ≤ t) :
    ∑ d ∈ D, ‖g d - g (leftStep D d)‖ₑ ≤ eVariationOn g (Set.Iic t) := by
  set μ := stieltjesMeasureIic g t
  have h_term (d : ι) (hd : d ∈ D) : g d - g (leftStep D d) = μ (Set.Ioc (leftStep D d) d) := by
    rw [stieltjesMeasureIic_Ioc hg hg_rc (leftStep_le_self D d), min_eq_left (hD d hd),
      min_eq_left ((leftStep_le_self D d).trans (hD d hd))]
  calc ∑ d ∈ D, ‖g d - g (leftStep D d)‖ₑ
      = ∑ d ∈ D, ‖μ (Set.Ioc (leftStep D d) d)‖ₑ :=
        Finset.sum_congr rfl fun d hd ↦ by rw [h_term d hd]
    _ ≤ ∑ d ∈ D, μ.variation (Set.Ioc (leftStep D d) d) :=
        Finset.sum_le_sum fun d _ ↦ VectorMeasure.eNorm_measure_le_variation μ _
    _ ≤ μ.variation Set.univ :=
        sum_measure_le_measure_univ (fun _ _ ↦ measurableSet_Ioc.nullMeasurableSet)
          fun d hd d' hd' hne ↦ (pairwise_disjoint_Ioc_leftStep D hd hd' hne).aedisjoint
    _ = eVariationOn g (Set.Iic t) := variation_stieltjesMeasureIic_univ hg hg_rc

/-- The sum of the norms of the jumps of a right-continuous function `g` of locally bounded
variation on `Iic t` is at most the variation of `g` on `Iic t`. -/
lemma tsum_enorm_jump_le_eVariationOn (hg : LocallyBoundedVariationOn g Set.univ)
    (hg_rc : IsRightContinuous g) (t : ι) :
    ∑' s : Set.Iic t, ‖Δ g s‖ₑ ≤ eVariationOn g (Set.Iic t) := by
  set μ := stieltjesMeasureIic g t
  calc ∑' s : Set.Iic t, ‖Δ g s‖ₑ = ∑' s : Set.Iic t, ‖μ {(s : ι)}‖ₑ :=
        tsum_congr fun s ↦ by rw [stieltjesMeasureIic_singleton hg hg_rc s.property]
    _ ≤ ∑' s : Set.Iic t, μ.variation {(s : ι)} :=
        tsum_le_tsum fun s ↦ VectorMeasure.eNorm_measure_le_variation μ _
    _ ≤ μ.variation (⋃ s : Set.Iic t, {(s : ι)}) :=
        tsum_meas_le_meas_iUnion_of_disjoint _ (fun _ ↦ measurableSet_singleton _)
          fun s s' hne ↦ Set.disjoint_singleton.2 (Subtype.coe_injective.ne hne)
    _ ≤ μ.variation Set.univ := measure_mono (Set.subset_univ _)
    _ = eVariationOn g (Set.Iic t) := variation_stieltjesMeasureIic_univ hg hg_rc

/-- The sum of the norms of the jumps of a right-continuous function `g` of locally bounded
variation on `Ioc a b` is at most the variation of `g` on `Icc a b`. -/
lemma tsum_enorm_jump_Ioc_le_eVariationOn (hg : LocallyBoundedVariationOn g Set.univ)
    (hg_rc : IsRightContinuous g) {a b : ι} (hab : a ≤ b) :
    ∑' s : Set.Ioc a b, ‖Δ g s‖ₑ ≤ eVariationOn g (Set.Icc a b) := by
  set μ := stieltjesMeasureIic g b
  calc ∑' s : Set.Ioc a b, ‖Δ g s‖ₑ = ∑' s : Set.Ioc a b, ‖μ {(s : ι)}‖ₑ :=
        tsum_congr fun s ↦ by rw [stieltjesMeasureIic_singleton hg hg_rc s.property.2]
    _ ≤ ∑' s : Set.Ioc a b, μ.variation {(s : ι)} :=
        tsum_le_tsum fun s ↦ VectorMeasure.eNorm_measure_le_variation μ _
    _ ≤ μ.variation (⋃ s : Set.Ioc a b, {(s : ι)}) :=
        tsum_meas_le_meas_iUnion_of_disjoint _ (fun _ ↦ measurableSet_singleton _)
          fun s s' hne ↦ Set.disjoint_singleton.2 (Subtype.coe_injective.ne hne)
    _ ≤ μ.variation (Set.Ioc a b) := measure_mono fun u hu ↦ by
        obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hu
        rw [Set.mem_singleton_iff.1 hs]
        exact s.property
    _ = eVariationOn g (Set.Icc a b) := by
        rw [variation_stieltjesMeasureIic_Ioc hg hg_rc hab, min_eq_left hab, min_self]

omit [CompleteSpace F] in
/-- The jumps of a right-continuous monotone function `h` on `Ioc a b` sum to at most
`h b - h a`. -/
lemma tsum_jump_Ioc_le_of_monotone {h : ι → ℝ} (hh : Monotone h) (hh_rc : IsRightContinuous h)
    {a b : ι} (hab : a ≤ b) :
    Summable (fun s : Set.Ioc a b ↦ Δ h s) ∧ ∑' s : Set.Ioc a b, Δ h s ≤ h b - h a := by
  have hbv : LocallyBoundedVariationOn h Set.univ := (hh.monotoneOn _).locallyBoundedVariationOn
  have h_le := tsum_enorm_jump_Ioc_le_eVariationOn hbv hh_rc hab
  rw [← Set.univ_inter (Set.Icc a b),
    (hh.monotoneOn _).eVariationOn_eq (Set.mem_univ a) (Set.mem_univ b)] at h_le
  have h_ne : ∑' s : Set.Ioc a b, ‖Δ h s‖ₑ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_le
  have h_sum : Summable fun s : Set.Ioc a b ↦ Δ h s := by
    have := ENNReal.summable_toReal h_ne
    simp only [toReal_eNorm, Real.norm_eq_abs] at this
    exact this.congr fun s ↦ abs_of_nonneg (jump_nonneg_of_monotone hh)
  refine ⟨h_sum, ?_⟩
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
  rw [ENNReal.tsum_toReal_eq fun _ ↦ eNorm_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hh hab))] at h'
  simpa only [toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg (jump_nonneg_of_monotone hh)]
    using h'

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f : ι → E}

/-- **Pathwise covariation with a function of finite variation**: for a càdlàg function `f`, a
càdlàg function `g` of locally bounded variation and a continuous bilinear map `B`, the sums
`∑_{d} B (f d - f d⁻, g d - g d⁻)` along the partitions `partitionIic n t` converge to
`∑_{s ≤ t} B (Δf s, Δg s)`. -/
theorem _root_.IsCadlag.tendsto_sum_partitionIic_apply_sub (hf : IsCadlag f) (hg : IsCadlag g)
    (hg_bv : LocallyBoundedVariationOn g Set.univ) (B : E →L[ℝ] F →L[ℝ] G) (t : ι) :
    Tendsto (fun n ↦ ∑ d ∈ partitionIic n t, B (f d - f (leftStep (partitionIic n t) d))
        (g d - g (leftStep (partitionIic n t) d))) atTop
      (𝓝 (∑' s : Set.Iic t, B (Δ f s) (Δ g s))) := by
  classical
  have hg_rc := hg.isRightContinuous
  -- bounds on `f` and on the variation of `g`
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (Set.Icc_bot (a := t) ▸ isCompact_Icc)).exists_norm_le
  have hC' : ∀ s ≤ t, ‖f s‖ ≤ C := fun s hs ↦ hC _ ⟨s, hs, rfl⟩
  have hjf (s : ι) (hs : s ≤ t) : ‖Δ f s‖ ≤ 2 * C := by
    have h1 := hf.norm_sub_jump_le hC' hs
    have h2 := hC' s hs
    calc ‖Δ f s‖ = ‖f s - (f s - Δ f s)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f s‖ + ‖f s - Δ f s‖ := norm_sub_le _ _
      _ ≤ 2 * C := by linarith
  have hV_ne : eVariationOn g (Set.Iic t) ≠ ∞ := by
    have := hg_bv ⊥ t (Set.mem_univ _) (Set.mem_univ _)
    rwa [Set.univ_inter, Set.Icc_bot] at this
  set V := (eVariationOn g (Set.Iic t)).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  -- the jumps of `g` are summable
  have hjg : Summable fun s : Set.Iic t ↦ ‖Δ g s‖ := by
    have := (tsum_enorm_jump_le_eVariationOn hg_bv hg_rc t).trans_lt hV_ne.lt_top
    simpa [toReal_eNorm] using ENNReal.summable_toReal this.ne
  have h_sum : Summable fun s : Set.Iic t ↦ B (Δ f s) (Δ g s) := by
    refine Summable.of_norm_bounded (hjg.mul_left (‖B‖ * (2 * C))) fun s ↦ ?_
    calc ‖B (Δ f s) (Δ g s)‖ ≤ ‖B‖ * ‖Δ f s‖ * ‖Δ g s‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (2 * C) * ‖Δ g s‖ := by gcongr; exact hjf s s.property
  -- the sums of the increments of `g` are bounded by the variation
  have hP_var (n : ℕ) : ∑ d ∈ partitionIic n t, ‖g d - g (leftStep (partitionIic n t) d)‖ ≤ V := by
    have h := sum_enorm_sub_leftStep_le_eVariationOn hg_bv hg_rc (D := partitionIic n t)
      fun d hd ↦ le_of_mem_partitionIic hd
    have h' := ENNReal.toReal_mono hV_ne h
    rwa [ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top] at h'
  -- the main estimate
  set J := ∑' s : Set.Iic t, B (Δ f s) (Δ g s)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / 3
  have hη : 0 < η := by positivity
  set δ := η / (‖B‖ * V + 1)
  have hδ : 0 < δ := by positivity
  have hδ3 : 0 < δ / 3 := by positivity
  have hBδV : ‖B‖ * δ * V < η := by
    have h1 : ‖B‖ * δ * V = η * (‖B‖ * V / (‖B‖ * V + 1)) := by
      simp only [δ]
      field_simp
    rw [h1]
    have h2 : ‖B‖ * V / (‖B‖ * V + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc η * (‖B‖ * V / (‖B‖ * V + 1)) < η * 1 := by gcongr
      _ = η := mul_one η
  -- the large jumps of `f` are finitely many
  have h_big : {s : Set.Iic t | δ / 3 < ‖Δ f s‖}.Finite := by
    refine ((hf.finite_setOf_le_norm_jump_inter_Iic hδ3 t).preimage
      Subtype.val_injective.injOn).subset fun s (hs : δ / 3 < ‖Δ f s‖) ↦ ⟨hs.le, s.property⟩
  obtain ⟨T, hT_sub, hT_tail⟩ : ∃ T : Finset (Set.Iic t), h_big.toFinset ⊆ T ∧
      ‖∑ s ∈ T, B (Δ f s) (Δ g s) - J‖ < η := by
    have h_tendsto : Tendsto (fun T : Finset (Set.Iic t) ↦ ∑ s ∈ T, B (Δ f s) (Δ g s)) atTop
        (𝓝 J) := h_sum.hasSum
    obtain ⟨T, hT1, hT2⟩ := ((h_tendsto.eventually (Metric.ball_mem_nhds J hη)).and
      (eventually_ge_atTop h_big.toFinset)).exists
    exact ⟨T, hT2, by rwa [dist_eq_norm] at hT1⟩
  set S : Finset ι := T.map (Embedding.subtype _) with hS
  have hS_le (s : ι) (hs : s ∈ S) : s ≤ t := by
    obtain ⟨⟨s', hs'⟩, -, rfl⟩ := Finset.mem_map.1 hs
    exact hs'
  have hS_sum : ∑ s ∈ S, B (Δ f s) (Δ g s) = ∑ s ∈ T, B (Δ f s) (Δ g s) := by
    rw [hS, Finset.sum_map]
    rfl
  have hS_big (s : ι) (hs : s ≤ t) (hjump : δ / 3 < ‖Δ f s‖) : s ∈ (S : Set ι) := by
    refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨s, hs⟩, hT_sub ?_, rfl⟩)
    exact (Set.Finite.mem_toFinset _).2 hjump
  -- the cells containing the points of `S`
  have h_lim : Tendsto (fun n ↦ ∑ s ∈ S, B (f (rightStep n t s) - f (leftStep (partitionIic n t) s))
      (g (rightStep n t s) - g (leftStep (partitionIic n t) s))) atTop
      (𝓝 (∑ s ∈ S, B (Δ f s) (Δ g s))) := by
    refine tendsto_finsetSum _ fun s hs ↦ ?_
    have h := (B.continuous₂.tendsto _).comp
      (((hf.tendsto_rightStep (hS_le s hs)).sub
        (hf.tendsto_leftStep_partitionIic (hS_le s hs))).prodMk_nhds
        ((hg.tendsto_rightStep (hS_le s hs)).sub
          (hg.tendsto_leftStep_partitionIic (hS_le s hs))))
    simp only [sub_sub_cancel] at h
    exact h
  have h_inj : ∀ᶠ n in atTop, Set.InjOn (rightStep n t) S := by
    have h_pairs : ∀ p ∈ S ×ˢ S, ∀ᶠ n in atTop, p.1 < p.2 → rightStep n t p.1 < p.2 :=
      fun p hp ↦ by
        by_cases h : p.1 < p.2
        · filter_upwards [eventually_rightStep_lt (hS_le _ (Finset.mem_product.1 hp).1) h]
            with n hn _ using hn
        · exact .of_forall fun n h' ↦ absurd h' h
    filter_upwards [(eventually_all_finset _).2 h_pairs] with n hn
    intro s hs s' hs' h_eq
    by_contra h_ne
    rcases lt_or_gt_of_ne h_ne with h | h
    · have := hn (s, s') (Finset.mem_product.2 ⟨hs, hs'⟩) h
      exact absurd (h_eq ▸ this) (not_lt.2 (rightStep_spec (hS_le s' hs')).2.1)
    · have := hn (s', s) (Finset.mem_product.2 ⟨hs', hs⟩) h
      exact absurd (h_eq.symm ▸ this) (not_lt.2 (rightStep_spec (hS_le s hs)).2.1)
  filter_upwards [h_lim.eventually (Metric.ball_mem_nhds _ hη), h_inj,
    hf.eventually_norm_sub_leftStep_le t hδ hS_big] with n hn_lim hn_inj hn_small
  set P := partitionIic n t
  set Q := S.image (rightStep n t)
  have hQP : Q ⊆ P := fun d hd ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
    exact (rightStep_spec (hS_le s hs)).1
  -- the sum over the cells containing a point of `S`
  have hQ_sum : ∑ d ∈ Q, B (f d - f (leftStep P d)) (g d - g (leftStep P d))
      = ∑ s ∈ S, B (f (rightStep n t s) - f (leftStep P s))
        (g (rightStep n t s) - g (leftStep P s)) := by
    rw [Finset.sum_image hn_inj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [leftStep_rightStep (hS_le s hs)]
  -- the sum over the other cells
  have h_rest : ‖∑ d ∈ P \ Q, B (f d - f (leftStep P d)) (g d - g (leftStep P d))‖
      ≤ ‖B‖ * δ * V := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ P \ Q, ‖B (f d - f (leftStep P d)) (g d - g (leftStep P d))‖
        ≤ ∑ d ∈ P \ Q, ‖B‖ * δ * ‖g d - g (leftStep P d)‖ := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          obtain ⟨hdP, hdQ⟩ := Finset.mem_sdiff.1 hd
          have h_small : ‖f d - f (leftStep P d)‖ ≤ δ :=
            hn_small d hdP fun s hs hs_mem ↦ hdQ
              (Finset.mem_image.2 ⟨s, hs, rightStep_eq_of_mem_Ioc (hS_le s hs) hdP hs_mem⟩)
          calc ‖B (f d - f (leftStep P d)) (g d - g (leftStep P d))‖
              ≤ ‖B‖ * ‖f d - f (leftStep P d)‖ * ‖g d - g (leftStep P d)‖ := B.le_opNorm₂ _ _
            _ ≤ ‖B‖ * δ * ‖g d - g (leftStep P d)‖ := by gcongr
      _ ≤ ‖B‖ * δ * ∑ d ∈ P, ‖g d - g (leftStep P d)‖ := by
          rw [← Finset.mul_sum]
          gcongr
          exact Finset.sdiff_subset
      _ ≤ ‖B‖ * δ * V := by gcongr; exact hP_var n
  rw [dist_eq_norm, ← Finset.sum_sdiff hQP, hQ_sum]
  rw [dist_eq_norm, hS_sum] at hn_lim
  calc ‖∑ d ∈ P \ Q, B (f d - f (leftStep P d)) (g d - g (leftStep P d))
        + ∑ s ∈ S, B (f (rightStep n t s) - f (leftStep P s))
          (g (rightStep n t s) - g (leftStep P s)) - J‖
      = ‖∑ d ∈ P \ Q, B (f d - f (leftStep P d)) (g d - g (leftStep P d))
        + (∑ s ∈ S, B (f (rightStep n t s) - f (leftStep P s))
          (g (rightStep n t s) - g (leftStep P s)) - ∑ s ∈ T, B (Δ f s) (Δ g s))
        + (∑ s ∈ T, B (Δ f s) (Δ g s) - J)‖ := by congr 1; abel
    _ < η + η + η := (norm_add₃_le).trans_lt (by gcongr; exact h_rest.trans_lt hBδV)
    _ = ε := by simp only [η]; ring

end Variation

section Covariation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X A : ι → Ω → F}

/-- **Covariation with a process of finite variation** (Métivier, 26.5): for a semimartingale `X`
and an adapted process `A` of finite variation, almost surely
`[X, A]_t = ∑_{s ≤ t} ⟪ΔX_s, ΔA_s⟫`. -/
theorem IsSemimartingale.ae_semimartCovariation_eq_tsum (hX : IsSemimartingale X 𝓕 P)
    (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A) (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation X A 𝓕 P t ω
      = ∑' s : Set.Iic t, ⟪Δ (X · ω) s, Δ (A · ω) s⟫ := by
  have hAs : IsSemimartingale A 𝓕 P := hA_fv.isSemimartingale hA
  have hm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ ∑ d ∈ partitionIic n t,
      ⟪X d ω - X (leftStep (partitionIic n t) d) ω,
        A d ω - A (leftStep (partitionIic n t) d) ω⟫) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
      ((hX.stronglyMeasurable d).sub (hX.stronglyMeasurable _)).inner
        ((hAs.stronglyMeasurable d).sub (hAs.stronglyMeasurable _))).aestronglyMeasurable
  refine tendstoInMeasure_ae_unique (hX.tendstoInMeasure_sum_inner hAs t)
    (tendstoInMeasure_of_tendsto_ae hm (ae_of_all _ fun ω ↦ ?_))
  exact (hX.isCadlag ω).tendsto_sum_partitionIic_apply_sub
    (hA_fv.isCadlag ω) (hA_fv.locallyBoundedVariationOn ω) (innerSL ℝ) t

/-- **The quadratic variation of a process of finite variation** is the sum of the squared jumps:
for an adapted process `A` of finite variation, almost surely `[A]_t = ∑_{s ≤ t} ‖ΔA_s‖²`. -/
theorem HasFiniteVariation.ae_semimartQuadVariation_eq_tsum (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (t : ι) :
    ∀ᵐ ω ∂P, semimartQuadVariation A 𝓕 P t ω = ∑' s : Set.Iic t, ‖Δ (A · ω) s‖ ^ 2 := by
  filter_upwards [(hA_fv.isSemimartingale (P := P) hA).ae_semimartCovariation_eq_tsum hA hA_fv t]
    with ω hω
  rw [← semimartCovariation_self, hω]
  simp_rw [real_inner_self_eq_norm_sq]

/-- **A semimartingale without jumps has no covariation with a process of finite variation**: for a
semimartingale `L` whose paths almost surely have no jumps and an adapted process `A` of finite
variation, almost surely `[L, A]_t = 0`. -/
theorem IsSemimartingale.ae_semimartCovariation_eq_zero_of_jump_eq_zero
    (hL : IsSemimartingale X 𝓕 P) (hL_jump : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0)
    (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A) (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation X A 𝓕 P t ω = 0 := by
  filter_upwards [hL.ae_semimartCovariation_eq_tsum hA hA_fv t, hL_jump] with ω hω hω'
  simp [hω, hω']

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [InnerProductSpace ℝ F]
  [CompleteSpace F] in
/-- The real sum of the squared jumps, written as a sum of real numbers. -/
lemma jumpSqSum_toReal_eq_tsum (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (jumpSqSum X t ω).toReal = ∑' s : Set.Iic t, ‖Δ (X · ω) s‖ ^ 2 := by
  rw [jumpSqSum, ENNReal.tsum_toReal_eq fun _ ↦ by finiteness]
  simp [ENNReal.toReal_pow, toReal_eNorm]

/-- **The continuous part of the quadratic variation**: almost surely, the process
`t ↦ [X]_t - ∑_{s ≤ t} ‖ΔX_s‖²` is nondecreasing and has no jumps. -/
theorem IsSemimartingale.ae_monotone_semimartQuadVariation_sub_jumpSqSum
    (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ semimartQuadVariation X 𝓕 P t ω - (jumpSqSum X t ω).toReal) ∧
      ∀ t, Δ (fun t ↦ semimartQuadVariation X 𝓕 P t ω - (jumpSqSum X t ω).toReal) t = 0 := by
  filter_upwards [hX.ae_monotone_semimartQuadVariation, hX.ae_isCadlag_semimartQuadVariation,
    hX.ae_jump_semimartQuadVariation, hX.ae_jumpSqSum_lt_top] with ω hm hc hj hfin
  set h : ι → ℝ := (semimartQuadVariation X 𝓕 P · ω)
  set J : ι → ℝ := fun t ↦ (jumpSqSum X t ω).toReal
  have hJ_mono : Monotone J := fun s t hst ↦
    ENNReal.toReal_mono (hfin t).ne (jumpSqSum_mono X ω hst)
  refine ⟨fun s t hst ↦ ?_, fun t ↦ ?_⟩
  · -- the jumps of `X` in `(s, t]` are the jumps of `[X]`
    set φ : ι → ℝ := fun u ↦ ‖Δ (X · ω) u‖ ^ 2
    have hφ (T : ι) : Summable ((Set.Iic T).indicator φ) :=
      summable_subtype_iff_indicator.1 (summable_norm_jump_sq (hfin T).ne)
    have hJ_sub : J t - J s = ∑' u, (Set.Ioc s t).indicator φ u := by
      simp only [J, jumpSqSum_toReal_eq_tsum]
      exact tsum_Iic_sub_tsum_Iic (hφ s) (hφ t) hst
    obtain ⟨-, h_le⟩ := tsum_jump_Ioc_le_of_monotone hm hc.isRightContinuous hst
    have h_eq : ∑' u : Set.Ioc s t, Δ h u = ∑' u, (Set.Ioc s t).indicator φ u := by
      rw [_root_.tsum_subtype]
      congr 1
      ext u
      simp only [Set.indicator_apply]
      split_ifs
      · exact hj u
      · rfl
    change h s - J s ≤ h t - J t
    linarith
  · change Δ (h - J) t = 0
    rw [jump_sub (hc.tendsto_nhdsLT t) ⟨_, hJ_mono.tendsto_nhdsLT t⟩, hj t,
      jump_jumpSqSum_toReal X ω hfin t, sub_self]

/-- **The continuous part of the quadratic variation depends only on the martingale part**: for a
decomposition `X = X_⊥ + N + A` of a semimartingale with `N` a semimartingale and `A` an adapted
process of finite variation, almost surely
`[X]_t - ∑_{s ≤ t} ‖ΔX_s‖² = [N]_t - ∑_{s ≤ t} ‖ΔN_s‖²`. -/
theorem IsSemimartingale.ae_semimartQuadVariation_sub_jumpSqSum_eq (hX : IsSemimartingale X 𝓕 P)
    {N : ι → Ω → F} (hN : IsSemimartingale N 𝓕 P) (hA : StronglyAdapted 𝓕 A)
    (hA_fv : HasFiniteVariation A) (hXNA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω)
    (t : ι) :
    ∀ᵐ ω ∂P, semimartQuadVariation X 𝓕 P t ω - (jumpSqSum X t ω).toReal
      = semimartQuadVariation N 𝓕 P t ω - (jumpSqSum N t ω).toReal := by
  have hAs : IsSemimartingale A 𝓕 P := hA_fv.isSemimartingale hA
  have hNA := hN.add hAs
  -- `[X] = [N + A]`: the sums of the squared increments agree
  have h1 : semimartQuadVariation X 𝓕 P t =ᵐ[P] semimartQuadVariation (N + A) 𝓕 P t := by
    refine tendstoInMeasure_ae_unique (hX.tendstoInMeasure_sum_sq t)
      ((hNA.tendstoInMeasure_sum_sq t).congr_left fun n ↦ ?_)
    filter_upwards [hXNA] with ω hω
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hω d, hω (leftStep (partitionIic n t) d)]
    simp only [Pi.add_apply]
    congr 2
    abel
  filter_upwards [h1, hN.ae_semimartQuadVariation_add hAs,
    hN.ae_semimartCovariation_eq_tsum hA hA_fv t,
    HasFiniteVariation.ae_semimartQuadVariation_eq_tsum hA hA_fv t, hXNA,
    hN.ae_jumpSqSum_lt_top, hAs.ae_jumpSqSum_lt_top] with ω h1 h2 h3 h4 h5 hfinN hfinA
  -- the jumps of `X` are the sums of the jumps of `N` and `A`
  have h_jump (u : ι) : Δ (X · ω) u = Δ (N · ω) u + Δ (A · ω) u := by
    have h_eq : (X · ω) = (fun s ↦ X ⊥ ω + N s ω) + (A · ω) := funext fun s ↦ h5 s
    rw [h_eq, jump_add (((hN.isCadlag ω).tendsto_nhdsLT u).elim fun l hl ↦
        ⟨_, tendsto_const_nhds.add hl⟩) ((hAs.isCadlag ω).tendsto_nhdsLT u)]
    congr 1
    rw [show (fun s ↦ X ⊥ ω + N s ω) = (fun _ ↦ X ⊥ ω) + (N · ω) from rfl,
      jump_add ⟨_, tendsto_const_nhds⟩ ((hN.isCadlag ω).tendsto_nhdsLT u), jump_const, zero_add]
  have hSN : Summable fun s : Set.Iic t ↦ ‖Δ (N · ω) s‖ ^ 2 := summable_norm_jump_sq (hfinN t).ne
  have hSA : Summable fun s : Set.Iic t ↦ ‖Δ (A · ω) s‖ ^ 2 := summable_norm_jump_sq (hfinA t).ne
  have hSNA : Summable fun s : Set.Iic t ↦ ⟪Δ (N · ω) s, Δ (A · ω) s⟫ := by
    refine Summable.of_norm_bounded ((hSN.add hSA).div_const 2) fun s ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖Δ (N · ω) s‖ - ‖Δ (A · ω) s‖)]
  have hJX : (jumpSqSum X t ω).toReal = (jumpSqSum N t ω).toReal
      + 2 * ∑' s : Set.Iic t, ⟪Δ (N · ω) s, Δ (A · ω) s⟫
      + ∑' s : Set.Iic t, ‖Δ (A · ω) s‖ ^ 2 := by
    simp only [jumpSqSum_toReal_eq_tsum]
    simp_rw [h_jump, norm_add_sq_real]
    rw [(hSN.add (hSNA.mul_left 2)).tsum_add hSA, hSN.tsum_add (hSNA.mul_left 2), tsum_mul_left]
  rw [h1, h2 t, h3, h4, hJX]
  ring

end Covariation

section MartingaleIntegral

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [InnerProductSpace ℝ G] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- An adapted process with càdlàg paths indistinguishable from a locally square-integrable
martingale is a locally square-integrable martingale. -/
lemma IsLocallySquareIntegrable.congr_of_ae [NormedSpace ℝ G] {X Y : ι → Ω → G}
    (hX : IsLocallySquareIntegrable X 𝓕 P) (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    IsLocallySquareIntegrable Y 𝓕 P := by
  obtain ⟨τ, hτ, hτX⟩ := hX
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hτX ⊢
  exact (hτX n).congr (stronglyAdapted_stopIndicator hY
    (fun ω ↦ (hY_cadlag ω).isRightContinuous) (hτ.isStoppingTime n))
    (isCadlag_stopIndicator hY_cadlag (hτ.isStoppingTime n))
    (Indistinguishable.stopIndicator hXY (τ n))

/-- **The stochastic integral of a locally bounded integrand against a locally square-integrable
martingale** (Métivier, 24.4 (4°)): for an adapted locally square-integrable martingale `M` with
càdlàg paths and an adapted process `Y` with càdlàg paths, `∫ B (Y₋, dM)` is indistinguishable from
an adapted locally square-integrable martingale with càdlàg paths. -/
theorem IsLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_leftLimProcess
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_adapted : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {Y : ι → Ω → E} (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ Z : ι → Ω → G, IsLocallySquareIntegrable Z 𝓕 P ∧ StronglyAdapted 𝓕 Z ∧
      (∀ ω, IsCadlag (Z · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral B (leftLimProcess Y) M 𝓕 P t ω := by
  have hMs : IsSemimartingale M 𝓕 P := IsLocalMartingale.isSemimartingale
    (hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hM_adapted hM_cadlag
  have hV := hMs.isStochIntegrable_leftLimProcess hY hY_cadlag B
  -- an adapted càdlàg version of the integral
  obtain ⟨Z, hZ, hZ_cadlag, hZI⟩ := exists_stronglyAdapted_isCadlag_ae_eq
    (stronglyAdapted_stochIntegral (B := B) (V := leftLimProcess Y) (P := P) hM_adapted)
    (hMs.ae_isCadlag_stochIntegral hV)
  refine ⟨Z, ?_, hZ, hZ_cadlag, hZI⟩
  -- localization along `τ_n = inf {t | ‖Y_t‖ ≥ n}`
  have hτ := isLocalizingSequence_leastGE 𝓕 (fun t ↦ (hY t).norm)
    (fun ω ↦ (hY_cadlag ω).continuous_comp continuous_norm) (P := P)
  refine isStable_isSquareIntegrable.locally_locally_iff'.1 ⟨_, hτ, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator]
  obtain ⟨W, hW_pred, hW_le, hW⟩ :=
    hMs.exists_stochIntegral_eq_stopIndicator_leftLimProcess hY hY_cadlag B hZI n
  obtain ⟨Ψ, hΨ, -, -, -, hΨW⟩ :=
    hM.exists_isLocallySquareIntegrable_stochIntegral hM_adapted hM_cadlag (B := B) hW_pred hW_le
  refine hΨ.congr_of_ae (stronglyAdapted_stopIndicator hZ
    (fun ω ↦ (hZ_cadlag ω).isRightContinuous) (hτ.isStoppingTime n))
    (isCadlag_stopIndicator hZ_cadlag (hτ.isStoppingTime n)) ?_
  filter_upwards [hW, hΨW] with ω hWω hΨω t
  rw [hΨω t, hWω t]

end MartingaleIntegral

section PurelyDiscontinuous

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {K : ι → Ω → F}

/-- **A square-integrable martingale of finite variation is purely discontinuous** (He–Wang–Yan,
7.23): a square-integrable martingale `K` with paths of finite variation and `K_⊥ = 0` is orthogonal
to every square-integrable martingale without jumps. For such an `L`, `[L, K] = 0` and the
integration by parts formula makes `⟪L, K⟫` a local martingale. -/
theorem IsSquareIntegrable.isPurelyDiscontinuous_of_hasFiniteVariation
    (hK : IsSquareIntegrable K 𝓕 P) (hK_fv : HasFiniteVariation K)
    (hK_bot : ∀ᵐ ω ∂P, K ⊥ ω = 0) :
    IsPurelyDiscontinuous K 𝓕 P := by
  refine ⟨hK.isAESquareIntegrable, fun Y hY hY_jump ↦ ?_⟩
  -- a square-integrable version `L` of `Y` without jumps
  set L := hY.toContinuous Y
  have hL : IsSquareIntegrable L 𝓕 P := hY.isSquareIntegrable_toContinuous hY_jump
  have hYL : Y ≡ᵐ[P] L := hY.indist_toContinuous hY_jump
  have hK_adapted : StronglyAdapted 𝓕 K := hK.martingale.stronglyAdapted
  have hL_adapted : StronglyAdapted 𝓕 L := hL.martingale.stronglyAdapted
  have hLs : IsSemimartingale L 𝓕 P := hL.martingale.isSemimartingale hL.cadlag
  -- the covariation `[L, K]` vanishes
  have h_cov : ∀ᵐ ω ∂P, ∀ t, semimartCovariation L K 𝓕 P t ω = 0 := by
    have h_dense : ∀ᵐ ω ∂P, ∀ d ∈ denseSet ι, semimartCovariation L K 𝓕 P d ω = 0 :=
      (ae_ball_iff (denseSet_countable ι)).2 fun d _ ↦
        hLs.ae_semimartCovariation_eq_zero_of_jump_eq_zero
          (ae_of_all _ fun ω t ↦ hY.jump_toContinuous_eq_zero ω t) hK_adapted hK_fv d
    filter_upwards [h_dense, hLs.ae_locallyBoundedVariationOn_semimartCovariation
      (hK.martingale.isSemimartingale hK.cadlag)] with ω hω ⟨hrc, _⟩ t
    exact eq_of_forall_mem_denseSet (g := fun _ ↦ 0) hrc
      (fun _ ↦ continuousWithinAt_const) hω t
  -- the stochastic integrals are local martingales
  obtain ⟨Z₁, hZ₁, hZ₁_adapted, hZ₁_cadlag, hZ₁I⟩ :=
    hK.isLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_leftLimProcess
      hK_adapted hK.cadlag hL_adapted hL.cadlag (innerSL ℝ)
  obtain ⟨Z₂, hZ₂, hZ₂_adapted, hZ₂_cadlag, hZ₂I⟩ :=
    hL.isLocallySquareIntegrable.exists_isLocallySquareIntegrable_stochIntegral_leftLimProcess
      hL_adapted hL.cadlag hK_adapted hK.cadlag (innerSL ℝ)
  have hZ_loc : IsLocalMartingale (Z₁ + Z₂) 𝓕 P :=
    IsLocalMartingale.add (hZ₁.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩)
      (hZ₂.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩)
  have h_loc : IsLocalMartingale (fun t ω ↦ ⟪L t ω, K t ω⟫) 𝓕 P := by
    refine hZ_loc.congr (hL.stronglyAdapted_inner hK) (hL.isCadlag_inner hK) ?_
    filter_upwards [hZ₁I, hZ₂I, h_cov, hK_bot] with ω h1 h2 h3 h4 t
    rw [inner_eq_add_semimartCovariation (𝓕 := 𝓕) (P := P) t ω, h4, inner_zero_right, h3 t,
      Pi.add_apply, Pi.add_apply, h1 t, h2 t]
    ring
  -- hence `L` and `K` are strongly orthogonal
  have h_orth : IsStronglyOrthogonal L K 𝓕 P :=
    (isStronglyOrthogonal_iff_predQuadCovariation hL hK).2
      (predQuadCovariation_eq_zero_of_isLocalMartingale_inner hL.isLocallySquareIntegrable
        hK.isLocallySquareIntegrable hL.cadlag hK.cadlag h_loc)
  have h_int := h_orth.integral_inner_limitProcess hL hK
  have h_bot : ∫ ω, ⟪L ⊥ ω, K ⊥ ω⟫ ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hK_bot] with ω hω
    simp [hω]
  rw [h_bot] at h_int
  rw [← h_int]
  refine integral_congr_ae ?_
  filter_upwards [𝓕.limitProcess_congr hYL] with ω hω
  rw [hω, real_inner_comm]

end PurelyDiscontinuous

section LocalContinuousPart

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X Y M M' M₁ M₂ Y₁ Y₂ : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The sum of two purely discontinuous square-integrable martingales is purely discontinuous. -/
lemma IsPurelyDiscontinuous.add (hX : IsPurelyDiscontinuous X 𝓕 P)
    (hY : IsPurelyDiscontinuous Y 𝓕 P) :
    IsPurelyDiscontinuous (X + Y) 𝓕 P := by
  refine ⟨hX.1.add hY.1, fun Z hZ hZ_jump ↦ ?_⟩
  rw [(hX.1.add hY.1).inner_limitProcess_eq hZ, SquareIntegrable.mk_add (hX := hX.1) (hY := hY.1),
    inner_add_left, ← hX.1.inner_limitProcess_eq hZ, ← hY.1.inner_limitProcess_eq hZ,
    hX.2 Z hZ hZ_jump, hY.2 Z hZ hZ_jump, add_zero]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Additivity of the continuous part** of square-integrable martingales, up to
indistinguishability. -/
lemma continuousPart_add_indistinguishable (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) :
    continuousPart X 𝓕 P + continuousPart Y 𝓕 P ≡ᵐ[P] continuousPart (X + Y) 𝓕 P := by
  have hcX : IsSquareIntegrable (continuousPart X 𝓕 P) 𝓕 P := isSquareIntegrable_continuousPart
  have hcY : IsSquareIntegrable (continuousPart Y 𝓕 P) 𝓕 P := isSquareIntegrable_continuousPart
  refine indist_continuousPart (hcX.isAESquareIntegrable.add hcY.isAESquareIntegrable) ?_
    ((isPurelyDiscontinuous_discontinuousPart hX).add (isPurelyDiscontinuous_discontinuousPart hY))
    (hX.add hY) ?_
  · filter_upwards [ae_jump_continuousPart_eq_zero (𝓕 := 𝓕) (P := P) X,
      ae_jump_continuousPart_eq_zero (𝓕 := 𝓕) (P := P) Y] with ω h1 h2 t
    rw [show ((continuousPart X 𝓕 P + continuousPart Y 𝓕 P) · ω)
        = (continuousPart X 𝓕 P · ω) + (continuousPart Y 𝓕 P · ω) from rfl,
      jump_add ((hcX.cadlag ω).tendsto_nhdsLT t) ((hcY.cadlag ω).tendsto_nhdsLT t), h1 t, h2 t,
      add_zero]
  · refine ae_of_all _ fun ω t ↦ ?_
    simp only [Pi.add_apply, discontinuousPart_def, Pi.sub_apply]
    abel

variable [Approximable 𝓕 P]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Additivity of the continuous martingale part**: if `Y₁` and `Y₂` are continuous martingale
parts of the locally square-integrable martingales `M₁` and `M₂`, then `Y₁ + Y₂` is a continuous
martingale part of `M₁ + M₂`. -/
theorem IsLocalContinuousPart.add (hY₁ : IsLocalContinuousPart M₁ Y₁ 𝓕 P)
    (hY₂ : IsLocalContinuousPart M₂ Y₂ 𝓕 P) (hM₁ : IsLocallySquareIntegrable M₁ 𝓕 P)
    (hM₁_adapted : StronglyAdapted 𝓕 M₁) (hM₂ : IsLocallySquareIntegrable M₂ 𝓕 P)
    (hM₂_adapted : StronglyAdapted 𝓕 M₂) :
    IsLocalContinuousPart (M₁ + M₂) (Y₁ + Y₂) 𝓕 P := by
  refine ⟨hY₁.stronglyAdapted.add hY₂.stronglyAdapted,
    fun ω ↦ (hY₁.isCadlag ω).add (hY₂.isCadlag ω), fun σ hσ hσM ↦ ?_⟩
  obtain ⟨τ₁, hτ₁, h₁⟩ := hM₁.sub_bot hM₁_adapted
  obtain ⟨τ₂, hτ₂, h₂⟩ := hM₂.sub_bot hM₂_adapted
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h₁ h₂
  have hτ := hτ₁.min hτ₂
  have hM₀ : (M₁ + M₂) - (fun _ ↦ (M₁ + M₂) ⊥)
      = (M₁ - fun _ ↦ M₁ ⊥) + (M₂ - fun _ ↦ M₂ ⊥) := by
    ext t ω
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  refine indistinguishable_of_stopIndicator hτ.tendsto_top fun n ↦ ?_
  set ρ : Ω → WithTop ι := min τ₁ τ₂ n ⊓ σ
  have hρ : IsStoppingTime 𝓕 ρ := (hτ.isStoppingTime n).min hσ
  have hρ_le₁ : ρ ⊓ τ₁ n = ρ := funext fun ω ↦ inf_eq_left.2
    ((inf_le_left (a := min τ₁ τ₂ n ω)).trans (min_le_left _ _))
  have hρ_le₂ : ρ ⊓ τ₂ n = ρ := funext fun ω ↦ inf_eq_left.2
    ((inf_le_left (a := min τ₁ τ₂ n ω)).trans (min_le_right _ _))
  have hρσ : ρ ⊓ σ = ρ := by simp only [ρ, inf_assoc, inf_idem]
  -- the stopped processes are square integrable
  have hρ₁ : IsSquareIntegrable (MeasureTheory.stopIndicator ρ (M₁ - fun _ ↦ M₁ ⊥)) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (h₁ n) ρ hρ
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ_le₁] at this
  have hρ₂ : IsSquareIntegrable (MeasureTheory.stopIndicator ρ (M₂ - fun _ ↦ M₂ ⊥)) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (h₂ n) ρ hρ
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ_le₂] at this
  -- the continuous parts commute with stopping
  have h_key := stopIndicator_continuousPart hσM.isAESquareIntegrable
    (stopIndicator_sub_bot_bot σ (M₁ + M₂)) hρ
  rw [stopIndicator_stopIndicator, hρσ] at h_key
  have h_add := (continuousPart_add_indistinguishable hρ₁.isAESquareIntegrable
    hρ₂.isAESquareIntegrable).stopIndicator ρ
  rw [← stopIndicator_add, ← hM₀] at h_add
  set M₀ := (M₁ + M₂) - fun _ ↦ (M₁ + M₂) ⊥
  set c₁ := continuousPart (MeasureTheory.stopIndicator ρ (M₁ - fun _ ↦ M₁ ⊥)) 𝓕 P
  set c₂ := continuousPart (MeasureTheory.stopIndicator ρ (M₂ - fun _ ↦ M₂ ⊥)) 𝓕 P
  filter_upwards [hY₁.stopIndicator_eq ρ hρ hρ₁, hY₂.stopIndicator_eq ρ hρ hρ₂, h_add, h_key]
    with ω h1 h2 h3 h4 t
  rw [stopIndicator_stopIndicator, stopIndicator_stopIndicator]
  change MeasureTheory.stopIndicator ρ (Y₁ + Y₂) t ω
    = MeasureTheory.stopIndicator ρ (continuousPart (MeasureTheory.stopIndicator σ M₀) 𝓕 P) t ω
  calc MeasureTheory.stopIndicator ρ (Y₁ + Y₂) t ω
      = MeasureTheory.stopIndicator ρ Y₁ t ω + MeasureTheory.stopIndicator ρ Y₂ t ω := by
        rw [stopIndicator_add]
        rfl
    _ = MeasureTheory.stopIndicator ρ c₁ t ω + MeasureTheory.stopIndicator ρ c₂ t ω := by
        rw [h1 t, h2 t]
    _ = MeasureTheory.stopIndicator ρ (c₁ + c₂) t ω := by
        rw [stopIndicator_add]
        rfl
    _ = MeasureTheory.stopIndicator ρ (continuousPart (MeasureTheory.stopIndicator ρ M₀) 𝓕 P) t ω :=
        h3 t
    _ = MeasureTheory.stopIndicator ρ (continuousPart (MeasureTheory.stopIndicator σ M₀) 𝓕 P) t ω :=
        (h4 t).symm

omit [MeasurableSpace ι] [BorelSpace ι] [Approximable 𝓕 P] in
/-- A continuous martingale part of `M` is a continuous martingale part of every adapted process
with càdlàg paths indistinguishable from `M`. -/
theorem IsLocalContinuousPart.congr_left (hY : IsLocalContinuousPart M Y 𝓕 P)
    (hM : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hMM' : M ≡ᵐ[P] M') :
    IsLocalContinuousPart M' Y 𝓕 P := by
  refine ⟨hY.stronglyAdapted, hY.isCadlag, fun τ hτ hK' ↦ ?_⟩
  have hK : MeasureTheory.stopIndicator τ (M' - fun _ ↦ M' ⊥)
      ≡ᵐ[P] MeasureTheory.stopIndicator τ (M - fun _ ↦ M ⊥) := by
    refine Indistinguishable.stopIndicator ?_ τ
    filter_upwards [hMM'] with ω hω t
    simp [hω t, hω ⊥]
  have hK_sq : IsSquareIntegrable (MeasureTheory.stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P :=
    hK'.congr (stronglyAdapted_stopIndicator (hM.sub fun _ ↦ (hM ⊥).mono (𝓕.mono bot_le))
      (fun ω ↦ ((hM_cadlag ω).sub IsCadlag.const).isRightContinuous) hτ)
      (isCadlag_stopIndicator (fun ω ↦ (hM_cadlag ω).sub IsCadlag.const) hτ) hK
  rw [continuousPart_congr hK]
  exact hY.stopIndicator_eq τ hτ hK_sq

omit [Approximable 𝓕 P] in
/-- **A process of finite variation has no continuous martingale part** (He–Wang–Yan, 7.23): `0` is
a continuous martingale part of a process `M` of finite variation. -/
theorem HasFiniteVariation.isLocalContinuousPart_zero (hM_fv : HasFiniteVariation M) :
    IsLocalContinuousPart M 0 𝓕 P := by
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ IsCadlag.const, fun τ hτ hK ↦ ?_⟩
  have hK_fv : HasFiniteVariation (stopIndicator τ (M - fun _ ↦ M ⊥)) := by
    have := isStable_hasFiniteVariation _ hM_fv.sub_bot τ hτ
    rwa [stoppedProcess_indicator_eq_stopIndicator] at this
  have hK_pd := hK.isPurelyDiscontinuous_of_hasFiniteVariation hK_fv
    (ae_of_all _ fun ω ↦ by rw [stopIndicator_sub_bot_bot]; rfl)
  have h0 : IsAESquareIntegrable (0 : ι → Ω → F) 𝓕 P := by
    simpa using hK.isAESquareIntegrable.sub hK.isAESquareIntegrable
  have h := indist_continuousPart h0 (ae_of_all _ fun ω t ↦ by simp) hK_pd
    hK.isAESquareIntegrable (ae_of_all _ fun ω t ↦ by simp)
  filter_upwards [h.stopIndicator τ] with ω hω t
  rw [← hω t]

end LocalContinuousPart

section SemimartContinuousPart

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X N A : ι → Ω → F}

open Classical in
/-- The **continuous martingale part** `Xᶜ` of a semimartingale `X` with values in a Hilbert space
(Métivier, 23.7 (3°)): the continuous martingale part of `N`, for a decomposition
`X = X_⊥ + N + A` with `N` a locally square-integrable martingale and `A` an adapted process of
finite variation, and `0` if there is no such decomposition. It does not depend on the
decomposition (`IsSemimartingale.isLocalContinuousPart_semimartContinuousPart`). -/
noncomputable def semimartContinuousPart (X : ι → Ω → F) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] : ι → Ω → F :=
  if h : ∃ N A : ι → Ω → F, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧
      (∀ ω, IsCadlag (N · ω)) ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω
    then localContinuousPart h.choose 𝓕 P else 0

/-- **The continuous martingale part does not depend on the decomposition** (Métivier, 23.7 (3°),
exercise E.13): for every decomposition `X = X_⊥ + N + A` of a semimartingale `X` with `N` an
adapted locally square-integrable martingale with càdlàg paths and `A` an adapted process of finite
variation, `Xᶜ` is a continuous martingale part of `N`. Two such `N` differ by a locally
square-integrable martingale of finite variation, whose continuous part vanishes. -/
theorem IsSemimartingale.isLocalContinuousPart_semimartContinuousPart
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_adapted : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A)
    (hXNA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω) :
    IsLocalContinuousPart N (semimartContinuousPart X 𝓕 P) 𝓕 P := by
  have h : ∃ N A : ι → Ω → F, IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧
      (∀ ω, IsCadlag (N · ω)) ∧ StronglyAdapted 𝓕 A ∧ HasFiniteVariation A ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω :=
    ⟨N, A, hN, hN_adapted, hN_cadlag, hA, hA_fv, hXNA⟩
  rw [semimartContinuousPart, dite_eq_left h]
  obtain ⟨hN₀, hN₀_adapted, hN₀_cadlag, hA₀, hA₀_fv, hXNA₀⟩ := h.choose_spec.choose_spec
  set N₀ := h.choose
  set A₀ := h.choose_spec.choose
  -- the difference `D = N - N₀ = A₀ - A` has finite variation
  set D : ι → Ω → F := N - N₀ with hD_def
  have hD : IsLocallySquareIntegrable D 𝓕 P := hN.sub hN₀
  have hD_adapted : StronglyAdapted 𝓕 D := hN_adapted.sub hN₀_adapted
  have hD_cadlag (ω : Ω) : IsCadlag (D · ω) := (hN_cadlag ω).sub (hN₀_cadlag ω)
  have hD_bv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (D · ω) Set.univ := by
    filter_upwards [hXNA, hXNA₀] with ω h1 h2
    have h_eq : (D · ω) = fun t ↦ A₀ t ω - A t ω := by
      funext t
      have e1 := h1 t
      have e2 := h2 t
      simp only [hD_def, Pi.sub_apply]
      rw [← sub_eq_zero]
      have : X ⊥ ω + N t ω + A t ω - (X ⊥ ω + N₀ t ω + A₀ t ω) = 0 := by rw [← e1, ← e2, sub_self]
      rw [← this]
      abel
    rw [h_eq]
    exact LocallyBoundedVariationOn.sub (hA₀_fv.locallyBoundedVariationOn ω)
      (hA_fv.locallyBoundedVariationOn ω)
  obtain ⟨D', hD', hD'_fv, hD'D⟩ := exists_hasFiniteVariation_ae_eq hD_adapted hD_cadlag hD_bv
  have h0 : IsLocalContinuousPart D 0 𝓕 P :=
    hD'_fv.isLocalContinuousPart_zero.congr_left hD' hD'_fv.isCadlag hD'D
  have h_sum := (hN₀.isLocalContinuousPart_localContinuousPart hN₀_adapted).add h0 hN₀
    hN₀_adapted hD hD_adapted
  have h_eq : N₀ + D = N := by
    ext t ω
    simp [hD_def]
  rwa [h_eq, add_zero] at h_sum

/-- The continuous martingale part `Xᶜ` of a semimartingale is the continuous martingale part of
the martingale part of every decomposition `X = X_⊥ + N + A`, up to indistinguishability. -/
theorem IsSemimartingale.semimartContinuousPart_indistinguishable
    (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_adapted : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hA : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A)
    (hXNA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + N t ω + A t ω) :
    semimartContinuousPart X 𝓕 P ≡ᵐ[P] localContinuousPart N 𝓕 P :=
  (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart hN hN_adapted hN_cadlag hA hA_fv
    hXNA).indistinguishable (hN.isLocalContinuousPart_localContinuousPart hN_adapted) hN
    hN_adapted

/-- The continuous martingale part of a semimartingale is an adapted locally square-integrable
martingale with càdlàg paths, without jumps and vanishing at `⊥`, almost surely. -/
theorem IsSemimartingale.isLocallySquareIntegrable_semimartContinuousPart
    (hX : IsSemimartingale X 𝓕 P) :
    IsLocallySquareIntegrable (semimartContinuousPart X 𝓕 P) 𝓕 P ∧
      StronglyAdapted 𝓕 (semimartContinuousPart X 𝓕 P) ∧
      (∀ ω, IsCadlag (semimartContinuousPart X 𝓕 P · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, Δ (semimartContinuousPart X 𝓕 P · ω) t = 0) ∧
      semimartContinuousPart X 𝓕 P ⊥ =ᵐ[P] 0 := by
  obtain ⟨N, A, hN, hN_adapted, hN_cadlag, hA, hA_fv, hXNA⟩ := hX.exists_decomposition
  have h := IsSemimartingale.isLocalContinuousPart_semimartContinuousPart hN hN_adapted hN_cadlag
    hA hA_fv hXNA
  exact ⟨h.isLocallySquareIntegrable hN hN_adapted, h.stronglyAdapted, h.isCadlag,
    h.ae_jump_eq_zero hN hN_adapted, h.ae_bot_eq_zero hN hN_adapted⟩

end SemimartContinuousPart

end ProbabilityTheory
