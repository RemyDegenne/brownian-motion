/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.MeminFiniteDim

/-! # The integrands of control processes belong to `L(X)`

Let `X` be a semimartingale with values in a finite-dimensional inner product space and `V` a real
predictable process which is integrable with respect to a control process `A` of `X`, in the sense
that `∫_{(⊥, t]} V² dA < ∞` for all `t` and `ω` (`IsControlIntegrable`). Then `V` is integrable for
a decomposition of `X`, hence belongs to `L(X)`. The control process may be any one: the integral
`stochIntegral` is defined on the union over all control processes of `X` of their classes of
integrands, and that union is contained in `L(X)`.

For a real `X`, the integrals `∫ (V 1_{|V| ≤ n}) dX` of the truncations form a Cauchy sequence in
the Émery topology: by associativity, `∫ K d(∫ V_n dX - ∫ V_m dX) = ∫ K (V_n - V_m) dX` for
`|K| ≤ 1`, and the inequality of Lenglart type for the control process bounds its supremum in
probability by that of `A_T ∫_{(⊥, T]} (V - V_{n ∧ m})² dA`, uniformly in `K`. Mémin's theorem then
gives `V ∈ L(X)`. In finite dimension, `A` is a control process of each coordinate `⟪b i, X⟫`, and
the coordinates characterize `L(X)` (`IsSemimartingale.isDecompositionIntegrable_iff_forall_inner`).

As a consequence, the sum of two `X`-integrable processes, integrable with respect to possibly
different control processes, belongs to `L(X)`, and its integral is the sum of their integrals.

## Main statements

* `ProbabilityTheory.IsSemimartingale.cauchyEmery_of_isControlIntegrable`: for a real `X`, the
  integrals of the truncations of a process integrable with respect to a control process form a
  Cauchy sequence in the Émery topology.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_isControlIntegrable`,
  `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_isStochIntegrable`: in finite
  dimension, an `X`-integrable real process is integrable for a decomposition of `X`.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_isStochIntegrable`: it belongs to
  `L(X)`, and its integral is the integral with respect to control processes.
* `ProbabilityTheory.IsSemimartingale.ae_semimartIntegral_add_of_isStochIntegrable`: the sum of
  two `X`-integrable real processes belongs to `L(X)` and its integral is the sum of their
  integrals.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω F F' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {A : ι → Ω → ℝ} {V : ι → Ω → ℝ}

omit [Approximable 𝓕 P] in
/-- **The truncations of a process integrable with respect to a control process are Cauchy in the
Émery topology**: let `X` be a real semimartingale, `A` a control process of `X` and `V` a
predictable process integrable with respect to `A`. If `Y n` are semimartingales
indistinguishable from the integrals of the truncations `V 1_{|V| ≤ n}`, then `Y` is a Cauchy
sequence in the Émery topology. -/
theorem IsSemimartingale.cauchyEmery_of_isControlIntegrable {X : ι → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P)
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) {Y : ℕ → ι → Ω → ℝ}
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    CauchyEmery 𝓕 P Y := by
  set V' : ℕ → ι → Ω → ℝ := fun n t ω ↦ if |V t ω| ≤ n then V t ω else 0 with hV'_def
  have hV' (n : ℕ) : IsStronglyPredictable 𝓕 (V' n) := hV.isStronglyPredictable.ite_abs_le n
  have hV'_le (n : ℕ) (t : ι) (ω : Ω) : ‖V' n t ω‖ ≤ n := Real.norm_ite_abs_le_le n.cast_nonneg
  have hV'C (n : ℕ) : IsControlIntegrable 𝓕 A (V' n) :=
    IsControlIntegrable.of_bddAbove (hV' n) fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hV'_le n s ω⟩
  have h_diff (n m : ℕ) (t : ι) (ω : Ω) :
      ‖V' n t ω - V' m t ω‖ ≤ ‖V t ω - V' (min n m) t ω‖ := by
    rcases le_total n m with h | h
    · rw [min_eq_left h]
      exact Real.norm_ite_abs_le_sub_ite_abs_le_le _ h
    · rw [min_eq_right h, norm_sub_rev]
      exact Real.norm_ite_abs_le_sub_ite_abs_le_le _ h
  refine ⟨fun ε hε ↦ tendsto_const_nhds.congr fun p ↦ ?_, fun T ε hε ↦ ?_⟩
  · -- the values at `⊥` vanish
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
    filter_upwards [hY_eq p.1, hY_eq p.2] with ω h₁ h₂
    simp [h₁ ⊥, h₂ ⊥, hε.ne']
  -- it suffices to consider `ε < ∞`
  set ε₁ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  have hε₁_top : ε₁ ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  -- the processes `C k = A_T ∫_{(⊥, T]} (V - V' k)² dA` converge to `0` in probability
  set D : ℕ → ι → Ω → ℝ := fun k ↦ V - V' k
  have hD (k : ℕ) : IsControlIntegrable 𝓕 A (D k) := hV.sub (hV'C k)
  set C : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (A T ω) *
    ∫⁻ s in Ioc ⊥ T, ‖D k s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))
  have hC_lim (ω : Ω) : Tendsto (fun k ↦ C k ω) atTop (𝓝 0) := by
    have h_meas (k : ℕ) : Measurable fun s ↦ ‖D k s ω‖ₑ ^ 2 :=
      (((hD k).isStronglyPredictable.mono 𝓕.predictable_le_prod).comp_measurable
        measurable_prodMk_right).eNorm.pow_const 2
    have h_int : Tendsto (fun k ↦ ∫⁻ s in Ioc ⊥ T, ‖D k s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (A · ω))) atTop (𝓝 0) := by
      have h_dct := tendsto_lintegral_of_dominated_convergence
        (μ := (stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T)) (f := fun _ ↦ 0)
        (fun s ↦ ‖V s ω‖ₑ ^ 2) h_meas (fun k ↦ ae_of_all _ fun s ↦ ?_)
        (by simpa using hV.lintegral_ne_top ω T) (ae_of_all _ fun s ↦ ?_)
      · simpa using h_dct
      · refine pow_le_pow_left₀ zero_le ?_ 2
        simp only [D, Pi.sub_apply, hV'_def]
        split_ifs <;> simp
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈|V s ω|⌉₊] with k hk
        simp [D, hV'_def, Nat.ceil_le.1 hk]
    have := ENNReal.Tendsto.const_mul h_int (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (A T ω))
    simpa using this
  have hC_meas (k : ℕ) : Measurable (C k) :=
    ((hA.adapted T).mono (𝓕.le T) le_rfl).ennreal_ofReal.mul
      ((measurable_lintegral_Ioc_stieltjesMeasureOfMono hA.adapted hA.monotone hA.isRightContinuous
        (hD k).isStronglyPredictable.isStronglyProgressive T).mono (𝓕.le T) le_rfl)
  have hP {η : ℝ≥0∞} (hη : 0 < η) : Tendsto (fun k ↦ P {ω | η ≤ C k ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (L := atTop)
      (A := ∅) (As := fun k ↦ {ω | η ≤ C k ω}) MeasurableSet.empty
      (fun k ↦ measurableSet_le measurable_const (hC_meas k)) (ae_of_all _ fun ω ↦ ?_)
    · simpa using h
    · filter_upwards [(hC_lim ω).eventually (gt_mem_nhds hη)] with k hk
      simp [not_le.2 hk]
  -- the bound, uniform in `K`
  have h_bound (n m : ℕ) (K : ι → Ω → ℝ) (hK : IsStronglyPredictable 𝓕 K)
      (hK1 : ∀ t ω, |K t ω| ≤ 1) (η : ℝ≥0∞) :
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ Y n t ω - Y m t ω) 𝓕 P t ω‖ₑ}
        ≤ η * P univ / ε₁ ^ 2 + P {ω | η ≤ C (min n m) ω} := by
    set U : ι → Ω → ℝ := fun s ω ↦ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (K s ω)
      ((V' n - V' m) s ω)
    have hU_le (s : ι) (ω : Ω) : ‖U s ω‖ ≤ ‖V s ω - V' (min n m) s ω‖ := by
      simp only [U, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Pi.sub_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((Real.norm_eq_abs _).trans_le (hK1 s ω))).trans
        (h_diff n m s ω)
    have hU_bdd (s : ι) (ω : Ω) : ‖U s ω‖ ≤ n + m := by
      simp only [U, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Pi.sub_apply]
      calc ‖K s ω‖ * ‖V' n s ω - V' m s ω‖ ≤ 1 * (n + m) := by
            gcongr
            · exact (Real.norm_eq_abs _).trans_le (hK1 s ω)
            · exact (norm_sub_le _ _).trans (add_le_add (hV'_le n s ω) (hV'_le m s ω))
        _ = n + m := one_mul _
    have hU : IsControlIntegrable 𝓕 A U :=
      IsControlIntegrable.of_bddAbove
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous₂.comp_stronglyMeasurable
          (hK.prodMk ((hV' n).sub (hV' m)))) fun ω t ↦
        ⟨n + m, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hU_bdd s ω⟩
    -- `Y n - Y m` is the integral of `V' n - V' m`, and associativity
    have hS : ∀ᵐ ω ∂P, ∀ t, Y n t ω - Y m t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V' n - V' m) X 𝓕 P t ω := by
      filter_upwards [hY_eq n, hY_eq m, stochIntegral_sub hX.isRightContinuous
        hX.stronglyMeasurable hA (hV'C n) (hV'C m)] with ω h₁ h₂ h₃ t
      rw [h₁ t, h₂ t, h₃ t]
    have h_assoc := hX.ae_stochIntegral_stochIntegral
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (B₁ := ContinuousLinearMap.lsmul ℝ ℝ) (B₃ := ContinuousLinearMap.lsmul ℝ ℝ)
      (B₄ := ContinuousLinearMap.lsmul ℝ ℝ) (fun x y z ↦ by simp [mul_assoc])
      ((hV' n).sub (hV' m)) (fun ω t ↦ ⟨n + m, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (norm_sub_le _ _).trans
        (add_le_add (hV'_le n s ω) (hV'_le m s ω))⟩)
      (S := fun t ω ↦ Y n t ω - Y m t ω)
      (fun ω ↦ ((hY n).isCadlag ω).isRightContinuous.sub ((hY m).isCadlag ω).isRightContinuous)
      (fun t ↦ ((hY n).stronglyMeasurable t).sub ((hY m).stronglyMeasurable t)) hS hK
      (fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK1 s ω)⟩)
    calc P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y n t ω - Y m t ω) 𝓕 P t ω‖ₑ}
        ≤ P {ω | ε₁ ≤ ⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) U X 𝓕 P t ω‖ₑ} := by
          refine measure_mono_ae ?_
          filter_upwards [h_assoc] with ω hω h
          exact (min_le_left _ _).trans (h.trans_eq (by simp_rw [hω]; rfl))
      _ ≤ η * P univ / ε₁ ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
          ∫⁻ s in Ioc ⊥ T, ‖U s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} :=
          ProbabilityTheory.measure_le_iSup_stochIntegral_le hX.isRightContinuous
            hX.stronglyMeasurable hA hU T hε₁.ne' hε₁_top η
      _ ≤ η * P univ / ε₁ ^ 2 + P {ω | η ≤ C (min n m) ω} := by
          refine add_le_add le_rfl (measure_mono fun ω (hω : η ≤ _) ↦
            show η ≤ C (min n m) ω from hω.trans ?_)
          refine mul_le_mul' le_rfl (lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le ?_ 2)
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hU_le s ω)
  -- choice of the level `η`
  have h_tend : Tendsto (fun k : ℕ ↦ (k : ℝ≥0∞)⁻¹ * P univ / ε₁ ^ 2) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (measure_ne_top P univ)) (b := P univ)
    rw [zero_mul] at h1
    have h2 := ENNReal.Tendsto.div_const h1 (Or.inr (pow_ne_zero 2 hε₁.ne')) (b := ε₁ ^ 2)
    rwa [ENNReal.zero_div] at h2
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨k, hk⟩ := (h_tend.eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
  have hη : 0 < (k : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hP hη).eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne')))
  filter_upwards [eventually_ge_atTop (N, N)] with p hp
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hK1 ↦ ?_
  calc _ ≤ _ := h_bound p.1 p.2 K hK hK1 _
    _ ≤ δ / 2 + δ / 2 := add_le_add hk.le (hN _ (le_min hp.1 hp.2)).le
    _ = δ := ENNReal.add_halves δ

/-- **The integrands of control processes belong to `L(X)`**: let `X` be a semimartingale with
values in a finite-dimensional inner product space and `A` a control process of `X` for the real
integrands. A real predictable process integrable with respect to `A` is integrable for a
decomposition of `X`. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_isControlIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) :
    IsDecompositionIntegrable V X 𝓕 P := by
  set b := stdOrthonormalBasis ℝ F
  refine (hX.isDecompositionIntegrable_iff_forall_inner b hV.isStronglyPredictable).2 fun i ↦ ?_
  -- each coordinate is a real semimartingale controlled by `A`
  have hXi : IsSemimartingale (fun t ω ↦ inner ℝ (b i) (X t ω)) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (b i))
  have hAi : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      (fun t ω ↦ inner ℝ (b i) (X t ω)) A 𝓕 P :=
    hA.continuousLinearMap_comp (innerSL ℝ (b i)) (by rw [innerSL_apply_norm, b.orthonormal.1 i])
  choose Y hY hY_eq using fun n : ℕ ↦ hXi.exists_isSemimartingale_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hV.isStronglyPredictable.ite_abs_le n)
    fun _ _ ↦ Real.norm_ite_abs_le_le n.cast_nonneg
  exact (hXi.isDecompositionIntegrable_iff_cauchyEmery hV.isStronglyPredictable hY hY_eq).2
    (hXi.cauchyEmery_of_isControlIntegrable hAi hV hY hY_eq)

/-- **`X`-integrable processes are integrable for a decomposition**: in finite dimension, a real
process integrable with respect to some control process of the semimartingale `X` is integrable for
a decomposition of `X`. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_isStochIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V X 𝓕 P) :
    IsDecompositionIntegrable V X 𝓕 P := by
  obtain ⟨A, hA, hVA⟩ := hV
  exact hX.isDecompositionIntegrable_of_isControlIntegrable hA hVA

/-- **The integrands of control processes are integrable**: in finite dimension, a real process
integrable with respect to some control process of the semimartingale `X` is integrable with
respect to `X`, and its integral is the integral with respect to control processes. -/
theorem IsSemimartingale.isSemimartIntegrable_of_isStochIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t,
        (V ●[𝓕, P] X) t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P t ω := by
  have h := (hX.isSemimartIntegrable_of_isDecompositionIntegrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hX.isDecompositionIntegrable_of_isStochIntegrable hV)).1
  exact ⟨h, hX.semimartIntegral_eq_stochIntegral h hV⟩

/-- **Sums of integrands of different control processes**: in finite dimension, for real processes
`V₁` and `V₂` integrable with respect to possibly different control processes of the semimartingale
`X`, `V₁ + V₂` is integrable with respect to `X` and `∫ (V₁ + V₂) dX = ∫ V₁ dX + ∫ V₂ dX`, up to
indistinguishability, the integrals on the right being integrals with respect to control
processes. -/
theorem IsSemimartingale.ae_semimartIntegral_add_of_isStochIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P) {V₁ V₂ : ι → Ω → ℝ}
    (hV₁ : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V₁ X 𝓕 P)
    (hV₂ : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V₂ X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (V₁ + V₂) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((V₁ + V₂) ●[𝓕, P] X) t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V₁ X 𝓕 P t ω
          + stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V₂ X 𝓕 P t ω := by
  obtain ⟨h₁, e₁⟩ := hX.isSemimartIntegrable_of_isStochIntegrable hV₁
  obtain ⟨h₂, e₂⟩ := hX.isSemimartIntegrable_of_isStochIntegrable hV₂
  obtain ⟨h, e⟩ := h₁.add hX h₂
  refine ⟨h, ?_⟩
  filter_upwards [e, e₁, e₂] with ω h₀ h₁ h₂ t
  rw [h₀ t, h₁ t, h₂ t]

end ProbabilityTheory
