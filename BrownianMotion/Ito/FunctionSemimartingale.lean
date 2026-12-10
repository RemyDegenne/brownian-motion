/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.FormulaTrace
public import BrownianMotion.Integral.Associativity
public import BrownianMotion.Integral.Stopping
public import BrownianMotion.Semimartingale.QuasimartingaleSemimartingale
public import BrownianMotion.Semimartingale.Stability
public import BrownianMotion.StochasticIntegral.LocalizingLeastGE

/-!
# Functions of class `C²` of semimartingales are semimartingales

Let `X` be a semimartingale with values in a Hilbert space `F` and `f : F → ℝ` a function of class
`C²`. Then `f (X)` is a semimartingale. By Itô's formula,
`f (X_t) = f (X_⊥) + ∫_{(⊥, t]} Df (X₋) dX + ½ ∫_{(⊥, t]} D²f (X₋) d[[X]] + ∑_{s ≤ t} (…)`,
in which the last two terms have paths of locally bounded variation. The stochastic integral of the
left limits of an adapted càdlàg process is a semimartingale: its integrand is locally bounded, and
we localize the semimartingale property of the stochastic integral of a bounded integrand.

## Main statements

* `IsSemimartingale.exists_isSemimartingale_stochIntegral_leftLimProcess`: for an adapted process
  `Y` with càdlàg paths, `∫ B (Y₋, dX)` is indistinguishable from a semimartingale.
* `isSemimartingale_of_ae_locallyBoundedVariationOn`: an adapted càdlàg process whose paths have
  almost surely locally bounded variation is a semimartingale.
* `IsSemimartingale.isSemimartingale_comp`: `f (X)` is a semimartingale for `f` of class `C²`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 27.2.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

section BotValue

/-! ### The stochastic integral does not see the value of the integrand at `⊥` -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V V' : ι → Ω → E}

-- TODO: move to `BrownianMotion/Integral/Construction.lean`
/-- An approximating sequence for `V` is an approximating sequence for every predictable process
which agrees with `V` at all times `t > ⊥`. -/
lemma IsApproxSeq.congr_of_bot_lt {W : ℕ → SimpleProcess E 𝓕} (h : IsApproxSeq B X A V W P)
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

variable [IsFiniteMeasure P] [CompleteSpace G]

-- TODO: move to `BrownianMotion/Integral/Construction.lean`
/-- **The stochastic integral does not depend on the value of the integrand at `⊥`**: if `V` is
`X`-integrable and `V'` is a predictable process which agrees with `V` at all times `t > ⊥`, then
`V'` is `X`-integrable and the integrals of `V` and `V'` are indistinguishable. -/
theorem stochIntegral_congr_of_bot_lt (hX_rc : ∀ ω, IsRightContinuous (X · ω))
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

end BotValue

section Modification

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [Zero E]

-- TODO: move to `BrownianMotion/StochasticIntegral/Locally.lean`
/-- For a complete filtration, an adapted process with almost surely càdlàg paths is
indistinguishable from an adapted process with càdlàg paths. -/
lemma exists_stronglyAdapted_isCadlag_ae_eq [𝓕.IsComplete P] {I : ι → Ω → E}
    (hI : StronglyAdapted 𝓕 I) (hI_cadlag : ∀ᵐ ω ∂P, IsCadlag (I · ω)) :
    ∃ I' : ι → Ω → E, StronglyAdapted 𝓕 I' ∧ (∀ ω, IsCadlag (I' · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, I' t ω = I t ω := by
  classical
  obtain ⟨N, hN_sub, -, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hI_cadlag)
  refine ⟨fun t ω ↦ if ω ∈ N then 0 else I t ω, fun t ↦ stronglyMeasurable_const.ite
    (Filtration.IsComplete.measurableSet_of_null hN0 t) (hI t), fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
      exact IsCadlag.const
    · simp only [hω, ite_false]
      exact not_not.1 fun h ↦ hω (hN_sub h)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp [hω]

end Modification

section LeftLimit

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E] {Y : ι → Ω → E} {ω : Ω} {t : ι}

-- TODO: move to `BrownianMotion/StochasticIntegral/LeftLimitProcess.lean`
/-- The left value at `t ≠ ⊥` of a process whose path has a left limit at `t` obeys the bounds of
the path on `Iio t`. -/
lemma norm_leftLimProcess_le (ht : t ≠ ⊥) (hY : ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) {C : ℝ}
    (hC : ∀ u < t, ‖Y u ω‖ ≤ C) :
    ‖leftLimProcess Y t ω‖ ≤ C := by
  by_cases h : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := h
    rw [leftLimProcess_of_covBy hs]
    exact hC s hs.lt
  · push Not at h
    obtain ⟨l, hl⟩ := hY
    have : (𝓝[<] t).NeBot := by
      rw [neBot_iff, ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists]
      exact ⟨fun h_bot ↦ ht h_bot.eq_bot, fun s hs ↦ h s hs⟩
    rw [tendsto_leftLimProcess_of_not_covBy ht h hl]
    exact le_of_tendsto hl.norm (eventually_nhdsWithin_of_forall fun u hu ↦ hC u hu)

end LeftLimit

section JumpSum

variable {ι H : Type*} [LinearOrder ι] [NormedAddCommGroup H]

-- TODO: move to `BrownianMotion/Ito/Pathwise.lean`
/-- For `s ≤ t`, the difference of the sums over `Iic t` and `Iic s` is the sum over `Ioc s t`. -/
lemma tsum_Iic_sub_tsum_Iic {φ : ι → H} {s t : ι} (hs : Summable ((Set.Iic s).indicator φ))
    (ht : Summable ((Set.Iic t).indicator φ)) (hst : s ≤ t) :
    ∑' u : Set.Iic t, φ u - ∑' u : Set.Iic s, φ u = ∑' u, (Set.Ioc s t).indicator φ u := by
  rw [_root_.tsum_subtype, _root_.tsum_subtype, ← ht.tsum_sub hs]
  congr 1
  ext u
  simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioc]
  by_cases hus : u ≤ s
  · simp [hus, hus.trans hst, not_lt.2 hus]
  · by_cases hut : u ≤ t
    · simp [hus, hut, not_le.1 hus]
    · simp [hus, hut]

variable [CompleteSpace H]

/-- The partial sums `t ↦ ∑_{s ≤ t} g s` of a function which is absolutely summable on every
`Iic T` have locally bounded variation. -/
lemma locallyBoundedVariationOn_tsum_Iic {g : ι → H}
    (hg : ∀ T : ι, Summable fun s : Set.Iic T ↦ ‖g s‖) :
    LocallyBoundedVariationOn (fun t : ι ↦ ∑' s : Set.Iic t, g s) Set.univ := by
  have hsum (T : ι) : Summable ((Set.Iic T).indicator g) :=
    summable_subtype_iff_indicator.1 (hg T).of_norm
  have hsumn (T : ι) : Summable ((Set.Iic T).indicator fun s ↦ ‖g s‖) :=
    summable_subtype_iff_indicator.1 (hg T)
  have hsumn' {s t : ι} : Summable ((Set.Ioc s t).indicator fun s ↦ ‖g s‖) :=
    Summable.of_nonneg_of_le (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) u)
      (fun u ↦ Set.indicator_le_indicator_of_subset Set.Ioc_subset_Iic_self
        (fun _ ↦ norm_nonneg _) u) (hsumn t)
  have h_inc (s t : ι) (hst : s ≤ t) : ∑' u : Set.Iic t, ‖g u‖ - ∑' u : Set.Iic s, ‖g u‖
      = ∑' u, (Set.Ioc s t).indicator (fun u ↦ ‖g u‖) u :=
    tsum_Iic_sub_tsum_Iic (hsumn s) (hsumn t) hst
  refine locallyBoundedVariationOn_of_norm_sub_le (h := fun t : ι ↦ ∑' s : Set.Iic t, ‖g s‖)
    (fun s t hst ↦ ?_) fun s t hst ↦ ?_
  · have := h_inc s t hst
    have : 0 ≤ ∑' u, (Set.Ioc s t).indicator (fun u ↦ ‖g u‖) u :=
      tsum_nonneg fun u ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) u
    linarith
  · rw [tsum_Iic_sub_tsum_Iic (hsum s) (hsum t) hst, h_inc s t hst]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun u ↦ ?_)
    · exact hsumn'.congr fun u ↦ (norm_indicator_eq_indicator_norm g u).symm
    · exact norm_indicator_eq_indicator_norm g u

end JumpSum

section FiniteVariation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [OrderTopology ι] [PolishSpace ι] [IsFiniteMeasure P] [NormedSpace ℝ F] [CompleteSpace F] in
/-- For a complete filtration, an adapted process with càdlàg paths which almost surely have locally
bounded variation is indistinguishable from an adapted process of finite variation. -/
lemma exists_hasFiniteVariation_ae_eq {A : ι → Ω → F} (hA : StronglyAdapted 𝓕 A)
    (hA_cadlag : ∀ ω, IsCadlag (A · ω))
    (hA_bv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (A · ω) Set.univ) :
    ∃ A' : ι → Ω → F, StronglyAdapted 𝓕 A' ∧ HasFiniteVariation A' ∧
      ∀ᵐ ω ∂P, ∀ t, A' t ω = A t ω := by
  classical
  obtain ⟨N, hN_sub, -, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hA_bv)
  refine ⟨fun t ω ↦ if ω ∈ N then 0 else A t ω, fun t ↦ stronglyMeasurable_const.ite
    (Filtration.IsComplete.measurableSet_of_null hN0 t) (hA t), ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩, ?_⟩
  · by_cases hω : ω ∈ N
    · simp [hω]
    · simpa [hω] using (hA_cadlag ω).isRightContinuous
  · by_cases hω : ω ∈ N
    · simpa [hω] using locallyBoundedVariationOn_of_norm_sub_le (g := fun _ : ι ↦ (0 : F))
        (h := fun _ ↦ 0) monotone_const (by simp)
    · simpa [hω] using not_not.1 fun h ↦ hω (hN_sub h)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp [hω]

-- TODO: move to `BrownianMotion/Semimartingale/QuasimartingaleSemimartingale.lean`, next to
-- `IsSemimartingale.of_indistinguishable`
/-- For a complete filtration, an adapted process with càdlàg paths which almost surely have locally
bounded variation is a semimartingale. -/
theorem isSemimartingale_of_ae_locallyBoundedVariationOn {A : ι → Ω → F}
    (hA : StronglyAdapted 𝓕 A) (hA_cadlag : ∀ ω, IsCadlag (A · ω))
    (hA_bv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (A · ω) Set.univ) :
    IsSemimartingale A 𝓕 P := by
  obtain ⟨A', hA', hA'_fv, hA'A⟩ := exists_hasFiniteVariation_ae_eq hA hA_cadlag hA_bv
  refine IsSemimartingale.of_indistinguishable (hA'_fv.isSemimartingale (P := P) hA') hA
    hA_cadlag ?_
  filter_upwards [hA'A] with ω hω t
  exact (hω t).symm

end FiniteVariation

section Localization

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

/-- **Localization of the integral of a left-limit process**: for an adapted process `Y` with
càdlàg paths and `τ_n = inf {t | ‖Y_t‖ ≥ n}`, the process `1_{τ_n > ⊥} I^{τ_n}`, for any version
`I` of `∫ B (Y₋, dX)`, is indistinguishable from the integral of a predictable process bounded by
`n`, namely `1_{]]⊥, τ_n]]} Y₋`. -/
lemma IsSemimartingale.exists_stochIntegral_eq_stopIndicator_leftLimProcess
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → E} (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (B : E →L[ℝ] F →L[ℝ] G) {I : ι → Ω → G}
    (hI : ∀ᵐ ω ∂P, ∀ t, I t ω = stochIntegral B (leftLimProcess Y) X 𝓕 P t ω) (n : ℕ) :
    ∃ W : ι → Ω → E, IsStronglyPredictable 𝓕 W ∧ (∀ t ω, ‖W t ω‖ ≤ n) ∧
      ∀ᵐ ω ∂P, ∀ t, stochIntegral B W X 𝓕 P t ω
        = MeasureTheory.stopIndicator (leastGE (fun t ω ↦ ‖Y t ω‖) n) I t ω := by
  classical
  set V := leftLimProcess Y
  set τ : Ω → WithTop ι := leastGE (fun t ω ↦ ‖Y t ω‖) n
  have hV : IsStochIntegrable B V X 𝓕 P := hX.isStochIntegrable_leftLimProcess hY hY_cadlag B
  have hV_pred : IsStronglyPredictable 𝓕 V :=
    hY.isStronglyPredictable_leftLimProcess_of_isCadlag hY_cadlag
  have hτ : IsStoppingTime 𝓕 τ := (isLocalizingSequence_leastGE 𝓕 (fun t ↦ (hY t).norm)
    (fun ω ↦ (hY_cadlag ω).continuous_comp continuous_norm) (P := P)).isStoppingTime n
  -- the integrand `1_{]]⊥, τ]]} Y₋`, bounded by `n`
  set U : ι → Ω → E := fun t ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0
  set W : ι → Ω → E := fun t ω ↦ if ⊥ < t then U t ω else 0
  have hU : IsStochIntegrable B U X 𝓕 P := by
    obtain ⟨A, hA, hVA⟩ := hV
    exact ⟨A, hA, hVA.ite_le hτ⟩
  have hW_pred : IsStronglyPredictable 𝓕 W := by
    refine StronglyMeasurable.ite ?_ (hV_pred.ite_le hτ) stronglyMeasurable_const
    have : {p : ι × Ω | ⊥ < p.1} = Set.Ioi ⊥ ×ˢ Set.univ := by
      ext p
      simp
    rw [this]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  have hW_le (t : ι) (ω : Ω) : ‖W t ω‖ ≤ n := by
    simp only [W, U]
    split_ifs with h1 h2
    · refine norm_leftLimProcess_le h1.ne' ((hY_cadlag ω).tendsto_nhdsLT t) fun u hu ↦ ?_
      have hlt : (u : WithTop ι) < τ ω := (WithTop.coe_lt_coe.2 hu).trans_le h2
      have h_not := Function.notMem_of_lt_hittingAfter (bot_le (a := u)) hlt
      simp only [Set.mem_Ici, not_le] at h_not
      exact h_not.le
    all_goals simp
  refine ⟨W, hW_pred, hW_le, ?_⟩
  have h1 := hX.ae_stoppedProcess_stochIntegral hV hτ
  have h2 := (stochIntegral_congr_of_bot_lt hX.isRightContinuous hX.stronglyMeasurable hU hW_pred
    fun t ht ω ↦ by simp [W, ht]).2
  filter_upwards [hI, h1, h2] with ω hIω h1ω h2ω t
  rw [h2ω t, ← h1ω t, stopIndicator_apply]
  split_ifs with hpos
  · rw [hIω]
    rfl
  · have h_bot : τ ω = ⊥ := not_bot_lt_iff.1 hpos
    simp [MeasureTheory.stoppedProcess, h_bot, ← WithTop.coe_bot]

/-- **The stochastic integral of a locally bounded integrand is a semimartingale**: for an adapted
process `Y` with càdlàg paths, `∫ B (Y₋, dX)` is indistinguishable from a semimartingale. The
integrand `Y₋` is bounded by `n` on the stochastic interval `]]⊥, τ_n]]`, where
`τ_n = inf {t | ‖Y_t‖ ≥ n}`, and the semimartingale property is local. -/
theorem IsSemimartingale.exists_isSemimartingale_stochIntegral_leftLimProcess
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → E} (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ Z : ι → Ω → G, IsSemimartingale Z 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral B (leftLimProcess Y) X 𝓕 P t ω := by
  have hV := hX.isStochIntegrable_leftLimProcess hY hY_cadlag B
  -- an adapted càdlàg version of the integral
  obtain ⟨Z, hZ, hZ_cadlag, hZI⟩ := exists_stronglyAdapted_isCadlag_ae_eq
    (stronglyAdapted_stochIntegral (B := B) (V := leftLimProcess Y) (P := P) hX.stronglyAdapted)
    (hX.ae_isCadlag_stochIntegral hV)
  refine ⟨Z, isSemimartingale_of_locally hZ hZ_cadlag ?_, hZI⟩
  -- localization along `τ_n = inf {t | ‖Y_t‖ ≥ n}`
  have hτ := isLocalizingSequence_leastGE 𝓕 (fun t ↦ (hY t).norm)
    (fun ω ↦ (hY_cadlag ω).continuous_comp continuous_norm) (P := P)
  refine ⟨_, hτ, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_eq_stopIndicator]
  obtain ⟨W, hW_pred, hW_le, hW⟩ :=
    hX.exists_stochIntegral_eq_stopIndicator_leftLimProcess hY hY_cadlag B hZI n
  obtain ⟨Ψ, hΨ, hΨW⟩ := hX.exists_isSemimartingale_stochIntegral (B := B) hW_pred hW_le
  refine IsSemimartingale.of_indistinguishable hΨ
    (stronglyAdapted_stopIndicator hZ (fun ω ↦ (hZ_cadlag ω).isRightContinuous)
      (hτ.isStoppingTime n)) (isCadlag_stopIndicator hZ_cadlag (hτ.isStoppingTime n)) ?_
  filter_upwards [hW, hΨW] with ω hWω hΨω t
  rw [hΨω t, hWω t]

end Localization

section Function

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

/-- **A function of class `C²` of a semimartingale is a semimartingale**: for a semimartingale `X`
with values in a Hilbert space and `f : F → ℝ` of class `C²`, `f (X)` is a semimartingale. -/
theorem IsSemimartingale.isSemimartingale_comp (hX : IsSemimartingale X 𝓕 P) {f : F → ℝ}
    (hf : ContDiff ℝ 2 f) :
    IsSemimartingale (fun t ω ↦ f (X t ω)) 𝓕 P := by
  classical
  have hf0 : Continuous f := hf.continuous
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  have hΦ : Continuous fun x ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) x) :=
    (BilinFormSpace.of F).continuous.comp hD2
  set r : F → F → ℝ := fun a c ↦ f c - f a - fderiv ℝ f a (c - a)
    - fderiv ℝ (fderiv ℝ f) a (c - a) (c - a) / 2
  have hr : ∀ K : Set F, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ c ∈ K, ‖c - a‖ ≤ δ →
      ‖r a c‖ ≤ ε * ‖c - a‖ ^ 2 := hf.norm_taylorRemainder_fderiv_le
  -- the stochastic integral is a semimartingale
  set Y₁ : ι → Ω → F →L[ℝ] ℝ := fun s ω ↦ fderiv ℝ f (X s ω)
  have hY₁ : StronglyAdapted 𝓕 Y₁ := fun s ↦ hD1.comp_stronglyMeasurable (hX.stronglyAdapted s)
  have hY₁_cadlag (ω : Ω) : IsCadlag (Y₁ · ω) := (hX.isCadlag ω).continuous_comp hD1
  have hY₁_eq : leftLimProcess Y₁ = fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω) := by
    funext s ω
    exact leftLimProcess_comp_apply hD1 ((hX.isCadlag ω).tendsto_nhdsLT s)
  obtain ⟨Z, hZ, hZI⟩ := hX.exists_isSemimartingale_stochIntegral_leftLimProcess hY₁ hY₁_cadlag
    (ContinuousLinearMap.apply ℝ ℝ).flip
  rw [hY₁_eq] at hZI
  -- the remaining part has paths of locally bounded variation, by Itô's formula
  set A : ι → Ω → ℝ := fun t ω ↦ f (X t ω) - Z t ω
  have hA : StronglyAdapted 𝓕 A := fun t ↦
    (hf0.comp_stronglyMeasurable (hX.stronglyAdapted t)).sub (hZ.stronglyAdapted t)
  have hA_cadlag (ω : Ω) : IsCadlag (A · ω) :=
    ((hX.isCadlag ω).continuous_comp hf0).sub (hZ.isCadlag ω)
  have hA_bv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (A · ω) Set.univ := by
    filter_upwards [hX.ae_itoFormula_hilbert_forall hf, hZI, hX.ae_jumpSqSum_lt_top,
      hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation] with ω hito hZω hjump ⟨hrc, hbv⟩
    set g : ι → ℝ := fun s ↦ f (X s ω) - f (leftLimProcess X s ω)
      - fderiv ℝ f (leftLimProcess X s ω) (Δ (X · ω) s)
      - fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω) (Δ (X · ω) s) (Δ (X · ω) s) / 2
    have hg_eq (s : ι) : g s = r (X s ω - Δ (X · ω) s) (X s ω) := by
      simp only [g, r, leftLimProcess_apply, sub_sub_cancel]
    have hg_sum (T : ι) : Summable fun s : Set.Iic T ↦ ‖g s‖ :=
      ((hX.isCadlag ω).summable_norm_of_isLittleO T hr
        (summable_norm_jump_sq (hjump T).ne)).congr fun s ↦ by rw [hg_eq]
    set Q : ι → ℝ := fun t ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
      (fun s ↦ BilinFormSpace.of F (fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)))
      (semimartTraceQuadVariation X 𝓕 P · ω) t
    have hQ : LocallyBoundedVariationOn Q Set.univ :=
      locallyBoundedVariationOn_stieltjesIntegral hbv hrc fun T ↦
        (integrable_sub_jump_stieltjesMeasureIic hbv hrc ((hX.isCadlag ω).continuous_comp hΦ)
          T).congr (ae_of_all _ fun s ↦
            leftLimProcess_comp_apply hΦ ((hX.isCadlag ω).tendsto_nhdsLT s))
    have h_eq : (A · ω) = fun t ↦ (f (X ⊥ ω) + ((fun x : ℝ ↦ (2 : ℝ)⁻¹ • x) ∘ Q) t)
        + ∑' s : Set.Iic t, g s := by
      funext t
      simp only [A, Function.comp_apply, smul_eq_mul]
      rw [hito t, hZω t]
      ring
    rw [h_eq]
    exact LocallyBoundedVariationOn.add (LocallyBoundedVariationOn.add
      (monotoneOn_const : MonotoneOn (fun _ : ι ↦ f (X ⊥ ω)) Set.univ).locallyBoundedVariationOn
      ((lipschitzWith_smul (2 : ℝ)⁻¹).comp_locallyBoundedVariationOn hQ))
      (locallyBoundedVariationOn_tsum_Iic hg_sum)
  have h_sum : (fun t ω ↦ f (X t ω)) = Z + A := by
    ext t ω
    simp [A]
  rw [h_sum]
  exact hZ.add (isSemimartingale_of_ae_locallyBoundedVariationOn hA hA_cadlag hA_bv)

end Function

end ProbabilityTheory

section Examples

open ProbabilityTheory
open scoped NNReal

variable {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartingale (fun t ω ↦ ‖X t ω‖ ^ 2) 𝓕 P :=
  hX.isSemimartingale_comp (contDiff_norm_sq ℝ)

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {f : F → ℝ} (hf : ContDiff ℝ 2 f) :
    IsSemimartingale (fun t ω ↦ f (X t ω)) 𝓕 P :=
  hX.isSemimartingale_comp hf

end Examples
