/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SquareIntegrable.Density
public import BrownianMotion.SquareIntegrable.QuadVariationHilbert
public import BrownianMotion.StochasticIntegral.ElementaryIntegral

/-! # The isometric stochastic integral against a square-integrable martingale

Let `M` be a square-integrable martingale with values in a Hilbert space `F`, and let
`B : E →L[ℝ] F →L[ℝ] G` be a continuous bilinear map into a Hilbert space `G`. For a simple process
`V`, the elementary integral `V ●[B] M` is a square-integrable martingale and
`E[‖(V ●[B] M)_t‖²] ≤ ‖B‖² E[∫_{[⊥, t]} ‖V_s‖² d⟨M⟩_s]`, with equality if `‖B v x‖ = ‖v‖ ‖x‖` for
all `v, x` (for example for the scalar multiplication). Since simple processes are dense in
`L2M E M P 𝓕`, the elementary integral extends to a continuous linear map from `L2M E M P 𝓕` to the
Hilbert space of square-integrable martingales with values in `G`, of norm at most `‖B‖`.

## Main definitions

* `ProbabilityTheory.SimpleProcess.integralL2ₗ B hM`: the elementary integral against `M`, as a
  linear map from simple processes to square-integrable martingales.
* `ProbabilityTheory.stochasticIntegralL2 B hM`: the stochastic integral against `M`, as a
  continuous linear map from `L2M E M P 𝓕` to `SquareIntegrable G P 𝓕`.

## Main statements

* `ProbabilityTheory.SimpleProcess.integral_apply_sub_integral_apply`: on an interval `(u', u]`
  which contains no endpoint of the intervals of `V`, the increment of `V ●[B] X` is
  `B V_u (X_u - X_u')`.
* `ProbabilityTheory.SimpleProcess.lintegral_enorm_integral_sq_le`: the isometry inequality
  `E[‖(V ●[B] M)_t‖²] ≤ ‖B‖² E[∫_{[⊥, t]} ‖V_s‖² d⟨M⟩_s]`.
* `ProbabilityTheory.SimpleProcess.lintegral_enorm_integral_sq_eq`: the Itô isometry
  `E[‖(V ●[B] M)_t‖²] = E[∫_{[⊥, t]} ‖V_s‖² d⟨M⟩_s]` if `‖B v x‖ = ‖v‖ ‖x‖`.
* `ProbabilityTheory.SimpleProcess.isSquareIntegrable_integral`: `V ●[B] M` is a square-integrable
  martingale.
* `ProbabilityTheory.stochasticIntegralL2_toL2Predictable`: the stochastic integral of a simple
  process is its elementary integral.
* `ProbabilityTheory.norm_stochasticIntegralL2_le`: the stochastic integral has norm at most `‖B‖`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §18 and §20-22.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VI, §2.
-/

@[expose] public section

open MeasureTheory Filter Function
open scoped ENNReal

/-- A finite sum of càdlàg functions is càdlàg. -/
lemma IsCadlag.finsetSum {α X Y : Type*} [TopologicalSpace X] [PartialOrder X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset α) {f : α → X → Y}
    (hf : ∀ a ∈ s, IsCadlag (f a)) :
    IsCadlag (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsCadlag.const
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

namespace ProbabilityTheory

namespace SimpleProcess

section Increment

/-! ### Increments of the elementary integral between consecutive endpoints -/

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G} {V : SimpleProcess E 𝓕} {u' u s : ι}

omit [OrderBot ι] in
/-- If `a` and `b` are not in `(u', u)`, then a point `s ∈ (u', u]` belongs to `(a, b]` if and only
if `u` does. -/
private lemma mem_Ioc_iff_of_notMem_Ioo {a b : ι} (hs : s ∈ Set.Ioc u' u)
    (ha : a ∉ Set.Ioo u' u) (hb : b ∉ Set.Ioo u' u) :
    s ∈ Set.Ioc a b ↔ u ∈ Set.Ioc a b := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ha hb
  simp only [Set.mem_Ioc] at hs ⊢
  constructor
  · rintro ⟨has, hsb⟩
    refine ⟨has.trans_le hs.2, ?_⟩
    rcases hb with hb | hb
    · exact absurd (hs.1.trans_le hsb) hb.not_gt
    · exact hb
  · rintro ⟨hau, hub⟩
    refine ⟨?_, hs.2.trans hub⟩
    rcases ha with ha | ha
    · exact ha.trans_lt hs.1
    · exact absurd hau ha.not_gt

/-- If no endpoint of the intervals of `V` lies in `(u', u)`, then `V` is constant on `(u', u]`. -/
lemma apply_eq_of_mem_Ioc
    (h_supp : ∀ p ∈ V.value.support, p.1 ∉ Set.Ioo u' u ∧ p.2 ∉ Set.Ioo u' u)
    (hs : s ∈ Set.Ioc u' u) (ω : Ω) :
    V s ω = V u ω := by
  have hs_bot : s ≠ ⊥ := (bot_le.trans_lt hs.1).ne'
  have hu_bot : u ≠ ⊥ := (bot_le.trans_lt (hs.1.trans_le hs.2)).ne'
  rw [apply_eq, apply_eq, Set.indicator_of_notMem (by simpa using hs_bot),
    Set.indicator_of_notMem (by simpa using hu_bot)]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Set.indicator_apply, mem_Ioc_iff_of_notMem_Ioo hs (h_supp p hp).1 (h_supp p hp).2]

/-- If no endpoint of the intervals of `V` lies in `(u', u)` and `u' < u`, then `V u` is
`𝓕 u'`-measurable. -/
lemma stronglyMeasurable_apply_of_notMem_Ioo (hu : u' < u)
    (h_supp : ∀ p ∈ V.value.support, p.1 ∉ Set.Ioo u' u ∧ p.2 ∉ Set.Ioo u' u) :
    StronglyMeasurable[𝓕 u'] (V u) := by
  have hu_bot : u ≠ ⊥ := (bot_le.trans_lt hu).ne'
  have h_eq : V u = fun ω ↦ ∑ p ∈ V.value.support, (Set.Ioc p.1 p.2).indicator
      (fun _ ↦ V.value p ω) u := by
    ext ω
    rw [apply_eq, Set.indicator_of_notMem (by simpa using hu_bot), zero_add]
    rfl
  rw [h_eq]
  refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
  by_cases hup : u ∈ Set.Ioc p.1 p.2
  · simp only [Set.indicator_of_mem hup]
    have hp1 : p.1 ≤ u' := by
      have h := (h_supp p hp).1
      simp only [Set.mem_Ioo, not_and_or, not_lt] at h
      exact h.resolve_right hup.1.not_ge
    exact (V.stronglyMeasurable_value p).mono (𝓕.mono hp1)
  · simp only [Set.indicator_of_notMem hup]
    exact stronglyMeasurable_const

/-- If no endpoint of the intervals of `V` lies in `(u', u)` and `u' < u`, then the increment of the
elementary integral `V ●[B] X` between `u'` and `u` is `B (V u) (X u - X u')`. -/
lemma integral_apply_sub_integral_apply (X : ι → Ω → F) (hu : u' < u)
    (h_supp : ∀ p ∈ V.value.support, p.1 ∉ Set.Ioo u' u ∧ p.2 ∉ Set.Ioo u' u) (ω : Ω) :
    (V ●[B] X) u ω - (V ●[B] X) u' ω = B (V u ω) (X u ω - X u' ω) := by
  have hu_bot : u ≠ ⊥ := (bot_le.trans_lt hu).ne'
  rw [integral_apply_eq_sum, integral_apply_eq_sum, ← Finset.sum_sub_distrib, apply_eq,
    Set.indicator_of_notMem (by simpa using hu_bot), zero_add, Finsupp.sum, map_sum,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp12 := V.le_of_mem_support_value p hp
  have h1 := (h_supp p hp).1
  have h2 := (h_supp p hp).2
  simp only [Set.mem_Ioo, not_and_or, not_lt] at h1 h2
  rw [← map_sub]
  rcases le_or_gt u p.1 with hup | hpu
  · -- the interval `(p.1, p.2]` is after `u`
    rw [Set.indicator_of_notMem (fun (h : u ∈ Set.Ioc p.1 p.2) ↦ h.1.not_ge hup), map_zero,
      _root_.zero_apply, min_eq_right (hup.trans hp12), min_eq_right hup,
      min_eq_right ((hu.le.trans hup).trans hp12), min_eq_right (hu.le.trans hup)]
    simp
  have hp1 : p.1 ≤ u' := h1.resolve_right hpu.not_ge
  rcases h2 with hp2 | hp2
  · -- the interval `(p.1, p.2]` is before `u'`
    rw [Set.indicator_of_notMem (fun (h : u ∈ Set.Ioc p.1 p.2) ↦ (hp2.trans_lt hu).not_ge h.2),
      map_zero,
      _root_.zero_apply, min_eq_left (hp2.trans hu.le), min_eq_left hp2,
      min_eq_left (hp1.trans hu.le), min_eq_left hp1]
    simp
  · -- the interval `(u', u]` is contained in `(p.1, p.2]`
    rw [Set.indicator_of_mem (show u ∈ Set.Ioc p.1 p.2 from ⟨hpu, hp2⟩), min_eq_right hp2,
      min_eq_right (hu.le.trans hp2), min_eq_left (hp1.trans hu.le), min_eq_left hp1,
      sub_sub_sub_cancel_right]

end Increment

section MemLp

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}

/-- The elementary integral of a simple process against a process with square-integrable values has
square-integrable values. -/
lemma memLp_integral_apply {X : ι → Ω → F} (hX : ∀ t, MemLp (X t) 2 P) (V : SimpleProcess E 𝓕)
    (t : ι) :
    MemLp ((V ●[B] X) t) 2 P := by
  have h_eq : (V ●[B] X) t = fun ω ↦ ∑ p ∈ V.value.support,
      B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) := by
    ext ω
    exact integral_apply_eq_sum V X t ω
  rw [h_eq]
  refine memLp_finsetSum (f := fun p ω ↦ B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω)) _
    fun p _ ↦ ?_
  have hX' : MemLp (fun ω ↦ X (min p.2 t) ω - X (min p.1 t) ω) 2 P := (hX _).sub (hX _)
  have hv : AEStronglyMeasurable (V.value p) P :=
    ((V.stronglyMeasurable_value p).mono (𝓕.le p.1)).aestronglyMeasurable
  refine hX'.of_le_mul (c := ‖B‖ * V.valueBound)
    (B.continuous₂.comp_aestronglyMeasurable₂ hv hX'.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  calc ‖B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω)‖
      ≤ ‖B‖ * ‖V.value p ω‖ * ‖X (min p.2 t) ω - X (min p.1 t) ω‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * V.valueBound * ‖X (min p.2 t) ω - X (min p.1 t) ω‖ := by
      gcongr
      exact V.value_le_valueBound p ω

end MemLp

section Cadlag

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G}

/-- The elementary integral of a process with càdlàg paths has càdlàg paths. -/
lemma isCadlag_integral {X : ι → Ω → F} (hX : ∀ ω, IsCadlag (X · ω)) (V : SimpleProcess E 𝓕)
    (ω : Ω) :
    IsCadlag ((V ●[B] X) · ω) := by
  have h_eq : (fun t ↦ (V ●[B] X) t ω) = fun t ↦ ∑ p ∈ V.value.support,
      B (V.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω) := by
    ext t
    exact integral_apply_eq_sum V X t ω
  have h_min (a : ι) : IsCadlag (fun t ↦ X (min a t) ω) :=
    (hX ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_left a h)
      (continuous_const.min continuous_id)
  rw [h_eq]
  exact IsCadlag.finsetSum _ fun p _ ↦
    ((h_min p.2).sub (h_min p.1)).continuous_comp (B (V.value p ω)).continuous

end Cadlag

section Isometry

/-! ### The isometry inequality for simple processes -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F}

private lemma eLpNorm_two_sq {α H : Type*} [NormedAddCommGroup H] {_ : MeasurableSpace α}
    {μ : Measure α} {f : α → H} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by simp) hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
  exact h

omit [IsFiniteMeasure P] in
private lemma lintegral_enorm_sq_eq {H : Type*} [NormedAddCommGroup H] {f : Ω → H}
    (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun ω ↦ by positivity)]
  congr with ω
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- If no endpoint of the intervals of `V` lies in `(u', u)` and `u' < u`, then
`E[‖V_u‖² ‖M_u - M_u'‖²] = E[∫_{(u', u]} ‖V_s‖² d⟨M⟩_s]`. -/
private lemma lintegral_mul_enorm_sub_sq (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕)
    {u' u : ι} (hu : u' < u)
    (h_supp : ∀ p ∈ V.value.support, p.1 ∉ Set.Ioo u' u ∧ p.2 ∉ Set.Ioo u' u) :
    ∫⁻ ω, ‖V u ω‖ₑ ^ 2 * ‖M u ω - M u' ω‖ₑ ^ 2 ∂P
      = ∫⁻ q in Set.Ioc u' u ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
  obtain ⟨C, hC⟩ := V.coe_bounded
  have hV : StronglyMeasurable[𝓕 u'] (V u) := V.stronglyMeasurable_apply_of_notMem_Ioo hu h_supp
  have hg : StronglyMeasurable[𝓕 u'] (fun ω ↦ ‖V u ω‖ ^ 2) := hV.norm.pow 2
  have hgC (ω : Ω) : |‖V u ω‖ ^ 2| ≤ C ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC u ω) 2
  have hg_meas : AEStronglyMeasurable (fun ω ↦ ‖V u ω‖ ^ 2) P :=
    (hg.mono (𝓕.le u')).aestronglyMeasurable
  have hg_bdd : ∀ᵐ ω ∂P, ‖‖V u ω‖ ^ 2‖ ≤ C ^ 2 := ae_of_all _ fun ω ↦ by
    simpa only [Real.norm_eq_abs] using hgC ω
  have h_int₁ : Integrable (fun ω ↦ ‖V u ω‖ ^ 2 * ‖M u ω - M u' ω‖ ^ 2) P :=
    (((hM.memLp_two u).sub (hM.memLp_two u')).integrable_norm_pow two_ne_zero).bdd_mul hg_meas
      hg_bdd
  have h_int₂ : Integrable (fun ω ↦ ‖V u ω‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ u ω - ⟨M; P, 𝓕⟩ₘ u' ω)) P :=
    ((hM.integrable_predQuadVariation u).sub (hM.integrable_predQuadVariation u')).bdd_mul
      hg_meas hg_bdd
  have h_ind_meas : Measurable ((Set.Ioc u' u ×ˢ Set.univ).indicator
      fun q : ι × Ω ↦ ‖V u q.2‖ₑ ^ 2) :=
    ((((hV.mono (𝓕.le u')).eNorm.pow_const 2).comp measurable_snd).indicator
      (measurableSet_Ioc.prod MeasurableSet.univ))
  calc ∫⁻ ω, ‖V u ω‖ₑ ^ 2 * ‖M u ω - M u' ω‖ₑ ^ 2 ∂P
      = ENNReal.ofReal (∫ ω, ‖V u ω‖ ^ 2 * ‖M u ω - M u' ω‖ ^ 2 ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal h_int₁ (ae_of_all _ fun ω ↦ by positivity)]
        congr with ω
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ = ENNReal.ofReal (∫ ω, ‖V u ω‖ ^ 2 * (⟨M; P, 𝓕⟩ₘ u ω - ⟨M; P, 𝓕⟩ₘ u' ω) ∂P) := by
        rw [hM.integral_mul_norm_sub_sq hu.le hg hgC]
    _ = ∫⁻ ω, ‖V u ω‖ₑ ^ 2 * ENNReal.ofReal (⟨M; P, 𝓕⟩ₘ u ω - ⟨M; P, 𝓕⟩ₘ u' ω) ∂P := by
        rw [ofReal_integral_eq_lintegral_ofReal h_int₂ (ae_of_all _ fun ω ↦ mul_nonneg
          (by positivity) (sub_nonneg.2 (monotone_predQuadVariation ω hu.le)))]
        congr with ω
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ∫⁻ ω, ∫⁻ s, (Set.Ioc u' u ×ˢ Set.univ).indicator (fun q ↦ ‖V u q.2‖ₑ ^ 2) (s, ω)
          ∂(stieltjesMeasureOfMono (⟨M; P, 𝓕⟩ₘ · ω)) ∂P := by
        congr with ω
        have h_eq : (fun s ↦ (Set.Ioc u' u ×ˢ Set.univ).indicator
            (fun q : ι × Ω ↦ ‖V u q.2‖ₑ ^ 2) (s, ω))
            = (Set.Ioc u' u).indicator (fun _ ↦ ‖V u ω‖ₑ ^ 2) := by
          ext s
          simp [Set.indicator_apply]
        rw [h_eq, lintegral_indicator_const measurableSet_Ioc,
          stieltjesMeasureOfMono_Ioc (monotone_predQuadVariation ω)
            (isRightContinuous_predQuadVariation M P 𝓕 ω)]
    _ = ∫⁻ q, (Set.Ioc u' u ×ˢ Set.univ).indicator (fun q ↦ ‖V u q.2‖ₑ ^ 2) q
          ∂(predQuadVariationMeasure M P 𝓕) :=
        (lintegral_predQuadVariationMeasure h_ind_meas).symm
    _ = ∫⁻ q in Set.Ioc u' u ×ˢ Set.univ, ‖V u q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) :=
        lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ) _
    _ = ∫⁻ q in Set.Ioc u' u ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) :=
        setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
          fun q hq ↦ by rw [V.apply_eq_of_mem_Ioc h_supp hq.1]

/-- Two-sided bounds on `E[‖(V ●[B] M)_t‖²]` in terms of `E[∫_{[⊥, t]} ‖V_s‖² d⟨M⟩_s]`, from
two-sided bounds on `B`. The proof is by induction on the number of endpoints of the intervals of
`V` before `t`, using the orthogonality of the increments of the martingale `V ●[B] M`. -/
private lemma lintegral_enorm_integral_sq_bounds (hM : IsSquareIntegrable M 𝓕 P)
    (V : SimpleProcess E 𝓕) {c₁ c₂ : ℝ≥0∞} (hB₁ : ∀ v x, c₁ * (‖v‖ₑ * ‖x‖ₑ) ≤ ‖B v x‖ₑ)
    (hB₂ : ∀ v x, ‖B v x‖ₑ ≤ c₂ * (‖v‖ₑ * ‖x‖ₑ)) (t : ι) :
    c₁ ^ 2 * ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕)
        ≤ ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P ∧
      ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P
        ≤ c₂ ^ 2 * ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2
          ∂(predQuadVariationMeasure M P 𝓕) := by
  classical
  set D : ι → ℝ≥0∞ := fun r ↦ ∫⁻ q in Set.Iic r ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2
    ∂(predQuadVariationMeasure M P 𝓕) with hD
  have hY : Martingale (V ●[B] M) 𝓕 P := V.martingale_integral hM.martingale
  have hY2 (r : ι) : MemLp ((V ●[B] M) r) 2 P := memLp_integral_apply hM.memLp_two V r
  -- the bounds hold at `⊥`, where both sides vanish
  have h_bot : c₁ ^ 2 * D ⊥ ≤ ∫⁻ ω, ‖(V ●[B] M) ⊥ ω‖ₑ ^ 2 ∂P ∧
      ∫⁻ ω, ‖(V ●[B] M) ⊥ ω‖ₑ ^ 2 ∂P ≤ c₂ ^ 2 * D ⊥ := by
    have hD0 : D ⊥ = 0 := by
      simp only [hD, Set.Iic_bot]
      refine setLIntegral_measure_zero _ _ ?_
      exact doleansMeasureOfMono_singleton_bot_prod _
    simp [hD0, integral_bot]
  -- the induction step, between two consecutive endpoints
  have h_step (u' u : ι) (hu : u' < u)
      (h_supp : ∀ p ∈ V.value.support, p.1 ∉ Set.Ioo u' u ∧ p.2 ∉ Set.Ioo u' u)
      (h : c₁ ^ 2 * D u' ≤ ∫⁻ ω, ‖(V ●[B] M) u' ω‖ₑ ^ 2 ∂P ∧
        ∫⁻ ω, ‖(V ●[B] M) u' ω‖ₑ ^ 2 ∂P ≤ c₂ ^ 2 * D u') :
      c₁ ^ 2 * D u ≤ ∫⁻ ω, ‖(V ●[B] M) u ω‖ₑ ^ 2 ∂P ∧
        ∫⁻ ω, ‖(V ●[B] M) u ω‖ₑ ^ 2 ∂P ≤ c₂ ^ 2 * D u := by
    have h_incr := integral_apply_sub_integral_apply (B := B) M hu h_supp
    have h_orth : ∫⁻ ω, ‖(V ●[B] M) u ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖(V ●[B] M) u' ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ‖B (V u ω) (M u ω - M u' ω)‖ₑ ^ 2 ∂P := by
      have h_sub : MemLp (fun ω ↦ B (V u ω) (M u ω - M u' ω)) 2 P := by
        convert (hY2 u).sub (hY2 u') using 1
        ext ω
        exact (h_incr ω).symm
      rw [lintegral_enorm_sq_eq (hY2 u), lintegral_enorm_sq_eq (hY2 u'),
        lintegral_enorm_sq_eq h_sub, hY.integral_norm_sq_eq_add hY2 hu.le,
        ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity)
          (integral_nonneg fun _ ↦ by positivity)]
      simp_rw [h_incr]
    have hX := lintegral_mul_enorm_sub_sq hM V hu h_supp
    have hD_add : D u = D u' + ∫⁻ q in Set.Ioc u' u ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2
        ∂(predQuadVariationMeasure M P 𝓕) := by
      simp only [hD]
      rw [← lintegral_union (measurableSet_Ioc.prod MeasurableSet.univ)
        (Set.disjoint_prod.2 (Or.inl (Set.Iic_disjoint_Ioc le_rfl))), ← Set.union_prod,
        Set.Iic_union_Ioc_eq_Iic hu.le]
    have h_meas : AEMeasurable (fun ω ↦ ‖V u ω‖ₑ ^ 2 * ‖M u ω - M u' ω‖ₑ ^ 2) P :=
      (((V.stronglyMeasurable_apply_of_notMem_Ioo hu h_supp).mono
        (𝓕.le u')).eNorm.pow_const 2).aemeasurable.mul
        (((hM.memLp_two u).sub (hM.memLp_two u')).aestronglyMeasurable.eNorm.pow_const 2)
    constructor
    · rw [hD_add, mul_add, h_orth, ← hX, ← lintegral_const_mul'' _ h_meas]
      refine add_le_add h.1 (lintegral_mono fun ω ↦ ?_)
      calc c₁ ^ 2 * (‖V u ω‖ₑ ^ 2 * ‖M u ω - M u' ω‖ₑ ^ 2)
          = (c₁ * (‖V u ω‖ₑ * ‖M u ω - M u' ω‖ₑ)) ^ 2 := by ring
        _ ≤ ‖B (V u ω) (M u ω - M u' ω)‖ₑ ^ 2 := pow_le_pow_left' (hB₁ _ _) 2
    · rw [hD_add, mul_add, h_orth, ← hX, ← lintegral_const_mul'' _ h_meas]
      refine add_le_add h.2 (lintegral_mono fun ω ↦ ?_)
      calc ‖B (V u ω) (M u ω - M u' ω)‖ₑ ^ 2
          ≤ (c₂ * (‖V u ω‖ₑ * ‖M u ω - M u' ω‖ₑ)) ^ 2 := pow_le_pow_left' (hB₂ _ _) 2
        _ = c₂ ^ 2 * (‖V u ω‖ₑ ^ 2 * ‖M u ω - M u' ω‖ₑ ^ 2) := by ring
  -- induction on the number of endpoints of the intervals of `V` before `t`
  set T : Finset ι := V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd
  have h_mem_T (p : ι × ι) (hp : p ∈ V.value.support) : p.1 ∈ T ∧ p.2 ∈ T :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  suffices h : ∀ n r, (T.filter (· < r)).card = n →
      c₁ ^ 2 * D r ≤ ∫⁻ ω, ‖(V ●[B] M) r ω‖ₑ ^ 2 ∂P ∧
        ∫⁻ ω, ‖(V ●[B] M) r ω‖ₑ ^ 2 ∂P ≤ c₂ ^ 2 * D r from h _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hr
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact h_bot
  -- the largest endpoint `u'` strictly before `r`, or `⊥`
  set S := insert ⊥ (T.filter (· < r)) with hS_def
  have hS : S.Nonempty := ⟨⊥, Finset.mem_insert_self _ _⟩
  have hu'_mem : S.max' hS ∈ S := S.max'_mem hS
  have hu' : S.max' hS < r := by
    rcases Finset.mem_insert.1 hu'_mem with h | h
    · rw [h]
      exact bot_lt_iff_ne_bot.2 hr_bot
    · exact (Finset.mem_filter.1 h).2
  have h_supp : ∀ p ∈ V.value.support, p.1 ∉ Set.Ioo (S.max' hS) r ∧
      p.2 ∉ Set.Ioo (S.max' hS) r := by
    have key (x : ι) (hx : x ∈ T) : x ∉ Set.Ioo (S.max' hS) r := fun h ↦
      (S.le_max' x (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, h.2⟩))).not_gt h.1
    exact fun p hp ↦ ⟨key _ (h_mem_T p hp).1, key _ (h_mem_T p hp).2⟩
  refine h_step _ r hu' h_supp ?_
  rcases eq_or_ne (S.max' hS) ⊥ with h | h
  · rw [h]
    exact h_bot
  have hu'T : S.max' hS ∈ T.filter (· < r) := (Finset.mem_insert.1 hu'_mem).resolve_left h
  refine ih _ ?_ _ rfl
  rw [← hr]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2
    ⟨S.max' hS, hu'T, by simp⟩)
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.trans hu'⟩

/-- **Isometry inequality** for the elementary integral against a square-integrable martingale:
`E[‖(V ●[B] M)_t‖²] ≤ ‖B‖² E[∫_{[⊥, t]} ‖V_s‖² d⟨M⟩_s]`. -/
theorem lintegral_enorm_integral_sq_le (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕)
    (t : ι) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2
        ∂(predQuadVariationMeasure M P 𝓕) := by
  refine (lintegral_enorm_integral_sq_bounds hM V (c₁ := 0) (fun _ _ ↦ by simp)
    (fun v x ↦ ?_) t).2
  calc ‖B v x‖ₑ = ENNReal.ofReal ‖B v x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖B‖ * ‖v‖ * ‖x‖) := ENNReal.ofReal_le_ofReal (B.le_opNorm₂ v x)
    _ = ‖B‖ₑ * (‖v‖ₑ * ‖x‖ₑ) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg B), ofReal_norm,
        ofReal_norm, ofReal_norm, mul_assoc]

/-- **Itô isometry** for the elementary integral against a square-integrable martingale, for a
bilinear map `B` such that `‖B v x‖ = ‖v‖ ‖x‖` (for example the scalar multiplication):
`E[‖(V ●[B] M)_t‖²] = E[∫_{[⊥, t]} ‖V_s‖² d⟨M⟩_s]`. -/
theorem lintegral_enorm_integral_sq_eq (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖)
    (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕) (t : ι) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P
      = ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
  have hB' (v : E) (x : F) : ‖B v x‖ₑ = 1 * (‖v‖ₑ * ‖x‖ₑ) := by
    rw [one_mul, ← ofReal_norm, hB, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have h := lintegral_enorm_integral_sq_bounds hM V (fun v x ↦ (hB' v x).ge)
    (fun v x ↦ (hB' v x).le) t
  simp only [one_pow, one_mul] at h
  exact le_antisymm h.2 h.1

/-- The `L²` norm of the elementary integral against a square-integrable martingale at any time is
at most `‖B‖` times the norm of the integrand in `L²(M)`. -/
lemma eLpNorm_integral_apply_le (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕) (t : ι) :
    eLpNorm ((V ●[B] M) t) 2 P
      ≤ ‖B‖ₑ * eLpNorm (uncurry ⇑V) 2 (predQuadVariationMeasure M P 𝓕) := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    eLpNorm_two_sq (memLp_integral_apply hM.memLp_two V t).aestronglyMeasurable,
    eLpNorm_two_sq (V.isStronglyPredictable.mono 𝓕.predictable_le_prod).aestronglyMeasurable]
  exact (lintegral_enorm_integral_sq_le hM V t).trans
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

/-- The elementary integral of a simple process against a square-integrable martingale is a
square-integrable martingale. -/
theorem isSquareIntegrable_integral (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕) :
    IsSquareIntegrable (V ●[B] M) 𝓕 P where
  martingale := V.martingale_integral hM.martingale
  cadlag := isCadlag_integral hM.cadlag V
  bounded := by
    have := hM.isFiniteMeasure_predQuadVariationMeasure
    exact lt_of_le_of_lt (iSup_le fun t ↦ eLpNorm_integral_apply_le hM V t)
      (ENNReal.mul_lt_top eNorm_lt_top (V.memLp_two _).eLpNorm_lt_top)

end Isometry

end SimpleProcess

section StochasticIntegral

/-! ### Extension to `L2M E M P 𝓕` -/

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] [Approximable 𝓕 P]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F}

/-- The supremum over `t` of the integrals over `[⊥, t] × Ω` of a function is its integral. -/
lemma iSup_setLIntegral_Iic_prod_univ {μ : Measure (ι × Ω)} (f : ι × Ω → ℝ≥0∞) :
    ⨆ t, ∫⁻ q in Set.Iic t ×ˢ Set.univ, f q ∂μ = ∫⁻ q, f q ∂μ := by
  have h_mono : Monotone fun t : ι ↦ Set.Iic t ×ˢ (Set.univ : Set Ω) :=
    fun s t h ↦ Set.prod_mono (Set.Iic_subset_Iic.2 h) subset_rfl
  have h_univ : ⋃ t : ι, Set.Iic t ×ˢ (Set.univ : Set Ω) = Set.univ := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, iff_true]
    exact ⟨q.1, le_rfl⟩
  have h (t : ι) : ∫⁻ q in Set.Iic t ×ˢ Set.univ, f q ∂μ
      = μ.withDensity f (Set.Iic t ×ˢ Set.univ) :=
    (withDensity_apply f (measurableSet_Iic.prod MeasurableSet.univ)).symm
  simp_rw [h]
  rw [← h_mono.measure_iUnion, h_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- The extended norm of the class of a square-integrable martingale `Y` is
`sup_t ‖Y_t‖_{L²}`. -/
lemma SquareIntegrable.enorm_mk {Y : ι → Ω → G} (hY : IsSquareIntegrable Y 𝓕 P) :
    ‖SquareIntegrable.mk Y hY.isAESquareIntegrable‖ₑ = ⨆ t, eLpNorm (Y t) 2 P := by
  rw [SquareIntegrable.enorm_def,
    eLpNorm_congr_ae (𝓕.limitProcess_congr (SquareIntegrable.mk_indist _)),
    hY.iSup_eLpNorm_eq_eLpNorm_limitProcess]

namespace SimpleProcess

variable (B) in
/-- The elementary integral against a square-integrable martingale `M`, as a linear map from simple
processes to the Hilbert space of square-integrable martingales. -/
noncomputable def integralL2ₗ (hM : IsSquareIntegrable M 𝓕 P) :
    SimpleProcess E 𝓕 →ₗ[ℝ] SquareIntegrable G P 𝓕 where
  toFun V := SquareIntegrable.mk (V ●[B] M) (V.isSquareIntegrable_integral hM).isAESquareIntegrable
  map_add' V W := by
    ext
    grw [SquareIntegrable.mk_indist, SquareIntegrable.coe_add, SquareIntegrable.mk_indist,
      SquareIntegrable.mk_indist, integral_add_left]
  map_smul' c V := by
    ext
    grw [SquareIntegrable.mk_indist, RingHom.id_apply, SquareIntegrable.coe_smul,
      SquareIntegrable.mk_indist, integral_smul_left]

lemma integralL2ₗ_apply (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕) :
    integralL2ₗ B hM V
      = SquareIntegrable.mk (V ●[B] M) (V.isSquareIntegrable_integral hM).isAESquareIntegrable :=
  rfl

/-- The elementary integral against a square-integrable martingale `M`, as an element of the space
of square-integrable martingales, has norm at most `‖B‖` times the norm of the integrand in
`L2M E M P 𝓕`. -/
lemma norm_integralL2ₗ_le (hM : IsSquareIntegrable M 𝓕 P)
    [IsFiniteMeasure (predQuadVariationMeasure M P 𝓕)] (V : SimpleProcess E 𝓕) :
    ‖integralL2ₗ B hM V‖
      ≤ ‖B‖ * ‖toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕) V‖ := by
  rw [← toReal_eNorm (integralL2ₗ B hM V), integralL2ₗ_apply,
    SquareIntegrable.enorm_mk (V.isSquareIntegrable_integral hM),
    toL2Predictable, LinearMap.coe_mk, AddHom.coe_mk, IsStronglyPredictable.norm_toL2Predictable,
    ← toReal_eNorm B, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (V.memLp_two _).eLpNorm_ne_top)
    (iSup_le fun t ↦ eLpNorm_integral_apply_le hM V t)

/-- If `‖B v x‖ = ‖v‖ ‖x‖` for all `v, x`, then the elementary integral against a square-integrable
martingale `M` is an isometry from simple processes with the norm of `L2M E M P 𝓕` to the space of
square-integrable martingales. -/
lemma norm_integralL2ₗ_eq (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖) (hM : IsSquareIntegrable M 𝓕 P)
    [IsFiniteMeasure (predQuadVariationMeasure M P 𝓕)] (V : SimpleProcess E 𝓕) :
    ‖integralL2ₗ B hM V‖ = ‖toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕) V‖ := by
  rw [← toReal_eNorm (integralL2ₗ B hM V), integralL2ₗ_apply,
    SquareIntegrable.enorm_mk (V.isSquareIntegrable_integral hM), toL2Predictable,
    LinearMap.coe_mk, AddHom.coe_mk, IsStronglyPredictable.norm_toL2Predictable]
  congr 1
  set D : ι → ℝ≥0∞ := fun t ↦ ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2
    ∂(predQuadVariationMeasure M P 𝓕)
  have h_eq (t : ι) : eLpNorm ((V ●[B] M) t) 2 P ^ 2 = D t := by
    rw [eLpNorm_two_sq (memLp_integral_apply hM.memLp_two V t).aestronglyMeasurable]
    exact lintegral_enorm_integral_sq_eq hB hM V t
  have hV : eLpNorm (uncurry ⇑V) 2 (predQuadVariationMeasure M P 𝓕) ^ 2 = ⨆ t, D t := by
    rw [eLpNorm_two_sq (V.isStronglyPredictable.mono 𝓕.predictable_le_prod).aestronglyMeasurable,
      ← iSup_setLIntegral_Iic_prod_univ]
    rfl
  refine le_antisymm (iSup_le fun t ↦ (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_)
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_)
  · rw [h_eq, hV]
    exact le_iSup D t
  · rw [hV]
    refine iSup_le fun t ↦ ?_
    rw [← h_eq]
    exact pow_le_pow_left' (le_iSup (fun t ↦ eLpNorm ((V ●[B] M) t) 2 P) t) 2

end SimpleProcess

variable (B) in
/-- The **stochastic integral** against a square-integrable martingale `M`, as a continuous linear
map from the space `L2M E M P 𝓕` of predictable processes which are square integrable with respect
to the Doléans measure of `⟨M⟩` to the Hilbert space of square-integrable martingales. It is the
continuous extension of the elementary integral of simple processes. -/
noncomputable def stochasticIntegralL2 (hM : IsSquareIntegrable M 𝓕 P) :
    L2M E M P 𝓕 →L[ℝ] SquareIntegrable G P 𝓕 :=
  haveI := hM.isFiniteMeasure_predQuadVariationMeasure
  LinearMap.extendOfNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (SimpleProcess.integralL2ₗ B hM)
    (SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕))

/-- The stochastic integral of a simple process is its elementary integral. -/
theorem stochasticIntegralL2_toL2Predictable (hM : IsSquareIntegrable M 𝓕 P)
    [IsFiniteMeasure (predQuadVariationMeasure M P 𝓕)] (V : SimpleProcess E 𝓕) :
    stochasticIntegralL2 B hM
        (SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕) V)
      = SimpleProcess.integralL2ₗ B hM V :=
  LinearMap.extendOfNorm_eq (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (f := SimpleProcess.integralL2ₗ B hM)
    (e := SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕))
    SimpleProcess.denseRange_toL2Predictable ⟨‖B‖, SimpleProcess.norm_integralL2ₗ_le hM⟩ V

/-- The stochastic integral against a square-integrable martingale has operator norm at most
`‖B‖`. -/
theorem norm_stochasticIntegralL2_le (hM : IsSquareIntegrable M 𝓕 P) :
    ‖stochasticIntegralL2 B hM‖ ≤ ‖B‖ := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  exact LinearMap.opNorm_extendOfNorm_le (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (f := SimpleProcess.integralL2ₗ B hM)
    (e := SimpleProcess.toL2Predictable E 𝓕 (predQuadVariationMeasure M P 𝓕))
    SimpleProcess.denseRange_toL2Predictable (norm_nonneg B) (SimpleProcess.norm_integralL2ₗ_le hM)

/-- **Itô isometry**: if `‖B v x‖ = ‖v‖ ‖x‖` for all `v, x` (for example for the scalar
multiplication), then the stochastic integral against a square-integrable martingale is an
isometry. -/
theorem norm_stochasticIntegralL2_apply (hB : ∀ v x, ‖B v x‖ = ‖v‖ * ‖x‖)
    (hM : IsSquareIntegrable M 𝓕 P) (X : L2M E M P 𝓕) :
    ‖stochasticIntegralL2 B hM X‖ = ‖X‖ := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  refine (SimpleProcess.denseRange_toL2Predictable (E := E) (𝓕 := 𝓕)
    (ν := predQuadVariationMeasure M P 𝓕)).induction_on X
    (isClosed_eq (stochasticIntegralL2 B hM).continuous.norm continuous_norm) fun V ↦ ?_
  rw [stochasticIntegralL2_toL2Predictable, SimpleProcess.norm_integralL2ₗ_eq hB]

end StochasticIntegral

section Examples

/-! The stochastic integral is defined in discrete and continuous time. -/

open scoped NNReal SimpleProcess

variable {Ω E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕) (t : ℕ) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2
        ∂(predQuadVariationMeasure M P 𝓕) :=
  SimpleProcess.lintegral_enorm_integral_sq_le hM V t

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (V : SimpleProcess E 𝓕) (t : ℝ≥0) :
    ∫⁻ ω, ‖(V ●[B] M) t ω‖ₑ ^ 2 ∂P
      ≤ ‖B‖ₑ ^ 2 * ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖V q.1 q.2‖ₑ ^ 2
        ∂(predQuadVariationMeasure M P 𝓕) :=
  SimpleProcess.lintegral_enorm_integral_sq_le hM V t

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℕ → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) :
    ‖stochasticIntegralL2 (E := E) B hM‖ ≤ ‖B‖ :=
  norm_stochasticIntegralL2_le hM

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M : ℝ≥0 → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (X : L2M ℝ M P 𝓕) :
    ‖stochasticIntegralL2 (ContinuousLinearMap.lsmul ℝ ℝ) hM X‖ = ‖X‖ :=
  norm_stochasticIntegralL2_apply (fun v x ↦ norm_smul v x) hM X

end Examples

end ProbabilityTheory
