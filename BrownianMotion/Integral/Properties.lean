/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Construction

/-! # Properties of the stochastic integral against a process with a control process

We prove the basic properties of the stochastic integral `stochIntegral B V X 𝓕 P` built in
`BrownianMotion/Integral/Construction.lean` (Métivier, 24.2 to 24.4 and 26.3).

## Main statements

* `ProbabilityTheory.ae_isRightContinuous_stochIntegral`: the stochastic integral has
  right-continuous paths, almost surely.
* `ProbabilityTheory.stronglyAdapted_stochIntegral`: the stochastic integral against an adapted
  process is adapted.
* `ProbabilityTheory.ae_eq_stochIntegral_of_tendsto`: the stochastic integral is the limit of the
  elementary integrals of any sequence of simple processes which converges to the integrand for
  the control seminorms at a sequence of stopping times tending to `⊤`.
* `ProbabilityTheory.stochIntegral_simpleProcess`: for a simple process, the stochastic integral
  is the elementary integral.
* `ProbabilityTheory.stochIntegral_add`, `ProbabilityTheory.stochIntegral_smul`,
  `ProbabilityTheory.stochIntegral_neg`, `ProbabilityTheory.stochIntegral_sub`: linearity, for
  integrands which are integrable with respect to a common control process.
* `ProbabilityTheory.lintegral_iSup_stochIntegral_le`: the control inequality extends to the
  stochastic integral of an integrable process (Métivier, 24.4).
* `ProbabilityTheory.exists_subseq_tendstoUniformlyOn_stochIntegral`: **dominated convergence
  theorem** (Métivier, 24.2): a subsequence of the stochastic integrals converges almost surely,
  uniformly on every interval `Iic T`.

## Implementation notes

All identities between processes hold up to indistinguishability: `∀ᵐ ω ∂P, ∀ t, ...`.

Linearity is proved for integrands which are integrable with respect to a common control process
(this is the case for locally bounded integrands, and for integrands dominated by an integrable
one). Whether two integrands which are integrable with respect to two different control processes
have an integrable sum is not addressed.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §24 and §26.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

-- TODO: move to `Mathlib/Topology/UniformSpace/UniformApproximation.lean`
/-- A uniform limit on an open set `s` of right-continuous functions is right-continuous at the
points of `s`. -/
lemma TendstoUniformlyOn.continuousWithinAt_Ioi {α β κ : Type*} [TopologicalSpace α]
    [PartialOrder α] [UniformSpace β] {F : κ → α → β} {f : α → β} {p : Filter κ} [p.NeBot]
    {s : Set α} (h : TendstoUniformlyOn F f p s) (hs : IsOpen s)
    (hF : ∀ n, IsRightContinuous (F n)) {x : α} (hx : x ∈ s) :
    ContinuousWithinAt f (Ioi x) x := by
  rw [continuousWithinAt_Ioi_iff_Ici]
  refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Ici
    fun u hu ↦ ⟨s, mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx), ?_⟩
  obtain ⟨n, hn⟩ := (h u hu).exists
  exact ⟨F n, continuousWithinAt_Ioi_iff_Ici.1 (hF n x), fun y hy ↦ hn y hy⟩

namespace ProbabilityTheory

open scoped SimpleProcess

section Regularity

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- The values of the stochastic integral against a process with strongly measurable values are
strongly measurable. -/
lemma stronglyMeasurable_stochIntegral (hX : ∀ t, StronglyMeasurable (X t)) (t : ι) :
    StronglyMeasurable (stochIntegral B V X 𝓕 P t) := by
  unfold stochIntegral
  split_ifs with h
  · exact StronglyMeasurable.limUnder fun n ↦
      (h.choose_spec.choose n).stronglyMeasurable_integral hX t
  · exact stronglyMeasurable_const

/-- The stochastic integral against an adapted process is adapted. No completeness of the
filtration is needed. -/
lemma stronglyAdapted_stochIntegral (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (stochIntegral B V X 𝓕 P) := by
  intro t
  unfold stochIntegral
  split_ifs with h
  · let _ : MeasurableSpace Ω := 𝓕 t
    exact StronglyMeasurable.limUnder fun n ↦
      (h.choose_spec.choose n).stronglyAdapted_integral hX t
  · exact stronglyMeasurable_const

/-- The stochastic integral has right-continuous paths, almost surely. -/
theorem ae_isRightContinuous_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, IsRightContinuous (stochIntegral B V X 𝓕 P · ω) := by
  obtain ⟨A, W, h⟩ := hV.exists_isApproxSeq
  have hA := h.isControlProcess
  filter_upwards [h.ae_tendstoUniformlyOn hX_rc hX, h.ae_tendsto hX_rc hX,
    h.ae_tendsto_stochIntegral hX_rc hX] with ω h_unif h_lim h_lim' t
  have h_eq : (stochIntegral B V X 𝓕 P · ω) =
      fun t ↦ (W 0 ●[B] X) t ω + ∑' j, ((W (j + 1) - W j) ●[B] X) t ω :=
    funext fun t ↦ tendsto_nhds_unique (h_lim' t) (h_lim t)
  rw [h_eq]
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous h.lintegral_ne_top ω t
  refine (h_unif k).continuousWithinAt_Ioi ?_
    (fun n ↦ SimpleProcess.isRightContinuous_integral hX_rc (W n) ω) hk
  cases h_τ : controlTime A V k ω with
  | top => simp
  | coe c =>
    simp only [WithTop.coe_lt_coe]
    exact isOpen_Iio

end Regularity


section Characterization

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V V₁ V₂ : ι → Ω → E}

/-- **Characterization of the stochastic integral by approximation**: let `A` be a control process
of `X` and `V` integrable with respect to `A`. If the squared control seminorms of `Wₙ - V` at the
stopping times `ρ k` tend to `0` for every `k`, where `ρ k` tend to `⊤`, and the elementary
integrals `Wₙ ●[B] X` converge almost surely to `Y`, then `Y` is the stochastic integral of `V`, up
to indistinguishability. -/
theorem ae_eq_stochIntegral_of_tendsto [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V)
    {W : ℕ → SimpleProcess E 𝓕} {Y : ι → Ω → G}
    (hY : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    {ρ : ℕ → Ω → WithTop ι} (hρ : ∀ k, IsStoppingTime 𝓕 (ρ k))
    (hρ_lt : ∀ ω (t : ι), ∃ k, (t : WithTop ι) < ρ k ω)
    (hW : ∀ k, Tendsto (fun n ↦ controlNormSq P A (ρ k) (fun t ω ↦ W n t ω - V t ω)) atTop
      (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨U, hU⟩ := exists_isApproxSeq hA hV
  have hU_lim := hU.ae_tendsto_stochIntegral hX_rc hX
  have hV_meas := hV.isStronglyPredictable.mono 𝓕.predictable_le_prod
  have h_kj (k j : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι,
      (t : WithTop ι) < min (ρ k ω) (controlTime A V j ω) →
        Y t ω = stochIntegral B V X 𝓕 P t ω := by
    have hσ := (hρ k).min (hV.isStoppingTime_controlTime hA j)
    obtain ⟨C, hC, hUC⟩ := hU.exists_controlNormSq_le j
    refine ae_eq_of_tendsto_controlNormSq hX_rc hX hA hσ (W := W) (W' := U)
      (hY.mono fun ω hω t _ ↦ hω t) (hU_lim.mono fun ω hω t _ ↦ hω t) ?_
    have h_upper : Tendsto (fun n ↦ 2 * controlNormSq P A (ρ k) (fun t ω ↦ W n t ω - V t ω) +
        2 * (C * 4⁻¹ ^ n)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ ↦ C * (4 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
        rw [← mul_zero C]
        exact ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hC)
      have := (ENNReal.Tendsto.const_mul (a := 2) (hW k) (Or.inr ENNReal.ofNat_ne_top)).add
        (ENNReal.Tendsto.const_mul (a := 2) h4 (Or.inr ENNReal.ofNat_ne_top))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine (controlNormSq_sub_le hA.adapted hA.isRightContinuous hA.monotone hσ
      ((W n).isStronglyPredictable.mono 𝓕.predictable_le_prod) hV_meas
      ((U n).isStronglyPredictable.mono 𝓕.predictable_le_prod)).trans ?_
    gcongr
    · exact controlNormSq_mono_right (fun ω ↦ min_le_left _ _) _
    · exact (controlNormSq_mono_right (fun ω ↦ min_le_right _ _) _).trans (hUC n)
  filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ h_kj k j] with ω hω t
  obtain ⟨k, hk⟩ := hρ_lt ω t
  obtain ⟨j, hj⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous hV.lintegral_ne_top ω t
  exact hω k j t (lt_min hk hj)

omit [NormedSpace ℝ E]
  [CompleteSpace G] in
/-- The squared control seminorm is homogeneous of degree `2`. -/
lemma controlNormSq_smul {τ : Ω → WithTop ι} (c : ℝ) [NormedSpace ℝ E] (V : ι → Ω → E) :
    controlNormSq P A τ (fun t ω ↦ c • V t ω) = ‖c‖ₑ ^ 2 * controlNormSq P A τ V := by
  have hc : ‖c‖ₑ ^ 2 ≠ ∞ := ENNReal.pow_ne_top eNorm_ne_top
  simp_rw [controlNormSq, eNorm_smul, mul_pow, lintegral_const_mul' _ _ hc,
    mul_left_comm _ (‖c‖ₑ ^ 2)]
  exact lintegral_const_mul' _ _ hc

omit [CompleteSpace G] in
/-- A simple process is integrable with respect to any process. -/
lemma SimpleProcess.isControlIntegrable (V : SimpleProcess E 𝓕) :
    IsControlIntegrable 𝓕 A ⇑V where
  isStronglyPredictable := V.isStronglyPredictable
  lintegral_ne_top ω t := by
    obtain ⟨C, hC⟩ := V.coe_bounded
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc ⊥ t, ENNReal.ofReal C ^ 2
      ∂(stieltjesMeasureOfMono (A · ω))) ?_ (lintegral_mono fun s ↦ ?_)
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_Ioc_lt_top.ne
    · gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC s ω)

omit [CompleteSpace G] in
/-- A simple process is `X`-integrable for every process `X` which has a control process. -/
lemma SimpleProcess.isStochIntegrable (hA : IsControlProcess B X A 𝓕 P)
    (V : SimpleProcess E 𝓕) :
    IsStochIntegrable B ⇑V X 𝓕 P :=
  ⟨A, hA, V.isControlIntegrable⟩

/-- **The stochastic integral extends the elementary integral**: for a simple process `V`, the
stochastic integral of `V` is the elementary integral `V ●[B] X`, up to indistinguishability. -/
theorem stochIntegral_simpleProcess [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (V : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B ⇑V X 𝓕 P t ω = (V ●[B] X) t ω := by
  have hV : IsControlIntegrable 𝓕 A ⇑V := V.isControlIntegrable
  refine (ae_eq_stochIntegral_of_tendsto hX_rc hX hA hV (W := fun _ ↦ V)
    (ae_of_all _ fun ω t ↦ tendsto_const_nhds) (hV.isStoppingTime_controlTime hA)
    (exists_lt_controlTime hA.monotone hA.isRightContinuous hV.lintegral_ne_top)
    fun k ↦ ?_).mono fun ω h t ↦ (h t).symm
  simp [controlNormSq]

omit [NormedSpace ℝ E]
  [CompleteSpace G] in
/-- The sum of two processes integrable with respect to `A` is integrable with respect to `A`. -/
lemma IsControlIntegrable.add (hV₁ : IsControlIntegrable 𝓕 A V₁)
    (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    IsControlIntegrable 𝓕 A (V₁ + V₂) := by
  have hV₁_meas := hV₁.isStronglyPredictable.mono 𝓕.predictable_le_prod
  have hV₂_meas := hV₂.isStronglyPredictable.mono 𝓕.predictable_le_prod
  refine ⟨hV₁.isStronglyPredictable.add hV₂.isStronglyPredictable, fun ω t ↦ ?_⟩
  have h_path (V : ι → Ω → E) (hV : StronglyMeasurable (uncurry V)) :
      Measurable fun s ↦ ‖V s ω‖ₑ ^ 2 :=
    (hV.comp_measurable measurable_prodMk_right).eNorm.pow_const 2
  refine ne_top_of_le_ne_top (b := 2 * ∫⁻ s in Ioc ⊥ t, ‖V₁ s ω‖ₑ ^ 2
    ∂(stieltjesMeasureOfMono (A · ω)) + 2 * ∫⁻ s in Ioc ⊥ t, ‖V₂ s ω‖ₑ ^ 2
    ∂(stieltjesMeasureOfMono (A · ω))) ?_ ?_
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (hV₁.lintegral_ne_top ω t), ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (hV₂.lintegral_ne_top ω t)⟩
  · rw [← lintegral_const_mul _ (h_path V₁ hV₁_meas), ← lintegral_const_mul _ (h_path V₂ hV₂_meas),
      ← lintegral_add_left ((h_path V₁ hV₁_meas).const_mul 2)]
    exact lintegral_mono fun s ↦ eNorm_add_sq_le _ _

omit [CompleteSpace G] in
/-- A multiple of a process integrable with respect to `A` is integrable with respect to `A`. -/
lemma IsControlIntegrable.smul (hV : IsControlIntegrable 𝓕 A V) (c : ℝ) :
    IsControlIntegrable 𝓕 A (c • V) := by
  refine ⟨hV.isStronglyPredictable.const_smul c, fun ω t ↦ ?_⟩
  simp_rw [Pi.smul_apply, eNorm_smul, mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (hV.lintegral_ne_top ω t)

omit [CompleteSpace G] in
lemma IsControlIntegrable.neg (hV : IsControlIntegrable 𝓕 A V) :
    IsControlIntegrable 𝓕 A (-V) := by
  have h := hV.smul (-1)
  simp only [neg_smul, one_smul] at h
  exact h

omit [CompleteSpace G] in
lemma IsControlIntegrable.sub (hV₁ : IsControlIntegrable 𝓕 A V₁)
    (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    IsControlIntegrable 𝓕 A (V₁ - V₂) := by
  rw [sub_eq_add_neg]
  exact hV₁.add hV₂.neg

/-- **Additivity of the stochastic integral**, for integrands which are integrable with respect to
a common control process. -/
theorem stochIntegral_add [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV₁ : IsControlIntegrable 𝓕 A V₁)
    (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (V₁ + V₂) X 𝓕 P t ω =
      stochIntegral B V₁ X 𝓕 P t ω + stochIntegral B V₂ X 𝓕 P t ω := by
  have hV₁_meas := hV₁.isStronglyPredictable.mono 𝓕.predictable_le_prod
  have hV₂_meas := hV₂.isStronglyPredictable.mono 𝓕.predictable_le_prod
  have hV := hV₁.add hV₂
  obtain ⟨W₁, h₁⟩ := exists_isApproxSeq hA hV₁
  obtain ⟨W₂, h₂⟩ := exists_isApproxSeq hA hV₂
  have hρ (k : ℕ) := (hV₁.isStoppingTime_controlTime hA k).min (hV₂.isStoppingTime_controlTime hA k)
  refine (ae_eq_stochIntegral_of_tendsto hX_rc hX hA hV (W := fun n ↦ W₁ n + W₂ n)
    (Y := stochIntegral B V₁ X 𝓕 P + stochIntegral B V₂ X 𝓕 P) ?_ hρ (fun ω t ↦ ?_)
    fun k ↦ ?_).mono fun ω h t ↦ (h t).symm
  · filter_upwards [h₁.ae_tendsto_stochIntegral hX_rc hX, h₂.ae_tendsto_stochIntegral hX_rc hX]
      with ω h1 h2 t
    simp_rw [SimpleProcess.integral_add_left, Pi.add_apply]
    exact (h1 t).add (h2 t)
  · obtain ⟨k, hk⟩ := ((eventually_lt_controlTime hA.monotone hA.isRightContinuous
      hV₁.lintegral_ne_top ω t).and (eventually_lt_controlTime hA.monotone hA.isRightContinuous
      hV₂.lintegral_ne_top ω t)).exists
    exact ⟨k, lt_min hk.1 hk.2⟩
  · obtain ⟨C₁, hC₁, hW₁⟩ := h₁.exists_controlNormSq_le k
    obtain ⟨C₂, hC₂, hW₂⟩ := h₂.exists_controlNormSq_le k
    have h_upper : Tendsto (fun n : ℕ ↦ (2 * C₁ + 2 * C₂) * (4 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
      rw [← mul_zero (2 * C₁ + 2 * C₂)]
      exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num)) (Or.inr (by finiteness))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ zero_le) fun n ↦ ?_
    have h_eq : (fun t ω ↦ (W₁ n + W₂ n) t ω - (V₁ + V₂) t ω) =
        fun t ω ↦ (W₁ n t ω - V₁ t ω) + (W₂ n t ω - V₂ t ω) := by
      ext t ω
      simp only [SimpleProcess.coe_add, Pi.add_apply]
      abel
    simp only at h_eq ⊢
    rw [h_eq]
    refine (controlNormSq_add_le hA.adapted hA.isRightContinuous hA.monotone (hρ k)
      (U := fun t ω ↦ W₁ n t ω - V₁ t ω) (W := fun t ω ↦ W₂ n t ω - V₂ t ω)
      (((W₁ n).isStronglyPredictable.mono 𝓕.predictable_le_prod).sub hV₁_meas)
      (((W₂ n).isStronglyPredictable.mono 𝓕.predictable_le_prod).sub hV₂_meas)).trans ?_
    calc 2 * controlNormSq P A (fun ω ↦ min (controlTime A V₁ k ω) (controlTime A V₂ k ω))
          (fun t ω ↦ W₁ n t ω - V₁ t ω) +
        2 * controlNormSq P A (fun ω ↦ min (controlTime A V₁ k ω) (controlTime A V₂ k ω))
          (fun t ω ↦ W₂ n t ω - V₂ t ω)
        ≤ 2 * (C₁ * 4⁻¹ ^ n) + 2 * (C₂ * 4⁻¹ ^ n) := by
          gcongr
          · exact (controlNormSq_mono_right (fun ω ↦ min_le_left _ _) _).trans (hW₁ n)
          · exact (controlNormSq_mono_right (fun ω ↦ min_le_right _ _) _).trans (hW₂ n)
      _ = (2 * C₁ + 2 * C₂) * 4⁻¹ ^ n := by ring

/-- **Homogeneity of the stochastic integral**. -/
theorem stochIntegral_smul [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (c • V) X 𝓕 P t ω = c • stochIntegral B V X 𝓕 P t ω := by
  have hcV := hV.smul c
  obtain ⟨W, h⟩ := exists_isApproxSeq hA hV
  refine (ae_eq_stochIntegral_of_tendsto hX_rc hX hA hcV (W := fun n ↦ c • W n)
    (Y := c • stochIntegral B V X 𝓕 P) ?_ (hV.isStoppingTime_controlTime hA)
    (exists_lt_controlTime hA.monotone hA.isRightContinuous hV.lintegral_ne_top)
    fun k ↦ ?_).mono fun ω h t ↦ (h t).symm
  · filter_upwards [h.ae_tendsto_stochIntegral hX_rc hX] with ω h1 t
    simp_rw [SimpleProcess.integral_smul_left, Pi.smul_apply]
    exact (h1 t).const_smul c
  · obtain ⟨C, hC, hW⟩ := h.exists_controlNormSq_le k
    have h_upper : Tendsto (fun n : ℕ ↦ ‖c‖ₑ ^ 2 * (C * (4 : ℝ≥0∞)⁻¹ ^ n)) atTop (𝓝 0) := by
      rw [← mul_zero (‖c‖ₑ ^ 2), ← mul_zero C]
      exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hC))
        (Or.inr (ENNReal.pow_ne_top eNorm_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ zero_le) fun n ↦ ?_
    have h_eq : (fun t ω ↦ (c • W n) t ω - (c • V) t ω) = fun t ω ↦ c • (W n t ω - V t ω) := by
      ext t ω
      simp [smul_sub]
    simp only at h_eq ⊢
    rw [h_eq, controlNormSq_smul]
    gcongr
    exact hW n

/-- The stochastic integral of `-V` is the opposite of the stochastic integral of `V`. -/
theorem stochIntegral_neg [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (-V) X 𝓕 P t ω = -stochIntegral B V X 𝓕 P t ω := by
  have h := stochIntegral_smul hX_rc hX hA hV (-1)
  simp only [neg_smul, one_smul] at h
  exact h

/-- **Linearity of the stochastic integral**: the stochastic integral of `V₁ - V₂` is the
difference of the stochastic integrals, for integrands which are integrable with respect to a
common control process. -/
theorem stochIntegral_sub [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV₁ : IsControlIntegrable 𝓕 A V₁)
    (hV₂ : IsControlIntegrable 𝓕 A V₂) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (V₁ - V₂) X 𝓕 P t ω =
      stochIntegral B V₁ X 𝓕 P t ω - stochIntegral B V₂ X 𝓕 P t ω := by
  filter_upwards [stochIntegral_add hX_rc hX hA hV₁ hV₂.neg, stochIntegral_neg hX_rc hX hA hV₂]
    with ω h1 h2 t
  rw [sub_eq_add_neg, h1 t, h2 t, sub_eq_add_neg]

end Characterization


section ControlInequality

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}
  {τ : Ω → WithTop ι}

omit [NormedSpace ℝ E]
  [CompleteSpace G] in
/-- If the squared control seminorms of `Wₙ - V` at a stopping time tend to `0`, then
`liminf ‖Wₙ‖² ≤ ‖V‖²` for these seminorms. -/
lemma liminf_controlNormSq_le [SFinite P] (hA : Adapted 𝓕 A)
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_mono : ∀ ω, Monotone (A · ω))
    (hτ : IsStoppingTime 𝓕 τ) {W : ℕ → ι → Ω → E} (hW : ∀ n, StronglyMeasurable (uncurry (W n)))
    (hV : StronglyMeasurable (uncurry V))
    (h : Tendsto (fun n ↦ controlNormSq P A τ (fun t ω ↦ W n t ω - V t ω)) atTop (𝓝 0)) :
    liminf (fun n ↦ controlNormSq P A τ (W n)) atTop ≤ controlNormSq P A τ V := by
  set ν := controlMeasure P A hA hA_rc hA_mono τ
  have h_eq {U : ι → Ω → E} (hU : StronglyMeasurable (uncurry U)) :
      controlNormSq P A τ U = eLpNorm (uncurry U) 2 ν ^ 2 := by
    rw [eLpNorm_two_sq hU.aestronglyMeasurable,
      ← lintegral_controlMeasure_eq_controlNormSq hA hA_rc hA_mono hτ (hU.eNorm.pow_const 2)]
    rfl
  have h_sqrt : Tendsto (fun n ↦ eLpNorm (uncurry (W n) - uncurry V) 2 ν) atTop (𝓝 0) := by
    have h' : Tendsto (fun n ↦ eLpNorm (uncurry (W n) - uncurry V) 2 ν ^ 2) atTop (𝓝 0) := by
      convert h using 2 with n
      exact (h_eq (U := fun t ω ↦ W n t ω - V t ω) ((hW n).sub hV)).symm
    have h_rpow := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h'
    simp only [Function.comp_def, ENNReal.pow_rpow_inv_natCast two_ne_zero] at h_rpow
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h_rpow
  have h_bound (n : ℕ) : controlNormSq P A τ (W n) ≤
      (eLpNorm (uncurry V) 2 ν + eLpNorm (uncurry (W n) - uncurry V) 2 ν) ^ 2 := by
    rw [h_eq (hW n)]
    gcongr
    calc eLpNorm (uncurry (W n)) 2 ν = eLpNorm (uncurry V + (uncurry (W n) - uncurry V)) 2 ν := by
          rw [add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le one_le_two
  have h_lim : Tendsto (fun n ↦ (eLpNorm (uncurry V) 2 ν +
      eLpNorm (uncurry (W n) - uncurry V) 2 ν) ^ 2) atTop (𝓝 (eLpNorm (uncurry V) 2 ν ^ 2)) := by
    have := ((ENNReal.continuous_pow 2).tendsto _).comp
      ((tendsto_const_nhds (x := eLpNorm (uncurry V) 2 ν)).add h_sqrt)
    simpa [Function.comp_def] using this
  rw [h_eq hV, ← h_lim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall h_bound)

/-- **The control inequality extends to the stochastic integral** (Métivier, 24.4): for a process
`V` integrable with respect to a control process `A` of `X` and every stopping time `τ`,
`E[sup_{t < τ} ‖(∫ B (V, dX))_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. -/
theorem lintegral_iSup_stochIntegral_le [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V)
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2 ∂P ≤
      controlNormSq P A τ V := by
  obtain ⟨W, h⟩ := exists_isApproxSeq hA hV
  have hI := h.ae_tendsto_stochIntegral hX_rc hX
  set ρ : ℕ → Ω → WithTop ι := fun k ω ↦ min (τ ω) (controlTime A V k ω)
  have hρ (k : ℕ) : IsStoppingTime 𝓕 (ρ k) := hτ.min (hV.isStoppingTime_controlTime hA k)
  set f : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    ⨆ (t : ι) (_ : (t : WithTop ι) < ρ k ω), ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2
  -- the inequality before `τ_k`
  have h_step (k : ℕ) : ∫⁻ ω, f k ω ∂P ≤ controlNormSq P A τ V := by
    have h_meas (n : ℕ) : Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < ρ k ω),
        ‖(W n ●[B] X) t ω‖ₑ ^ 2 := by
      have := (W n).measurable_iSup_lt_eNorm_integral (B := B) hX_rc hX (hρ k)
      simp_rw [← ENNReal.iSup_pow_of_ne_zero two_ne_zero]
      exact this.pow_const 2
    obtain ⟨C, hC, hWC⟩ := h.exists_controlNormSq_le k
    have h_tendsto : Tendsto (fun n ↦ controlNormSq P A (ρ k) (fun t ω ↦ W n t ω - V t ω))
        atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ ↦ C * (4 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
        rw [← mul_zero C]
        exact ENNReal.Tendsto.const_mul
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hC)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
        fun n ↦ (controlNormSq_mono_right (fun ω ↦ min_le_right _ _) _).trans (hWC n)
    calc ∫⁻ ω, f k ω ∂P
        ≤ ∫⁻ ω, liminf (fun n ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < ρ k ω),
          ‖(W n ●[B] X) t ω‖ₑ ^ 2) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hI] with ω hω
          refine iSup₂_le fun t ht ↦ ?_
          have h_lim : Tendsto (fun n ↦ ‖(W n ●[B] X) t ω‖ₑ ^ 2) atTop
              (𝓝 (‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2)) :=
            ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp (hω t))
          rw [← h_lim.liminf_eq]
          exact liminf_le_liminf (Eventually.of_forall fun n ↦ le_iSup₂ (f := fun (t : ι)
            (_ : (t : WithTop ι) < ρ k ω) ↦ ‖(W n ●[B] X) t ω‖ₑ ^ 2) t ht)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < ρ k ω),
          ‖(W n ●[B] X) t ω‖ₑ ^ 2 ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (h_meas n).aemeasurable
      _ ≤ liminf (fun n ↦ controlNormSq P A (ρ k) (W n)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n ↦ hA.lintegral_iSup_le (W n) (hρ k))
      _ ≤ controlNormSq P A (ρ k) V :=
          liminf_controlNormSq_le hA.adapted hA.isRightContinuous hA.monotone (hρ k)
            (fun n ↦ (W n).isStronglyPredictable.mono 𝓕.predictable_le_prod)
            (hV.isStronglyPredictable.mono 𝓕.predictable_le_prod) h_tendsto
      _ ≤ controlNormSq P A τ V := controlNormSq_mono_right (fun ω ↦ min_le_left _ _) V
  -- monotone convergence as `k → ∞`
  have hf_meas (k : ℕ) : AEMeasurable (f k) P := by
    refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) ?_
      (fun t ↦ (stronglyMeasurable_stochIntegral hX t).eNorm.pow_const 2) (hρ k)
    filter_upwards [ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, hV⟩] with ω hω
    exact hω.continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm)
  have h_mono (ω : Ω) : Monotone fun k ↦ f k ω := fun k l hkl ↦
    iSup_mono fun t ↦ iSup_mono' fun ht ↦
      ⟨ht.trans_le (min_le_min le_rfl (monotone_controlTime A V ω hkl)), le_rfl⟩
  have h_sup (ω : Ω) : ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2
      = ⨆ k, f k ω := by
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_)
      (iSup_le fun k ↦ iSup_mono fun t ↦ iSup_mono' fun ht ↦ ⟨ht.trans_le (min_le_left _ _),
        le_rfl⟩)
    obtain ⟨k, hk⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous
      hV.lintegral_ne_top ω t
    exact le_iSup_of_le k (le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < ρ k ω) ↦
      ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) t (lt_min ht hk))
  simp_rw [h_sup]
  rw [lintegral_iSup' hf_meas (ae_of_all _ h_mono)]
  exact iSup_le h_step

end ControlInequality


section DominatedConvergence

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- **Dominated convergence theorem** for the stochastic integral (Métivier, 24.2 and 26.3): let
`A` be a control process of `X`, `Vₙ` predictable processes converging pointwise to `V`, with
`‖Vₙ‖ ≤ Φ` for a process `Φ` integrable with respect to `A`. Then `V` and the `Vₙ` are integrable
with respect to `A` and a subsequence of the stochastic integrals of the `Vₙ` converges almost
surely to the stochastic integral of `V`, uniformly on every interval `Iic T`. -/
theorem exists_subseq_tendstoUniformlyOn_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {V' : ℕ → ι → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ι → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    IsControlIntegrable 𝓕 A V ∧ (∀ n, IsControlIntegrable 𝓕 A (V' n)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ι,
        TendstoUniformlyOn (fun n t ↦ stochIntegral B (V' (φ n)) X 𝓕 P t ω)
          (stochIntegral B V X 𝓕 P · ω) atTop (Iic T) := by
  have hV_pred : IsStronglyPredictable 𝓕 V :=
    stronglyMeasurable_of_tendsto atTop hV' (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
  have h_le' (n : ℕ) (t : ι) (ω : Ω) : ‖V' n t ω‖ₑ ≤ ‖Φ t ω‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((h_le n t ω).trans (Real.le_norm_self _))
  have hV_le (t : ι) (ω : Ω) : ‖V t ω‖ₑ ≤ ‖Φ t ω‖ₑ :=
    le_of_tendsto' ((continuous_eNorm.tendsto _).comp (h_lim t ω)) fun n ↦ h_le' n t ω
  have hV'_int (n : ℕ) : IsControlIntegrable 𝓕 A (V' n) :=
    ⟨hV' n, fun ω t ↦ ne_top_of_le_ne_top (hΦ.lintegral_ne_top ω t)
      (lintegral_mono fun s ↦ by gcongr; exact h_le' n s ω)⟩
  have hV_int : IsControlIntegrable 𝓕 A V :=
    ⟨hV_pred, fun ω t ↦ ne_top_of_le_ne_top (hΦ.lintegral_ne_top ω t)
      (lintegral_mono fun s ↦ by gcongr; exact hV_le s ω)⟩
  refine ⟨hV_int, hV'_int, ?_⟩
  set σ := controlTime A Φ
  have hσ (k : ℕ) : IsStoppingTime 𝓕 (σ k) :=
    isStoppingTime_controlTime hA.adapted hA.monotone hA.isRightContinuous
      hΦ.isStronglyPredictable.isStronglyProgressive hΦ.lintegral_ne_top k
  set E' : ℕ → ℕ → ℝ≥0∞ := fun k n ↦ ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < σ k ω),
    ‖stochIntegral B (V' n) X 𝓕 P t ω - stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2 ∂P
  -- the stochastic integrals converge in the control seminorms
  have hE (k : ℕ) : Tendsto (E' k) atTop (𝓝 0) := by
    set ν := controlMeasure P A hA.adapted hA.isRightContinuous hA.monotone (σ k)
    have h_meas (n : ℕ) : Measurable fun p : ι × Ω ↦ ‖V' n p.1 p.2 - V p.1 p.2‖ₑ ^ 2 :=
      ((((hV' n).mono 𝓕.predictable_le_prod).sub
        (hV_pred.mono 𝓕.predictable_le_prod)).eNorm).pow_const 2
    have hΦ_meas : Measurable fun p : ι × Ω ↦ ‖Φ p.1 p.2‖ₑ ^ 2 :=
      ((hΦ.isStronglyPredictable.mono 𝓕.predictable_le_prod).eNorm).pow_const 2
    have h_cns : Tendsto (fun n ↦ controlNormSq P A (σ k) (fun t ω ↦ V' n t ω - V t ω)) atTop
        (𝓝 0) := by
      have h_eq (n : ℕ) : controlNormSq P A (σ k) (fun t ω ↦ V' n t ω - V t ω) =
          ∫⁻ p, ‖V' n p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ∂ν :=
        (lintegral_controlMeasure_eq_controlNormSq hA.adapted hA.isRightContinuous hA.monotone
          (hσ k) (V := fun t ω ↦ V' n t ω - V t ω) (h_meas n)).symm
      simp_rw [h_eq]
      have h_dct := tendsto_lintegral_of_dominated_convergence (μ := ν) (f := fun _ ↦ 0)
        (fun p ↦ 4 * ‖Φ p.1 p.2‖ₑ ^ 2) h_meas (fun n ↦ ae_of_all _ fun p ↦ ?_) ?_
        (ae_of_all _ fun p ↦ ?_)
      · simpa using h_dct
      · calc ‖V' n p.1 p.2 - V p.1 p.2‖ₑ ^ 2 ≤ (‖Φ p.1 p.2‖ₑ + ‖Φ p.1 p.2‖ₑ) ^ 2 := by
              gcongr
              exact eNorm_sub_le.trans (add_le_add (h_le' n _ _) (hV_le _ _))
          _ = 4 * ‖Φ p.1 p.2‖ₑ ^ 2 := by ring
      · rw [lintegral_const_mul _ hΦ_meas, lintegral_controlMeasure_eq_controlNormSq hA.adapted
          hA.isRightContinuous hA.monotone (hσ k) hΦ_meas]
        exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ne_top_of_le_ne_top
          (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k))
            (measure_ne_top P univ)) controlNormSq_controlTime_le)
      · have := ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp
          ((h_lim p.1 p.2).sub (tendsto_const_nhds (x := V p.1 p.2))))
        simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_cns
      (fun _ ↦ zero_le) fun n ↦ ?_
    calc E' k n = ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < σ k ω),
          ‖stochIntegral B (V' n - V) X 𝓕 P t ω‖ₑ ^ 2 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [stochIntegral_sub hX_rc hX hA (hV'_int n) hV_int] with ω hω
          simp_rw [hω]
      _ ≤ controlNormSq P A (σ k) (V' n - V) :=
          lintegral_iSup_stochIntegral_le hX_rc hX hA ((hV'_int n).sub hV_int) (hσ k)
      _ = controlNormSq P A (σ k) (fun t ω ↦ V' n t ω - V t ω) := rfl
  -- extraction of a subsequence
  obtain ⟨φ, hφ_mono, hφ⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ k ∈ Set.Iic n,
      E' k (φ n) ≤ 4⁻¹ ^ n := by
    refine Filter.extraction_forall_of_eventually
      (P := fun n m ↦ ∀ k ∈ Set.Iic n, E' k m ≤ 4⁻¹ ^ n) fun n ↦ ?_
    refine (Set.finite_Iic n).eventually_all.2 fun k _ ↦ ?_
    exact (hE k).eventually (Iic_mem_nhds (ENNReal.pow_pos (by norm_num) n))
  refine ⟨φ, hφ_mono, ?_⟩
  have h_rc := fun n ↦ ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, hV'_int n⟩
  have h_rcV := ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, hV_int⟩
  -- almost sure convergence before each `σ k`
  have h_ae (k : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < σ k ω),
      ‖stochIntegral B (V' (φ n)) X 𝓕 P t ω - stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) atTop
      (𝓝 0) := by
    set g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < σ k ω),
      ‖stochIntegral B (V' (φ (n + k))) X 𝓕 P t ω - stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2
    have hg_meas (n : ℕ) : AEMeasurable (g n) P := by
      refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖stochIntegral B (V' (φ (n + k))) X 𝓕 P t ω -
        stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) ?_ (fun t ↦ ?_) (hσ k)
      · filter_upwards [h_rc (φ (n + k)), h_rcV] with ω h1 h2
        exact (h1.sub h2).continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm)
      · exact (((stronglyMeasurable_stochIntegral hX t).sub
          (stronglyMeasurable_stochIntegral hX t)).eNorm).pow_const 2
    have h_sum : ∫⁻ ω, ∑' n, g n ω ∂P ≠ ∞ := by
      rw [lintegral_tsum hg_meas]
      refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (4 : ℝ≥0∞)⁻¹ ^ n) ?_
        (tsum_le_tsum fun n ↦ (hφ (n + k) k (by simp)).trans ?_)
      · rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by norm_num)).ne'
      · exact pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_add_right n k)
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas) h_sum] with ω hω
    exact (tendsto_add_atTop_iff_nat k).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  filter_upwards [ae_all_iff.2 h_ae] with ω hω T
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous hΦ.lintegral_ne_top ω T
  refine TendstoUniformlyOn.mono (s := {t : ι | (t : WithTop ι) < σ k ω}) ?_
    fun t ht ↦ (WithTop.coe_le_coe.2 ht).trans_lt hk
  rw [EMetric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(hω k).eventually (gt_mem_nhds (ENNReal.pow_pos hε 2))] with n hn t ht
  rw [edist_comm, eDist_eq_eNorm_sub]
  refine (ENNReal.pow_lt_pow_left_iff two_ne_zero).1 ((le_iSup₂ (f := fun (t : ι)
    (_ : (t : WithTop ι) < σ k ω) ↦ ‖stochIntegral B (V' (φ n)) X 𝓕 P t ω -
      stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2) t ht).trans_lt hn)

end DominatedConvergence

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory
open scoped ProbabilityTheory.SimpleProcess

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {A : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (V : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B ⇑V X 𝓕 P t ω = (V ●[B] X) t ω :=
  stochIntegral_simpleProcess (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX hA V

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) (V : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B ⇑V X 𝓕 P t ω = (V ●[B] X) t ω :=
  stochIntegral_simpleProcess hX_rc hX hA V

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {A : ℕ → Ω → ℝ} {V : ℕ → Ω → E}
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ℕ) (_ : (t : ℕ∞) < τ ω), ‖stochIntegral B V X 𝓕 P t ω‖ₑ ^ 2 ∂P ≤
      controlNormSq P A τ V :=
  lintegral_iSup_stochIntegral_le (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX
    hA hV hτ

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {V' : ℕ → ℝ≥0 → Ω → E}
    (hV' : ∀ n, IsStronglyPredictable 𝓕 (V' n)) {Φ : ℝ≥0 → Ω → ℝ}
    (hΦ : IsControlIntegrable 𝓕 A Φ) (h_le : ∀ n t ω, ‖V' n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n t ↦ stochIntegral B (V' (φ n)) X 𝓕 P t ω)
        (stochIntegral B V X 𝓕 P · ω) atTop (Iic T) :=
  (exists_subseq_tendstoUniformlyOn_stochIntegral hX_rc hX hA hV' hΦ h_le h_lim).2.2

end Examples
