/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.DenseCountable
public import BrownianMotion.StochasticIntegral.Cadlag
public import BrownianMotion.StochasticIntegral.MonotoneProcess
public import BrownianMotion.StochasticIntegral.SimpleProcess

/-! # Control processes

Let `X : ι → Ω → F` be a process and `B : E →L[ℝ] F →L[ℝ] G` a continuous bilinear map. A control
process for `X` (Métivier, 23.9 and 23.13) is an adapted process `A` with nonnegative, monotone and
right-continuous paths such that for every simple process `V` and every stopping time `τ`,
`E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V_s‖² dA_s]`.
The stochastic integral against `X` is then built as the continuous extension of the elementary
integral, for the seminorms given by the right-hand side.

## Main definitions

* `ProbabilityTheory.stieltjesMeasureOfMono f`: the Stieltjes measure of a monotone right-continuous
  function `f : ι → ℝ`, and `0` for other functions.
* `ProbabilityTheory.leftValue A τ`: the left value `A_{τ-} = sup_{t < τ} A_t` of a process at a
  random time, as an extended nonnegative real.
* `ProbabilityTheory.IsControlProcess B X A 𝓕 P`: `A` is a control process for `X`.

## Main statements

* `ProbabilityTheory.IsControlProcess.mono`: a larger process, with a larger Stieltjes measure, is
  still a control process. In particular `A + C` is a control process for `X` for every adapted
  process `C` with nonnegative, monotone and right-continuous paths
  (`ProbabilityTheory.IsControlProcess.add_right`), and so is `c A` for `c ≥ 1`.
* `ProbabilityTheory.IsControlProcess.smul`: `|c| A` is a control process for `c • X`.
* `ProbabilityTheory.IsControlProcess.add`: if `A₁` controls `X₁` and `A₂` controls `X₂`, then
  `2 (A₁ + A₂)` controls `X₁ + X₂`.
* `ProbabilityTheory.measurable_iSup_lt`, `ProbabilityTheory.aemeasurable_iSup_lt`: the supremum
  over `t < τ` of a process with (almost surely) right-continuous paths is (almost everywhere)
  measurable.
* `ProbabilityTheory.IsControlProcess.comp_left`,
  `ProbabilityTheory.IsControlProcess.continuousLinearMap_comp`: control processes for integrands
  mapped by a contraction, and for the image of the integrator by a linear map of norm at most `1`.

## Implementation notes

The supremum in the definition is over the times `t < τ` and the integral is over the open
interval `(⊥, τ)`, and the left value `A_{τ-}` appears instead of `A_τ`: the stopping times
`τₙ = inf {t | A_t ≥ n}` then satisfy `A_{τₙ-} ≤ n`, which localizes processes whose jumps are not
locally integrable.

The constants of Métivier's proof of 23.9 are corrected: his control `2 (2 ∨ |V|)` for a process
with finite variation `V` gives no mass to the intervals on which `|V| < 2`.

The expectation of the supremum is a lower Lebesgue integral, which is not subadditive for
non-measurable functions: some statements (such as `IsControlProcess.add`) assume that the paths
are right-continuous and the values strongly measurable, so that the suprema are measurable.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §23.
* M. Métivier and J. Pellaumail, *Stochastic Integration*.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

-- TODO: move to `Mathlib/Data/ENNReal/Operations.lean`
lemma _root_.ENNReal.add_sq_le_two_mul (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h := add_sq_le (a := a) (b := b)
  rw [mul_add] at h
  exact_mod_cast h

-- TODO: move to `Mathlib/Analysis/Normed/Group/Basic.lean`
lemma _root_.eNorm_add_sq_le {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 :=
  (pow_le_pow_left₀ zero_le (eNorm_add_le x y) 2).trans (ENNReal.add_sq_le_two_mul _ _)

-- TODO: move to `Mathlib/Analysis/Normed/Group/Basic.lean`
lemma _root_.norm_add_sq_le {F : Type*} [SeminormedAddCommGroup F] (x y : F) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (add_sq_le.trans_eq (by ring))

section StieltjesMeasureOfMono

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {f g : ι → ℝ}

open scoped Classical in
/-- The Stieltjes measure of a function `f : ι → ℝ`. If `f` is monotone and right-continuous, it is
the measure `df` which gives mass `f b - f a` to `(a, b]` (and no mass to the bottom element of
`ι`, if any). It is `0` for other functions. -/
noncomputable def stieltjesMeasureOfMono (f : ι → ℝ) : Measure ι :=
  if h : Monotone f ∧ IsRightContinuous f then
    (StieltjesFunction.mk f h.1 fun x ↦ continuousWithinAt_Ioi_iff_Ici.1 (h.2 x)).measure
  else 0

lemma stieltjesMeasureOfMono_eq (hf : Monotone f) (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f =
      (StieltjesFunction.mk f hf fun x ↦ continuousWithinAt_Ioi_iff_Ici.1 (hf_rc x)).measure := by
  rw [stieltjesMeasureOfMono, dite_eq_left ⟨hf, hf_rc⟩]

lemma stieltjesMeasureOfMono_of_not (h : ¬ (Monotone f ∧ IsRightContinuous f)) :
    stieltjesMeasureOfMono f = 0 := by
  rw [stieltjesMeasureOfMono, dite_eq_right h]

@[simp]
lemma stieltjesMeasureOfMono_Ioc (hf : Monotone f) (hf_rc : IsRightContinuous f) (a b : ι) :
    stieltjesMeasureOfMono f (Ioc a b) = ENNReal.ofReal (f b - f a) := by
  rw [stieltjesMeasureOfMono_eq hf hf_rc, StieltjesFunction.measure_Ioc]
  rfl

@[simp]
lemma stieltjesMeasureOfMono_botSet : stieltjesMeasureOfMono f botSet = 0 := by
  unfold stieltjesMeasureOfMono
  split_ifs
  · exact StieltjesFunction.measure_botSet _
  · rfl

@[simp]
lemma stieltjesMeasureOfMono_singleton_bot [OrderBot ι] : stieltjesMeasureOfMono f {⊥} = 0 := by
  rw [← botSet_eq_singleton_of_isBot isBot_bot, stieltjesMeasureOfMono_botSet]

instance : IsLocallyFiniteMeasure (stieltjesMeasureOfMono f) := by
  unfold stieltjesMeasureOfMono
  split_ifs <;> infer_instance

/-- The Stieltjes measure of a path of a process with monotone right-continuous paths. -/
lemma _root_.StieltjesFunction.measure_rightContMono {Ω : Type*} {X : ι → Ω → ℝ}
    (hcont : ∀ ω, IsRightContinuous (X · ω)) (hmono : ∀ ω, Monotone (X · ω)) (ω : Ω) :
    (StieltjesFunction.rightContMono hcont hmono ω).measure = stieltjesMeasureOfMono (X · ω) :=
  (stieltjesMeasureOfMono_eq (hmono ω) (hcont ω)).symm

@[simp]
lemma stieltjesMeasureOfMono_const (c : ℝ) : stieltjesMeasureOfMono (fun _ : ι ↦ c) = 0 := by
  rw [stieltjesMeasureOfMono_eq monotone_const IsRightContinuous.const]
  exact StieltjesFunction.measure_const c

lemma stieltjesMeasureOfMono_add (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (hg : Monotone g) (hg_rc : IsRightContinuous g) :
    stieltjesMeasureOfMono (fun x ↦ f x + g x) =
      stieltjesMeasureOfMono f + stieltjesMeasureOfMono g := by
  rw [stieltjesMeasureOfMono_eq (f := fun x ↦ f x + g x) (hf.add hg) (hf_rc.add hg_rc),
    stieltjesMeasureOfMono_eq hf hf_rc, stieltjesMeasureOfMono_eq hg hg_rc,
    ← StieltjesFunction.measure_add]
  rfl

lemma stieltjesMeasureOfMono_const_mul (c : ℝ≥0) (hf : Monotone f) (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono (fun x ↦ (c : ℝ) * f x) = c • stieltjesMeasureOfMono f := by
  have h_rc : IsRightContinuous (fun x ↦ (c : ℝ) * f x) :=
    fun x ↦ (continuous_const_mul (c : ℝ)).continuousAt.comp_continuousWithinAt (hf_rc x)
  rw [stieltjesMeasureOfMono_eq (f := fun x ↦ (c : ℝ) * f x) (hf.const_mul c.coe_nonneg) h_rc,
    stieltjesMeasureOfMono_eq hf hf_rc, ← StieltjesFunction.measure_smul]
  rfl

/-- The Stieltjes measure of a stopped monotone right-continuous function is the restriction of its
Stieltjes measure. -/
lemma stieltjesMeasureOfMono_comp_min (hf : Monotone f) (hf_rc : IsRightContinuous f) (t : ι) :
    stieltjesMeasureOfMono (fun s ↦ f (min s t)) = (stieltjesMeasureOfMono f).restrict (Iic t) := by
  have hg : Monotone (fun s ↦ f (min s t)) := fun a b hab ↦ hf (min_le_min_right t hab)
  have hg_rc : IsRightContinuous (fun s ↦ f (min s t)) :=
    hf_rc.comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right t h)
      (continuous_id.min continuous_const)
  rw [stieltjesMeasureOfMono_eq hg hg_rc]
  refine (StieltjesFunction.eq_measure_of_measure_Ioc _ (fun a b hab ↦ ?_) ?_).symm
  · rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic,
      stieltjesMeasureOfMono_Ioc hf hf_rc]
    change _ = ENNReal.ofReal (f (min b t) - f (min a t))
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat]
    · rw [min_eq_right hta, min_eq_right (hta.trans hab.le), sub_self, ENNReal.ofReal_zero,
        ENNReal.ofReal_eq_zero, sub_nonpos]
      exact hf hta
  · exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans
      stieltjesMeasureOfMono_botSet.le)

omit [CompactIccSpace ι] [SecondCountableTopology ι] in
/-- A lintegral on `ι` is bounded by any bound of the lintegrals on the intervals `Iic t`. -/
lemma lintegral_le_of_forall_setLIntegral_Iic_le [OrderBot ι]
    [(atTop : Filter ι).IsCountablyGenerated] {μ : Measure ι} {g : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ t, ∫⁻ s in Iic t, g s ∂μ ≤ a) : ∫⁻ s, g s ∂μ ≤ a := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_univ : (univ : Set ι) = ⋃ n, Iic (u n) := by
    ext s
    simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
    exact (hu.eventually_ge_atTop s).exists
  have h_mono : Monotone fun n ↦ Iic (u n) := fun n m hnm ↦ Iic_subset_Iic.2 (hu_mono hnm)
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, h_univ,
    h_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  rw [withDensity_apply _ measurableSet_Iic]
  exact h (u n)

/-- For the Stieltjes measure of a function on `ι`, the intervals `Iic t` and `(⊥, t]` are equal
up to a null set. -/
lemma Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono [OrderBot ι] (f : ι → ℝ) (t : ι) :
    (Iic t : Set ι) =ᵐ[stieltjesMeasureOfMono f] Ioc ⊥ t := by
  rw [← Icc_bot, ← insert_left_Ioc bot_le, insert_eq]
  exact union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.2 stieltjesMeasureOfMono_singleton_bot)

/-- If `F t` is the integral of `g` against `df` on `(⊥, t]` for every `t ≤ c`, then the integral
of `g` on `{s ≤ c}` is bounded by the total variation of `F`. -/
lemma setLIntegral_le_eVariationOn [OrderBot ι] [(atTop : Filter ι).IsCountablyGenerated]
    {f : ι → ℝ}
    {g : ι → ℝ≥0∞} {F : ι → ℝ} {c : WithTop ι}
    (hF : ∀ t : ι, (t : WithTop ι) ≤ c →
      ENNReal.ofReal (F t) = ∫⁻ s in Ioc ⊥ t, g s ∂(stieltjesMeasureOfMono f)) :
    ∫⁻ s in {s : ι | (s : WithTop ι) ≤ c}, g s ∂(stieltjesMeasureOfMono f)
      ≤ eVariationOn F univ := by
  have hF_bot : F ⊥ ≤ 0 := by
    have h := hF ⊥ (by simp)
    rw [Ioc_self, Measure.restrict_empty, lintegral_zero_measure] at h
    exact ENNReal.ofReal_eq_zero.1 h
  have h_le (t : ι) (ht : (t : WithTop ι) ≤ c) :
      ∫⁻ s in Iic t, g s ∂(stieltjesMeasureOfMono f) ≤ eVariationOn F univ := by
    rw [setLIntegral_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono f t), ← hF t ht]
    refine le_trans ?_ (eVariationOn.edist_le F (mem_univ t) (mem_univ ⊥))
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((by linarith : F t ≤ F t - F ⊥).trans (le_abs_self _))
  induction c using WithTop.recTopCoe with
  | top =>
    simp only [le_top, ofPred_true, Measure.restrict_univ]
    exact lintegral_le_of_forall_setLIntegral_Iic_le fun t ↦ h_le t le_top
  | coe c =>
    have h_eq : {s : ι | (s : WithTop ι) ≤ c} = Iic c := by
      ext s
      simp
    rw [h_eq]
    exact h_le c le_rfl

omit [CompactIccSpace ι] [SecondCountableTopology ι] in
/-- If `ofReal (I t) = ∫_{(⊥, t]} g dμ` for a nonnegative real function `I`, then
`ofReal (I b - I a) = ∫_{(a, b]} g dμ`. -/
lemma ofReal_sub_eq_setLIntegral_Ioc [OrderBot ι] {I : ι → ℝ} {μ : Measure ι} {g : ι → ℝ≥0∞}
    (h_eq : ∀ t, ENNReal.ofReal (I t) = ∫⁻ r in Ioc ⊥ t, g r ∂μ) (h_nonneg : ∀ t, 0 ≤ I t)
    {a b : ι} (hab : a ≤ b) : ENNReal.ofReal (I b - I a) = ∫⁻ r in Ioc a b, g r ∂μ := by
  have h_split : ∫⁻ r in Ioc ⊥ b, g r ∂μ = ∫⁻ r in Ioc ⊥ a, g r ∂μ + ∫⁻ r in Ioc a b, g r ∂μ := by
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc bot_le hab]
  rw [ENNReal.ofReal_sub _ (h_nonneg a), h_eq, h_eq, h_split,
    ENNReal.add_sub_cancel_left (by rw [← h_eq]; exact ENNReal.ofReal_ne_top)]

omit [TopologicalSpace ι] [OrderTopology ι] [CompactIccSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] in
/-- If `ofReal (I t) = ∫_{(⊥, t]} g dμ` for a nonnegative real function `I`, then `I` is
nondecreasing. -/
lemma monotone_of_ofReal_eq_setLIntegral_Ioc [OrderBot ι] {I : ι → ℝ} {μ : Measure ι}
    {g : ι → ℝ≥0∞} (h_eq : ∀ t, ENNReal.ofReal (I t) = ∫⁻ r in Ioc ⊥ t, g r ∂μ)
    (h_nonneg : ∀ t, 0 ≤ I t) : Monotone I := fun a b hab ↦ by
  rw [← ENNReal.ofReal_le_ofReal_iff (h_nonneg b), h_eq, h_eq]
  exact lintegral_mono_set (Ioc_subset_Ioc_right hab)

end StieltjesMeasureOfMono

section LeftValue

variable {ι Ω : Type*} [Preorder ι] {A A' : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {ω : Ω}

/-- The left value `A_{τ-} = sup_{t < τ} A_t` of a process `A` at a random time `τ`, as an extended
nonnegative real: the supremum of `ENNReal.ofReal (A t ω)` over the times `t < τ ω`. It is `0` if
there is no such time. -/
noncomputable def leftValue (A : ι → Ω → ℝ) (τ : Ω → WithTop ι) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ENNReal.ofReal (A t ω)

lemma le_leftValue {t : ι} (ht : (t : WithTop ι) < τ ω) :
    ENNReal.ofReal (A t ω) ≤ leftValue A τ ω :=
  le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦ ENNReal.ofReal (A t ω)) t ht

lemma leftValue_le_iff {c : ℝ≥0∞} :
    leftValue A τ ω ≤ c ↔ ∀ t : ι, (t : WithTop ι) < τ ω → ENNReal.ofReal (A t ω) ≤ c :=
  iSup₂_le_iff

lemma leftValue_mono (h : ∀ t, A t ω ≤ A' t ω) : leftValue A τ ω ≤ leftValue A' τ ω :=
  iSup₂_mono fun t _ ↦ ENNReal.ofReal_le_ofReal (h t)

lemma leftValue_mono_right (h : τ ω ≤ σ ω) : leftValue A τ ω ≤ leftValue A σ ω :=
  iSup_mono fun _ ↦ iSup_mono' fun ht ↦ ⟨ht.trans_le h, le_rfl⟩

lemma leftValue_const_mul {c : ℝ} (hc : 0 ≤ c) :
    leftValue (fun t ω ↦ c * A t ω) τ ω = ENNReal.ofReal c * leftValue A τ ω := by
  simp_rw [leftValue, ENNReal.mul_iSup, ENNReal.ofReal_mul hc]

end LeftValue

section SupBefore

/-! ### Measurability of suprema over the times before a stopping time -/

variable {ι Ω : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι]

/-- For a right-continuous function `f`, the supremum of `f` over the times `t < s` is its
supremum over the times `t < s` of the countable set `denseSet ι`. -/
lemma iSup_coe_lt_eq_iSup_denseSet {f : ι → ℝ≥0∞} (hf : IsRightContinuous f) (s : WithTop ι) :
    ⨆ (t : ι) (_ : (t : WithTop ι) < s), f t =
      ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < s), f t := by
  refine le_antisymm (iSup₂_le fun t hts ↦ ?_) (iSup_mono fun t ↦ iSup_le fun _ ↦ le_rfl)
  rcases eq_or_neBot (𝓝[>] t) with h | h
  · exact le_iSup₂_of_le t (mem_denseSet_of_nhdsGT_eq_bot h) (le_iSup_of_le hts le_rfl)
  -- `f t` is the limit of `f` along the points of `denseSet ι` in `(t, s)`
  obtain ⟨w, htw, hws⟩ : ∃ w, t < w ∧ (w : WithTop ι) ≤ s := by
    cases s with
    | top =>
      obtain ⟨w, hw⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin (s := Ioi t) (a := t))
      exact ⟨w, hw, le_top⟩
    | coe s => exact ⟨s, WithTop.coe_lt_coe.1 hts, le_rfl⟩
  have hne : (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s}).NeBot := by
    rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨O, hO, htO, hOU⟩ := mem_nhdsWithin.1 hU
    have hW : O ∩ Ioo t w ∈ 𝓝[>] t :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds htO)) (Ioo_mem_nhdsGT htw)
    obtain ⟨d, hd_mem, hdO, hd⟩ :=
      (denseSet_dense ι).exists_mem_open (hO.inter isOpen_Ioo) (Filter.nonempty_of_mem hW)
    exact ⟨d, hOU ⟨hdO, hd.1⟩, hd_mem, (WithTop.coe_lt_coe.2 hd.2).trans_le hws⟩
  have h_tendsto : Tendsto f (𝓝[>] t ⊓ 𝓟 {u | u ∈ denseSet ι ∧ (u : WithTop ι) < s})
      (𝓝 (f t)) := (hf t).mono_left inf_le_left
  refine le_of_tendsto h_tendsto ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with u hu
  exact le_iSup₂_of_le u hu.1 (le_iSup_of_le hu.2 le_rfl)

variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

/-- The supremum over the times `t < τ` in the countable set `denseSet ι` of a process with
measurable values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_denseSet_lt {f : ι → Ω → ℝ≥0∞} (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : t ∈ denseSet ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  refine Measurable.biSup _ (denseSet_countable ι) fun t _ ↦ ?_
  have h_eq : (fun ω ↦ ⨆ (_ : (t : WithTop ι) < τ ω), f t ω) =
      {ω | (t : WithTop ι) < τ ω}.indicator (f t) := by
    ext ω
    by_cases h : (t : WithTop ι) < τ ω <;> simp [h]
  rw [h_eq]
  refine (hf t).indicator ?_
  have := (hτ.measurableSet_le t).compl
  simp only [compl_ofPred, not_le] at this
  exact 𝓕.le t _ this

/-- The supremum over the times `t < τ` of a process with right-continuous paths and measurable
values is measurable, for a stopping time `τ`. -/
lemma measurable_iSup_lt {f : ι → Ω → ℝ≥0∞} (hf_rc : ∀ ω, IsRightContinuous (f · ω))
    (hf : ∀ t, Measurable (f t)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω := by
  simp_rw [iSup_coe_lt_eq_iSup_denseSet (hf_rc _)]
  exact measurable_iSup_denseSet_lt hf hτ

/-- The supremum over the times `t < τ` of a process with almost surely right-continuous paths and
measurable values is almost everywhere measurable, for a stopping time `τ`. -/
lemma aemeasurable_iSup_lt {P : Measure Ω} {f : ι → Ω → ℝ≥0∞}
    (hf_rc : ∀ᵐ ω ∂P, IsRightContinuous (f · ω)) (hf : ∀ t, Measurable (f t))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), f t ω) P :=
  (measurable_iSup_denseSet_lt hf hτ).aemeasurable.congr <| by
    filter_upwards [hf_rc] with ω hω
    exact (iSup_coe_lt_eq_iSup_denseSet hω _).symm

end SupBefore

section Definition

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X X₁ X₂ : ι → Ω → F} {A A' A₁ A₂ C : ι → Ω → ℝ}

open SimpleProcess

/-- A **control process** for `X` (Métivier, 23.9 and 23.13): an adapted process `A` with
nonnegative, monotone and right-continuous paths such that for every simple process `V` and every
stopping time `τ`,
`E[sup_{t < τ} ‖(V ●[B] X)_t‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V_s‖² dA_s]`,
where `dA` is the Stieltjes measure of the paths of `A` and `A_{τ-} = sup_{t < τ} A_t`. -/
structure IsControlProcess (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F) (A : ι → Ω → ℝ)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  adapted : Adapted 𝓕 A
  nonneg : ∀ t ω, 0 ≤ A t ω
  monotone : ∀ ω, Monotone (A · ω)
  isRightContinuous : ∀ ω, IsRightContinuous (A · ω)
  lintegral_iSup_le (V : SimpleProcess E 𝓕) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono (A · ω)) ∂P

namespace IsControlProcess

/-- A process which is larger than a control process, and whose paths have larger Stieltjes
measures, is a control process. -/
lemma mono (hA : IsControlProcess B X A 𝓕 P) (hA'_adapted : Adapted 𝓕 A')
    (hA'_mono : ∀ ω, Monotone (A' · ω)) (hA'_rc : ∀ ω, IsRightContinuous (A' · ω))
    (h_le : ∀ t ω, A t ω ≤ A' t ω)
    (h_meas : ∀ ω, stieltjesMeasureOfMono (A · ω) ≤ stieltjesMeasureOfMono (A' · ω)) :
    IsControlProcess B X A' 𝓕 P where
  adapted := hA'_adapted
  nonneg t ω := (hA.nonneg t ω).trans (h_le t ω)
  monotone := hA'_mono
  isRightContinuous := hA'_rc
  lintegral_iSup_le V _ hτ := (hA.lintegral_iSup_le V hτ).trans <| lintegral_mono fun ω ↦
    mul_le_mul' (leftValue_mono (h_le · ω))
      (lintegral_mono' (Measure.restrict_mono subset_rfl (h_meas ω)) le_rfl)

/-- If `A` is a control process for `X`, so is `A + C` for every adapted process `C` with
nonnegative, monotone and right-continuous paths. -/
lemma add_right (hA : IsControlProcess B X A 𝓕 P) (hC_adapted : Adapted 𝓕 C)
    (hC_nonneg : ∀ t ω, 0 ≤ C t ω) (hC_mono : ∀ ω, Monotone (C · ω))
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) :
    IsControlProcess B X (A + C) 𝓕 P := by
  refine hA.mono (hA.adapted.add hC_adapted) (fun ω ↦ (hA.monotone ω).add (hC_mono ω))
    (fun ω ↦ (hA.isRightContinuous ω).add (hC_rc ω))
    (fun t ω ↦ le_add_of_nonneg_right (hC_nonneg t ω)) fun ω ↦ ?_
  have h := stieltjesMeasureOfMono_add (hA.monotone ω) (hA.isRightContinuous ω) (hC_mono ω)
    (hC_rc ω)
  simp only [Pi.add_apply]
  rw [h]
  exact Measure.le_add_right le_rfl

/-- If `A` is a control process for `X`, so is `A + c` for every constant `c ≥ 0`. -/
lemma add_const (hA : IsControlProcess B X A 𝓕 P) {c : ℝ} (hc : 0 ≤ c) :
    IsControlProcess B X (fun t ω ↦ A t ω + c) 𝓕 P :=
  hA.add_right (C := fun _ _ ↦ c) (fun _ ↦ measurable_const) (fun _ _ ↦ hc)
    (fun _ ↦ monotone_const) (fun _ ↦ IsRightContinuous.const)

/-- If `A` is a control process for `X`, so is `c A` for every constant `c ≥ 1`. -/
lemma const_mul (hA : IsControlProcess B X A 𝓕 P) {c : ℝ} (hc : 1 ≤ c) :
    IsControlProcess B X (fun t ω ↦ c * A t ω) 𝓕 P := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine hA.mono (fun t ↦ (hA.adapted t).const_mul c) (fun ω ↦ (hA.monotone ω).const_mul hc0)
    (fun ω x ↦ (continuous_const_mul c).continuousAt.comp_continuousWithinAt
      (hA.isRightContinuous ω x))
    (fun t ω ↦ le_mul_of_one_le_left (hA.nonneg t ω) hc) fun ω ↦ ?_
  have h := stieltjesMeasureOfMono_const_mul c.toNNReal (hA.monotone ω) (hA.isRightContinuous ω)
  rw [Real.coe_toNNReal c hc0] at h
  rw [h]
  refine Measure.le_iff'.2 fun s ↦ ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine le_mul_of_one_le_left zero_le ?_
  have : (1 : ℝ≥0) ≤ c.toNNReal := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hc
  exact_mod_cast this

/-- If `A` is a control process for `X`, then `|c| A` is a control process for `c • X`. -/
lemma smul (hA : IsControlProcess B X A 𝓕 P) (c : ℝ) :
    IsControlProcess B (c • X) (fun t ω ↦ |c| * A t ω) 𝓕 P where
  adapted t := (hA.adapted t).const_mul _
  nonneg t ω := mul_nonneg (abs_nonneg c) (hA.nonneg t ω)
  monotone ω := (hA.monotone ω).const_mul (abs_nonneg c)
  isRightContinuous ω x := (continuous_const_mul |c|).continuousAt.comp_continuousWithinAt
    (hA.isRightContinuous ω x)
  lintegral_iSup_le V τ hτ := by
    have h_abs : |c| = (‖c‖₊ : ℝ) := by rw [coe_nnNorm, Real.norm_eq_abs]
    have h_meas (ω : Ω) : stieltjesMeasureOfMono (fun t ↦ |c| * A t ω) =
        ‖c‖₊ • stieltjesMeasureOfMono (A · ω) := by
      rw [h_abs]
      exact stieltjesMeasureOfMono_const_mul _ (hA.monotone ω) (hA.isRightContinuous ω)
    have h_c : ‖c‖ₑ ^ 2 = ENNReal.ofReal |c| * (‖c‖₊ : ℝ≥0∞) := by
      rw [h_abs, ENNReal.ofReal_coe_nnreal, sq, eNorm_eq_nnNorm]
    have h_lhs (ω : Ω) : ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] (c • X)) t ω‖ₑ ^ 2 =
        ‖c‖ₑ ^ 2 * ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X) t ω‖ₑ ^ 2 := by
      simp_rw [ENNReal.mul_iSup, integral_smul_right, Pi.smul_apply, eNorm_smul, mul_pow]
    have h_rhs (ω : Ω) : leftValue (fun t ω ↦ |c| * A t ω) τ ω *
        ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}, ‖V s ω‖ₑ ^ 2
          ∂(stieltjesMeasureOfMono (fun t ↦ |c| * A t ω)) =
        ‖c‖ₑ ^ 2 * (leftValue A τ ω * ∫⁻ s in {s | ⊥ < s ∧ (s : WithTop ι) < τ ω},
          ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))) := by
      rw [leftValue_const_mul (abs_nonneg c), h_meas, Measure.restrict_smul,
        lintegral_smul_measure, h_c, ENNReal.smul_def, smul_eq_mul]
      ring
    simp_rw [h_lhs, h_rhs]
    rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    exact mul_le_mul_right (hA.lintegral_iSup_le V hτ) _

/-- If `A₁` is a control process for `X₁` and `A₂` is a control process for `X₂`, then
`2 (A₁ + A₂)` is a control process for `X₁ + X₂`. The process `X₁` is assumed to have
right-continuous paths and strongly measurable values, so that the suprema of its elementary
integrals are measurable. -/
lemma add (hX₁_rc : ∀ ω, IsRightContinuous (X₁ · ω))
    (hX₁ : ∀ t, StronglyMeasurable (X₁ t)) (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P)
    (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P) :
    IsControlProcess B (X₁ + X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P where
  adapted t := ((hA₁.adapted t).add (hA₂.adapted t)).const_mul 2
  nonneg t ω := mul_nonneg zero_le_two (add_nonneg (hA₁.nonneg t ω) (hA₂.nonneg t ω))
  monotone ω := ((hA₁.monotone ω).add (hA₂.monotone ω)).const_mul zero_le_two
  isRightContinuous ω x := (continuous_const_mul 2).continuousAt.comp_continuousWithinAt
    (((hA₁.isRightContinuous ω).add (hA₂.isRightContinuous ω)) x)
  lintegral_iSup_le V τ hτ := by
    set J : Ω → Set ι := fun ω ↦ {s | ⊥ < s ∧ (s : WithTop ι) < τ ω}
    -- the suprema for `X₁` and `X₂`, and the bounds of the control processes
    set S₁ : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X₁) t ω‖ₑ ^ 2
    set S₂ : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] X₂) t ω‖ₑ ^ 2
    set M₁ : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in J ω, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A₁ · ω))
    set M₂ : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in J ω, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A₂ · ω))
    set L : Ω → ℝ≥0∞ := fun ω ↦ leftValue (fun t ω ↦ A₁ t ω + A₂ t ω) τ ω
    have hS₁ : Measurable S₁ := measurable_iSup_lt (f := fun t ω ↦ ‖(V ●[B] X₁) t ω‖ₑ ^ 2)
      (fun ω ↦ (SimpleProcess.isRightContinuous_integral hX₁_rc V ω).continuous_comp
        ((ENNReal.continuous_pow 2).comp continuous_eNorm))
      (fun t ↦ ((V.stronglyMeasurable_integral hX₁ t).eNorm).pow_const 2) hτ
    have h_lhs : ∀ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
        ‖(V ●[B] (X₁ + X₂)) t ω‖ₑ ^ 2 ≤ 2 * S₁ ω + 2 * S₂ ω := by
      intro ω
      refine iSup₂_le fun t ht ↦ ?_
      rw [integral_add_right, Pi.add_apply, Pi.add_apply]
      refine (eNorm_add_sq_le _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_right (le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦
          ‖(V ●[B] X₁) t ω‖ₑ ^ 2) t ht) _
      · exact mul_le_mul_right (le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ ω) ↦
          ‖(V ●[B] X₂) t ω‖ₑ ^ 2) t ht) _
    have h_rhs : ∀ ω, 2 * (leftValue A₁ τ ω * M₁ ω) + 2 * (leftValue A₂ τ ω * M₂ ω) ≤
        leftValue (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) τ ω *
          ∫⁻ s in J ω, ‖V s ω‖ₑ ^ 2
            ∂(stieltjesMeasureOfMono (fun t ↦ 2 * (A₁ t ω + A₂ t ω))) := by
      intro ω
      have h_meas : stieltjesMeasureOfMono (fun t ↦ 2 * (A₁ t ω + A₂ t ω)) =
          (2 : ℝ≥0) • (stieltjesMeasureOfMono (A₁ · ω) + stieltjesMeasureOfMono (A₂ · ω)) := by
        rw [← stieltjesMeasureOfMono_add (hA₁.monotone ω) (hA₁.isRightContinuous ω)
          (hA₂.monotone ω) (hA₂.isRightContinuous ω)]
        exact_mod_cast stieltjesMeasureOfMono_const_mul 2
          ((hA₁.monotone ω).add (hA₂.monotone ω))
          ((hA₁.isRightContinuous ω).add (hA₂.isRightContinuous ω))
      have hL₁ : leftValue A₁ τ ω ≤ L ω :=
        leftValue_mono fun t ↦ le_add_of_nonneg_right (hA₂.nonneg t ω)
      have hL₂ : leftValue A₂ τ ω ≤ L ω :=
        leftValue_mono fun t ↦ le_add_of_nonneg_left (hA₁.nonneg t ω)
      rw [leftValue_const_mul zero_le_two, h_meas, Measure.restrict_smul, lintegral_smul_measure,
        Measure.restrict_add, lintegral_add_measure, ENNReal.smul_def, smul_eq_mul,
        ENNReal.ofReal_ofNat]
      calc 2 * (leftValue A₁ τ ω * M₁ ω) + 2 * (leftValue A₂ τ ω * M₂ ω)
          ≤ 2 * (L ω * M₁ ω) + 2 * (L ω * M₂ ω) := by gcongr
        _ ≤ 2 * L ω * ((2 : ℝ≥0) * (M₁ ω + M₂ ω)) := by
          rw [ENNReal.coe_ofNat, ← mul_add, ← mul_add]
          calc 2 * (L ω * (M₁ ω + M₂ ω)) = 1 * (2 * (L ω * (M₁ ω + M₂ ω))) := (one_mul _).symm
            _ ≤ 2 * (2 * (L ω * (M₁ ω + M₂ ω))) := by gcongr; exact one_le_two
            _ = 2 * L ω * (2 * (M₁ ω + M₂ ω)) := by ring
    calc ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(V ●[B] (X₁ + X₂)) t ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, 2 * S₁ ω + 2 * S₂ ω ∂P := lintegral_mono h_lhs
      _ = 2 * ∫⁻ ω, S₁ ω ∂P + 2 * ∫⁻ ω, S₂ ω ∂P := by
        rw [lintegral_add_left' (hS₁.const_mul 2).aemeasurable, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * ∫⁻ ω, leftValue A₁ τ ω * M₁ ω ∂P + 2 * ∫⁻ ω, leftValue A₂ τ ω * M₂ ω ∂P := by
        exact add_le_add (mul_le_mul_right (hA₁.lintegral_iSup_le V hτ) _)
          (mul_le_mul_right (hA₂.lintegral_iSup_le V hτ) _)
      _ = ∫⁻ ω, 2 * (leftValue A₁ τ ω * M₁ ω) ∂P + ∫⁻ ω, 2 * (leftValue A₂ τ ω * M₂ ω) ∂P := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ ≤ ∫⁻ ω, 2 * (leftValue A₁ τ ω * M₁ ω) + 2 * (leftValue A₂ τ ω * M₂ ω) ∂P :=
        le_lintegral_add _ _
      _ ≤ _ := lintegral_mono h_rhs

/-- If `A₁` is a control process for `X₁` and `A₂` is a control process for `X₂`, then
`2 (A₁ + A₂)` is a control process for `X₁ - X₂`. -/
lemma sub (hX₁_rc : ∀ ω, IsRightContinuous (X₁ · ω))
    (hX₁ : ∀ t, StronglyMeasurable (X₁ t)) (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P)
    (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P) :
    IsControlProcess B (X₁ - X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P := by
  have h := hA₁.add hX₁_rc hX₁ (hA₂.smul (-1))
  simp only [abs_neg, abs_one, one_mul, neg_smul, one_smul] at h
  rwa [← sub_eq_add_neg] at h

/-- If `A` is a control process for `X`, it is a control process for `-X`. -/
lemma neg (hA : IsControlProcess B X A 𝓕 P) : IsControlProcess B (-X) A 𝓕 P := by
  have h := hA.smul (-1)
  simp only [abs_neg, abs_one, one_mul, neg_smul, one_smul] at h
  exact h

/-- **Change of integrands**: for a control process `A` of `X` for the bilinear map `B` and a
continuous linear map `L` with `‖L e‖ ≤ ‖e‖`, `A` is a control process of `X` for `B ∘ L`. -/
lemma comp_left {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hA : IsControlProcess B X A 𝓕 P) (L : E' →L[ℝ] E) (hL : ∀ e, ‖L e‖ ≤ ‖e‖) :
    IsControlProcess (B.comp L) X A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le := fun V {τ} hτ ↦ by
    have h := hA.lintegral_iSup_le (V.map L) hτ
    rw [SimpleProcess.integral_map] at h
    refine h.trans (lintegral_mono fun ω ↦ mul_le_mul' le_rfl (lintegral_mono fun s ↦ ?_))
    gcongr
    rw [SimpleProcess.coe_map, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hL _)

/-- **Control processes of the image by a linear map of norm at most `1`**: a control process of
`X` for the real integrands is a control process of `L ∘ X`. -/
lemma continuousLinearMap_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (L : F →L[ℝ] F') (hL : ‖L‖ ≤ 1) :
    IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F' →L[ℝ] F')
      (fun t ω ↦ L (X t ω)) A 𝓕 P where
  adapted := hA.adapted
  nonneg := hA.nonneg
  monotone := hA.monotone
  isRightContinuous := hA.isRightContinuous
  lintegral_iSup_le W τ hτ := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) (hA.lintegral_iSup_le W hτ)
    refine iSup₂_mono fun t _ ↦ ?_
    have h_eq : (W ●[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F' →L[ℝ] F')]
        fun t ω ↦ L (X t ω)) t ω
        = L ((W ●[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)] X) t ω) := by
      simp [SimpleProcess.integral_apply_eq_sum, map_sum, map_sub, map_smul]
    rw [h_eq]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((L.le_of_opNorm_le hL _).trans (one_mul _).le)

end IsControlProcess

end Definition

end ProbabilityTheory

section Examples

open NNReal ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X₁ X₂ : ℕ → Ω → F} {A₁ A₂ : ℕ → Ω → ℝ}
    (hX₁ : ∀ t, StronglyMeasurable (X₁ t)) (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P)
    (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P) :
    IsControlProcess B (X₁ + X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P :=
  hA₁.add (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX₁ hA₂

example {𝓕 : Filtration ℝ≥0 mΩ} {X₁ X₂ : ℝ≥0 → Ω → F} {A₁ A₂ : ℝ≥0 → Ω → ℝ}
    (hX₁_rc : ∀ ω, IsRightContinuous (X₁ · ω)) (hX₁ : ∀ t, StronglyMeasurable (X₁ t))
    (hA₁ : IsControlProcess B X₁ A₁ 𝓕 P) (hA₂ : IsControlProcess B X₂ A₂ 𝓕 P) :
    IsControlProcess B (X₁ + X₂) (fun t ω ↦ 2 * (A₁ t ω + A₂ t ω)) 𝓕 P :=
  hA₁.add hX₁_rc hX₁ hA₂

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ}
    (hA : IsControlProcess B X A 𝓕 P) (c : ℝ) :
    IsControlProcess B (c • X) (fun t ω ↦ |c| * A t ω) 𝓕 P :=
  hA.smul c

end Examples
