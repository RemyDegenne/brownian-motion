/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.StieltjesMeasure
public import BrownianMotion.FiniteVariation.VectorMeasure
public import BrownianMotion.StochasticIntegral.Cadlag
public import BrownianMotion.StochasticIntegral.Jump
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The pathwise Lebesgue-Stieltjes integral

Let `ι` be a linear order with a bottom element `⊥` (e.g. `ℕ` or `ℝ≥0`) and `f : ι → F` a
right-continuous function with values in a Banach space, of locally bounded variation. For a
continuous bilinear map `B : E →L[ℝ] F →L[ℝ] G`, we define the Lebesgue-Stieltjes integral
`stieltjesIntegral B v f t = ∫_{(⊥, t]} B (v s) (df s)`.

The measure `df` is in general not a finite measure on `ι` (think of `f = id` on `ℝ≥0`), so we
work with the finite vector measures `stieltjesMeasureIic f t`, the Stieltjes measures of the
functions `f` stopped at time `t`, which are the restrictions of `df` to `Iic t`.

On `ℕ`, the measure `stieltjesMeasureIic f t` gives mass `f n - f (n - 1)` to each `n ∈ (0, t]`
and the integral is `∑_{0 < k ≤ n} B (v k) (f k - f (k - 1))`.

## Main definitions

* `stieltjesMeasureIic f t`: the Stieltjes measure of `f` stopped at time `t`.
* `stieltjesIntegral B v f t`: the integral `∫_{(⊥, t]} B (v s) (df s)`.

## Main statements

* `stieltjesMeasureIic_Ioc`: the measure of `Ioc a b` is `f (min b t) - f (min a t)`.
* `restrict_stieltjesMeasureIic`: for `s ≤ t`, the restriction to `Iic s` of
  `stieltjesMeasureIic f t` is `stieltjesMeasureIic f s`.
* `variation_stieltjesMeasureIic_Ioc`: the variation of the measure on `Ioc a b` is the variation
  of `f` on `Icc (min a t) (min b t)`.
* `stieltjesMeasureIic_singleton`: the mass of `{s}` is the jump `Δ f s`, for `s ≤ t`.
* `stieltjesIntegral_indicator_Ioc`, `stieltjesIntegral_const`: integrals of step functions.
* `norm_stieltjesIntegral_le`: `‖∫ B (v, df)‖ ≤ ‖B‖ ∫ ‖v‖ d|df|`.
* `tendsto_stieltjesIntegral_of_dominated_convergence`,
  `tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence`: dominated convergence, pointwise
  and uniformly on `Iic T`; `tendsto_stieltjesIntegral_of_norm_le`: bounded convergence.
* `isCadlag_stieltjesIntegral`, `locallyBoundedVariationOn_stieltjesIntegral`,
  `eVariationOn_stieltjesIntegral_Icc_le`: the integral is càdlàg with locally bounded variation,
  and its variation on `[a, b]` is at most `‖B‖ ∫_{(a, b]} ‖v‖ d|df|`.
* `jump_stieltjesIntegral`: the jump of `t ↦ ∫_{(⊥, t]} B (v, df)` at `s` is `B (v s) (Δ f s)`.
* `stieltjesMeasureIic_stieltjesIntegral`: the Stieltjes measure of the integral is the vector
  measure with density `v` with respect to `df`.
* `stieltjesIntegral_assoc`: associativity, `∫ B₁ (w, d(∫ B₂ (v, df))) = ∫ B₄ (B₃ (w, v), df)`.
* `stieltjesIntegral_continuousLinearMap_comp_right`, `stieltjesIntegral_apply_comp_right`:
  integrals against the image of the integrator by a continuous linear map;
  `stieltjesIntegral_apply_smul_const`: `∫ ⟨φ y, dA⟩ = ∫ φ d⟨y, A⟩`.
* `stieltjesIntegral_comp_min`, `stieltjesIntegral_indicator_Iic`: stopping the integral is the
  same as stopping the integrator or restricting the integrand.
* `stieltjesIntegral_nat`: on `ℕ`, the integral is `∑_{0 < k ≤ n} B (v k) (f k - f (k - 1))`.
* `StieltjesFunction.stieltjesMeasureIic_eq_toSignedMeasure`,
  `StieltjesFunction.stieltjesIntegral_eq_setIntegral_measure`,
  `stieltjesIntegral_eq_setIntegral_of_monotone`: for an increasing right-continuous function, the
  Stieltjes measure and the Stieltjes integral are given by its (positive) Stieltjes measure.
* Linearity in `v` (`stieltjesIntegral_add`, ...), in `f` (`stieltjesIntegral_add_right`, ...)
  and in `B` (`stieltjesIntegral_add_cbm`).

## Implementation notes

The integral is over `(⊥, t]`, so that it vanishes at `⊥`. For a right-continuous function the
measure gives no mass to `⊥`, so that this is also the integral over `Iic t`.

The integrand is only assumed to be integrable against the variation of `df` (in the sense of
`MeasureTheory.VectorMeasure.Integrable`, which uses strong measurability), so that no separability
is assumed on the space `E` of the integrand. The value space `F` of the integrator is complete, as
needed for the construction of its Stieltjes measure.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §2 and §15.1.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §4.
-/

@[expose] public section

open Filter Set MeasureTheory VectorMeasure Function
open scoped Topology ENNReal NNReal

-- TODO: move to `Mathlib/MeasureTheory/Measure/Stieltjes.lean`
instance StieltjesFunction.isFiniteMeasure_restrict_Iic {ι : Type*} [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
    [MeasurableSpace ι] [BorelSpace ι] (f : StieltjesFunction ι) (t : ι) :
    IsFiniteMeasure (f.measure.restrict (Iic t)) := ⟨by
  rw [Measure.restrict_apply_univ, ← Icc_bot]
  exact isCompact_Icc.measure_lt_top⟩

section EVariationOn

variable {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E]

/-- The variation of a sum is bounded by the sum of the variations. -/
lemma eVariationOn_add_le (f g : α → E) (s : Set α) :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨n, u, hu, us⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i))
  _ ≤ ∑ i ∈ Finset.range n,
      (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
    gcongr with i
    exact edist_add_add_le _ _ _ _
  _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
      ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
  _ ≤ eVariationOn f s + eVariationOn g s :=
    add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

/-- The variation of `-f` is the variation of `f`. -/
@[simp] lemma eVariationOn_neg (f : α → E) (s : Set α) :
    eVariationOn (-f) s = eVariationOn f s := by
  simp [eVariationOn, edist_neg_neg]

lemma BoundedVariationOn.add {f g : α → E} {s : Set α} (hf : BoundedVariationOn f s)
    (hg : BoundedVariationOn g s) : BoundedVariationOn (f + g) s :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (eVariationOn_add_le f g s)

lemma BoundedVariationOn.neg {f : α → E} {s : Set α} (hf : BoundedVariationOn f s) :
    BoundedVariationOn (-f) s := by
  rwa [BoundedVariationOn, eVariationOn_neg]

lemma BoundedVariationOn.sub {f g : α → E} {s : Set α} (hf : BoundedVariationOn f s)
    (hg : BoundedVariationOn g s) : BoundedVariationOn (f - g) s := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma LocallyBoundedVariationOn.add {f g : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (f + g) s :=
  fun a b ha hb ↦ (hf a b ha hb).add (hg a b ha hb)

lemma LocallyBoundedVariationOn.neg {f : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) : LocallyBoundedVariationOn (-f) s :=
  fun a b ha hb ↦ (hf a b ha hb).neg

lemma LocallyBoundedVariationOn.sub {f g : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (f - g) s :=
  fun a b ha hb ↦ (hf a b ha hb).sub (hg a b ha hb)

/-- The variation of a function stopped at time `t` on `Icc a b` is its variation on
`Icc (min a t) (min b t)`. -/
lemma eVariationOn_comp_min_Icc (f : α → E) (t a b : α) :
    eVariationOn (fun s ↦ f (min s t)) (Icc a b) = eVariationOn f (Icc (min a t) (min b t)) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty_of_lt hab, eVariationOn.subsingleton _ subsingleton_empty,
      eVariationOn.subsingleton _ (subsingleton_Icc_of_ge (min_le_min_right t hab.le))]
  rw [show (fun s ↦ f (min s t)) = f ∘ (fun s ↦ min s t) from rfl,
    eVariationOn.comp_eq_of_monotoneOn _ _ (fun x _ y _ hxy ↦ min_le_min_right t hxy)]
  congr 1
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨min_le_min_right t hax, min_le_min_right t hxb⟩
  · rintro ⟨hy1, hy2⟩
    rcases le_or_gt t y with hty | hyt
    · have hyt : y = t := le_antisymm (hy2.trans (min_le_right _ _)) hty
      subst hyt
      exact ⟨b, ⟨hab, le_rfl⟩, le_antisymm (min_le_right _ _) hy2⟩
    · refine ⟨y, ⟨?_, hy2.trans (min_le_left _ _)⟩, min_eq_left hyt.le⟩
      rcases le_total a t with hat | hta
      · rwa [min_eq_left hat] at hy1
      · rw [min_eq_right hta] at hy1
        exact absurd hy1 (not_le.2 hyt)

end EVariationOn

section StoppedFunction

variable {ι F : Type*} [LinearOrder ι] [NormedAddCommGroup F] {f : ι → F}

/-- A function of locally bounded variation, stopped at time `t`, has bounded variation. -/
lemma LocallyBoundedVariationOn.boundedVariationOn_comp_min [OrderBot ι]
    (hf : LocallyBoundedVariationOn f univ) (t : ι) :
    BoundedVariationOn (fun s ↦ f (min s t)) univ := by
  refine ne_top_of_le_ne_top (hf ⊥ t (mem_univ _) (mem_univ _)) ?_
  exact eVariationOn.comp_le_of_monotoneOn f (fun s ↦ min s t)
    (fun x _ y _ hxy ↦ min_le_min_right t hxy) (fun x _ ↦ ⟨mem_univ _, bot_le, min_le_right _ _⟩)

variable [TopologicalSpace ι] [OrderTopology ι]

/-- A right-continuous function stopped at time `t` is right-continuous. -/
lemma IsRightContinuous.comp_min (hf : IsRightContinuous f) (t : ι) :
    IsRightContinuous (fun s ↦ f (min s t)) :=
  hf.comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right t h)
    (continuous_id.min continuous_const)

/-- The right limit of a right-continuous function is the function itself. -/
lemma IsRightContinuous.rightLim_eq (hf : IsRightContinuous f) : Function.rightLim f = f :=
  funext fun s ↦ (continuousWithinAt_Ioi_iff_Ici.1 (hf s)).rightLim_eq

end StoppedFunction

section StieltjesMeasureIic

variable {ι F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [CompleteSpace F] {f g : ι → F} {s t a b : ι}

open scoped Classical in
/-- The Stieltjes measure `df` of a function `f` restricted to `Iic t`. It is defined as the
Stieltjes measure of the function `f` stopped at time `t`, `s ↦ f (min s t)`, and it is `0` if that
function does not have bounded variation. For a right-continuous function of locally bounded
variation, it gives mass `f (min b t) - f (min a t)` to `Ioc a b` (see
`stieltjesMeasureIic_Ioc`). -/
noncomputable def stieltjesMeasureIic (f : ι → F) (t : ι) : VectorMeasure ι F :=
  if h : BoundedVariationOn (fun s ↦ f (min s t)) univ then h.stieltjesMeasure else 0

instance : IsFiniteMeasure (stieltjesMeasureIic f t).variation := by
  unfold stieltjesMeasureIic
  split_ifs with h
  · infer_instance
  · rw [variation_zero]
    infer_instance

lemma stieltjesMeasureIic_eq (hf : LocallyBoundedVariationOn f univ) (t : ι) :
    stieltjesMeasureIic f t = (hf.boundedVariationOn_comp_min t).stieltjesMeasure :=
  dite_eq_left _

omit [OrderBot ι] in
/-- The Stieltjes measure on `Iic t` of `f` stopped at time `a` is that of `f` on `Iic (min t a)`.
-/
lemma stieltjesMeasureIic_comp_min (f : ι → F) (a t : ι) :
    stieltjesMeasureIic (fun s ↦ f (min s a)) t = stieltjesMeasureIic f (min t a) := by
  have h : (fun s ↦ f (min (min s t) a)) = fun s ↦ f (min s (min t a)) := by
    funext s
    rw [min_assoc]
  simp only [stieltjesMeasureIic]
  rw [h]

variable (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
include hf hf_rc

/-- The Stieltjes measure of `f` on `Iic t` gives mass `f (min b t) - f (min a t)` to `Ioc a b`. -/
@[simp] lemma stieltjesMeasureIic_Ioc (hab : a ≤ b) :
    stieltjesMeasureIic f t (Ioc a b) = f (min b t) - f (min a t) := by
  rw [stieltjesMeasureIic_eq hf, BoundedVariationOn.stieltjesMeasure_Ioc _ hab,
    (hf_rc.comp_min t).rightLim_eq]

@[simp] lemma stieltjesMeasureIic_singleton_bot : stieltjesMeasureIic f t {⊥} = 0 := by
  rw [stieltjesMeasureIic_eq hf, BoundedVariationOn.stieltjesMeasure_singleton_of_isBot _ isBot_bot,
    (hf_rc.comp_min t).rightLim_eq, sub_self]

lemma stieltjesMeasureIic_botSet : stieltjesMeasureIic f t botSet = 0 := by
  rw [botSet_eq_singleton_of_isBot isBot_bot, stieltjesMeasureIic_singleton_bot hf hf_rc]

/-- For `s ≤ t`, the restriction to `Iic s` of the Stieltjes measure of `f` on `Iic t` is the
Stieltjes measure of `f` on `Iic s`. -/
lemma restrict_stieltjesMeasureIic (hst : s ≤ t) :
    (stieltjesMeasureIic f t).restrict (Iic s) = stieltjesMeasureIic f s := by
  refine ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [restrict_apply _ measurableSet_Iic measurableSet_Ioc, Ioc_inter_Iic,
      stieltjesMeasureIic_Ioc hf hf_rc hab]
    rcases le_total a s with has | hsa
    · rw [stieltjesMeasureIic_Ioc hf hf_rc (le_min hab has), min_eq_left has,
        min_eq_left (has.trans hst), min_eq_left ((min_le_right b s).trans hst)]
    · rw [Ioc_eq_empty_of_le ((min_le_right b s).trans hsa), VectorMeasure.empty,
        min_eq_right hsa, min_eq_right (hsa.trans hab), sub_self]
  · rw [restrict_apply _ measurableSet_Iic measurableSet_botSet,
      stieltjesMeasureIic_botSet hf hf_rc, botSet_eq_singleton_of_isBot isBot_bot,
      singleton_inter_of_mem (show (⊥ : ι) ∈ Iic s from bot_le),
      stieltjesMeasureIic_singleton_bot hf hf_rc]

lemma restrict_Iic_stieltjesMeasureIic :
    (stieltjesMeasureIic f t).restrict (Iic t) = stieltjesMeasureIic f t :=
  restrict_stieltjesMeasureIic hf hf_rc le_rfl

/-- The variation of the Stieltjes measure of `f` on `Iic t` vanishes on `Ioi t`. -/
lemma variation_stieltjesMeasureIic_Ioi : (stieltjesMeasureIic f t).variation (Ioi t) = 0 := by
  rw [← restrict_Iic_stieltjesMeasureIic hf hf_rc, variation_restrict measurableSet_Iic,
    Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Iic, Ioc_self, measure_empty]

/-- The variation of the Stieltjes measure of `f` on `Iic t` on the interval `Ioc a b` is the
variation of `f` on `Icc (min a t) (min b t)`. -/
lemma variation_stieltjesMeasureIic_Ioc (hab : a ≤ b) :
    (stieltjesMeasureIic f t).variation (Ioc a b) = eVariationOn f (Icc (min a t) (min b t)) := by
  rw [stieltjesMeasureIic_eq hf, BoundedVariationOn.variation_stieltjesMeasure_Ioc _ hab,
    (hf_rc.comp_min t).rightLim_eq, eVariationOn_comp_min_Icc]

lemma variation_stieltjesMeasureIic_singleton_bot :
    (stieltjesMeasureIic f t).variation {⊥} = 0 := by
  rw [variation_apply_singleton, stieltjesMeasureIic_singleton_bot hf hf_rc, eNorm_zero]

/-- The variation of the Stieltjes measure of `f` on `Iic t` on the complement of `Ioc ⊥ t`
vanishes. -/
lemma variation_stieltjesMeasureIic_compl_Ioc_bot :
    (stieltjesMeasureIic f t).variation (Ioc ⊥ t)ᶜ = 0 := by
  have : (Ioc ⊥ t)ᶜ = {⊥} ∪ Ioi t := by
    ext x
    simp only [mem_compl_iff, mem_Ioc, not_and, not_le, mem_union, mem_singleton_iff, mem_Ioi]
    constructor
    · intro h
      rcases eq_or_ne x ⊥ with hx | hx
      · exact Or.inl hx
      · exact Or.inr (h (bot_lt_iff_ne_bot.2 hx))
    · rintro (rfl | h) h'
      · exact absurd h' (lt_irrefl _)
      · exact h
  rw [this]
  exact measure_union_null (variation_stieltjesMeasureIic_singleton_bot hf hf_rc)
    (variation_stieltjesMeasureIic_Ioi hf hf_rc)

lemma restrict_Ioc_bot_stieltjesMeasureIic :
    (stieltjesMeasureIic f t).restrict (Ioc ⊥ t) = stieltjesMeasureIic f t :=
  restrict_eq_self_of_variation_compl measurableSet_Ioc
    (variation_stieltjesMeasureIic_compl_Ioc_bot hf hf_rc)

/-- The total variation of the Stieltjes measure of `f` on `Iic t` is the variation of `f`
on `Iic t`. -/
lemma variation_stieltjesMeasureIic_univ :
    (stieltjesMeasureIic f t).variation univ = eVariationOn f (Iic t) := by
  rw [← restrict_Ioc_bot_stieltjesMeasureIic hf hf_rc, variation_restrict measurableSet_Ioc,
    Measure.restrict_apply_univ, variation_stieltjesMeasureIic_Ioc hf hf_rc bot_le,
    min_eq_left bot_le, min_self, Icc_bot]

end StieltjesMeasureIic

section Integral

variable {ι E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {f g : ι → F} {v w : ι → E} {s t T a b : ι}

/-- The Lebesgue-Stieltjes integral `∫_{(⊥, t]} B (v s) (df s)` of `v : ι → E` against a function
`f : ι → F` with locally bounded variation, paired through a continuous bilinear map `B`.
It is defined as the integral of `v` on `Ioc ⊥ t` against the vector measure
`stieltjesMeasureIic f t`. It vanishes at `⊥`. -/
noncomputable def stieltjesIntegral (B : E →L[ℝ] F →L[ℝ] G) (v : ι → E) (f : ι → F) (t : ι) : G :=
  ∫ᵛ s in Ioc ⊥ t, v s ∂[B; stieltjesMeasureIic f t]

@[simp] lemma stieltjesIntegral_bot : stieltjesIntegral B v f ⊥ = 0 := by
  simp [stieltjesIntegral]

@[simp] lemma stieltjesIntegral_zero_left : stieltjesIntegral B (0 : ι → E) f t = 0 := by
  simp [stieltjesIntegral]

/-- The Stieltjes integral up to time `t` only depends on the integrand on `(⊥, t]`. -/
lemma stieltjesIntegral_congr (h : ∀ s ∈ Ioc ⊥ t, v s = w s) :
    stieltjesIntegral B v f t = stieltjesIntegral B w f t :=
  VectorMeasure.setIntegral_congr_fun h

lemma stieltjesIntegral_add (hv : (stieltjesMeasureIic f t).Integrable v)
    (hw : (stieltjesMeasureIic f t).Integrable w) :
    stieltjesIntegral B (v + w) f t = stieltjesIntegral B v f t + stieltjesIntegral B w f t :=
  integral_add hv.restrict hw.restrict

lemma stieltjesIntegral_neg : stieltjesIntegral B (-v) f t = -stieltjesIntegral B v f t :=
  integral_neg _ _ _

lemma stieltjesIntegral_sub (hv : (stieltjesMeasureIic f t).Integrable v)
    (hw : (stieltjesMeasureIic f t).Integrable w) :
    stieltjesIntegral B (v - w) f t = stieltjesIntegral B v f t - stieltjesIntegral B w f t :=
  integral_sub hv.restrict hw.restrict

lemma stieltjesIntegral_smul (c : ℝ) :
    stieltjesIntegral B (c • v) f t = c • stieltjesIntegral B v f t :=
  integral_smul _ _ _ c

/-- The Stieltjes integral of a finite sum is the sum of the Stieltjes integrals. -/
lemma stieltjesIntegral_finsetSum {κ : Type*} (R : Finset κ) {v : κ → ι → E}
    (hv : ∀ i ∈ R, (stieltjesMeasureIic f t).Integrable (v i)) :
    stieltjesIntegral B (fun s ↦ ∑ i ∈ R, v i s) f t = ∑ i ∈ R, stieltjesIntegral B (v i) f t :=
  VectorMeasure.integral_finsetSum R fun i hi ↦ (hv i hi).restrict

/-- The Stieltjes integral of `c • y`, for a real function `c` and a vector `y`, is
`B y (∫ c df)`. -/
lemma stieltjesIntegral_smul_const [CompleteSpace G] {c : ι → ℝ}
    (hc : (stieltjesMeasureIic f t).Integrable c) (y : E) :
    stieltjesIntegral B (fun s ↦ c s • y) f t
      = B y (stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ) c f t) := by
  have hc' := hc.restrict (s := Ioc ⊥ t)
  have h : (fun s ↦ c s • y) = fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ y (c s) := by
    ext s
    simp
  rw [stieltjesIntegral, stieltjesIntegral, VectorMeasure.continuousLinearMap_apply_integral hc', h,
    VectorMeasure.integral_continuousLinearMap_comp hc']
  congr 1
  ext x
  simp

/-- The norm of the Stieltjes integral is bounded by `‖B‖` times the integral of `‖v‖` against the
variation of `df`. -/
lemma norm_stieltjesIntegral_le :
    ‖stieltjesIntegral B v f t‖ ≤
      ‖B‖ * ∫ x in Ioc ⊥ t, ‖v x‖ ∂(stieltjesMeasureIic f t).variation := by
  rw [stieltjesIntegral, ← variation_restrict measurableSet_Ioc]
  exact norm_integral_le_integral_norm

/-- The extended norm of the Stieltjes integral is bounded by `‖B‖` times the integral of `‖v‖`
against the variation of `df`. -/
lemma eNorm_stieltjesIntegral_le :
    ‖stieltjesIntegral B v f t‖ₑ ≤
      ‖B‖ₑ * ∫⁻ x in Ioc ⊥ t, ‖v x‖ₑ ∂(stieltjesMeasureIic f t).variation := by
  rw [stieltjesIntegral, ← variation_restrict measurableSet_Ioc]
  exact eNorm_integral_le_lintegral_eNorm

section RightContinuous

variable (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
include hf hf_rc

lemma stieltjesIntegral_eq_integral :
    stieltjesIntegral B v f t = ∫ᵛ x, v x ∂[B; stieltjesMeasureIic f t] := by
  rw [stieltjesIntegral, restrict_Ioc_bot_stieltjesMeasureIic hf hf_rc]

/-- For `t ≤ T`, the Stieltjes integral up to time `t` can be computed with the Stieltjes measure
of `f` on `Iic T`. -/
lemma stieltjesIntegral_eq_setIntegral (htT : t ≤ T) :
    stieltjesIntegral B v f t = ∫ᵛ x in Ioc ⊥ t, v x ∂[B; stieltjesMeasureIic f T] := by
  rw [stieltjesIntegral, ← restrict_stieltjesMeasureIic hf hf_rc htT,
    restrict_restrict _ measurableSet_Ioc measurableSet_Iic, Ioc_inter_Iic, min_self]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma MeasureTheory.VectorMeasure.Integrable.stieltjesMeasureIic_of_le (hst : s ≤ t)
    (hv : (stieltjesMeasureIic f t).Integrable v) : (stieltjesMeasureIic f s).Integrable v := by
  rw [← restrict_stieltjesMeasureIic hf hf_rc hst]
  exact hv.restrict

/-- The Stieltjes integral of the indicator of `Ioc a b` with value `e` is `B e (f b - f a)`,
with `a` and `b` stopped at time `t`. -/
lemma stieltjesIntegral_indicator_Ioc [CompleteSpace G] (e : E) (hab : a ≤ b) :
    stieltjesIntegral B ((Ioc a b).indicator fun _ ↦ e) f t = B e (f (min b t) - f (min a t)) := by
  rw [stieltjesIntegral_eq_integral hf hf_rc, integral_indicator_const e measurableSet_Ioc,
    stieltjesMeasureIic_Ioc hf hf_rc hab]

/-- The Stieltjes integral of a constant `e` up to time `t` is `B e (f t - f ⊥)`. -/
lemma stieltjesIntegral_const [CompleteSpace G] (e : E) :
    stieltjesIntegral B (fun _ ↦ e) f t = B e (f t - f ⊥) := by
  rw [stieltjesIntegral, VectorMeasure.setIntegral_const, stieltjesMeasureIic_Ioc hf hf_rc bot_le,
    min_self, min_eq_left bot_le]

/-- The Stieltjes integral of a step function `e₀ 1_{⊥} + ∑ p ∈ s, e p 1_{(a p, b p]}` is
`∑ p ∈ s, B (e p) (f (min (b p) t) - f (min (a p) t))`: the value at `⊥` does not contribute. -/
lemma stieltjesIntegral_indicator_bot_add_sum_indicator_Ioc [CompleteSpace G] {κ : Type*}
    (s : Finset κ) {a b : κ → ι} (hab : ∀ p ∈ s, a p ≤ b p) (e : κ → E) (e₀ : E) :
    stieltjesIntegral B (fun x ↦ ({⊥} : Set ι).indicator (fun _ ↦ e₀) x +
        ∑ p ∈ s, (Ioc (a p) (b p)).indicator (fun _ ↦ e p) x) f t =
      ∑ p ∈ s, B (e p) (f (min (b p) t) - f (min (a p) t)) := by
  rw [stieltjesIntegral_eq_integral hf hf_rc,
    VectorMeasure.integral_fun_add ((integrable_const e₀).indicator (measurableSet_singleton _))
      (integrable_finsetSum _ fun p _ ↦ (integrable_const (e p)).indicator measurableSet_Ioc),
    VectorMeasure.integral_indicator_const e₀ (measurableSet_singleton _),
    stieltjesMeasureIic_singleton_bot hf hf_rc, _root_.map_zero, zero_add,
    VectorMeasure.integral_finsetSum _ fun p _ ↦
      (integrable_const (e p)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [VectorMeasure.integral_indicator_const (e p) measurableSet_Ioc,
    stieltjesMeasureIic_Ioc hf hf_rc (hab p hp)]

/-- The increment of the Stieltjes integral between `s ≤ t` is the integral on `Ioc s t`. -/
lemma stieltjesIntegral_sub_stieltjesIntegral (hst : s ≤ t)
    (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B v f t - stieltjesIntegral B v f s =
      ∫ᵛ x in Ioc s t, v x ∂[B; stieltjesMeasureIic f t] := by
  rw [stieltjesIntegral_eq_setIntegral hf hf_rc hst, stieltjesIntegral,
    ← Ioc_union_Ioc_eq_Ioc bot_le hst, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc measurableSet_Ioc hv.integrableOn hv.integrableOn]
  abel

/-- For `s ≤ T`, the Stieltjes integral up to time `s` is the mass of `Iic s` for the vector
measure with density `v` with respect to the Stieltjes measure of `f` on `Iic T`. -/
lemma stieltjesIntegral_eq_withDensity_Iic (hv : (stieltjesMeasureIic f T).Integrable v)
    (hsT : s ≤ T) :
    stieltjesIntegral B v f s = (stieltjesMeasureIic f T).withDensity v B (Iic s) := by
  rw [VectorMeasure.withDensity_apply hv, restrict_stieltjesMeasureIic hf hf_rc hsT,
    ← stieltjesIntegral_eq_integral hf hf_rc]

/-- **Dominated convergence theorem** for the Stieltjes integral. -/
lemma tendsto_stieltjesIntegral_of_dominated_convergence {V : ℕ → ι → E} (bound : ι → ℝ)
    (hV_meas : ∀ n, AEStronglyMeasurable (V n) (stieltjesMeasureIic f t).variation)
    (h_bound : Integrable bound (stieltjesMeasureIic f t).variation)
    (h_le : ∀ n, ∀ᵐ x ∂(stieltjesMeasureIic f t).variation, ‖V n x‖ ≤ bound x)
    (h_lim : ∀ᵐ x ∂(stieltjesMeasureIic f t).variation,
      Tendsto (fun n ↦ V n x) atTop (𝓝 (v x))) :
    Tendsto (fun n ↦ stieltjesIntegral B (V n) f t) atTop (𝓝 (stieltjesIntegral B v f t)) := by
  simp_rw [stieltjesIntegral_eq_integral hf hf_rc]
  exact tendsto_integral_of_dominated_convergence bound hV_meas h_bound h_le h_lim

omit [NormedSpace ℝ F] in
/-- The total variation of the Stieltjes measure of `f` on `Iic t` is carried by `(⊥, t]`. -/
lemma ae_mem_Ioc_variation_stieltjesMeasureIic :
    ∀ᵐ s ∂(stieltjesMeasureIic f t).variation, s ∈ Ioc ⊥ t :=
  (measure_eq_zero_iff_ae_notMem.1 (variation_stieltjesMeasureIic_compl_Ioc_bot hf hf_rc)).mono
    fun _ hs ↦ not_not.1 hs

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- A strongly measurable function which is bounded on `(⊥, t]` is integrable with respect to the
Stieltjes measure of `f` on `Iic t`. -/
lemma integrable_stieltjesMeasureIic_of_norm_le (hv : StronglyMeasurable v) {K : ℝ}
    (hK : ∀ s ∈ Ioc ⊥ t, ‖v s‖ ≤ K) :
    (stieltjesMeasureIic f t).Integrable v :=
  Integrable.of_bound hv.aestronglyMeasurable K
    ((ae_mem_Ioc_variation_stieltjesMeasureIic hf hf_rc).mono hK)

/-- **Bounded convergence theorem** for the Stieltjes integral. -/
lemma tendsto_stieltjesIntegral_of_norm_le {V : ℕ → ι → E} (hV : ∀ n, StronglyMeasurable (V n))
    {K : ℝ} (hK : ∀ n, ∀ s ∈ Ioc ⊥ t, ‖V n s‖ ≤ K)
    (h_lim : ∀ s ∈ Ioc ⊥ t, Tendsto (fun n ↦ V n s) atTop (𝓝 (v s))) :
    Tendsto (fun n ↦ stieltjesIntegral B (V n) f t) atTop (𝓝 (stieltjesIntegral B v f t)) :=
  tendsto_stieltjesIntegral_of_dominated_convergence hf hf_rc (fun _ ↦ K)
    (fun n ↦ (hV n).aestronglyMeasurable) (integrable_const K)
    (fun n ↦ (ae_mem_Ioc_variation_stieltjesMeasureIic hf hf_rc).mono (hK n))
    ((ae_mem_Ioc_variation_stieltjesMeasureIic hf hf_rc).mono h_lim)

/-- The Stieltjes integral of `v` against `f` stopped at `a` is the Stieltjes integral against `f`
stopped at time `a`. -/
lemma stieltjesIntegral_comp_min (a : ι) :
    stieltjesIntegral B v (fun s ↦ f (min s a)) t = stieltjesIntegral B v f (min t a) := by
  rw [stieltjesIntegral, stieltjesMeasureIic_comp_min, stieltjesIntegral_eq_integral hf hf_rc,
    ← restrict_Ioc_bot_stieltjesMeasureIic hf hf_rc (t := min t a),
    restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, Ioc_inter_Ioc, sup_idem,
    min_eq_right (min_le_left t a)]

/-- Integrating `v` restricted to `Iic a` gives the Stieltjes integral stopped at time `a`. -/
lemma stieltjesIntegral_indicator_Iic (a : ι) :
    stieltjesIntegral B ((Iic a).indicator v) f t = stieltjesIntegral B v f (min t a) := by
  rw [stieltjesIntegral, setIntegral_indicator measurableSet_Ioc measurableSet_Iic, Ioc_inter_Iic,
    stieltjesIntegral_eq_setIntegral hf hf_rc (min_le_left t a)]

section PathProperties

/-- The Stieltjes integral is right-continuous in time. -/
lemma isRightContinuous_stieltjesIntegral (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) :
    IsRightContinuous (stieltjesIntegral B v f) := by
  intro s
  rcases (Ioi s).eq_empty_or_nonempty with h | ⟨T, hT⟩
  · simp [ContinuousWithinAt, h]
  have := isFiniteMeasure_variation_withDensity B (hv T)
  refine (continuousWithinAt_Ioi_apply_Iic s).congr_of_eventuallyEq ?_
    (stieltjesIntegral_eq_withDensity_Iic hf hf_rc (hv T) (le_of_lt hT))
  filter_upwards [Ioo_mem_nhdsGT hT] with x hx
    using stieltjesIntegral_eq_withDensity_Iic hf hf_rc (hv T) hx.2.le

/-- The Stieltjes integral has left limits: at `s`, the limit on the left is the integral on
`Ioo ⊥ s` (expressed with the vector measure with density `v`). -/
lemma tendsto_stieltjesIntegral_nhdsLT (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v)
    (s : ι) :
    Tendsto (stieltjesIntegral B v f) (𝓝[<] s)
      (𝓝 ((stieltjesMeasureIic f s).withDensity v B (Iio s))) := by
  have := isFiniteMeasure_variation_withDensity B (hv s)
  refine (tendsto_apply_Iic_nhdsLT s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x < s)
  exact (stieltjesIntegral_eq_withDensity_Iic hf hf_rc (hv s) hx.le).symm

/-- The Stieltjes integral is càdlàg in time. -/
lemma isCadlag_stieltjesIntegral (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) :
    IsCadlag (stieltjesIntegral B v f) where
  isRightContinuous := isRightContinuous_stieltjesIntegral hf hf_rc hv
  tendsto_nhdsLT s := ⟨_, tendsto_stieltjesIntegral_nhdsLT hf hf_rc hv s⟩

/-- The variation of the Stieltjes integral on `Icc a b`, for `b ≤ T`, is bounded by `‖B‖` times
the integral of `‖v‖` on `Ioc a b` against the variation of `df`. -/
lemma eVariationOn_stieltjesIntegral_Icc_le (hv : (stieltjesMeasureIic f T).Integrable v)
    (hbT : b ≤ T) :
    eVariationOn (stieltjesIntegral B v f) (Icc a b) ≤
      ‖B‖ₑ * ∫⁻ x in Ioc a b, ‖v x‖ₑ ∂(stieltjesMeasureIic f T).variation := by
  calc eVariationOn (stieltjesIntegral B v f) (Icc a b)
  _ = eVariationOn (fun x ↦ (stieltjesMeasureIic f T).withDensity v B (Iic x)) (Icc a b) :=
    eVariationOn.eq_of_eqOn fun x hx ↦
      stieltjesIntegral_eq_withDensity_Iic hf hf_rc hv (hx.2.trans hbT)
  _ ≤ ((stieltjesMeasureIic f T).withDensity v B).variation (Ioc a b) :=
    eVariationOn_apply_Iic_Icc_le _ a b
  _ ≤ (‖B‖₊ • (stieltjesMeasureIic f T).variation.withDensity (fun x ↦ ‖v x‖ₑ)) (Ioc a b) :=
    variation_withDensity_le_smul _ v B _
  _ = ‖B‖ₑ * ∫⁻ x in Ioc a b, ‖v x‖ₑ ∂(stieltjesMeasureIic f T).variation := by
    rw [smul_apply, MeasureTheory.withDensity_apply _ measurableSet_Ioc, ENNReal.smul_def,
      smul_eq_mul, eNorm_eq_nnNorm]

/-- The Stieltjes integral has locally bounded variation. -/
lemma locallyBoundedVariationOn_stieltjesIntegral
    (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) :
    LocallyBoundedVariationOn (stieltjesIntegral B v f) univ := by
  intro a b _ _
  rw [univ_inter, BoundedVariationOn]
  have := isFiniteMeasure_variation_withDensity B (hv b)
  refine ne_top_of_le_ne_top (measure_ne_top
    ((stieltjesMeasureIic f b).withDensity v B).variation (Ioc a b)) ?_
  calc eVariationOn (stieltjesIntegral B v f) (Icc a b)
  _ = eVariationOn (fun x ↦ (stieltjesMeasureIic f b).withDensity v B (Iic x)) (Icc a b) :=
    eVariationOn.eq_of_eqOn fun x hx ↦
      stieltjesIntegral_eq_withDensity_Iic hf hf_rc (hv b) hx.2
  _ ≤ ((stieltjesMeasureIic f b).withDensity v B).variation (Ioc a b) :=
    eVariationOn_apply_Iic_Icc_le _ a b

/-- The Stieltjes measure of the Stieltjes integral `∫ B (v, df)` on `Iic t` is the vector measure
with density `v` with respect to the Stieltjes measure of `f` on `Iic t`. -/
lemma stieltjesMeasureIic_stieltjesIntegral [CompleteSpace G]
    (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) (t : ι) :
    stieltjesMeasureIic (stieltjesIntegral B v f) t =
      (stieltjesMeasureIic f t).withDensity v B := by
  have hI := locallyBoundedVariationOn_stieltjesIntegral (B := B) hf hf_rc hv
  have hI_rc := isRightContinuous_stieltjesIntegral (B := B) hf hf_rc hv
  have h_restrict : ((stieltjesMeasureIic f t).withDensity v B).restrict (Iic t) =
      (stieltjesMeasureIic f t).withDensity v B := by
    rw [restrict_withDensity (hv t), restrict_Iic_stieltjesMeasureIic hf hf_rc]
  refine ext_of_Ioc (fun (a b : ι) (hab : a ≤ b) ↦ ?_) ?_
  · rw [stieltjesMeasureIic_Ioc hI hI_rc hab,
      stieltjesIntegral_eq_withDensity_Iic hf hf_rc (hv t) (min_le_right _ _),
      stieltjesIntegral_eq_withDensity_Iic hf hf_rc (hv t) (min_le_right _ _),
      apply_Iic_sub_apply_Iic (min_le_min_right t hab)]
    conv_rhs => rw [← h_restrict, restrict_apply _ measurableSet_Iic measurableSet_Ioc,
      Ioc_inter_Iic]
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat]
    · rw [min_eq_right hta, min_eq_right (hta.trans hab), Ioc_self, Ioc_eq_empty_of_le hta]
  · rw [stieltjesMeasureIic_botSet hI hI_rc, botSet_eq_singleton_of_isBot isBot_bot,
      VectorMeasure.withDensity_apply (hv t), VectorMeasure.integral_singleton,
      stieltjesMeasureIic_singleton_bot hf hf_rc, _root_.map_zero]

/-- **Dominated convergence theorem** for the Stieltjes integral, uniformly in time: if `V n → v`
almost everywhere and `‖V n‖ ≤ bound` with `bound` integrable against the variation of `df` on
`Iic T`, then the Stieltjes integrals of `V n` converge to that of `v` uniformly on `Iic T`. -/
lemma tendstoUniformlyOn_stieltjesIntegral_of_dominated_convergence {V : ℕ → ι → E}
    (bound : ι → ℝ)
    (hV_meas : ∀ n, AEStronglyMeasurable (V n) (stieltjesMeasureIic f T).variation)
    (h_bound : Integrable bound (stieltjesMeasureIic f T).variation)
    (h_le : ∀ n, ∀ᵐ x ∂(stieltjesMeasureIic f T).variation, ‖V n x‖ ≤ bound x)
    (h_lim : ∀ᵐ x ∂(stieltjesMeasureIic f T).variation,
      Tendsto (fun n ↦ V n x) atTop (𝓝 (v x))) :
    TendstoUniformlyOn (fun n ↦ stieltjesIntegral B (V n) f) (stieltjesIntegral B v f) atTop
      (Iic T) := by
  set μ := (stieltjesMeasureIic f T).variation with hμ
  have hv_meas : AEStronglyMeasurable v μ := aestronglyMeasurable_of_tendsto_ae _ hV_meas h_lim
  have hv_le : ∀ᵐ x ∂μ, ‖v x‖ ≤ bound x := by
    filter_upwards [ae_all_iff.2 h_le, h_lim] with x hx hx_lim
    exact le_of_tendsto' hx_lim.norm hx
  have hv_int : Integrable v μ := h_bound.mono' hv_meas hv_le
  have hV_int n : Integrable (V n) μ := h_bound.mono' (hV_meas n) (h_le n)
  -- the `L¹` distance between `V n` and `v` tends to zero
  have h_tendsto : Tendsto (fun n ↦ ∫ x, ‖v x - V n x‖ ∂μ) atTop (𝓝 0) := by
    have := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (fun x ↦ 2 * bound x)
      (F := fun n x ↦ ‖v x - V n x‖) (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (hv_meas.sub (hV_meas n)).norm) (h_bound.const_mul 2) (fun n ↦ ?_) ?_
    · simpa using this
    · filter_upwards [h_le n, hv_le] with x hx hx'
      rw [norm_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hx' hx)
    · filter_upwards [h_lim] with x hx
      simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.1 hx)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h_mul : Tendsto (fun n ↦ ‖B‖ * ∫ x, ‖v x - V n x‖ ∂μ) atTop (𝓝 0) := by
    simpa using h_tendsto.const_mul ‖B‖
  filter_upwards [h_mul.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_eq_norm, ← stieltjesIntegral_sub
    (VectorMeasure.Integrable.stieltjesMeasureIic_of_le hf hf_rc hx hv_int)
    (VectorMeasure.Integrable.stieltjesMeasureIic_of_le hf hf_rc hx (hV_int n)),
    stieltjesIntegral_eq_setIntegral hf hf_rc hx]
  refine lt_of_le_of_lt ?_ hn
  refine (VectorMeasure.norm_integral_le_integral_norm).trans ?_
  rw [variation_restrict measurableSet_Ioc]
  gcongr
  exact setIntegral_le_integral (hv_int.sub (hV_int n)).norm (ae_of_all _ fun _ ↦ norm_nonneg _)

end PathProperties

end RightContinuous

end Integral

/-! ### Increasing integrators -/

section MonotoneIntegrator

variable {ι F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]

namespace StieltjesFunction

omit [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] in
/-- A Stieltjes function has locally bounded variation. -/
lemma locallyBoundedVariationOn (f : StieltjesFunction ι) :
    LocallyBoundedVariationOn f univ :=
  (f.mono.monotoneOn univ).locallyBoundedVariationOn

omit [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] in
/-- A Stieltjes function is right-continuous. -/
lemma isRightContinuous (f : StieltjesFunction ι) : IsRightContinuous f :=
  fun x ↦ continuousWithinAt_Ioi_iff_Ici.2 (f.right_continuous x)

/-- The Stieltjes measure on `Iic t` of an increasing right-continuous function `f` is the
restriction to `Iic t` of the Stieltjes measure of `f`. -/
lemma stieltjesMeasureIic_eq_toSignedMeasure (f : StieltjesFunction ι) (t : ι) :
    stieltjesMeasureIic f t = (f.measure.restrict (Iic t)).toSignedMeasure := by
  refine VectorMeasure.ext_of_Ioc (fun a b hab ↦ ?_) ?_
  · rw [stieltjesMeasureIic_Ioc f.locallyBoundedVariationOn f.isRightContinuous hab,
      Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic, measure_Ioc]
    rcases le_total a t with hat | hta
    · rw [min_eq_left hat, ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono (le_min hab hat)))]
    · rw [min_eq_right hta, min_eq_right (hta.trans hab), sub_self,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (f.mono hta)), ENNReal.toReal_zero]
  · rw [stieltjesMeasureIic_botSet f.locallyBoundedVariationOn f.isRightContinuous,
      Measure.toSignedMeasure_apply_measurable measurableSet_botSet, measureReal_def,
      Measure.restrict_apply measurableSet_botSet,
      measure_mono_null inter_subset_left (measure_botSet _), ENNReal.toReal_zero]

/-- The Stieltjes integral of a function with values in a normed space against an increasing
right-continuous function `f` is the integral against the Stieltjes measure of `f`. -/
lemma stieltjesIntegral_eq_setIntegral_measure [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : StieltjesFunction ι) (v : ι → F) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip v f t
      = ∫ s in Ioc ⊥ t, v s ∂f.measure := by
  rw [stieltjesIntegral, f.stieltjesMeasureIic_eq_toSignedMeasure,
    VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Iic, min_self]

end StieltjesFunction

open ProbabilityTheory in
/-- For an increasing right-continuous function `g`, the Stieltjes integral against `g` of a
function with values in a normed space is the integral against the (positive) Stieltjes measure of
`g`. -/
lemma stieltjesIntegral_eq_setIntegral_of_monotone [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → ℝ} (hg : Monotone g) (hg_rc : IsRightContinuous g) (v : ι → F) (t : ι) :
    stieltjesIntegral (ContinuousLinearMap.lsmul ℝ ℝ).flip v g t
      = ∫ s in Ioc ⊥ t, v s ∂(stieltjesMeasureOfMono g) := by
  rw [stieltjesMeasureOfMono_eq hg hg_rc]
  exact (StieltjesFunction.mk g hg fun x ↦ continuousWithinAt_Ioi_iff_Ici.1 (hg_rc x))
    |>.stieltjesIntegral_eq_setIntegral_measure v t

end MonotoneIntegrator

section ConstIntegrator

variable {ι E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {v : ι → E} {t : ι}

omit [NormedSpace ℝ F] in
/-- The Stieltjes measure of a constant function is zero. -/
@[simp] lemma stieltjesMeasureIic_const (c : F) : stieltjesMeasureIic (fun _ : ι ↦ c) t = 0 := by
  have hc : LocallyBoundedVariationOn (fun _ : ι ↦ c) univ := fun a b _ _ ↦ by
    rw [BoundedVariationOn, eVariationOn.constant_on
      (subsingleton_singleton.anti (by rintro _ ⟨x, -, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top
  refine ext_of_Ioc (fun (a b : ι) (hab : a ≤ b) ↦ ?_) ?_
  · rw [stieltjesMeasureIic_Ioc hc IsRightContinuous.const hab, sub_self, zero_apply]
  · rw [stieltjesMeasureIic_botSet hc IsRightContinuous.const, zero_apply]

/-- The Stieltjes integral against a constant function is zero. -/
@[simp] lemma stieltjesIntegral_const_right (c : F) :
    stieltjesIntegral B v (fun _ : ι ↦ c) t = 0 := by
  simp [stieltjesIntegral]

@[simp] lemma stieltjesIntegral_zero_right : stieltjesIntegral B v (0 : ι → F) t = 0 :=
  stieltjesIntegral_const_right 0

end ConstIntegrator

section Jump

variable {ι E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {f : ι → F} {v : ι → E} {s t : ι}

/-- The jump of the distribution function `x ↦ ν (Iic x)` of a vector measure with finite variation
at a point `s` which is not the bottom element is the mass `ν {s}`. -/
lemma MeasureTheory.VectorMeasure.jump_apply_Iic {H : Type*} [NormedAddCommGroup H]
    (ν : VectorMeasure ι H) [IsFiniteMeasure ν.variation] (hs : s ≠ ⊥) :
    Δ (fun x ↦ ν (Iic x)) s = ν {s} := by
  have hs' : ¬ IsBot s := fun h ↦ hs (isBot_iff_eq_bot.1 h)
  by_cases hcov : ∃ p, p ⋖ s
  · obtain ⟨p, hp⟩ := hcov
    have : Ioc p s = {s} := by rw [← Ioi_inter_Iic, hp.Ioi_eq, Ici_inter_Iic, Icc_self]
    rw [jump_of_covBy hp, apply_Iic_sub_apply_Iic hp.le, this]
  push Not at hcov
  have : (𝓝[<] s).NeBot := ⟨fun h ↦ (nhdsLT_eq_bot_iff.1 h).elim hs' fun ⟨b, hb⟩ ↦ hcov b hb⟩
  rw [jump_of_not_covBy hcov, leftLim_eq_of_tendsto (tendsto_apply_Iic_nhdsLT s),
    ← insert_Iio, insert_eq, union_comm,
    of_union (disjoint_singleton_right.2 (lt_irrefl s)) measurableSet_Iio
      (measurableSet_singleton s)]
  abel

variable (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
include hf hf_rc

omit [NormedSpace ℝ F] in
/-- For `s ≤ t`, the Stieltjes measure of `f` on `Iic t` gives mass `Δ f s` to `{s}`, where the
jump `Δ f s` is `f s - f p` if `s` covers `p` (e.g. on `ℕ`), `f s - leftLim f s` if `s` is a
limit of smaller points, and `0` at `⊥`. -/
lemma stieltjesMeasureIic_singleton (hst : s ≤ t) : stieltjesMeasureIic f t {s} = Δ f s := by
  by_cases hs : IsBot s
  · rw [isBot_iff_eq_bot.1 hs, stieltjesMeasureIic_singleton_bot hf hf_rc, jump_bot]
  by_cases hcov : ∃ p, p ⋖ s
  · obtain ⟨p, hp⟩ := hcov
    rw [jump_of_covBy hp, stieltjesMeasureIic_eq hf,
      BoundedVariationOn.stieltjesMeasure_singleton_of_covBy _ hp, (hf_rc.comp_min t).rightLim_eq]
    simp only [min_eq_left hst, min_eq_left (hp.le.trans hst)]
  push Not at hcov
  rw [jump_of_not_covBy hcov, stieltjesMeasureIic_eq hf,
    BoundedVariationOn.stieltjesMeasure_singleton_of_forall_not_covBy _ hs hcov,
    (hf_rc.comp_min t).rightLim_eq]
  simp only [min_eq_left hst]
  congr 1
  exact leftLim_congr fun x hx ↦ by simp only [min_eq_left (hx.trans hst)]

/-- The jump of the Stieltjes integral `∫ B (v, df)` at `s` is `B (v s) (Δ f s)`. -/
lemma jump_stieltjesIntegral [CompleteSpace G] (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v)
    (s : ι) :
    Δ (stieltjesIntegral B v f) s = B (v s) (Δ f s) := by
  rcases eq_or_ne s ⊥ with rfl | hs
  · simp
  have := isFiniteMeasure_variation_withDensity B (hv s)
  rw [jump_congr (g := fun x ↦ (stieltjesMeasureIic f s).withDensity v B (Iic x))
    fun x hx ↦ stieltjesIntegral_eq_withDensity_Iic hf hf_rc (hv s) hx,
    jump_apply_Iic _ hs, VectorMeasure.withDensity_apply (hv s), VectorMeasure.integral_singleton,
    stieltjesMeasureIic_singleton hf hf_rc le_rfl]

end Jump

section Linearity

variable {ι E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B C : E →L[ℝ] F →L[ℝ] G} {f g : ι → F} {v : ι → E} {t : ι}

omit [NormedSpace ℝ F] in
lemma stieltjesMeasureIic_add (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hg : LocallyBoundedVariationOn g univ)
    (hg_rc : IsRightContinuous g) :
    stieltjesMeasureIic (f + g) t = stieltjesMeasureIic f t + stieltjesMeasureIic g t := by
  refine ext_of_Ioc (fun (a b : ι) (hab : a ≤ b) ↦ ?_) ?_
  · rw [add_apply, stieltjesMeasureIic_Ioc (hf.add hg) (hf_rc.add hg_rc) hab,
      stieltjesMeasureIic_Ioc hf hf_rc hab, stieltjesMeasureIic_Ioc hg hg_rc hab, Pi.add_apply,
      Pi.add_apply]
    abel
  · rw [add_apply, stieltjesMeasureIic_botSet (hf.add hg) (hf_rc.add hg_rc),
      stieltjesMeasureIic_botSet hf hf_rc, stieltjesMeasureIic_botSet hg hg_rc, add_zero]

omit [NormedSpace ℝ F] in
/-- Adding a constant to `f` does not change its Stieltjes measure. -/
lemma stieltjesMeasureIic_add_const (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (c : F) :
    stieltjesMeasureIic (fun s ↦ f s + c) t = stieltjesMeasureIic f t := by
  have hc : LocallyBoundedVariationOn (fun _ : ι ↦ c) univ := fun a b _ _ ↦ by
    rw [BoundedVariationOn, eVariationOn.constant_on
      (subsingleton_singleton.anti (by rintro _ ⟨x, -, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top
  rw [show (fun s ↦ f s + c) = f + fun _ ↦ c from rfl,
    stieltjesMeasureIic_add hf hf_rc hc IsRightContinuous.const, stieltjesMeasureIic_const,
    add_zero]

omit [NormedSpace ℝ F] in
lemma stieltjesMeasureIic_neg (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureIic (-f) t = -stieltjesMeasureIic f t := by
  refine ext_of_Ioc (fun (a b : ι) (hab : a ≤ b) ↦ ?_) ?_
  · rw [neg_apply, stieltjesMeasureIic_Ioc hf.neg hf_rc.neg hab,
      stieltjesMeasureIic_Ioc hf hf_rc hab, Pi.neg_apply, Pi.neg_apply]
    abel
  · rw [neg_apply, stieltjesMeasureIic_botSet hf.neg hf_rc.neg,
      stieltjesMeasureIic_botSet hf hf_rc, neg_zero]

lemma stieltjesMeasureIic_smul (c : ℝ) (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureIic (c • f) t = c • stieltjesMeasureIic f t := by
  have hcf : LocallyBoundedVariationOn (c • f) univ :=
    (lipschitzWith_smul c).comp_locallyBoundedVariationOn hf
  refine ext_of_Ioc (fun (a b : ι) (hab : a ≤ b) ↦ ?_) ?_
  · rw [smul_apply, stieltjesMeasureIic_Ioc hcf (hf_rc.const_smul c) hab,
      stieltjesMeasureIic_Ioc hf hf_rc hab, Pi.smul_apply, Pi.smul_apply, smul_sub]
  · rw [smul_apply, stieltjesMeasureIic_botSet hcf (hf_rc.const_smul c),
      stieltjesMeasureIic_botSet hf hf_rc, smul_zero]

/-- The Stieltjes integral is additive in the integrator. -/
lemma stieltjesIntegral_add_right (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hg : LocallyBoundedVariationOn g univ)
    (hg_rc : IsRightContinuous g) (hvf : (stieltjesMeasureIic f t).Integrable v)
    (hvg : (stieltjesMeasureIic g t).Integrable v) :
    stieltjesIntegral B v (f + g) t = stieltjesIntegral B v f t + stieltjesIntegral B v g t := by
  rw [stieltjesIntegral, stieltjesMeasureIic_add hf hf_rc hg hg_rc, restrict_add,
    integral_add_vectorMeasure hvf.restrict hvg.restrict]
  rfl

lemma stieltjesIntegral_neg_right (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    stieltjesIntegral B v (-f) t = -stieltjesIntegral B v f t := by
  rw [stieltjesIntegral, stieltjesMeasureIic_neg hf hf_rc, restrict_neg,
    integral_neg_vectorMeasure]
  rfl

lemma stieltjesIntegral_smul_right (c : ℝ) (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) :
    stieltjesIntegral B v (c • f) t = c • stieltjesIntegral B v f t := by
  rw [stieltjesIntegral, stieltjesMeasureIic_smul c hf hf_rc, restrict_smul,
    integral_smul_vectorMeasure]
  rfl

/-- The Stieltjes integral is additive in the bilinear map. -/
lemma stieltjesIntegral_add_cbm (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral (B + C) v f t = stieltjesIntegral B v f t + stieltjesIntegral C v f t :=
  integral_add_cbm hv.restrict

end Linearity

section Assoc

variable {ι E F G H I J : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup I] [NormedSpace ℝ I] [CompleteSpace I]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
  {B₄ : J →L[ℝ] G →L[ℝ] I} {w : ι → E} {v : ι → F} {f : ι → G} {t : ι}

omit [NormedSpace ℝ E] in
/-- A function `w` such that `‖w‖ ‖v‖` is integrable against `df` is integrable against
`d(∫ B (v, df))`. -/
lemma integrable_stieltjesMeasureIic_stieltjesIntegral (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v)
    (hw : AEStronglyMeasurable w (stieltjesMeasureIic f t).variation)
    (hwv : Integrable (fun x ↦ ‖w x‖ * ‖v x‖) (stieltjesMeasureIic f t).variation) :
    (stieltjesMeasureIic (stieltjesIntegral B₂ v f) t).Integrable w := by
  rw [stieltjesMeasureIic_stieltjesIntegral hf hf_rc hv]
  exact integrable_withDensity_of_integrable_norm_mul B₂ (hv t) hw hwv

/-- **Associativity of the Stieltjes integral**: if `B₁ x (B₂ y z) = B₄ (B₃ x y) z`, then
`∫ B₁ (w, d(∫ B₂ (v, df))) = ∫ B₄ (B₃ (w, v), df)`. -/
theorem stieltjesIntegral_assoc (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z)
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v)
    (hw : AEStronglyMeasurable w (stieltjesMeasureIic f t).variation)
    (hwv : Integrable (fun x ↦ ‖w x‖ * ‖v x‖) (stieltjesMeasureIic f t).variation) :
    stieltjesIntegral B₁ w (stieltjesIntegral B₂ v f) t =
      stieltjesIntegral B₄ (fun s ↦ B₃ (w s) (v s)) f t := by
  rw [stieltjesIntegral_eq_integral (locallyBoundedVariationOn_stieltjesIntegral hf hf_rc hv)
      (isRightContinuous_stieltjesIntegral hf hf_rc hv),
    stieltjesMeasureIic_stieltjesIntegral hf hf_rc hv,
    integral_withDensity_eq_integral hB (hv t) hw hwv, stieltjesIntegral_eq_integral hf hf_rc]

end Assoc

/-! ### Stieltjes integrals and continuous linear maps -/

section StieltjesComp

variable {ι E E' G H I : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup I]
  [NormedSpace ℝ I] {f : ι → G} {v : ι → E} {t : ι}

/-- **The Stieltjes integral against the image of the integrator by a continuous linear map**:
`∫_{(⊥, t]} B (v, d(M ∘ f)) = ∫_{(⊥, t]} B_M (v, df)` with `B_M (x, y) = B (x, M y)`.

For `B₂ (r, y) = r M y`, `M ∘ f - M (f ⊥) = ∫ B₂ (1, df)`, and the associativity of the Stieltjes
integral concludes. -/
lemma stieltjesIntegral_continuousLinearMap_comp_right (B : E →L[ℝ] H →L[ℝ] I) (M : G →L[ℝ] H)
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B v (fun s ↦ M (f s)) t = stieltjesIntegral (B.flip.comp M).flip v f t := by
  by_cases hI : CompleteSpace I
  swap
  · simp only [stieltjesIntegral, VectorMeasure.integral_of_not_completeSpace hI]
  set B₂ : ℝ →L[ℝ] G →L[ℝ] H := ContinuousLinearMap.toSpanSingleton ℝ M with hB₂
  have h1 (s : ι) : (stieltjesMeasureIic f s).Integrable fun _ ↦ (1 : ℝ) :=
    integrable_stieltjesMeasureIic_of_norm_le hf hf_rc stronglyMeasurable_const (K := 1)
      fun _ _ ↦ by simp
  -- `M ∘ f` is `M (f ⊥) + ∫ B₂ (1, df)`
  have hJ : (fun s ↦ M (f s))
      = fun s ↦ stieltjesIntegral B₂ (fun _ ↦ (1 : ℝ)) f s + M (f ⊥) := by
    ext s
    rw [stieltjesIntegral_const hf hf_rc, hB₂, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, map_sub, sub_add_cancel]
  have h_add : stieltjesIntegral B v (fun s ↦ stieltjesIntegral B₂ (fun _ ↦ (1 : ℝ)) f s
      + M (f ⊥)) t = stieltjesIntegral B v (stieltjesIntegral B₂ (fun _ ↦ (1 : ℝ)) f) t := by
    rw [stieltjesIntegral, stieltjesIntegral, stieltjesMeasureIic_add_const
      (locallyBoundedVariationOn_stieltjesIntegral hf hf_rc h1)
      (isRightContinuous_stieltjesIntegral hf hf_rc h1)]
  rw [hJ, h_add, stieltjesIntegral_assoc (B₃ := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    (B₄ := (B.flip.comp M).flip) (fun x y z ↦ ?_) hf hf_rc h1 hv.aestronglyMeasurable
    (hv.norm.mul_const _)]
  · simp
  · simp [hB₂]

omit [CompleteSpace H] in
/-- **The Stieltjes integral of the image of the integrand by a continuous linear map**:
`∫_{(⊥, t]} B (L ∘ v, df) = ∫_{(⊥, t]} (B ∘ L) (v, df)`. -/
lemma stieltjesIntegral_continuousLinearMap_comp (B : E →L[ℝ] G →L[ℝ] I) (L : E' →L[ℝ] E)
    {v : ι → E'} (hv : (stieltjesMeasureIic f t).Integrable v) :
    stieltjesIntegral B (fun s ↦ L (v s)) f t = stieltjesIntegral (B.comp L) v f t :=
  VectorMeasure.integral_continuousLinearMap_comp hv.restrict

omit [CompleteSpace H] in
/-- **Stieltjes integrals against a precomposed integrator**: for an integrator `A` with values in
the continuous dual of `E` and a continuous linear map `L : E' →L[ℝ] E`,
`∫_{(⊥, t]} ⟨v, d(A ∘ L)⟩ = ∫_{(⊥, t]} ⟨L ∘ v, dA⟩`. -/
lemma stieltjesIntegral_apply_comp_right {A : ι → E →L[ℝ] ℝ} (L : E' →L[ℝ] E)
    (hA : LocallyBoundedVariationOn A univ) (hA_rc : IsRightContinuous A) {v : ι → E'}
    (hv : (stieltjesMeasureIic A t).Integrable v) :
    stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) v (fun s ↦ (A s).comp L) t
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ L (v s)) A t := by
  have hM : (fun s ↦ (A s).comp L) = fun s ↦ (ContinuousLinearMap.compL ℝ E' E ℝ).flip L (A s) :=
    rfl
  have hB : ((ContinuousLinearMap.apply ℝ ℝ).flip.comp
      ((ContinuousLinearMap.compL ℝ E' E ℝ).flip L)).flip
      = (ContinuousLinearMap.apply ℝ ℝ).comp L := by
    ext
    rfl
  rw [stieltjesIntegral_continuousLinearMap_comp _ _ hv, hM,
    stieltjesIntegral_continuousLinearMap_comp_right _ _ hA hA_rc hv, hB]

/-- **Stieltjes integrals of the multiples of a fixed vector**: for an integrator `A` with values in
the continuous dual of `E`, a vector `y : E` and a function `φ` bounded on `(⊥, t]`,
`∫_{(⊥, t]} ⟨φ y, dA⟩ = ∫_{(⊥, t]} φ d⟨y, A⟩`. -/
lemma stieltjesIntegral_apply_smul_const {A : ι → E →L[ℝ] ℝ}
    (hA : LocallyBoundedVariationOn A univ) (hA_rc : IsRightContinuous A) {φ : ι → ℝ}
    (hφ : StronglyMeasurable φ) {K : ℝ} (hK : ∀ s ∈ Ioc ⊥ t, ‖φ s‖ ≤ K) (y : E) :
    stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ φ s • y) A t
      = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) φ (fun s ↦ A s y) t := by
  have hAy : LocallyBoundedVariationOn (fun s ↦ A s y) univ :=
    (ContinuousLinearMap.apply ℝ ℝ y).lipschitzWith.comp_locallyBoundedVariationOn hA
  have hAy_rc : IsRightContinuous fun s ↦ A s y := fun s ↦
    (ContinuousLinearMap.apply ℝ ℝ y).continuous.continuousAt.comp_continuousWithinAt (hA_rc s)
  have h₁ := stieltjesIntegral_apply_comp_right (ContinuousLinearMap.toSpanSingleton ℝ y) hA hA_rc
    (integrable_stieltjesMeasureIic_of_norm_le hA hA_rc hφ hK)
  have h₂ := stieltjesIntegral_continuousLinearMap_comp_right (ContinuousLinearMap.apply ℝ ℝ)
    (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℝ)) hAy hAy_rc
    (integrable_stieltjesMeasureIic_of_norm_le hAy hAy_rc hφ hK)
  have hM : (fun s ↦ (A s).comp (ContinuousLinearMap.toSpanSingleton ℝ y))
      = fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℝ) (A s y) := by
    ext s
    simp
  have hB : ((ContinuousLinearMap.apply ℝ ℝ).flip.comp
      (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℝ))).flip
      = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp
  simp only [ContinuousLinearMap.toSpanSingleton_apply] at h₁
  rw [← h₁, hM, ← hB]
  exact h₂

end StieltjesComp

section Nat

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On `ℕ`, every function has locally bounded variation. -/
lemma locallyBoundedVariationOn_nat (f : ℕ → F) : LocallyBoundedVariationOn f univ :=
  fun a b _ _ ↦ by
    rw [univ_inter]
    exact BoundedVariationOn.of_finite f _

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- On `ℕ`, every function is right-continuous. -/
lemma isRightContinuous_nat (f : ℕ → F) : IsRightContinuous f :=
  continuous_of_discreteTopology.isRightContinuous

omit [NormedSpace ℝ F] in
/-- On `ℕ`, the Stieltjes measure of `f` on `Iic n` gives mass `f k - f (k - 1)` to `k ≤ n`. -/
lemma stieltjesMeasureIic_nat_singleton (f : ℕ → F) {k n : ℕ} (hkn : k ≤ n) :
    stieltjesMeasureIic f n {k} = f k - f (k - 1) := by
  rw [stieltjesMeasureIic_singleton (locallyBoundedVariationOn_nat f) (isRightContinuous_nat f) hkn,
    jump_nat]

/-- On `ℕ`, the Stieltjes integral is the sum `∑_{0 < k ≤ n} B (v k) (f k - f (k - 1))`. -/
lemma stieltjesIntegral_nat (B : E →L[ℝ] F →L[ℝ] G) (v : ℕ → E) (f : ℕ → F) (n : ℕ) :
    stieltjesIntegral B v f n = ∑ k ∈ Finset.Ioc 0 n, B (v k) (f k - f (k - 1)) := by
  have h_eq : Ioc (⊥ : ℕ) n = ⋃ k ∈ Finset.Ioc 0 n, {k} := by
    ext k
    simp
  rw [stieltjesIntegral, h_eq, setIntegral_biUnion_finset _ (fun _ _ ↦ measurableSet_singleton _)
    (fun i _ j _ hij ↦ disjoint_singleton.2 hij)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [VectorMeasure.integral_singleton,
      stieltjesMeasureIic_nat_singleton f (Finset.mem_Ioc.1 hk).2]
  · intro k _
    rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
      variation_restrict (measurableSet_singleton _)]
    exact (integrableOn_singleton_iff (by simp)).2 (Or.inr (measure_lt_top _ _))

end Nat

section Examples

open NNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example (v : ℕ → E) (f : ℕ → F) (n : ℕ) :
    stieltjesIntegral B v f n = ∑ k ∈ Finset.Ioc 0 n, B (v k) (f k - f (k - 1)) :=
  stieltjesIntegral_nat B v f n

example (v : ℕ → E) (f : ℕ → F) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) (n : ℕ) :
    Δ (stieltjesIntegral B v f) n = B (v n) (f n - f (n - 1)) := by
  rw [jump_stieltjesIntegral (locallyBoundedVariationOn_nat f) (isRightContinuous_nat f) hv,
    jump_nat]

example {v : ℝ≥0 → E} {f : ℝ≥0 → F} (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) (t : ℝ≥0) :
    Δ (stieltjesIntegral B v f) t = B (v t) (Δ f t) :=
  jump_stieltjesIntegral hf hf_rc hv t

example {v : ℝ≥0 → E} {f : ℝ≥0 → F} (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) :
    IsCadlag (stieltjesIntegral B v f) ∧ LocallyBoundedVariationOn (stieltjesIntegral B v f) univ :=
  ⟨isCadlag_stieltjesIntegral hf hf_rc hv, locallyBoundedVariationOn_stieltjesIntegral hf hf_rc hv⟩

example {f : ℝ≥0 → F} (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f)
    (e : E) {a b t : ℝ≥0} (hab : a ≤ b) :
    stieltjesIntegral B ((Ioc a b).indicator fun _ ↦ e) f t = B e (f (min b t) - f (min a t)) :=
  stieltjesIntegral_indicator_Ioc hf hf_rc e hab

example {v : ℝ≥0 → E} {f : ℝ≥0 → F} (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (hv : ∀ t, (stieltjesMeasureIic f t).Integrable v) (t : ℝ≥0) :
    stieltjesMeasureIic (stieltjesIntegral B v f) t = (stieltjesMeasureIic f t).withDensity v B :=
  stieltjesMeasureIic_stieltjesIntegral hf hf_rc hv t

end Examples
