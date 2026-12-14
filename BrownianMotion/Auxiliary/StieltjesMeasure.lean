/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.Order.Cadlag

/-! # The Stieltjes measure of a function

We define the Stieltjes measure `stieltjesMeasureOfMono f` of any function `f : ι → ℝ`, without
proof arguments: it is the Stieltjes measure `df` of `f` if `f` is monotone and right-continuous,
and `0` otherwise.

## Main definitions

* `ProbabilityTheory.stieltjesMeasureOfMono f`: the Stieltjes measure of a monotone right-continuous
  function `f : ι → ℝ`, and `0` for other functions.

## Main statements

* `ProbabilityTheory.stieltjesMeasureOfMono_Ioc`: for a monotone right-continuous `f`, the
  Stieltjes measure of `(a, b]` is `f b - f a`.
* `ProbabilityTheory.stieltjesMeasureOfMono_add`,
  `ProbabilityTheory.stieltjesMeasureOfMono_const_mul`: the Stieltjes measure is additive and
  positively homogeneous on monotone right-continuous functions.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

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

/-- For a monotone right-continuous `f`, `stieltjesMeasureOfMono f` is the measure of the Stieltjes
function `f`. -/
lemma stieltjesMeasureOfMono_eq (hf : Monotone f) (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f =
      (StieltjesFunction.mk f hf fun x ↦ continuousWithinAt_Ioi_iff_Ici.1 (hf_rc x)).measure := by
  rw [stieltjesMeasureOfMono, dite_eq_left ⟨hf, hf_rc⟩]

/-- The Stieltjes measure of a function which is not monotone and right-continuous is `0`. -/
lemma stieltjesMeasureOfMono_of_not (h : ¬ (Monotone f ∧ IsRightContinuous f)) :
    stieltjesMeasureOfMono f = 0 := by
  rw [stieltjesMeasureOfMono, dite_eq_right h]

/-- For a monotone right-continuous `f`, the Stieltjes measure of `(a, b]` is `f b - f a`. -/
@[simp]
lemma stieltjesMeasureOfMono_Ioc (hf : Monotone f) (hf_rc : IsRightContinuous f) (a b : ι) :
    stieltjesMeasureOfMono f (Ioc a b) = ENNReal.ofReal (f b - f a) := by
  rw [stieltjesMeasureOfMono_eq hf hf_rc, StieltjesFunction.measure_Ioc]
  rfl

/-- The Stieltjes measure does not charge the bottom element of `ι`, if any. -/
@[simp]
lemma stieltjesMeasureOfMono_botSet : stieltjesMeasureOfMono f botSet = 0 := by
  unfold stieltjesMeasureOfMono
  split_ifs
  · exact StieltjesFunction.measure_botSet _
  · rfl

/-- The Stieltjes measure does not charge `{⊥}`. -/
@[simp]
lemma stieltjesMeasureOfMono_singleton_bot [OrderBot ι] : stieltjesMeasureOfMono f {⊥} = 0 := by
  rw [← botSet_eq_singleton_of_isBot isBot_bot, stieltjesMeasureOfMono_botSet]

instance : IsLocallyFiniteMeasure (stieltjesMeasureOfMono f) := by
  unfold stieltjesMeasureOfMono
  split_ifs <;> infer_instance

/-- For the Stieltjes measure of a function on `ι`, the intervals `Iic t` and `(⊥, t]` are equal
up to a null set. -/
lemma Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono [OrderBot ι] (f : ι → ℝ) (t : ι) :
    (Iic t : Set ι) =ᵐ[stieltjesMeasureOfMono f] Ioc ⊥ t := by
  rw [← Icc_bot, ← insert_left_Ioc bot_le, insert_eq]
  exact union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.2 stieltjesMeasureOfMono_singleton_bot)

/-- For a monotone right-continuous `f`, the Stieltjes measure of `Iic b` is `f b - f ⊥`. -/
lemma stieltjesMeasureOfMono_Iic [OrderBot ι] (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (b : ι) :
    stieltjesMeasureOfMono f (Iic b) = ENNReal.ofReal (f b - f ⊥) := by
  rw [measure_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono f b),
    stieltjesMeasureOfMono_Ioc hf hf_rc]

/-- For a monotone right-continuous `f`, the Stieltjes measure of `Ioi a` is `f ⊤ - f a`. -/
lemma stieltjesMeasureOfMono_Ioi [OrderTop ι] (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (a : ι) :
    stieltjesMeasureOfMono f (Ioi a) = ENNReal.ofReal (f ⊤ - f a) := by
  rw [← Ioc_top, stieltjesMeasureOfMono_Ioc hf hf_rc]

/-- For a monotone right-continuous `f`, the total mass of the Stieltjes measure is
`f ⊤ - f ⊥`. -/
lemma stieltjesMeasureOfMono_univ [OrderBot ι] [OrderTop ι] (hf : Monotone f)
    (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono f univ = ENNReal.ofReal (f ⊤ - f ⊥) := by
  rw [← Iic_top, stieltjesMeasureOfMono_Iic hf hf_rc]

instance [OrderBot ι] [OrderTop ι] : IsFiniteMeasure (stieltjesMeasureOfMono f) :=
  ⟨by rw [← Iic_top, ← Icc_bot]; exact measure_Icc_lt_top⟩

/-- The Stieltjes measure of a constant function is `0`. -/
@[simp]
lemma stieltjesMeasureOfMono_const (c : ℝ) : stieltjesMeasureOfMono (fun _ : ι ↦ c) = 0 := by
  rw [stieltjesMeasureOfMono_eq monotone_const IsRightContinuous.const]
  exact StieltjesFunction.measure_const c

/-- The Stieltjes measure is additive on monotone right-continuous functions. -/
lemma stieltjesMeasureOfMono_add (hf : Monotone f) (hf_rc : IsRightContinuous f)
    (hg : Monotone g) (hg_rc : IsRightContinuous g) :
    stieltjesMeasureOfMono (fun x ↦ f x + g x) =
      stieltjesMeasureOfMono f + stieltjesMeasureOfMono g := by
  rw [stieltjesMeasureOfMono_eq (f := fun x ↦ f x + g x) (hf.add hg) (hf_rc.add hg_rc),
    stieltjesMeasureOfMono_eq hf hf_rc, stieltjesMeasureOfMono_eq hg hg_rc,
    ← StieltjesFunction.measure_add]
  rfl

/-- Subtracting a constant does not change the Stieltjes measure. -/
@[simp]
lemma stieltjesMeasureOfMono_sub_const (f : ι → ℝ) (c : ℝ) :
    stieltjesMeasureOfMono (fun x ↦ f x - c) = stieltjesMeasureOfMono f := by
  by_cases h : Monotone f ∧ IsRightContinuous f
  · simp_rw [sub_eq_add_neg]
    rw [stieltjesMeasureOfMono_add h.1 h.2 monotone_const IsRightContinuous.const,
      stieltjesMeasureOfMono_const, add_zero]
  · have h' : ¬ (Monotone (fun x ↦ f x - c) ∧ IsRightContinuous (fun x ↦ f x - c)) := by
      refine fun h' ↦ h ⟨fun a b hab ↦ by simpa using h'.1 hab, ?_⟩
      have h_eq : f = (fun x ↦ f x - c) + fun _ ↦ c := by
        ext x
        simp
      rw [h_eq]
      exact h'.2.add IsRightContinuous.const
    rw [stieltjesMeasureOfMono_of_not h, stieltjesMeasureOfMono_of_not h']

/-- The Stieltjes measure of `c f`, for a monotone right-continuous `f` and `c ≥ 0`, is
`c • stieltjesMeasureOfMono f`. -/
lemma stieltjesMeasureOfMono_const_mul (c : ℝ≥0) (hf : Monotone f) (hf_rc : IsRightContinuous f) :
    stieltjesMeasureOfMono (fun x ↦ (c : ℝ) * f x) = c • stieltjesMeasureOfMono f := by
  have h_rc : IsRightContinuous (fun x ↦ (c : ℝ) * f x) :=
    fun x ↦ (continuous_const_mul (c : ℝ)).continuousAt.comp_continuousWithinAt (hf_rc x)
  rw [stieltjesMeasureOfMono_eq (f := fun x ↦ (c : ℝ) * f x) (hf.const_mul c.coe_nonneg) h_rc,
    stieltjesMeasureOfMono_eq hf hf_rc, ← StieltjesFunction.measure_smul]
  rfl

end ProbabilityTheory
