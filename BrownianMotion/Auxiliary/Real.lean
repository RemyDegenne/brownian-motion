/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Markus Himmel
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Real

lemma inv_rpow_logb {b : ℝ} (hb : 0 < b) (hb' : b ≠ 1) {x : ℝ} (hx : 0 < x) :
    b⁻¹ ^ Real.logb b x = x⁻¹ := by
  rw [inv_eq_one_div, Real.div_rpow (by norm_num) (le_of_lt hb)]
  simpa using Real.rpow_logb hb hb' hx

/-- The truncation `x 1_{|x| ≤ c}` of a real number is bounded by `c ≥ 0`. -/
lemma norm_ite_abs_le_le {x c : ℝ} (hc : 0 ≤ c) : ‖if |x| ≤ c then x else 0‖ ≤ c := by
  rw [Real.norm_eq_abs]
  split_ifs with h
  · exact h
  · simpa using hc

/-- For `n ≤ m`, the difference of the truncations `x 1_{|x| ≤ n}` and `x 1_{|x| ≤ m}` is at most
`|x - x 1_{|x| ≤ n}|`. -/
lemma norm_ite_abs_le_sub_ite_abs_le_le (x : ℝ) {n m : ℕ} (h : n ≤ m) :
    ‖(if |x| ≤ n then x else 0) - (if |x| ≤ m then x else 0)‖
      ≤ ‖x - if |x| ≤ n then x else 0‖ := by
  have hnm : (n : ℝ) ≤ m := Nat.cast_le.2 h
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd (h₁.trans hnm) h₂
  · simp
  · simp

end Real

/-- The tail `∑_{m ≤ i < n} (1/2)^i` of the geometric series is at most `2 (1/2)^m`. -/
lemma sum_Ico_geometric_two_le (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2) ^ m := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
