module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Real

lemma inv_rpow_logb {b : ℝ} (hb : 0 < b) (hb' : b ≠ 1) {x : ℝ} (hx : 0 < x) :
    b⁻¹ ^ Real.logb b x = x⁻¹ := by
  rw [inv_eq_one_div, Real.div_rpow (by norm_num) (le_of_lt hb)]
  simpa using Real.rpow_logb hb hb' hx

end Real

/-- The tail `∑_{m ≤ i < n} (1/2)^i` of the geometric series is at most `2 (1/2)^m`. -/
lemma sum_Ico_geometric_two_le (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2) ^ m := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
