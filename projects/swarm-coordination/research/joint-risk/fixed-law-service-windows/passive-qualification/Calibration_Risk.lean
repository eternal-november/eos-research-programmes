import Mathlib
namespace CalibrationRisk
def originalRisk (a bad overlap : ℚ) : ℚ := 1/4 + a*bad + (1-a)*overlap
theorem priced_overlap (a bad e o : ℚ) (ha : a ≤ 1) (he : o ≤ e) (hb : o ≤ bad) :
    originalRisk a bad o ≤ originalRisk a bad (min e bad) := by
  have h : o ≤ min e bad := le_min he hb
  have hm := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-a)
  unfold originalRisk
  linarith
theorem exact_example :
    originalRisk (1/2) (1/8) 0 = (5/16 : ℚ) ∧
    originalRisk (1/2) (1/8) (1/64) = (41/128 : ℚ) ∧
    originalRisk (1/2) (1/8) (1/8) = (3/8 : ℚ) := by
  norm_num [originalRisk]
theorem finite_cut : (7/8 : ℚ)^22 > (1/20 : ℚ) ∧ (7/8 : ℚ)^23 ≤ (1/20 : ℚ) := by
  norm_num
#print axioms priced_overlap
#print axioms exact_example
#print axioms finite_cut
end CalibrationRisk
