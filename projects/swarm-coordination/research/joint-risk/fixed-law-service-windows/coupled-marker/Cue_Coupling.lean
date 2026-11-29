import Mathlib

namespace QualifiedJoint

theorem capacity_upper (n k a total peak : ℚ)
    (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (mean : k * total ≤ n * peak) (cap : peak ≤ k * a) :
    3 * total - peak ≤ (3*n-k)*a := by
  have h1 : k * total ≤ k * (n*a) := by
    have hh := mul_le_mul_of_nonneg_left cap (le_of_lt hn)
    nlinarith
  have h2 : total ≤ n*a := le_of_mul_le_mul_left h1 hk
  have h3 : n*(3*total-peak) ≤ (3*n-k)*total := by nlinarith
  have hf : 0 ≤ 3*n-k := by linarith
  have h4 := mul_le_mul_of_nonneg_left h2 hf
  apply le_of_mul_le_mul_left _ hn
  nlinarith

theorem independent_branch_upper (n k a total peak : ℚ)
    (hn : 0 < n) (hkn : k ≤ n)
    (mean : k * total ≤ n * peak) (cap : total ≤ k * a) :
    n * (3 * total - peak) ≤ (3*n-k) * (k*a) := by
  have hf : 0 ≤ 3*n-k := by linarith
  have ht := mul_le_mul_of_nonneg_left cap hf
  nlinarith

theorem marker_danger (x y : ℚ) (hx : x ≤ 1) (hy : y ≤ 1/2) :
    (2*x+3*y)/8 ≤ (7/16 : ℚ) := by linarith

theorem marker_non_failure (x y : ℚ) (hx : x ≤ 1/2) (hy : y ≤ 1) :
    (x+4*y)/8 ≤ (9/16 : ℚ) := by linarith

theorem marker_unidentified (x y : ℚ) (hx : x ≤ 1/2) (hy : y ≤ 1/2) :
    (x+4*y)/8 ≤ (5/16 : ℚ) := by linarith

#print axioms capacity_upper
#print axioms independent_branch_upper
#print axioms marker_danger
#print axioms marker_non_failure
#print axioms marker_unidentified

end QualifiedJoint
