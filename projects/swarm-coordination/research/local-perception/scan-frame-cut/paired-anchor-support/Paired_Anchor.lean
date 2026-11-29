import Mathlib
namespace PairedAnchor
theorem exactAxial (x y : ℝ)
    (u : x^2 + (y+3/5)^2 ≤ 1)
    (l : x^2 + (y-3/5)^2 ≤ 1) : x≤4/5 := by
  have hx : x^2 ≤ (4/5:ℝ)^2 := by nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg (x-4/5)]

theorem attained :
    (4/5:ℝ)^2+(0+3/5)^2=1 ∧ (4/5:ℝ)^2+(0-3/5)^2=1 := by norm_num

#print axioms exactAxial
#print axioms attained
end PairedAnchor
