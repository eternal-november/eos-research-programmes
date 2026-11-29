import Mathlib

namespace FixedLawWindow

def paid (x y : ℚ) := (2 * max x y + 3 * min x y) / 8

theorem coupled_optimum (x y : ℚ)
    (h : 1/4 + max x y / 8 ≤ (5/16 : ℚ)) :
    paid x y ≤ (5/16 : ℚ) := by
  unfold paid
  have hm : min x y ≤ max x y := (min_le_left x y).trans (le_max_left x y)
  linarith

theorem rectangular_optimum (x y : ℚ)
    (h : 1/4 + (x+y) / 8 ≤ (5/16 : ℚ)) :
    paid x y ≤ (5/32 : ℚ) := by
  unfold paid
  by_cases hxy : x ≤ y
  · rw [max_eq_right hxy, min_eq_left hxy]
    linarith
  · have hyx := le_of_not_ge hxy
    rw [max_eq_left hyx, min_eq_right hyx]
    linarith

theorem attained : paid (1/2) (1/2) = (5/16 : ℚ) ∧
    paid (1/4) (1/4) = (5/32 : ℚ) := by
  norm_num [paid]

#print axioms coupled_optimum
#print axioms rectangular_optimum
#print axioms attained

end FixedLawWindow
