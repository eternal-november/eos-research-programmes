import Mathlib
namespace Calendar

theorem overwrites_urgent (x9 x10 x10through18 : ℕ)
    (urgent : 1 ≤ x10)
    (old_window : x9+x10 ≤ 1) (last_window : x10through18 ≤ 1) :
    x9+x10through18 ≤ 1 := by omega

theorem impossible_due_pair (x9 x10 x10through18 : ℕ)
    (urgent : 1 ≤ x10) (allwork : 2 ≤ x9+x10through18)
    (old_window : x9+x10 ≤ 1) (last_window : x10through18 ≤ 1) :
    False := by omega

theorem positive_cycle_impossible (a b c x y z : ℤ)
    (ab : x+a≤y) (bc : y+b≤z) (ca : z+c≤x) :
    a+b+c≤0 := by omega

#print axioms overwrites_urgent
#print axioms impossible_due_pair
#print axioms positive_cycle_impossible
end Calendar
