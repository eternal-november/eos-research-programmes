import Mathlib
namespace Refuge
-- If the current footprint is not already clear, a limited future pause
-- leaves exact clearance iff the remaining movement budget clears strictly.
theorem pause_threshold {d delta h : ℚ} (hd : d ≤ 2) :
    (2 < d + max 0 (delta-h)) ↔ h < delta+d-2 := by
  by_cases h₀ : 0 ≤ delta-h
  · rw [max_eq_right h₀]
    constructor <;> intro h₁ <;> linarith
  · rw [max_eq_left (le_of_not_ge h₀)]
    constructor <;> intro h₁ <;> linarith

theorem final_clearance_dominates_earlier {d0 d1 x0 x1 : ℚ}
    (move : d1-d0 ≤ x1-x0) (finish : 2 < d1-x1) :
    2 < d0-x0 := by linarith

#print axioms pause_threshold
#print axioms final_clearance_dominates_earlier
end Refuge
