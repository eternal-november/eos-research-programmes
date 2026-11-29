import Mathlib

/-- The neutral bound is physical rate at the relevant cut, not a receipt.
A grant change alone does not move the obstacle or open the refuge. -/
theorem occupied_straight_threshold
    (release touching endAt separation : ℤ)
    (lateRelease : 86 ≤ release)
    (arrives : endAt ≤ 90)
    (remaining : touching + 2 ≤ endAt)
    (motion : separation ≤ max 0 (touching - release)) :
    separation ≤ 2 := by
  have h : touching - release ≤ 2 := by omega
  exact le_trans motion (max_le (by omega) h)

theorem occupied_end_rules_out_detour
    (release endAt separation : ℤ)
    (lateRelease : 88 ≤ release)
    (arrives : endAt ≤ 90)
    (motion : separation ≤ max 0 (endAt - release)) :
    separation ≤ 2 := by
  have h : endAt - release ≤ 2 := by omega
  exact le_trans motion (max_le (by omega) h)

theorem side_placement_separates (width : ℤ) (safety : width < 3) :
    ¬ (3 ≤ width) := by omega

#print axioms occupied_straight_threshold
#print axioms occupied_end_rules_out_detour
#print axioms side_placement_separates
