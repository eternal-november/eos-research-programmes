import Mathlib
namespace BinnedGap

theorem wrong_center_discriminates : (200 : ℚ)/1599 < 240/1609 ∧
    (240 : ℚ)/1609 < 1800/10081 := by norm_num

theorem full_gap_qualifies :
    (500 : ℚ) * (1/99 - 1/101) < 240/1609 := by norm_num

#print axioms wrong_center_discriminates
#print axioms full_gap_qualifies
end BinnedGap
