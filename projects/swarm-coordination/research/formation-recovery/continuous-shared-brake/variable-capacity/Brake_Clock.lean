import Mathlib
namespace VariableBrake
-- The integrated bound from the current state and from terminal rest.
theorem envelopes {S r d v : ℝ}
    (p : v - d ≤ r) (q : d - v ≤ r)
    (f : v ≤ S-r) (g : -v ≤ S-r) :
    max (d-r) (-(S-r)) ≤ v ∧ v ≤ min (d+r) (S-r) := by
  constructor
  · apply max_le <;> linarith
  · apply le_min <;> linarith

theorem band_closed_under_blend {L U x y w : ℝ}
    (hx : L ≤ x ∧ x ≤ U) (hy : L ≤ y ∧ y ≤ U)
    (hp : 0 ≤ w ∧ w ≤ 1) :
    L ≤ (1-w)*x+w*y ∧ (1-w)*x+w*y ≤ U := by
  have z : 0 ≤ 1-w := sub_nonneg.mpr hp.2
  constructor
  · nlinarith [mul_nonneg z (sub_nonneg.mpr hx.1),
      mul_nonneg hp.1 (sub_nonneg.mpr hy.1)]
  · nlinarith [mul_nonneg z (sub_nonneg.mpr hx.2),
      mul_nonneg hp.1 (sub_nonneg.mpr hy.2)]

theorem timing_witness :
    ((1/2 : ℚ) < 1 ∧ (3/2 : ℚ) > 1) ∧
    ((3/4 : ℚ) > 2/3 ∧ (5/8 : ℚ) < 2/3) ∧
    ((3/2 : ℚ)*(25/36)-3/8 = 2/3 ∧
      (1/2 : ℚ)*(13/12)+1/8 = 2/3) := by norm_num

#print axioms envelopes
#print axioms band_closed_under_blend
#print axioms timing_witness
end VariableBrake
