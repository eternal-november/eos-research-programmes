import Mathlib
namespace YawEnvelope

theorem derivative_sign (s z negDs dz : ℝ)
    (hs0 : 0 ≤ s) (hz : 0 ≤ z)
    (hDs : (98 : ℝ) / 125 ≤ negDs)
    (hdz0 : 0 ≤ dz) (hdz1 : dz ≤ (1 : ℝ) / 8) :
    0 < negDs * (1 + z) - (1 - s) * dz := by
  have hD0 : 0 ≤ negDs := by linarith
  nlinarith [mul_nonneg hD0 hz, mul_nonneg hs0 hdz0]

theorem wide_witness :
    ((-91 : ℚ) / 100 + (2 : ℚ) / 101)^2 +
        ((-1 : ℚ) / 20 - ((3 : ℚ) / 5 - (20 : ℚ) / 101))^2 ≤ 1 ∧
    ((-91 : ℚ) / 100 - (2 : ℚ) / 101)^2 +
        ((-1 : ℚ) / 20 + ((3 : ℚ) / 5 - (20 : ℚ) / 101))^2 ≤ 1 ∧
    (3 : ℚ) - (91 : ℚ) / 100 < (21 : ℚ) / 10 := by
  norm_num

#print axioms derivative_sign
#print axioms wide_witness
end YawEnvelope
