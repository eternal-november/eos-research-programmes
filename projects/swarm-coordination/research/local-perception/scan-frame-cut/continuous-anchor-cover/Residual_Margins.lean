import Mathlib
namespace RationalCover

theorem separated_residuals (s : ℝ) (h : 0 < s) (H : s ≤ 1/400) :
    (1+s/4)^2*(1-25*s/64) > (1+s/64)^2 ∧
    (1+s/4)^2*(1-(10000/10201)*s) < 1 := by
  have h2 : s^2 ≤ s/400 := by
    nlinarith [mul_nonneg h.le (show 0 ≤ 1/400-s by linarith)]
  have h3 : s^3 ≤ s/160000 := by
    nlinarith [mul_nonneg h.le (show 0 ≤ s/400-s^2 by linarith)]
  have h3p : 0 ≤ s^3 := pow_nonneg h.le _
  constructor <;> nlinarith

theorem calibration_margin (h : ℝ) (p : 0 < h) (q : h ≤ 1/20) :
    h^2/128 < h/8 := by
  nlinarith [mul_nonneg p.le (show 0 ≤ 1/20-h by linarith)]

#print axioms separated_residuals
#print axioms calibration_margin
end RationalCover
