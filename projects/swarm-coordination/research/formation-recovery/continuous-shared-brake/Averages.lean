import Mathlib
namespace BrakeSharing

theorem triangle_area (T d : ℚ) :
    let t := (T-d)/2
    d*t+t*t/2+(T-t)^2/2 = (T*T+2*T*d-d*d)/4 := by
  dsimp
  ring

theorem inward_square {d u : ℚ} (hd : 0 ≤ d) :
    2*d^2 ≤ (max 0 (d+u))^2 + (max 0 (d-u))^2 := by
  by_cases h₁ : 0 ≤ d+u
  · rw [max_eq_right h₁]
    by_cases h₂ : 0 ≤ d-u
    · rw [max_eq_right h₂]
      nlinarith [sq_nonneg u]
    · rw [max_eq_left (le_of_not_ge h₂)]
      have h : d ≤ u := by linarith
      nlinarith [mul_nonneg hd (sub_nonneg.mpr h), sq_nonneg (u-d)]
  · rw [max_eq_left (le_of_not_ge h₁)]
    have h₂ : 0 ≤ d-u := by linarith
    rw [max_eq_right h₂]
    have h : d ≤ -u := by linarith
    nlinarith [mul_nonneg hd (sub_nonneg.mpr h), sq_nonneg (u+d)]

theorem late_notice_obstruction {d tau offset drift M : ℚ} (hd : 0 ≤ d)
    (front : d*tau+offset+(max 0 (d+drift))^2/2 ≤ M)
    (rear : d*tau-offset+(max 0 (d-drift))^2/2 ≤ M) :
    d*tau+d^2/2 ≤ M := by
  have h := inward_square (u := drift) hd
  linarith

theorem shortest_arrival_common_prefix {d drift rem : ℚ}
    (left : d+drift ≤ rem) (right : d-drift ≤ rem) : d ≤ rem := by linarith

#print axioms triangle_area
#print axioms inward_square
#print axioms late_notice_obstruction
#print axioms shortest_arrival_common_prefix
end BrakeSharing
