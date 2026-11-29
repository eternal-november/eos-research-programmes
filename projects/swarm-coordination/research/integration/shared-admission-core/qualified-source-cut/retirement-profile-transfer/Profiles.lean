import Mathlib

namespace RetirementProfiles

theorem split_fiber_no_decoder {W P A : Type}
    (p : W → P) (answer : W → A) (x y : W)
    (same : p x = p y) (split : answer x ≠ answer y) :
    ¬ ∃ decode : P → A, ∀ w, decode (p w) = answer w := by
  intro ⟨d, ok⟩
  apply split
  calc
    answer x = d (p x) := (ok x).symm
    _ = d (p y) := congrArg d same
    _ = answer y := ok y

theorem current_position_and_reverse_bound
    (x shift radius edge : ℤ) :
    (∀ y : ℤ, x-shift ≤ y → edge < y-radius) ↔ edge < x-radius-shift := by
  constructor
  · intro h
    have j := h (x-shift) (by omega)
    omega
  · intro h y proof
    omega

theorem no_reentry_during_segment
    (x y edge : ℝ) (hx : edge < x) (hy : edge < y)
    (a : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) :
    edge < (1-a)*x+a*y := by
  by_cases ha : a = 1
  · simpa [ha] using hy
  · have h : 0 < 1-a := by linarith [lt_of_le_of_ne hi ha]
    have j := mul_pos h (sub_pos.mpr hx)
    have k := mul_nonneg lo (sub_nonneg.mpr hy.le)
    nlinarith

end RetirementProfiles

