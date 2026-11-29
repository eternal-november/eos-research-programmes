import Mathlib
noncomputable section
namespace Fallback

theorem loss_window (k r h : ℝ) (r0 : 0 ≤ r) (h0 : 0 ≤ h) :
    (∃ q, |q| ≤ r ∧ |q-k| ≤ h) ↔ |k| ≤ r+h := by
  constructor
  · rintro ⟨q, A, B⟩
    rw [abs_le] at A B ⊢
    constructor <;> linarith [A.1,A.2,B.1,B.2]
  · intro valid
    rw [abs_le] at valid
    by_cases tooHigh : r < k
    · refine ⟨r, by simp [abs_of_nonneg r0], ?_⟩
      rw [abs_le]
      constructor <;> linarith [valid.2]
    · by_cases tooLow : k < -r
      · refine ⟨-r, by simp [abs_of_nonneg r0], ?_⟩
        rw [abs_le]
        constructor <;> linarith [valid.1]
      · refine ⟨k, ?_, ?_⟩
        · rw [abs_le]
          exact ⟨le_of_not_gt tooLow,le_of_not_gt tooHigh⟩
        · simpa

theorem reserved_still_fits_read (r h : ℝ)
    (r1 : r ≤ 1) (h0 : 0 ≤ h) (root : r^2+2*r=1) :
    (r+h)^2+2*(r+h) ≤ (1+h)^2+2*h := by
  have p : 0 ≤ (1-r)*h := mul_nonneg (by linarith) h0
  nlinarith

#print axioms loss_window
#print axioms reserved_still_fits_read
end Fallback
