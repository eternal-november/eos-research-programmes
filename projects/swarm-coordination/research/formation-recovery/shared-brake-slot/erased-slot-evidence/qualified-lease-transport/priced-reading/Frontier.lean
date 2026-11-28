import Mathlib
namespace Frontier

def sensed (B L R d : ℚ) : ℚ := max B (max L R + 2*d)
def blind (B L R : ℚ) : ℚ := min (max B (max L (R+2))) (max B (max (L+2) R))

theorem exact_delay_bound (B L R d G : ℚ) :
    sensed B L R d ≤ G ↔ B ≤ G ∧ d ≤ (G-max L R)/2 := by
  unfold sensed
  rw [max_le_iff]
  constructor
  · rintro ⟨hB, h⟩
    exact ⟨hB, by linarith⟩
  · rintro ⟨hB, h⟩
    exact ⟨hB, by linarith⟩

theorem full_slot_cannot_improve (B L R d : ℚ) (h : 1 ≤ d) :
    blind B L R ≤ sensed B L R d := by
  unfold blind sensed
  apply le_trans (min_le_left _ _)
  rw [max_le_iff, max_le_iff]
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · have hh := le_max_left L R
    apply le_trans _ (le_max_right B (max L R + 2*d))
    linarith
  · have hh := le_max_right L R
    apply le_trans _ (le_max_right B (max L R + 2*d))
    linarith
end Frontier
