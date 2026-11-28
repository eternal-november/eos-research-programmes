import Mathlib
namespace TwoChanges

inductive Side where
  | f | s
  deriving DecidableEq

def other : Side → Side
  | .f => .s
  | .s => .f

-- The primary is already unavailable. An unobserved second change
-- blocks just one fallback, so service needs the other.
def served (blocked selected : Side) : Prop := blocked ≠ selected

theorem local_root_only_cannot_guarantee
    {Label : Type} (read : Side → Label) (same : read .f = read .s) :
    ¬ ∃ control : Label → Side, ∀ fault, served fault (control (read fault)) := by
  rintro ⟨control,h⟩
  have hF := h .f
  have hS := h .s
  rw [← same] at hS
  generalize hz : control (read .f) = z at hF hS
  cases z
  · exact hF rfl
  · exact hS rfl

theorem qualified_second_port (fault : Side) : served fault (other fault) := by
  cases fault <;> simp [served, other]

end TwoChanges
