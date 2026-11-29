import Mathlib
namespace RestoredFrontier

def ConsistentEmpty {T : Type*} (legal covers : T → Prop) : Option T → Prop
  | none => True
  | some t => legal t ∧ ¬ covers t

theorem terminal_absence_iff_cover {T : Type*} (legal covers : T → Prop) :
    (∀ effect, ConsistentEmpty legal covers effect → effect = none) ↔
      (∀ t, legal t → covers t) := by
  classical
  constructor
  · intro h t legal_t
    by_contra missing
    have he := h (some t) ⟨legal_t, missing⟩
    simp at he
  · intro h effect same
    cases effect with
    | none => rfl
    | some t => exact (same.2 (h t same.1)).elim

#print axioms terminal_absence_iff_cover
end RestoredFrontier
