import Mathlib
namespace Scope

theorem incident_clamp (a b r : ℕ) (pair : a+b≤r) :
    a≤r ∧ b≤r := by omega

theorem member_rank (a b x y r : ℕ)
    (left : a≤x) (right : b≤y) (compatible : x+y≤r) :
    a+b≤r := by omega

theorem support_delta_exact {α : Type} (old current : Set α) (good : α → Prop)
    (past : ∀ a ∈ old, good a) :
    (∀ a ∈ current, good a) ↔ (∀ a ∈ current \ old, good a) := by
  classical
  constructor
  · intro all a h; exact all a h.1
  · intro fresh a h
    by_cases prior : a ∈ old
    · exact past a prior
    · exact fresh a ⟨h,prior⟩

theorem unary_cap_not_free (h r : ℕ) (d : ℕ) (init : d ≤ h) (used : d ≤ r) :
    h - min h r ≤ h-d := Nat.sub_le_sub_left (le_min init used) h

#print axioms incident_clamp
#print axioms member_rank
#print axioms support_delta_exact
#print axioms unary_cap_not_free
end Scope
