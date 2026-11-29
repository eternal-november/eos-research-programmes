import Mathlib
namespace ScopeGroups
theorem absent_context_cannot_be_covered {α : Type} (x : α) (a b : Set α)
    (ha : x ∉ a) (hb : x ∉ b) : x ∉ a ∪ b := by simp [ha,hb]

theorem rebinding_shrinks {α : Type} (old new : Set α) (x : α)
    (previous : x ∈ old) (retired : x ∉ new) : x ∈ old \ new :=
  ⟨previous,retired⟩

theorem separate_vs_group {α : Type} (x y : α) (a b : Set α)
    (xa : x ∈ a) (yb : y ∈ b) : x ∈ a ∪ b ∧ y ∈ a ∪ b :=
  ⟨Or.inl xa,Or.inr yb⟩

#print axioms absent_context_cannot_be_covered
#print axioms rebinding_shrinks
#print axioms separate_vs_group
end ScopeGroups
