import Mathlib
namespace Fanout

theorem live_old_and_two (C old first second : ℕ)
    (h : old+first+second ≤ C) (a : 1 ≤ old) (b : 1 ≤ first) (c : 1 ≤ second) :
    3 ≤ C := by omega

theorem separate_capacity (c a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a+b ≤ c) : 2 ≤ c := by omega

theorem common_not_cheaper {W R : Type} (feasible : W → R → Prop)
    (cost : R → ℕ) (budget : ℕ)
    (h : ∃ r, cost r ≤ budget ∧ ∀ w, feasible w r) :
    ∀ w, ∃ r, cost r ≤ budget ∧ feasible w r := by
  obtain ⟨r,hr,hf⟩ := h
  exact fun w => ⟨r,hr,hf w⟩

#print axioms live_old_and_two
#print axioms separate_capacity
#print axioms common_not_cheaper
end Fanout
