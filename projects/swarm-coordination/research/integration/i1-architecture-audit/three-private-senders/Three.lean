import Mathlib
namespace ThreePrivate

theorem odd_inequalities (a b c : Bool)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem a_split_works (a : Bool) :
    a ≠ !a ∧ !a ≠ a ∧ (!a) ≠ a := by
  cases a <;> decide

theorem parity_path (a b c : Bool) (ab : a ≠ b) (bc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

#print axioms odd_inequalities
#print axioms a_split_works
#print axioms parity_path
end ThreePrivate
