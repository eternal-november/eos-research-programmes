import Mathlib
namespace PrivateScope

theorem pair_coverage (a b : Bool) :
    ((a = false ∨ b = false) ∧ (a = true ∨ b = true)) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem no_common_second_action (y : Bool)
    (modeZero : false ≠ y) (modeOne : true ≠ y) : False := by
  cases y <;> simp_all

theorem qualified_second_works (m : Bool) : m ≠ !m := by
  cases m <;> decide

#print axioms pair_coverage
#print axioms no_common_second_action
#print axioms qualified_second_works
end PrivateScope
