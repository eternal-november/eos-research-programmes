import Mathlib

namespace QualifiedSlots

theorem literalSlots (d x : Int) (h : x = d ∨ x = d + 4) :
    ((d+3 < x-1 ∨ x+1 < d+3) ↔ x = d) ∧
    ((d+1 < x-1 ∨ x+1 < d+1) ↔ x = d+4) := by
  rcases h with h | h <;> omega

theorem consecutiveBlocks (d x y : Int)
    (hx : x = d ∨ x = d+4) (hy : y = d+5 ∨ y = d+9) :
    (x+1 < y ↔ ¬ (x = d+4 ∧ y = d+5)) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega

theorem guardEndpoint (a z x y : Int)
    (hx : x = a ∨ x = a+4) (hy : y = z ∨ y = z+4) :
    (((a-1)+1 < x) ∨ (y+1 < z+5)) ↔ (x = a+4 ∨ y = z) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega

theorem onlyTick (a : Int) (lo : 9≤a) (hi : a≤20) :
    ((a+8<10 ∨ 10+8<a) ∧ (a+8<28 ∨ 28+8<a)) ↔ a=19 := by omega

theorem branchCount (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

#print axioms literalSlots
#print axioms consecutiveBlocks
#print axioms guardEndpoint
#print axioms onlyTick
#print axioms branchCount
end QualifiedSlots
