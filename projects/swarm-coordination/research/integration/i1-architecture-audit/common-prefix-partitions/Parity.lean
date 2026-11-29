import Mathlib
namespace CommonPrefixParity

def x (i : Fin 4) : Bool := i.val ≥ 2
def y (i : Fin 4) : Bool := i.val = 1 ∨ i.val = 3
def z (i : Fin 4) : Bool := i.val = 1 ∨ i.val = 2
def repairZ (i : Fin 4) : Bool := z i ∨ i.val = 3

theorem no_pair_all_different (a b : Fin 4) :
    ¬ (x a ≠ x b ∧ y a ≠ y b ∧ z a ≠ z b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem fungible_residual_01 :
    y (0 : Fin 4) ≠ y 1 ∧ z (0 : Fin 4) ≠ z 1 := by decide

theorem restored_residual_03 :
    x (0 : Fin 4) ≠ x 3 ∧ y (0 : Fin 4) ≠ y 3 ∧
    z (0 : Fin 4) ≠ repairZ 3 := by decide

#print axioms no_pair_all_different
#print axioms fungible_residual_01
#print axioms restored_residual_03
end CommonPrefixParity
