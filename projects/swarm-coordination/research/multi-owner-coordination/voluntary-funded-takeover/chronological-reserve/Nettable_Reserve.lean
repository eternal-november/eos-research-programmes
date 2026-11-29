import Mathlib
namespace NettableReserve

theorem completePrefix (R earned held : Int) :
    0 ≤ R + earned - held ↔ held-earned ≤ R := by omega

theorem opening (R earned held additional : Int) :
    additional ≤ R + earned - held ↔ held+additional-earned ≤ R := by omega

theorem settleCannotBorrow (R earned held gain deposit : Int)
    (before : 0 ≤ R + earned - held) (secured : 0 ≤ deposit + gain) :
    0 ≤ R + (earned+gain) - (held-deposit) := by omega

theorem pairAlias :
    (0:Int) + (1) + (-1) = 0 ∧
    (0:Int) + (-1) + (1) = 0 ∧
    ¬ ((-1 : Int) ≥ 0) := by decide

theorem clipEncouragesAlternate (v p : Int) (h : p < v) :
    0 < v - p := by omega

#print axioms completePrefix
#print axioms opening
#print axioms settleCannotBorrow
#print axioms pairAlias
#print axioms clipEncouragesAlternate
end NettableReserve
