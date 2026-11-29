import Mathlib
namespace PairedBrakes
theorem towardCenter (b z : Int) (hz : 0 ≤ z) :
    |(if 0 < b then b-z else b+z)| ≤ max |b| z := by
  split_ifs with h
  · rw [abs_of_pos h]
    rw [abs_le]
    constructor <;> omega
  · rw [abs_of_nonpos (by omega : b ≤ 0)]
    rw [abs_le]
    constructor <;> omega
theorem lossPeak (k : Nat) (x : Int) (hx : 1 ≤ x) :
    2*(k:Int)+2 ≤ 1+2*(k:Int)+x := by omega
theorem deadline (v k h successes : Nat)
    (paid : 2*v ≤ successes) (charge : successes+k ≤ h) : 2*v+k ≤ h := by omega

#print axioms towardCenter
#print axioms lossPeak
#print axioms deadline
end PairedBrakes
