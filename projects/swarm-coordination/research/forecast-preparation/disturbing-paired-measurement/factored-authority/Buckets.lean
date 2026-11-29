import Mathlib
namespace Buckets

theorem carry_outside_bucket (common left right : ℤ) :
    max (common + left) (common + right) = common + max left right := by
  rcases le_total left right with l | r
  · have h : common + left ≤ common + right := by omega
    rw [max_eq_right l, max_eq_right h]
  · have h : common + right ≤ common + left := by omega
    rw [max_eq_left r, max_eq_left h]

def binaryOption (a b : Option ℤ) : Option ℤ :=
  match a,b with
  | none, t => t
  | t, none => t
  | some x, some y => some (max x y)

theorem option_carry (common : ℤ) (left right : Option ℤ) :
    binaryOption (left.map (common + ·)) (right.map (common + ·)) =
      (binaryOption left right).map (common + ·) := by
  cases left <;> cases right <;> simp [binaryOption]

theorem split_coverage (x y : Bool) :
    ({x,y} : Finset Bool).card = if x=y then 1 else 2 := by
  cases x <;> cases y <;> decide

#print axioms carry_outside_bucket
#print axioms option_carry
#print axioms split_coverage
end Buckets
