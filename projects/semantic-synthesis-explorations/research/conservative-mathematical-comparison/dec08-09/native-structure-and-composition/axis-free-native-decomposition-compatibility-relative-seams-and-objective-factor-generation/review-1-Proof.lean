import Mathlib
namespace ComparatorGrouping
def bit (b : Bool) : ℤ := if b then 1 else 0
def cost (a b c d : Bool) : ℤ :=
  10 * bit a + 30 * bit b + 90 * bit c + 10 * bit d +
    bit a * (2 * bit b - 1)
def AB (x y : Bool × Bool) : ℤ := cost x.1 x.2 y.1 y.2
def AC (x y : Bool × Bool) : ℤ := cost x.1 y.1 x.2 y.2
def AD (x y : Bool × Bool) : ℤ := cost x.1 y.1 y.2 x.2
def PortLeft (F : (Bool × Bool) → (Bool × Bool) → ℤ) : Prop :=
  ∀ x x' y y', F x y ≤ F x' y ↔ F x y' ≤ F x' y'
def PortRight (F : (Bool × Bool) → (Bool × Bool) → ℤ) : Prop :=
  ∀ x x' y y', F x y ≤ F x y' ↔ F x' y ≤ F x' y'
theorem ab_left : PortLeft AB := by
  unfold PortLeft
  decide
theorem ab_right : PortRight AB := by
  unfold PortRight
  decide
theorem ac_left : PortLeft AC := by
  unfold PortLeft
  decide
theorem ac_right : PortRight AC := by
  unfold PortRight
  decide
theorem ad_left_fails : ¬ PortLeft AD := by
  intro h
  have k := h (true,false) (false,true) (false,false) (true,false)
  norm_num [AD,cost,bit] at k
theorem original_nonadditive :
    cost true true false false + cost false false false false ≠
      cost true false false false + cost false true false false := by
  norm_num [cost,bit]
end ComparatorGrouping
