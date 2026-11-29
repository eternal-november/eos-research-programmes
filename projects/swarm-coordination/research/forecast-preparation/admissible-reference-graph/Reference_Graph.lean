import Std
namespace Reference

def pair {V : Type} (z : V → Bool) (a b : V) : Bool := xor (z a) (z b)

inductive Path {V : Type} (E : V → V → Prop) (a : V) : V → Prop
  | root : Path E a a
  | extend {i j} : Path E a i → E i j → Path E a j

theorem xor_join (x y z : Bool) :
    xor (xor x y) (xor y z) = xor x z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem pair_from_path {V : Type} {E : V → V → Prop} {a b : V}
    (x y : V → Bool) (hp : Path E a b)
    (h : ∀ i j, E i j → pair x i j = pair y i j) :
    pair x a b = pair y a b := by
  induction hp with
  | root =>
    unfold pair
    cases x a <;> cases y a <;> rfl
  | @extend i j hp hij ih =>
    have h2 := h i j hij
    calc
      pair x a j = xor (pair x a i) (pair x i j) := (xor_join (x a) (x i) (x j)).symm
      _ = xor (pair y a i) (pair y i j) := by rw [ih,h2]
      _ = pair y a j := xor_join (y a) (y i) (y j)

def flipped {V : Type} (x side : V → Bool) (v : V) : Bool := xor (x v) (side v)

theorem same_local_pairs {V : Type} (x side : V → Bool) (i j : V)
    (h : side i = side j) : pair x i j = pair (flipped x side) i j := by
  unfold pair flipped
  rw [h]
  cases x i <;> cases x j <;> cases side j <;> rfl

theorem opposite_preparation_target {V : Type} (x side : V → Bool) (a b : V)
    (ha : side a = false) (hb : side b = true) :
    pair x a b ≠ pair (flipped x side) a b := by
  unfold pair flipped
  rw [ha,hb]
  cases x a <;> cases x b <;> decide

#print axioms pair_from_path
#print axioms same_local_pairs
#print axioms opposite_preparation_target
end Reference
