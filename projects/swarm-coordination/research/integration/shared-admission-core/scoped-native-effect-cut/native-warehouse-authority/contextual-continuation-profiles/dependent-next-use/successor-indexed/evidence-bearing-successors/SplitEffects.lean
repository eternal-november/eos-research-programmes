import Mathlib
namespace SplitEffects
structure Cut where
  tx : Nat
  rx : Nat
  power : Bool
  physicallyOpen : Bool
  old : Nat
deriving DecidableEq

structure Answer where
  post : Cut
  charged : Bool
  delivered : Bool

def radio (h : Cut) (grant : Bool) : Answer :=
  if h.tx + 4 ≤ 12 then
    if h.rx + 4 ≤ 12 then
      ⟨{h with tx := h.tx+4, rx := h.rx+4, power := h.power || grant}, true, true⟩
    else ⟨{h with tx := h.tx+4},true,false⟩
  else ⟨h,false,false⟩

def canMove (h : Cut) : Bool := h.power && h.physicallyOpen

theorem old_invariant (h : Cut) (g : Bool) : (radio h g).post.old = h.old := by
  unfold radio
  split <;> simp_all
  split <;> rfl

theorem grant_source (h : Cut) (g : Bool) :
    (radio h g).post.power = (h.power || ((radio h g).delivered && g)) := by
  unfold radio
  split
  · split <;> simp_all
  · simp

theorem can_move_after_grant (h : Cut) (g : Bool) :
    canMove (radio h g).post =
      ((h.power || ((radio h g).delivered && g)) && h.physicallyOpen) := by
  have hp : (radio h g).post.physicallyOpen = h.physicallyOpen := by
    unfold radio
    split <;> simp_all
    split <;> rfl
  exact congrArg₂ Bool.and (grant_source h g) hp

def sample (n : Nat) : Cut := ⟨n, 0, false, true, 42⟩
def schedule (n : Nat) (firstGrant : Bool) : Bool × Bool × Bool :=
  let first := radio (sample n) firstGrant
  let second := radio first.post (!firstGrant)
  (first.delivered, second.delivered, canMove second.post)

theorem priority_witness :
    schedule 4 false = (true,true,true) ∧
    schedule 8 false = (true,false,false) ∧
    schedule 8 true = (true,false,true) := by decide
end SplitEffects
