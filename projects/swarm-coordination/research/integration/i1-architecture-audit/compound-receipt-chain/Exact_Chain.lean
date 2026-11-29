import Mathlib

namespace ExactChain

inductive Result
 | prior | west | east
 deriving DecidableEq
inductive Token
 | old | w | e
 deriving DecidableEq

def encode : Result → Token
 | .prior => .old
 | .west => .w
 | .east => .e

def asResult : Token → Result
 | .old => .prior
 | .w => .west
 | .e => .east

theorem transport_exact (r : Result) : asResult (encode r) = r := by
  cases r <;> rfl

inductive Side
 | north | south
 deriving DecidableEq

structure Case where
  historical : Bool
  side : Side
  successor : Bool
  retains : Bool
  relay : Bool
  stopped : Bool
  current : Bool

def original (c : Case) : Option Result :=
 if c.historical then some .prior
 else if c.stopped then none
 else some (match c.side with | .north => .west | .south => .east)

def received (c : Case) : Option Result :=
 if c.relay then (original c).map (fun r => asResult (encode r)) else none

def qualified (c : Case) : Option Result :=
 if c.retains then received c else none

def settled (c : Case) : Option Result :=
 if c.current then qualified c else none

theorem no_recreation (c : Case) (r : Result) :
    settled c = some r → original c = some r := by
  unfold settled qualified received
  by_cases a : c.current <;> simp [a]
  by_cases b : c.retains <;> simp [b]
  by_cases d : c.relay <;> simp [d, transport_exact]
  rintro x hx rfl
  exact hx

theorem all_admitted (c : Case)
    (running : c.stopped = false) (delivers : c.relay = true)
    (retained : c.retains = true) (current : c.current = true) :
    ∃ r, original c = some r ∧ received c = some r ∧ settled c = some r := by
  simp only [received, qualified, settled, delivers, retained, current, ite_true]
  have h : ∀ x : Option Result, (x.map fun r => asResult (encode r)) = x := by
    intro x; cases x <;> simp [transport_exact]
  rw [h]
  cases he : c.historical <;> simp [original,he,running]

theorem lost_custody_unsettled (c : Case) (h : c.retains = false) :
    settled c = none := by
  simp [settled,qualified,h]

#print axioms no_recreation
#print axioms all_admitted
#print axioms lost_custody_unsettled
end ExactChain
