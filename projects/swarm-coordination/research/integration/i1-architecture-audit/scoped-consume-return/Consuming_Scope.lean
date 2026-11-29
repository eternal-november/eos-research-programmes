import Mathlib

namespace ConsumingScope

inductive Answer (E G : Type) where
  | historical : E → Answer E G
  | perform : G → Answer E G
  | refuse : Answer E G
  deriving DecidableEq

variable {E G : Type}

/-- Both validations are made on the state linearized at consumption.
This describes request authorization, not occurrence of a physical effect. -/
def decide [DecidableEq G] (read : Bool) (scope : Finset G)
    (committed : Option E) (live : G) (ready : Bool) : Answer E G :=
  match committed with
  | some e => if read then .historical e else .refuse
  | none => if live ∈ scope ∧ ready = true then .perform live else .refuse

theorem may_start_exact [DecidableEq E] [DecidableEq G] (read : Bool)
    (scope : Finset G) (key : Option E) (live ask : G) (ready : Bool) :
    decide read scope key live ready = .perform ask ↔
      key = none ∧ live ∈ scope ∧ ready = true ∧ ask = live := by
  cases key with
  | none =>
     by_cases h : live ∈ scope ∧ ready = true
     · simp [decide,h,eq_comm]
     · simp [decide,h]
       intro inside r
       exact (h ⟨inside,r⟩).elim
  | some _ => cases read <;> simp [decide]

theorem may_return_exact [DecidableEq E] [DecidableEq G] (read : Bool)
    (scope : Finset G) (key : Option E) (live : G) (ready : Bool) (answer : E) :
    decide read scope key live ready = .historical answer ↔
      read = true ∧ key = some answer := by
  cases key with
  | none => by_cases h : live ∈ scope ∧ ready = true <;> simp [decide,h]
  | some _ => cases read <;> simp [decide]

/-- Checking an actor's current offer without the prior delegation
scope would turn a new valid source grant into an unauthorized expansion. -/
theorem ready_outside_scope [DecidableEq G] (read : Bool) (scope : Finset G)
    (live : G) (outside : live ∉ scope) :
    decide (E:=E) read scope none live true = .refuse := by
  simp [decide,outside]

end ConsumingScope

#print axioms ConsumingScope.may_start_exact
#print axioms ConsumingScope.may_return_exact
#print axioms ConsumingScope.ready_outside_scope
