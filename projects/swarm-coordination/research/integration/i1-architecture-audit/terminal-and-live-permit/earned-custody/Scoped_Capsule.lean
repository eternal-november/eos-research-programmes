import Std
namespace Capsule

inductive Result
| unpaidFenced | done | open
deriving DecidableEq

inductive Token
| safeEmpty | carriedPaid
deriving DecidableEq

def pack (first : Option Result) : Result → Option Token
  | .unpaidFenced => if first = some .unpaidFenced then some .safeEmpty else none
  | .done => if first = some .unpaidFenced then some .carriedPaid else none
  | .open => none

def unpack : Token → Result × Result
  | .safeEmpty => (.unpaidFenced,.unpaidFenced)
  | .carriedPaid => (.unpaidFenced,.done)

theorem exact_carried_meaning (old : Option Result) (current : Result) (t : Token)
    (h : pack old current = some t) :
    old = some (unpack t).1 ∧ current = (unpack t).2 := by
  cases old with
  | none => cases current <;> simp [pack] at h
  | some old =>
    cases old <;> cases current <;> cases t <;> simp_all [pack,unpack]

theorem cannot_pack_missing (current : Result) : pack none current = none := by
  cases current <;> simp [pack]

theorem cannot_pack_open (old : Option Result) : pack old .open = none := rfl

#print axioms exact_carried_meaning
#print axioms cannot_pack_missing
#print axioms cannot_pack_open
end Capsule
