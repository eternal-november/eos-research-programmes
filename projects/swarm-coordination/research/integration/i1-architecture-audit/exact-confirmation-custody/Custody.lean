import Mathlib

namespace ReceiptCustody

structure Receipt (Key Body Name : Type) where
  key : Key
  body : Body
  first : ℕ
  receiver : Name

def paidBy {Key Body Name : Type} (r : Receipt Key Body Name) (due : ℕ) :=
  r.first ≤ due

def confirmable {K A N : Type} (receipt : Receipt K A N) (key : K) (body : A)
    (authorized custody arrived : Prop) (deliverBy now confirmBy : ℕ) :=
  receipt.key = key ∧ receipt.body = body ∧ receipt.first ≤ deliverBy ∧
    authorized ∧ custody ∧ arrived ∧ now ≤ confirmBy

theorem confirms_prior_payment {K A N : Type} (r : Receipt K A N) (key : K) (body : A)
    (auth custody arrived : Prop) (due now close : ℕ)
    (h : confirmable r key body auth custody arrived due now close) :
    paidBy r due := h.2.2.1

/-- The exact earlier payment can remain valid even if the confirmation
    clock has since passed its independent deadline. -/
theorem late_confirmation_does_not_erase_service {K A N : Type} (r : Receipt K A N)
    (key : K) (body : A) (auth custody arrived : Prop) (due now close : ℕ)
    (h : paidBy r due) (tooLate : close < now) :
    paidBy r due ∧ ¬ confirmable r key body auth custody arrived due now close := by
  exact ⟨h,fun hc => (not_le_of_gt tooLate) hc.2.2.2.2.2.2⟩

/-- An observer that erases the decisive first-acceptance distinction
    cannot correctly settle this service deadline on both histories. -/
theorem first_cut_necessary {K A N V : Type} (view : Receipt K A N → V)
    (x y : Receipt K A N) (due : ℕ) (equal : view x = view y)
    (early : paidBy x due) (late : ¬ paidBy y due) :
    ¬ ∃ judge : V → Prop, ∀ r, judge (view r) ↔ paidBy r due := by
  rintro ⟨judge, law⟩
  apply late
  exact (law y).1 (equal ▸ (law x).2 early)

#print axioms confirms_prior_payment
#print axioms late_confirmation_does_not_erase_service
#print axioms first_cut_necessary
end ReceiptCustody
