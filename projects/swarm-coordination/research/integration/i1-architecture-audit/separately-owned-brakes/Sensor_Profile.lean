import Mathlib

abbrev clippedAllowed (history action : Fin 3) : Prop :=
  (history = 0 ∧ (action = 0 ∨ action = 2)) ∨
  (history = 1 ∧ action = 1) ∨ (history = 2 ∧ action = 2)

def strictAllowed (history action : Fin 3) : Prop := history = action

def bit (h : Fin 3) : Fin 2 := if h = 1 then 1 else 0
def recover (b : Fin 2) : Fin 3 := if b = 1 then 1 else 2

theorem clipped_bit : ∀ h, clippedAllowed h (recover (bit h)) := by
  intro h
  fin_cases h <;> decide

theorem clipped_cannot_be_constant (a : Fin 3) :
    ¬ ∀ h, clippedAllowed h a := by
  intro hall
  fin_cases a
  · have h := hall 1
    simp [clippedAllowed] at h
  · have h := hall 2
    simp [clippedAllowed] at h
  · have h := hall 1
    simp [clippedAllowed] at h

theorem strict_not_binary (enc : Fin 3 → Fin 2) (dec : Fin 2 → Fin 3)
    (correct : ∀ h, strictAllowed h (dec (enc h))) : False := by
  have injective : Function.Injective enc := by
    intro x y h
    exact (correct x).trans ((congrArg dec h).trans (correct y).symm)
  have bad := Fintype.card_le_of_injective enc injective
  simp at bad

