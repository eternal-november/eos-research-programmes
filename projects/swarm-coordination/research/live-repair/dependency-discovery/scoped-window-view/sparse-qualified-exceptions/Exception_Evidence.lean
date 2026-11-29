import Mathlib
open Finset
namespace SparseSource
variable {J : Type*} [DecidableEq J]

theorem one_missed {all checked : Finset J} {j : J}
    (present : j ∈ all) (not_seen : j ∉ checked) :
    (∀ q ∈ checked, (q ∈ all) ↔ q ∈ all.erase j) ∧
      (all.erase j).card < all.card := by
  constructor
  · intro q h
    have ne : q ≠ j := by
      intro same
      subst q
      exact not_seen h
    simp [ne]
  · exact Finset.card_erase_lt_of_mem present

theorem mask_and_paid (U blocked paid : Finset J) :
    (U \ blocked) \ paid = (U \ paid) \ blocked := by
  ext i
  simp only [mem_sdiff]
  tauto

#print axioms one_missed
#print axioms mask_and_paid
end SparseSource
