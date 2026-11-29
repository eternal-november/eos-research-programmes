import Mathlib
open Finset
namespace ChainView

def boundary (bad : Finset ℕ) : ℕ := bad.sup (fun x => x+1)

theorem valid_suffix (bad : Finset ℕ) (i : ℕ) :
    (∀ b ∈ bad, b < i) ↔ boundary bad ≤ i := by
  unfold boundary
  rw [Finset.sup_le_iff]
  simp only [Nat.add_one_le_iff]

theorem same_boundary_all_queries (a b : Finset ℕ) (h : boundary a = boundary b) :
    ∀ i : ℕ, ((∀ q ∈ a, q < i) ↔ (∀ q ∈ b, q < i)) := by
  intro i
  rw [valid_suffix, valid_suffix, h]

theorem recover_bit (bad : Finset ℕ) (j : ℕ) :
    j ∈ bad ↔ j < boundary (bad.filter (fun i => i ≤ j)) := by
  constructor
  · intro h
    have h' : j ∈ bad.filter (fun i => i ≤ j) :=
      mem_filter.mpr ⟨h, le_rfl⟩
    have lb : j+1 ≤ boundary (bad.filter (fun i => i ≤ j)) :=
      Finset.le_sup (f := fun x => x+1) h'
    omega
  · intro h
    by_contra absent
    have all_lt : ∀ i ∈ bad.filter (fun i => i ≤ j), i < j := by
      intro i ih
      have q := mem_filter.mp ih
      have ne : i ≠ j := by
        intro eq
        subst i
        exact absent q.1
      exact lt_of_le_of_ne q.2 ne
    exact (not_le_of_gt h) ((valid_suffix _ _).mp all_lt)

#print axioms recover_bit
#print axioms valid_suffix
#print axioms same_boundary_all_queries
end ChainView
