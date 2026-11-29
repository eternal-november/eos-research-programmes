import Mathlib
namespace Whole
theorem shifted_forces_neighbor {α : Type} (p step : α → α)
    (inj : Function.Injective p) (nonfixed : ∀ a, step a ≠ a)
    (opts : ∀ a, p a = a ∨ p a = step a)
    (a : α) (h : p a = step a) :
    p (step a) = step (step a) := by
  rcases opts (step a) with equal | shift
  · have same : p a = p (step a) := h.trans equal.symm
    exact False.elim (nonfixed a (inj same).symm)
  · exact shift

theorem propagation {α : Type} (p step : α → α)
    (inj : Function.Injective p) (nonfixed : ∀ a, step a ≠ a)
    (opts : ∀ a, p a = a ∨ p a = step a)
    (a : α) (h : p a = step a) (n : ℕ) :
    p (step^[n] a) = step (step^[n] a) := by
  induction n with
  | zero => simpa using h
  | succ n prev =>
    rw [Function.iterate_succ_apply']
    exact shifted_forces_neighbor p step inj nonfixed opts (step^[n] a) prev

theorem fixed_cannot_absorb_new {ι : Type} [DecidableEq ι]
    (fixed moved : Finset ι) :
    (fixed ∪ moved).card = fixed.card + (moved \ fixed).card := by
  have h : fixed ∪ moved = (moved \ fixed) ∪ fixed := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [h,Finset.card_union_of_disjoint]
  · omega
  · exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy

#print axioms shifted_forces_neighbor
#print axioms propagation
#print axioms fixed_cannot_absorb_new
end Whole
