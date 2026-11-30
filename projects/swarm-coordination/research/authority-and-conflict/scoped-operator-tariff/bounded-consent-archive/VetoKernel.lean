import Mathlib
namespace R5
variable {A : Type*} [DecidableEq A]
def stamp (k : Nat) (s : Finset A) : Option (Finset A) :=
  if s.card ≤ k then some s else none

omit [DecidableEq A] in
theorem coarsest (k : Nat) (s t : Finset A) :
    stamp k s = stamp k t ↔
      ∀ d : Finset A, d.card ≤ k → (s ⊆ d ↔ t ⊆ d) := by
  by_cases hs : s.card ≤ k <;> by_cases ht : t.card ≤ k
  · simp only [stamp, ite_eq_left hs, ite_eq_left ht, Option.some.injEq]
    constructor
    · rintro rfl d _
      rfl
    · intro h
      exact Finset.Subset.antisymm ((h t ht).mpr (by intro x hx; exact hx))
        ((h s hs).mp (by intro x hx; exact hx))
  · simp only [stamp, ite_eq_left hs, ite_eq_right ht]
    constructor
    · intro h
      cases h
    · intro h
      have ht' : t ⊆ s := (h s hs).mp (by intro x hx; exact hx)
      exact False.elim (ht ((Finset.card_le_card ht').trans hs))
  · simp only [stamp, ite_eq_right hs, ite_eq_left ht]
    constructor
    · intro h
      cases h
    · intro h
      have hs' : s ⊆ t := (h t ht).mpr (by intro x hx; exact hx)
      exact False.elim (hs ((Finset.card_le_card hs').trans ht))
  · simp only [stamp, ite_eq_right hs, ite_eq_right ht]
    constructor
    · intro _ d hd
      constructor
      · intro h
        exact False.elim (hs ((Finset.card_le_card h).trans hd))
      · intro h
        exact False.elim (ht ((Finset.card_le_card h).trans hd))
    · intro _
      exact True.intro

omit [DecidableEq A] in
theorem fresh_conj (k : Nat) (s t d : Finset A)
    (h : stamp k s = stamp k t) (hd : d.card ≤ k) (ok : Prop) :
    (s ⊆ d ∧ ok) ↔ (t ⊆ d ∧ ok) :=
  and_congr ((coarsest k s t).mp h d hd) Iff.rfl

theorem rolling_budget_failure :
    let a : Finset Nat := {0, 1}
    let b : Finset Nat := {0, 2}
    stamp 1 a = stamp 1 b ∧
      (stamp 1 (a.erase 0) ≠ stamp 1 (b.erase 0)) := by decide

theorem cumulative_transport (k : Nat) (s t past next : Finset A)
    (h : stamp k s = stamp k t)
    (budget : past.card + next.card ≤ k) :
    (s \ past ⊆ next) ↔ (t \ past ⊆ next) := by
  have fit : (past ∪ next).card ≤ k :=
    (Finset.card_union_le past next).trans budget
  have law (w : Finset A) : (w \ past ⊆ next) ↔ w ⊆ past ∪ next := by
    constructor
    · intro hw a ha
      by_cases hp : a ∈ past
      · exact Finset.mem_union.mpr (Or.inl hp)
      · exact Finset.mem_union.mpr (Or.inr (hw (Finset.mem_sdiff.mpr ⟨ha, hp⟩)))
    · intro hw a ha
      have ⟨ha', hn⟩ := Finset.mem_sdiff.mp ha
      exact (Finset.mem_union.mp (hw ha')).resolve_left hn
  exact (law s).trans (((coarsest k s t).mp h _ fit).trans (law t).symm)

#print axioms cumulative_transport
#print axioms rolling_budget_failure
#print axioms coarsest
#print axioms fresh_conj
end R5
