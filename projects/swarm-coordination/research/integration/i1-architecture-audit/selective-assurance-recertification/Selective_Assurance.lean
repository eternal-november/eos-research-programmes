import Mathlib
namespace SelectiveAssurance
variable {H V A : Type}

def ValidAt (S : Set H) (view : H → V) (claim : H → A) (x : H) :=
  ∀ y ∈ S, view y = view x → claim y = claim x

theorem union {S D : Set H} {view : H → V} {claim : H → A} {x : H} :
    ValidAt (S ∪ D) view claim x ↔ ValidAt S view claim x ∧ ValidAt D view claim x := by
  constructor
  · intro h
    exact ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩
  · rintro ⟨hS,hD⟩ y (hy | hy)
    · exact hS y hy
    · exact hD y hy

theorem withRemainingObstruction {S D : Set H} {view : H → V} {claim : H → A} {x : H}
    (prev : ValidAt S view claim x) :
    ¬ ValidAt (S ∪ D) view claim x ↔ ∃ y ∈ D, view y = view x ∧ claim y ≠ claim x := by
  rw [union, and_iff_right prev]
  classical
  simp [ValidAt, not_forall]

theorem preserveUnderRefinement {S : Set H} {view : H → V} {detail : H → Nat} {claim : H → A} {x : H}
    (h : ValidAt S view claim x) : ValidAt S (fun y => (view y, detail y)) claim x := by
  intro y hy hv
  exact h y hy (congrArg Prod.fst hv)

#print axioms union
#print axioms withRemainingObstruction
#print axioms preserveUnderRefinement
end SelectiveAssurance
