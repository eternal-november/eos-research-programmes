import Mathlib

/- A first-cut observation quotient must preserve the viable action set.
   An owner-side delegation is a different action interface. -/
theorem no_uniform_primitive
    {H V A : Type} (view : H → V) (viable : H → A → Prop)
    (h k : H) (sameView : view h = view k)
    (separate : ∀ a, viable h a → ¬ viable k a) :
    ¬ ∃ p : V → A, ∀ x, viable x (p (view x)) := by
  rintro ⟨p, good⟩
  exact separate (p (view h)) (good h) (by simpa only [sameView] using good k)

inductive Primitive where
  | oldReleased | near | far | wait
  deriving DecidableEq

/-- At the declared first cut, old Q must run in the present history.
    In the absent history, near is a valid first move (and earliest O).
    Waiting and far can also remain viable there at the longer deadline. -/
def viable (present : Bool) (a : Primitive) : Prop :=
  if present then a = .oldReleased else a ≠ .oldReleased

def owner (present : Bool) : Primitive :=
  if present then .oldReleased else .near

theorem owner_preserves_first_cut : ∀ y, viable y (owner y) := by
  intro y
  cases y <;> simp [viable,owner]

theorem absent_receipt_no_uniform_choice :
    ¬ ∃ p : Unit → Primitive, ∀ y, viable y (p ()) := by
  apply no_uniform_primitive (fun _ : Bool => ()) viable true false rfl
  intro a h
  simp [viable] at h ⊢
  exact h

#print axioms no_uniform_primitive
#print axioms owner_preserves_first_cut
#print axioms absent_receipt_no_uniform_choice
