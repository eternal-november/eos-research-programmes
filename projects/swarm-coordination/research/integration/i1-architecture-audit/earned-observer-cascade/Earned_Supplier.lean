import Mathlib

namespace EarnedSupplier

inductive Scope
  | earned
  | oldCenter
  | fixedLeft
  | separateRight
  deriving DecidableEq

/-- The first paid move is the opposite side from the first blocker.
With one second blocker, its presence at the named near cell is enough. -/
def near (moved nextBlock : Bool) : Bool := moved == nextBlock

def recover (moved seen : Bool) : Bool := if seen then moved else !moved

theorem recover_block (moved block : Bool) :
    recover moved (near moved block) = block := by
  cases moved <;> cases block <;> rfl

def view (scope : Scope) (moved nextBlock : Bool) : Option Bool :=
  match scope with
  | .earned => some (near moved nextBlock)
  | .oldCenter => none
  | .fixedLeft => if moved then none else some (near false nextBlock)
  | .separateRight => some (near true nextBlock)

def Wins (scope : Scope) : Prop :=
  ∃ next : Bool → Option Bool → Bool, ∀ moved block,
    next moved (view scope moved block) ≠ block

theorem earned_wins : Wins .earned := by
  refine ⟨fun moved x => !(recover moved (x.getD false)),?_⟩
  intro moved block
  simp [view,recover_block]

theorem separate_view_wins : Wins .separateRight := by
  refine ⟨fun _ x => !(recover true (x.getD false)),?_⟩
  intro moved block
  simp [view,recover_block]

/-- These paired executions have the same first payment and next
observation. Their different successful moves refute every old table,
even when the table remembers which first payment occurred. -/
theorem paired_alias {scope : Scope} (paid : Bool)
    (same : view scope paid false = view scope paid true) :
    ¬ Wins scope := by
  rintro ⟨p,holds⟩
  have noFalse := holds paid false
  have noTrue := holds paid true
  rw [←same] at noTrue
  cases p paid (view scope paid false) <;> simp_all

theorem old_center_fails : ¬ Wins .oldCenter :=
  paired_alias false rfl

theorem fixed_left_fails : ¬ Wins .fixedLeft :=
  paired_alias true rfl

end EarnedSupplier

#print axioms EarnedSupplier.recover_block
#print axioms EarnedSupplier.earned_wins
#print axioms EarnedSupplier.separate_view_wins
#print axioms EarnedSupplier.paired_alias
