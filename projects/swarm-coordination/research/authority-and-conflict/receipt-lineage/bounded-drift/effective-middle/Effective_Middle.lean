import Mathlib
namespace R5.Switch
abbrev Domain := Fin 3
def edits (a b c : Domain) : Nat :=
  (if a = b then 0 else 1) + (if b = c then 0 else 1)
def covers (a b x y : Domain) : Prop :=
  (a = x ∨ a = y) ∧ (b = x ∨ b = y)
instance (a b x y : Domain) : Decidable (covers a b x y) := by unfold covers; infer_instance
def possible (a b c d e f : Domain) : Prop :=
  ∃ x0 x1 x2 y0 y1 y2 : Domain,
    edits x0 x1 x2 ≤ 1 ∧ edits y0 y1 y2 ≤ 1 ∧
    covers a b x0 y0 ∧ covers c d x1 y1 ∧ covers e f x2 y2
theorem backtrack_separates : ¬ possible 0 1 0 2 0 1 := by
  unfold possible edits
  decide
theorem cyclic_collides : possible 0 1 1 2 0 2 := by
  refine ⟨0,2,2,1,1,0,?_⟩
  decide
def one (a b : Domain) : Prop :=
  ∃ x0 x1 x2 y0 y1 y2 : Domain,
    edits x0 x1 x2 ≤ 1 ∧ edits y0 y1 y2 ≤ 1 ∧
    covers 0 1 x0 y0 ∧ (a = x1 ∨ b = y1) ∧ covers 0 1 x2 y2

theorem sparse_sep : ¬ one 2 2 := by
  unfold one edits
  decide

theorem alias_overlap : one 0 0 := by
  refine ⟨0,0,0,1,1,1,?_⟩
  decide

def lineage (scope route : Bool) : Domain := if scope = route then 2 else 0
theorem observed_scope_enables :
    ∃ f : Bool → Bool, ∀ scope, ¬ one (lineage scope (f scope)) (lineage scope (f scope)) := by
  refine ⟨id,?_⟩
  intro b
  simpa [lineage] using sparse_sep

theorem blind_slot_impossible (r : Bool) : ∃ scope, one (lineage scope r) (lineage scope r) := by
  refine ⟨!r,?_⟩
  cases r <;> simpa [lineage] using alias_overlap

#print axioms sparse_sep
#print axioms alias_overlap
#print axioms observed_scope_enables
#print axioms blind_slot_impossible
#print axioms backtrack_separates
#print axioms cyclic_collides
end R5.Switch
