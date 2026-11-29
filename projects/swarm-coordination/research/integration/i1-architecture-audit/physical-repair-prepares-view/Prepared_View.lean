import Mathlib

namespace PreparedView

variable {P H O A : Type}

/-- A fixed prefix includes its own safety, duty and consumed capacity.
The later table is built from the actually exported observation. -/
def Wins (prefixOK : P → H → Prop) (view : P → H → O)
    (continuation : P → H → A → Prop) (p : P) : Prop :=
  ∃ later : O → A, ∀ h, prefixOK p h ∧ continuation p h (later (view p h))

/-- A replacement interpreted through the same reader needs both
awareness of the later view and transport of actual service. Keeping
only the prefix postcondition alone is insufficient. -/
theorem transports {p q : P} {prefixOK : P → H → Prop}
    {view : P → H → O} {continuation : P → H → A → Prop}
    (project : O → O)
    (observes : ∀ h, project (view q h) = view p h)
    (preChecked : ∀ h, prefixOK p h → prefixOK q h)
    (serves : ∀ h a, continuation p h a → continuation q h a)
    (old : Wins prefixOK view continuation p) :
    Wins prefixOK view continuation q := by
  obtain ⟨later,checks⟩ := old
  refine ⟨later ∘ project,fun h => ⟨preChecked h (checks h).1,?_⟩⟩
  change continuation q h (later (project (view q h)))
  rw [observes h]
  exact serves h _ (checks h).2

theorem same_view_opposite_moves {prefixOK : P → H → Prop}
    {view : P → H → O} {continuation : P → H → A → Prop}
    {p : P} {l r : H} (equalObservation : view p l = view p r)
    (impossible : ∀ a, ¬ (continuation p l a ∧ continuation p r a)) :
    ¬ Wins prefixOK view continuation p := by
  rintro ⟨later,good⟩
  apply impossible (later (view p r))
  exact ⟨equalObservation ▸ (good l).2,(good r).2⟩

def prepared (installed qualifiedRead block : Bool) : Option Bool :=
  if installed && qualifiedRead then some block else none

def currentResult (_ : Bool) (block move : Bool) : Prop := move ≠ block

theorem exact_fixture (installed qualifiedRead : Bool) :
    Wins (fun (_ : Bool) (_ : Bool) => True)
      (fun p h => prepared p qualifiedRead h) currentResult installed
      ↔ installed = true ∧ qualifiedRead = true := by
  cases installed <;> cases qualifiedRead
  · simp only [Bool.false_eq_true, false_and, iff_false]
    apply same_view_opposite_moves (l:=false) (r:=true) (by rfl)
    intro a
    cases a <;> simp [currentResult]
  · simp only [Bool.false_eq_true, false_and, iff_false]
    apply same_view_opposite_moves (l:=false) (r:=true) (by rfl)
    intro a
    cases a <;> simp [currentResult]
  · simp only [Bool.false_eq_true, true_and, iff_false]
    apply same_view_opposite_moves (l:=false) (r:=true) (by rfl)
    intro a
    cases a <;> simp [currentResult]
  · simp only [and_self, iff_true]
    refine ⟨fun o => !(o.getD false), ?_⟩
    intro h
    cases h <;> simp [prepared,currentResult]

end PreparedView

#print axioms PreparedView.transports
#print axioms PreparedView.same_view_opposite_moves
#print axioms PreparedView.exact_fixture
