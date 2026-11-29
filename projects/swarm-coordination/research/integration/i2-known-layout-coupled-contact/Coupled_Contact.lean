import Mathlib
namespace CoupledContact
inductive Relay | none | near | far deriving DecidableEq
inductive Site | inspection | alternate deriving DecidableEq

/-- Qualified fixed-cut projection of the fixture. A full native execution
    is still responsible for supplying these observed callback flags. -/
def d (a : Relay) : Bool := a != .near
def q (outage : Bool) (s : Site) (b : Relay) : Bool :=
  if outage then b == .near
  else s == .alternate || b != .none

def allowed (closed off early : Bool) (s : Site) (a b : Relay) : Bool :=
  (!closed || s == .inspection) && (!off || b != .far) &&
  (a == .none || a == b) && (!early || a == b)

theorem outage_early_has_no_combined_service
    (gate : Bool) (s : Site) (a b : Relay) :
    ¬ (allowed gate true true s a b = true ∧ d a = true ∧ q true s b = true) := by
  cases a <;> cases b <;> cases s <;> cases gate <;> decide

theorem late_near_works (gate off : Bool) :
    allowed gate off false .inspection .none .near = true ∧
      d .none = true ∧ q off .inspection .near = true := by
  cases gate <;> cases off <;> decide

theorem no_relay_iff_nominal (gate off : Bool) :
    (∃ s, allowed gate off false s .none .none = true ∧
           d .none = true ∧ q off s .none = true) ↔
    gate = false ∧ off = false := by
  constructor
  · rintro ⟨s,h⟩
    cases s <;> cases gate <;> cases off <;> simp_all [allowed,d,q]
  · rintro ⟨rfl,rfl⟩
    exact ⟨.alternate,by decide⟩

#print axioms outage_early_has_no_combined_service
#print axioms late_near_works
#print axioms no_relay_iff_nominal
end CoupledContact
