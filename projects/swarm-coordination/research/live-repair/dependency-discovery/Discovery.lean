import Mathlib
namespace Discovery

def evaluate {K V : Type} (facts : K → Option V) (route : Option K) :
    Option V := route.bind facts

/-- Even when a lookup is absent, its selected address must agree.
The author of the route selector is a separate dependency. -/
theorem unchanged_observation {K V : Type}
    (oldFacts newFacts : K → Option V) (oldRoute newRoute : Option K)
    (selector : oldRoute = newRoute)
    (retained : ∀ k, oldRoute = some k → oldFacts k = newFacts k) :
    evaluate oldFacts oldRoute = evaluate newFacts newRoute := by
  cases oldRoute with
  | none => simp [evaluate, ← selector]
  | some k =>
    simpa [evaluate, ← selector] using retained k rfl

theorem missing_is_a_live_dependency {K V : Type}
    (oldFacts newFacts : K → Option V) (k : K) (v : V)
    (previous : oldFacts k = none) (arrival : newFacts k = some v) :
    evaluate oldFacts (some k) ≠ evaluate newFacts (some k) := by
  simp [evaluate, previous, arrival]

#print axioms unchanged_observation
#print axioms missing_is_a_live_dependency
end Discovery
