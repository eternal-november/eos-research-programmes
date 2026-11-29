import Std
namespace Life

def protects (floor : Nat) (cuts : List Nat) : Prop := ∀ g ∈ cuts, floor ≤ g

theorem retired_never_matches_at_recorded_cuts {old floor : Nat} {cuts : List Nat}
    (h : old < floor) (j : protects floor cuts) :
    ∀ g ∈ cuts, ¬ g = old := by
  intro g hg hg'
  have h' := j g hg
  omega

theorem equal_endpoints_lack_interval_information :
    let valid := [3,4]
    let alternative := [3,2,3,4]
    valid.head? = alternative.head? ∧ valid.getLast? = alternative.getLast? ∧
      protects 3 valid ∧ ¬ protects 3 alternative := by
  simp [protects]

#print axioms retired_never_matches_at_recorded_cuts
#print axioms equal_endpoints_lack_interval_information
end Life
