import Mathlib

/-- At the last effect-making choice both worlds showed the same earlier cue.
The direct path is usable just in the stable world. Deployment is the only
other path in the declared menu. -/
theorem same_early_cue_requires_reserve
    (deploy : Bool → Bool) (viewStable viewReturn : Bool)
    (same : viewStable = viewReturn)
    (serviceReturn : (deploy viewReturn || false) = true) :
    deploy viewStable = true := by simpa [same] using serviceReturn

theorem qualified_view_allows_nonuniform_placement
    (stable returnWorld : Bool)
    (qualified : stable = true ∧ returnWorld = false) :
    (!stable || stable) = true ∧ (!returnWorld || returnWorld) = true ∧
    !stable = false ∧ !returnWorld = true := by
  rcases qualified with ⟨rfl,rfl⟩
  decide

theorem sampled_receipt_does_not_preserve_delivery
    (seen endReturn : Bool)
    (change : endReturn = false)
    (policy : Bool → Bool)
    (skip : policy seen = false) :
    (policy seen || endReturn) = false := by simp [skip,change]

#print axioms same_early_cue_requires_reserve
#print axioms qualified_view_allows_nonuniform_placement
#print axioms sampled_receipt_does_not_preserve_delivery
