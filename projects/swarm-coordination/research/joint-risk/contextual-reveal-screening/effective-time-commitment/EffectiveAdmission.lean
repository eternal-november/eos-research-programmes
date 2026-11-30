import Mathlib

namespace EffectiveAdmission

theorem before_iff (l u expiry : Int) (valid : l ≤ u) :
    (∀ t : Int, l ≤ t → t ≤ u → t < expiry) ↔ u < expiry := by
  constructor
  · exact fun h => h u valid (le_refl u)
  · exact fun h t _ ht => lt_of_le_of_lt ht h

theorem cut_rule (l u expiry : Int) (valid : l ≤ u) (strictOK : Prop) :
    (∀ t : Int, l ≤ t → t ≤ u → (t < expiry ∨ strictOK)) ↔
    (u < expiry ∨ strictOK) := by
  constructor
  · exact fun h => h u valid (le_refl u)
  · intro h t _ ht
    exact h.elim (fun x => Or.inl (lt_of_le_of_lt ht x)) Or.inr

theorem effective_bound (requested expiry : Int) :
    expiry ≤ max requested expiry := le_max_right _ _

#print axioms before_iff
#print axioms cut_rule
#print axioms effective_bound
end EffectiveAdmission
