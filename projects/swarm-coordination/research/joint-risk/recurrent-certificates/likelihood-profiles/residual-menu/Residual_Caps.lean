import Mathlib
namespace Residual

def same (K : Set ℚ) (p q : ℚ) : Prop := ∀ t ∈ K, (p ≤ t ↔ q ≤ t)

-- A permitted new report multiplies odds, so child queries are exactly
-- protected by the corresponding preimages in the parent's menu.
theorem lawful_step {parent child : Set ℚ} {p q m : ℚ}
    (hm : 0 < m) (hmaps : ∀ t ∈ child, t/m ∈ parent) (h : same parent p q) :
    same child (p*m) (q*m) := by
  intro t ht
  rw [←le_div_iff₀ hm, ←le_div_iff₀ hm]
  exact h (t/m) (hmaps t ht)

theorem refinement_obstruction {parent : Set ℚ} {p q new : ℚ}
    (h : same parent p q) (hp : p ≤ new) (hq : new < q) :
    same parent p q ∧ ¬ same (insert new parent) p q := by
  refine ⟨h,?_⟩
  intro a
  exact (not_le_of_gt hq) ((a new (Set.mem_insert new parent)).1 hp)

#print axioms lawful_step
#print axioms refinement_obstruction
end Residual
