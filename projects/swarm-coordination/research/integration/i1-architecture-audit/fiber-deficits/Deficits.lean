import Mathlib
namespace Deficits

theorem exact_local_shortfall (goal flex old add : ℕ) :
    goal ≤ flex+old+add ↔ goal-flex-old ≤ add := by omega

theorem sum_lower_bound {β : Type} (fiber : Finset β)
    (old add : β → ℕ) (goal flex budget : ℕ)
    (h : ∀ b ∈ fiber, goal ≤ flex+old b+add b)
    (used : (∑ b ∈ fiber, add b) ≤ budget) :
    (∑ b ∈ fiber, (goal-flex-old b)) ≤ budget := by
  calc
    (∑ b ∈ fiber, (goal-flex-old b)) ≤ ∑ b ∈ fiber, add b :=
      Finset.sum_le_sum fun b hb => (exact_local_shortfall _ _ _ _).1 (h b hb)
    _ ≤ budget := used

theorem exact_increment_is_feasible (goal flex old : ℕ) :
    goal ≤ flex+old+(goal-flex-old) := by omega

theorem edge_deficit_is_cover (a b : ℕ) :
    (1-a)+(1-b) ≤ 1 ↔ 0<a ∨ 0<b := by omega

#print axioms exact_local_shortfall
#print axioms sum_lower_bound
#print axioms exact_increment_is_feasible
#print axioms edge_deficit_is_cover
end Deficits
