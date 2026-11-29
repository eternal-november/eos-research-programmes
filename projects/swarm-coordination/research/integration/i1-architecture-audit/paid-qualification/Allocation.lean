import Mathlib
namespace Qualification

theorem reserve_floor_bound (k r g : ℕ)
    (hk : 0 < k) (bound : k*g ≤ r) :
    g ≤ r/k := by
  exact (Nat.le_div_iff_mul_le hk).2 (by simpa [Nat.mul_comm] using bound)

theorem reserve_floor_achievable (k total : ℕ) :
    (total/k)*k + (total%k) = total := by
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div total k

theorem every_bank_requires_credits {ι : Type} [Fintype ι]
    (u : ι → ℕ) (g n : ℕ)
    (h : ∀ i, g ≤ u i) (bound : ∑ i, u i ≤ n) :
    Fintype.card ι * g ≤ n := by
  calc
    Fintype.card ι * g = ∑ _i : ι, g := by simp
    _ ≤ ∑ i, u i := Finset.sum_le_sum fun i _ => h i
    _ ≤ n := bound

theorem query_loss_is_not_better (n c m : ℕ) :
    m + (n-m-c)/2 ≤ m + (n-m)/2 := by omega

#print axioms reserve_floor_bound
#print axioms reserve_floor_achievable
#print axioms every_bank_requires_credits
#print axioms query_loss_is_not_better
end Qualification
