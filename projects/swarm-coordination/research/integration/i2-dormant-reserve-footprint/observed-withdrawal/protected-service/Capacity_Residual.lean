import Mathlib

namespace WithdrawalService

def withDemand (c p k : ℕ) (old : ℕ) : ℕ :=
  old + if c ≤ k then p else 0

theorem exact_extension (old s : ℕ → ℕ) (c p : ℕ)
    (hbase : ∀ k, old k ≤ s k) :
    (∀ k, withDemand c p k (old k) ≤ s k) ↔
      (∀ k, c ≤ k → p ≤ s k - old k) := by
  constructor
  · intro h k hk
    specialize h k
    simp [withDemand, ite_eq_left hk] at h
    have hb := hbase k
    omega
  · intro h k
    by_cases hk : c ≤ k
    · have hb := hbase k
      have hp := h k hk
      simp [withDemand, ite_eq_left hk]
      omega
    · simpa [withDemand, ite_eq_right hk] using hbase k

theorem exact_uncertain_supply {W : Type*} (d low : ℕ → ℕ)
    (s : W → ℕ → ℕ)
    (hlow : ∀ w k, low k ≤ s w k)
    (hatt : ∀ k, ∃ w, low k = s w k) :
    (∀ w k, d k ≤ s w k) ↔ (∀ k, d k ≤ low k) := by
  constructor
  · intro h k
    obtain ⟨w,hw⟩ := hatt k
    rw [hw]
    exact h w k
  · intro h w k
    exact (h k).trans (hlow w k)

theorem batch_suffix_test (a r : ℕ → ℕ) (ha : Monotone a) :
    (∀ k, a k ≤ r k) ↔ (∀ j k, j ≤ k → a j ≤ r k) := by
  constructor
  · intro h j k hjk
    exact (ha hjk).trans (h k)
  · intro h k
    exact h k k le_rfl

theorem cumulative_batch_replacement (a r s : ℕ → ℕ) (ha : Monotone a)
    (same : ∀ j p, (∀ k, j ≤ k → p ≤ r k) ↔
                   (∀ k, j ≤ k → p ≤ s k)) :
    (∀ k, a k ≤ r k) ↔ (∀ k, a k ≤ s k) := by
  rw [batch_suffix_test a r ha, batch_suffix_test a s ha]
  constructor
  · intro h j
    exact (same j (a j)).mp (h j)
  · intro h j
    exact (same j (a j)).mpr (h j)

#print axioms batch_suffix_test
#print axioms cumulative_batch_replacement
#print axioms exact_extension
#print axioms exact_uncertain_supply

end WithdrawalService
