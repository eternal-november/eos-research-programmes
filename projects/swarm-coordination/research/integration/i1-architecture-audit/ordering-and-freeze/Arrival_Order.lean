import Mathlib

def legal (S : Set (ℤ × ℤ)) (D a b : ℤ) : Prop :=
  ∀ d ∈ S, b + d.2 < a + d.1 ∧ a + d.1 ≤ D ∧ b + d.2 ≤ D

theorem monotone_corner (S : Set (ℤ × ℤ))
    (D a b latestA earliestB : ℤ) (ha : a ≤ latestA)
    (hb : earliestB ≤ b)
    (cap : ∀ d ∈ S, latestA + d.1 ≤ D)
    (law : legal S D a b) : legal S D latestA earliestB := by
  intro d hd
  have h := law d hd
  exact ⟨by omega, cap d hd, by omega⟩

theorem same_marginal_order_discriminator :
    legal ({(0, 0), (1, 1)} : Set (ℤ × ℤ)) 3 2 1 ∧
    ¬ legal ({(0, 1), (1, 0)} : Set (ℤ × ℤ)) 3 2 1 := by
  constructor
  · intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl <;> decide
  · intro h
    have bad := h (0, 1) (by simp)
    omega
