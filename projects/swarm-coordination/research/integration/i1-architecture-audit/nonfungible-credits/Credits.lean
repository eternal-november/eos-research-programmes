import Mathlib
namespace Credits

theorem subset_conservation {β σ : Type}
    (B : Finset β) (R : Finset σ)
    (x : β → σ → ℕ) (d : β → ℕ) (c : σ → ℕ)
    (served : ∀ b ∈ B, d b ≤ (∑ s ∈ R, x b s))
    (limited : ∀ s ∈ R, (∑ b ∈ B, x b s) ≤ c s) :
    (∑ b ∈ B, d b) ≤ (∑ s ∈ R, c s) := by
  calc
    (∑ b ∈ B, d b) ≤ ∑ b ∈ B, ∑ s ∈ R, x b s :=
      Finset.sum_le_sum served
    _ = ∑ s ∈ R, ∑ b ∈ B, x b s := Finset.sum_comm
    _ ≤ ∑ s ∈ R, c s := Finset.sum_le_sum limited

theorem singleton_does_not_combine (a b cap : ℕ)
    (needA : 1≤a) (needB : 1≤b) (shared : a+b≤cap) :
    2≤cap := by omega

#print axioms subset_conservation
#print axioms singleton_does_not_combine
end Credits
