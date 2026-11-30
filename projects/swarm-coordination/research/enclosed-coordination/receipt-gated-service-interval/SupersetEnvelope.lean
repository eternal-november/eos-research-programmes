import Mathlib
namespace SupersetEnvelope

theorem update_core {W : Type} [Preorder W]
    (R H A K : W → ℤ)
    (lower : ∀ i j, i ≤ j → H i ≤ R j)
    (attain : ∀ i, ∃ j, i ≤ j ∧ H i = R j)
    (mono : Monotone A)
    (lowK : ∀ i j, i ≤ j → K i ≤ R j - A j)
    (attainK : ∀ i, ∃ j, i ≤ j ∧ K i = R j - A j)
    (i : W) :
    (∀ j, i ≤ j → K i ≤ H j - A j) ∧
      (∃ j, i ≤ j ∧ K i = H j - A j) := by
  have main : ∀ j, i ≤ j → K i ≤ H j - A j := by
    intro j hij
    obtain ⟨k, hjk, h⟩ := attain j
    have lb := lowK i k (le_trans hij hjk)
    have inc := mono hjk
    rw [h]
    omega
  refine ⟨main, ?_⟩
  obtain ⟨j, hij, h⟩ := attainK i
  refine ⟨j, hij, le_antisymm (main j hij) ?_⟩
  have hH := lower j j le_rfl
  omega

theorem singleton_limit {W : Type} [Preorder W]
    (R H : W → ℤ) (i : W) (a : ℤ)
    (lower : ∀ j, i ≤ j → H i ≤ R j)
    (attain : ∃ j, i ≤ j ∧ H i = R j) :
    (∀ j, i ≤ j → a ≤ R j) ↔ a ≤ H i := by
  constructor
  · intro holds
    obtain ⟨j, hij, hj⟩ := attain
    simpa [hj] using holds j hij
  · intro h j hij
    exact le_trans h (lower j hij)
#print axioms update_core
#print axioms singleton_limit
end SupersetEnvelope
