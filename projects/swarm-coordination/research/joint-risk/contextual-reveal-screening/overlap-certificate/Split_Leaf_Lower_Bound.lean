import Mathlib
namespace SplitInclusion

/-- Deterministic rectangle property even if only the holder of B
    must compute the result and its local output is not sent. -/
theorem accepting_diagonal_injective {E L : Type*} (t : Set E → Set E → L)
    (accept : L → Set E → Prop)
    (sound : ∀ A B, accept (t A B) B → B ⊆ A)
    (completeDiag : ∀ A, accept (t A A) A)
    (rect : ∀ A B, t A A = t B B →
        t A B = t A A ∧ t B A = t A A) :
    Function.Injective (fun A => t A A) := by
  intro A B h
  change t A A = t B B at h
  obtain ⟨hAB,hBA⟩ := rect A B h
  have yx : B ⊆ A := by
    apply sound A B
    rw [hAB,h]
    exact completeDiag B
  have xy : A ⊆ B := by
    apply sound B A
    rw [hBA]
    exact completeDiag A
  exact Set.Subset.antisymm xy yx

end SplitInclusion
