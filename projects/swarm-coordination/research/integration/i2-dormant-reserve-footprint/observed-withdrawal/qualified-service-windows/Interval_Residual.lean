import Mathlib

section

variable {W I : Type*} [Preorder I]

omit [Preorder I] in
theorem interval_joint_margin_exact
    (supply demand : W → I → ℤ) (additional residual : I → ℤ)
    (lower : ∀ w i, residual i ≤ supply w i - demand w i)
    (attained : ∀ i, ∃ w, residual i = supply w i - demand w i) :
    (∀ w i, demand w i + additional i ≤ supply w i) ↔
      ∀ i, additional i ≤ residual i := by
  constructor
  · intro h i
    obtain ⟨w, hw⟩ := attained i
    have hi := h w i
    rw [hw]
    omega
  · intro h w i
    have hi := (h i).trans (lower w i)
    omega

theorem interval_context_export
    (old added : I → ℤ) (mono : Monotone added) :
    (∀ i, added i ≤ old i) ↔
      (∀ i j, i ≤ j → added i ≤ old j) := by
  constructor
  · intro h i j hij
    exact (mono hij).trans (h j)
  · intro h i
    exact h i i le_rfl

theorem interval_export_append
    (f raw a : I → ℤ)
    (below : ∀ i j, i ≤ j → f i ≤ raw j)
    (attained : ∀ i, ∃ j, i ≤ j ∧ f i = raw j)
    (mono : Monotone a) (start : I) (n : ℤ) :
    (∀ j, start ≤ j → n ≤ raw j - a j) ↔
      (∀ j, start ≤ j → n ≤ f j - a j) := by
  constructor
  · intro h j hj
    obtain ⟨k, hjk, hf⟩ := attained j
    have q := h k (hj.trans hjk)
    have p := mono hjk
    omega
  · intro h j hj
    have q := h j hj
    have p := below j j le_rfl
    omega

#print axioms interval_joint_margin_exact
#print axioms interval_context_export
#print axioms interval_export_append

end
