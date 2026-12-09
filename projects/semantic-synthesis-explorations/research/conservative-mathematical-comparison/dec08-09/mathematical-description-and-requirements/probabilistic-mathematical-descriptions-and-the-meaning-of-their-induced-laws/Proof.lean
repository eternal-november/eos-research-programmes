import Mathlib

namespace ProbabilisticDescriptions

variable {T : Type*} [DecidableEq T]
def mass (a z : T) : ℕ := if a = z then 1 else 0

theorem dirac_rectangle {a b c d : T}
    (h : ∀ z, mass a z + mass d z = mass b z + mass c z) :
    (a = b ∧ d = c) ∨ (a = c ∧ d = b) := by
  by_cases hab : a = b
  · left
    refine ⟨hab, ?_⟩
    have e := h d
    rw [hab] at e
    have e' : mass d d = mass c d := Nat.add_left_cancel e
    by_contra hdc
    simp [mass, Ne.symm hdc] at e'
  · right
    have hac : a = c := by
      by_contra hn
      have e := h a
      simp [mass, Ne.symm hab, Ne.symm hn] at e
    refine ⟨hac, ?_⟩
    have e := h d
    rw [hac, Nat.add_comm (mass b d) (mass c d)] at e
    have e' : mass d d = mass b d := Nat.add_left_cancel e
    by_contra hdb
    simp [mass, Ne.symm hdb] at e'

theorem deterministic_rectangle_rigidity {R A : Type*} (f : R → A → T)
    (h : ∀ (r s : R) (a b : A) (z : T),
      mass (f r a) z + mass (f s b) z =
      mass (f r b) z + mass (f s a) z) :
    (∀ r a b, f r a = f r b) ∨ (∀ r s a, f r a = f s a) := by
  classical
  by_cases hl : ∀ r a b, f r a = f r b
  · exact Or.inl hl
  · right
    push Not at hl
    obtain ⟨r,a,b,hr⟩ := hl
    have hb : ∀ s c, f r c = f s c := by
      intro s c
      by_cases hca : f r c = f r a
      · have hcb : f r c ≠ f r b := by
          intro e
          exact hr (hca.symm.trans e)
        rcases dirac_rectangle (h r s c b) with h1 | h2
        · exact (hcb h1.1).elim
        · exact h2.1
      · rcases dirac_rectangle (h r s c a) with h1 | h2
        · exact (hca h1.1).elim
        · exact h2.1
    intro r' s c
    exact (hb r' c).symm.trans (hb s c)

theorem zero_marginal_rectangle {R A : Type*} (f : R → A → ℝ)
    (h : ∀ r s a b, f r a + f s b = f r b + f s a)
    (r₀ : R) (a₀ : A) :
    ∀ r a, f r a = f r a₀ + f r₀ a - f r₀ a₀ := by
  intro r a
  linarith [h r r₀ a a₀]

end ProbabilisticDescriptions
