import Mathlib

namespace FixedRoster

/-- One amount per carrier. A readiness certificate must cover every
    still possible future, even when the final action can branch. -/
def covers {I W : Type} (demand : W → I → ℕ) (reserve : I → ℕ) :=
  ∀ w i, demand w i ≤ reserve i

theorem cover_glue {I W : Type} (demand : W → I → ℕ)
    (reserve : I → ℕ) (left right : Set W) :
    (∀ w ∈ left ∪ right, ∀ i, demand w i ≤ reserve i) ↔
    (∀ w ∈ left, ∀ i, demand w i ≤ reserve i) ∧
    (∀ w ∈ right, ∀ i, demand w i ≤ reserve i) := by
  constructor
  · intro h
    exact ⟨fun w hw => h w (Or.inl hw), fun w hw => h w (Or.inr hw)⟩
  · rintro ⟨hl, hr⟩ w (hw | hw)
    · exact hl w hw
    · exact hr w hw

theorem sharp_before_reveal (a b cap : ℕ) :
    (∃ x y : ℕ, x + y ≤ cap ∧ a ≤ x ∧ b ≤ y) ↔ a + b ≤ cap := by
  constructor
  · rintro ⟨x, y, hc, hx, hy⟩
    omega
  · intro h
    exact ⟨a, b, h, le_rfl, le_rfl⟩

theorem sharp_with_early_branch (a b cap : ℕ) :
    ((∃ x y : ℕ, x + y ≤ cap ∧ a ≤ x) ∧
     (∃ x y : ℕ, x + y ≤ cap ∧ b ≤ y)) ↔ max a b ≤ cap := by
  constructor
  · rintro ⟨⟨x, y, hc, hx⟩, ⟨u, v, hd, hv⟩⟩
    exact max_le (by omega) (by omega)
  · intro h
    exact ⟨⟨a, 0, by simpa using (le_trans (le_max_left a b) h), le_rfl⟩,
      ⟨0, b, by simpa using (le_trans (le_max_right a b) h), le_rfl⟩⟩

theorem two_moves_separate_not_joint :
    ((∃ x y : ℕ, x + y ≤ 2 ∧ 1 ≤ x) ∧
     (∃ x y : ℕ, x + y ≤ 2 ∧ 2 ≤ y)) ∧
    ¬ (∃ x y : ℕ, x + y ≤ 2 ∧ 1 ≤ x ∧ 2 ≤ y) := by
  rw [sharp_with_early_branch, sharp_before_reveal]
  decide

#print axioms cover_glue
#print axioms sharp_before_reveal
#print axioms sharp_with_early_branch
#print axioms two_moves_separate_not_joint

end FixedRoster
