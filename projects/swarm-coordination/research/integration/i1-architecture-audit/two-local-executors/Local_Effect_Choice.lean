import Mathlib

def GoodOne {H B : Type} (b : H → B) (Aok Bok : H → Prop) (y : B → Bool) :=
  ∀ h, (y (b h) = false → Aok h) ∧ (y (b h) = true → Bok h)

theorem one_sided_boundary {H B : Type} (b : H → B) (Aok Bok : H → Prop) :
    (∃ y, GoodOne b Aok Bok y) ↔
    (∀ v, (∀ h, b h = v → Aok h) ∨ (∀ h, b h = v → Bok h)) := by
  classical
  constructor
  · rintro ⟨y, hy⟩ v
    cases hv : y v
    · exact Or.inl (fun h e => (hy h).1 (e ▸ hv))
    · exact Or.inr (fun h e => (hy h).2 (e ▸ hv))
  · intro h
    refine ⟨fun v => if ∀ t, b t = v → Aok t then false else true, ?_⟩
    intro t
    dsimp only
    by_cases e : ∀ s, b s = b t → Aok s
    · simp only [if_pos e]
      exact ⟨fun _ => e t rfl, by simp⟩
    · rcases h (b t) with l | r
      · exact False.elim (e l)
      · simp only [if_neg e]
        exact ⟨by simp, fun _ => r t rfl⟩

-- Equality of oriented colors is what each exact-one edge enforces.
theorem connected_color {V : Type} (edge : V → V → Prop) (c : V → Bool)
    (compat : ∀ a b, edge a b → c a = c b) :
    ∀ a b, Relation.ReflTransGen edge a b → c a = c b := by
  intro a b p
  induction p with
  | refl => rfl
  | tail _ h ih => exact ih.trans (compat _ _ h)

theorem three_edge_impossible (a0 a1 b0 b1 : Bool)
    (_w0 : a0 ≠ b0) (w1 : a1 ≠ b0) (_w2 : a1 ≠ b1)
    (forbid_b0 : b0 = false) (forbid_a1 : a1 = false) : False := by
  exact w1 (forbid_a1.trans forbid_b0.symm)
