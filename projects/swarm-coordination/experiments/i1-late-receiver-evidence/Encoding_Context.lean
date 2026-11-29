import Mathlib

/-- A sender commits a common code before the receiving context resolves.
Each admitted context has its own possible histories, qualified view and
required answer. A viable code preserves exactly the induced distinctions:
histories jointly possible there with equal views but different answers
cannot share a symbol. Context and view are available only at decoding. -/
theorem commonCode_iff {X C V K Y : Type*} (fallback : Y)
    (admit : C → X → Prop)
    (view : C → X → V) (answer : C → X → Y) (enc : X → K) :
    (∃ decode : C → V → K → Y, ∀ c x, admit c x →
      decode c (view c x) (enc x) = answer c x) ↔
    (∀ c x y, admit c x → admit c y →
      view c x = view c y → enc x = enc y → answer c x = answer c y) := by
  constructor
  · rintro ⟨decode, exact_decode⟩ c x y hx hy hv he
    rw [← exact_decode c x hx, ← exact_decode c y hy, hv, he]
  · intro compatible
    classical
    let decode : C → V → K → Y := fun c v k =>
      if p : ∃ x, admit c x ∧ view c x = v ∧ enc x = k
      then answer c p.choose else fallback
    refine ⟨decode, ?_⟩
    intro c x hx
    have p : ∃ y, admit c y ∧ view c y = view c x ∧ enc y = enc x := ⟨x, hx, rfl, rfl⟩
    simpa only [decode, dite_eq_left p] using
      compatible c p.choose x p.choose_spec.1 hx p.choose_spec.2.1 p.choose_spec.2.2
