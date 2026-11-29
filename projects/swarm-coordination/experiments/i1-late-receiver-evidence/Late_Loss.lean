import Mathlib
theorem fallbackAndQualifiedJointRequireInjective
    (enc : Fin 17 × Fin 16 → Fin 257)
    (fallback : Fin 257 → Fin 17)
    (fresh : Fin 257 → Nat → Fin 16)
    (h0 : ∀ x, fallback (enc x) = x.1)
    (h1 : ∀ x, fresh (enc x) (x.1.val % 2) = x.2) :
    Function.Injective enc := by
  intro a b h
  have hH : a.1 = b.1 := (h0 a).symm.trans ((congrArg fallback h).trans (h0 b))
  have hQaux : fresh (enc a) (a.1.val % 2) = fresh (enc b) (b.1.val % 2) := by
    rw [h,hH]
  exact Prod.ext hH ((h1 a).symm.trans (hQaux.trans (h1 b)))

theorem noOctetWithBothGuards
    (enc : Fin 17 × Fin 16 → Fin 257)
    (fallback : Fin 257 → Fin 17)
    (fresh : Fin 257 → Nat → Fin 16) :
    ¬ ((∀ x, fallback (enc x) = x.1) ∧
       (∀ x, fresh (enc x) (x.1.val % 2) = x.2)) := by
  rintro ⟨h0,h1⟩
  have hc := Fintype.card_le_of_injective enc (fallbackAndQualifiedJointRequireInjective enc fallback fresh h0 h1)
  simp at hc
