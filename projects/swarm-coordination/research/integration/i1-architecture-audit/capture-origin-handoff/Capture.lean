import Mathlib
namespace I1.Capture
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def edits {X : Type*} [DecidableEq X] (x : Fin 3 → X) : Nat :=
   (if x 0 = x 1 then 0 else 1) + (if x 1 = x 2 then 0 else 1)

theorem edits_equiv (f : A ≃ B) (g : Fin 3 → A) :
    edits (fun i => f (g i)) = edits g := by
  simp [edits, f.injective.eq_iff]

def reveals {X : Type*} (domain : Fin 3 → Fin 2 → X)
    (report : Fin 3 → Fin 2 → Bool)
    (truth : Bool) (bad : Fin 3 → X) : Prop :=
  ∀ i j, domain i j ≠ bad i → report i j = truth

omit [DecidableEq A] [DecidableEq B] in
theorem reveals_equiv (f : A ≃ B) (domain : Fin 3 → Fin 2 → A)
    (report : Fin 3 → Fin 2 → Bool) (truth : Bool) (bad : Fin 3 → A) :
    reveals (fun i j => f (domain i j)) report truth (fun i => f (bad i)) ↔
      reveals domain report truth bad := by
  unfold reveals
  simp only [ne_eq, f.injective.eq_iff]

theorem candidates_equiv (f : A ≃ B)
    (d : Fin 3 → Fin 2 → A) (r : Fin 3 → Fin 2 → Bool) (t : Bool) (k : Nat) :
    (∃ b, edits b ≤ k ∧ reveals d r t b) ↔
    (∃ b, edits b ≤ k ∧ reveals (fun i j => f (d i j)) r t b) := by
  constructor
  · rintro ⟨b,v,h⟩
    exact ⟨fun i => f (b i), (edits_equiv f b).symm ▸ v, (reveals_equiv f d r t b).2 h⟩
  · rintro ⟨b,v,h⟩
    let old : Fin 3 → A := fun i => f.symm (b i)
    have hb : (fun i => f (old i)) = b := by ext i; simp [old]
    exact ⟨old, (by rw [← edits_equiv f old, hb]; exact v),
      (reveals_equiv f d r t old).1 (by simpa only [hb] using h)⟩

#print axioms edits_equiv
#print axioms reveals_equiv
#print axioms candidates_equiv
end I1.Capture
