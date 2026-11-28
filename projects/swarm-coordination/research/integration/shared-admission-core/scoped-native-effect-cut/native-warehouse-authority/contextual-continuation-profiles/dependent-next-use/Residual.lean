import Mathlib

/- A declared finite probe can see a receive predicate only through a
   sender that can actually commit. Histories are prefix states, not
   counterfactual choices of a concrete realised future. -/
namespace Residual

structure Cut (S D : Type) where
  tx : S → Bool
  rx : D → Bool

def reply {S D : Type} (h : Cut S D) (s : S) (d : D) : Bool × Bool :=
  (h.tx s, h.tx s && h.rx d)

def kernel {S D : Type} (x y : Cut S D) : Prop :=
  (∀ s, x.tx s = y.tx s) ∧
    ((∃ s, x.tx s = true) → ∀ d, x.rx d = y.rx d)

theorem response_iff_kernel {S D : Type} [Nonempty D] (x y : Cut S D) :
    (∀ s d, reply x s d = reply y s d) ↔ kernel x y := by
  constructor
  · intro obs
    have ht : ∀ s, x.tx s = y.tx s := by
      intro s
      obtain ⟨d⟩ := ‹Nonempty D›
      exact congrArg Prod.fst (obs s d)
    refine ⟨ht, ?_⟩
    rintro ⟨s, hs⟩ d
    have hys : y.tx s = true := (ht s).symm.trans hs
    have e := congrArg Prod.snd (obs s d)
    simpa [reply, hs, hys] using e
  · rintro ⟨ht, hr⟩ s d
    cases he : x.tx s with
    | false =>
      have ey : y.tx s = false := (ht s).symm.trans he
      simp [reply, he, ey]
    | true =>
      have ey : y.tx s = true := (ht s).symm.trans he
      simp [reply, he, ey, hr ⟨s, he⟩ d]

-- Once the probe family is widened, transport requires an extra factorisation.
theorem descends_iff {H A B : Type} (p : H → A) (r : H → B) :
    (∀ x y, p x = p y → r x = r y) ↔
    ∃ decode : {a : A // ∃ x, p x = a} → B, ∀ x, decode ⟨p x, x, rfl⟩ = r x := by
  classical
  constructor
  · intro h
    use fun a => r (Classical.choose a.property)
    intro x
    exact h _ x (Classical.choose_spec (show ∃ y, p y = p x from ⟨x, rfl⟩))
  · rintro ⟨d, hd⟩ x y h
    have e : (⟨p x, x, rfl⟩ : {a : A // ∃ x, p x = a}) = ⟨p y, y, rfl⟩ := Subtype.ext h
    exact (hd x).symm.trans ((congrArg d e).trans (hd y))
end Residual
