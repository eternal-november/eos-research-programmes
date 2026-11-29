import Mathlib

-- If the same retained state and actual wire transcript result, no decoder
-- can emit distinct lawful actions, regardless of implementation.
theorem equal_transcript_obstruction {State Wire : Type}
    (decode : State → Wire → Bool) (s₁ s₂ : State) (w₁ w₂ : Wire)
    (hs : s₁ = s₂) (hw : w₁ = w₂) :
    ¬ (decode s₁ w₁ = true ∧ decode s₂ w₂ = false) := by
  subst s₂
  subst w₂
  simp

-- A qualified veto refines the two modeled continuations to the no-visit
-- world; absence or a rejected receipt does not certify a veto.
def canEarly (visited : Bool) : Bool := !visited
def compatible (q : Option Bool) (h : Bool) : Prop :=
  ∀ v, q = some v → v = h

theorem early_iff_veto (q : Option Bool) :
    (∀ h, compatible q h → canEarly h = true) ↔ q = some false := by
  cases q with
  | none => simp [compatible, canEarly]
  | some h => cases h <;> simp [compatible, canEarly]

-- Conditional lower bound: N full action identities are still mutually
-- confusable absent a tag, and every one must be decoded exactly.
theorem exact_tag_alphabet_lower_bound (N M : Nat)
    (code : Fin N → Fin M) (decode : Fin M → Fin N)
    (roundtrip : ∀ i, decode (code i) = i) : N ≤ M := by
  have hinj : Function.Injective code := by
    intro x y h
    calc
      x = decode (code x) := (roundtrip x).symm
      _ = decode (code y) := congrArg decode h
      _ = y := roundtrip y
  simpa using Fintype.card_le_of_injective code hinj
