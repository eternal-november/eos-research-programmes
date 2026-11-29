import Mathlib

namespace MaskedPresence

/-- A paid key can be read separately. A pending key requires the
current, concrete effect grant; consuming a wrong request cannot serve it. -/
def serves (paid grant : Bool) (xs : List Bool) : Prop := (paid = true ∧ xs ≠ []) ∨ grant ∈ xs

def worksBlind (xs : List Bool) : Prop :=
  ∀ present paid, serves paid present xs

theorem blind_exact (xs : List Bool) :
    worksBlind xs ↔ false ∈ xs ∧ true ∈ xs := by
  constructor
  · intro h
    exact ⟨(h false false).resolve_left (fun hh => by cases hh.1),
      (h true false).resolve_left (fun hh => by cases hh.1)⟩
  · rintro ⟨hf,ht⟩ present paid
    exact Or.inr (by cases present <;> assumption)

theorem need_two (xs : List Bool) (w : worksBlind xs) : 2 ≤ xs.length := by
  rcases xs with _ | ⟨a, tail⟩
  · have bad := ((blind_exact []).mp w).1
    simp at bad
  · rcases tail with _ | ⟨b,tail⟩
    · have h := (blind_exact [a]).mp w
      cases a <;> simp at h
    · simp

/-- The received independent traffic is six bytes in the native
window. Each admitted concrete request charges two before the effect
worker resolves its meaning. No indirect local-delegation command is
included in this remote comparison. -/
theorem charged_floor (cap : Nat) :
    (∃ xs, worksBlind xs ∧ 6 + 2 * xs.length ≤ cap) ↔ 10 ≤ cap := by
  constructor
  · rintro ⟨xs,ok,budget⟩
    have bound := need_two xs ok
    omega
  · intro budget
    exact ⟨[false,true], (blind_exact _).mpr (by simp), by simpa using budget⟩

theorem local_choice (present paid : Bool) : serves paid present [present] := by
  exact Or.inr (by simp)

end MaskedPresence

#print axioms MaskedPresence.blind_exact
#print axioms MaskedPresence.charged_floor
#print axioms MaskedPresence.local_choice
