import Mathlib

namespace CaptureLifetime

/-- All times are cuts in one incarnation. A retirement of that incarnation
    cannot be undone by allocating a new object under the same public ID. -/
def live (death : ℕ → Prop) (cut : ℕ) := ¬ ∃ t ≤ cut, death t

def noRetirement (death : ℕ → Prop) (left right : ℕ) :=
  ¬ ∃ t, left < t ∧ t ≤ right ∧ death t

theorem factor_lifetime (death : ℕ → Prop) (capture effect : ℕ)
    (ordered : capture ≤ effect) :
    live death effect ↔ live death capture ∧ noRetirement death capture effect := by
  constructor
  · intro h
    exact ⟨fun ⟨t,hc,hd⟩ => h ⟨t,le_trans hc ordered,hd⟩,
        fun ⟨t,_,he,hd⟩ => h ⟨t,he,hd⟩⟩
  · rintro ⟨atCapture,during⟩ ⟨t,he,hd⟩
    by_cases hc : t ≤ capture
    · exact atCapture ⟨t,hc,hd⟩
    · exact during ⟨t,lt_of_not_ge hc,he,hd⟩

theorem complete_through_cut (death visible : ℕ → Prop) (cut : ℕ)
    (exactPrefix : ∀ t ≤ cut, death t ↔ visible t) :
    live death cut ↔ live visible cut := by
  constructor
  · intro h
    exact fun ⟨t,ht,e⟩ => h ⟨t,ht,(exactPrefix t ht).2 e⟩
  · intro h
    exact fun ⟨t,ht,e⟩ => h ⟨t,ht,(exactPrefix t ht).1 e⟩

theorem lease_carries_lifetime (death : ℕ → Prop) (cut effect expiry : ℕ)
    (h0 : cut ≤ effect) (h1 : effect ≤ expiry) (now : live death cut)
    (hold : noRetirement death cut expiry) : live death effect :=
  (factor_lifetime death cut effect h0).2 ⟨now,
    fun ⟨t,ha,hb,hd⟩ => hold ⟨t,ha,le_trans hb h1,hd⟩⟩

/-- Equal delivered observations can justify different live continuations.
    Agreement of pose observations alone cannot reflect both decisions. -/
theorem no_exact_classifier {O : Type} (v₀ v₁ : O) (same : v₀ = v₁) :
    ¬ ∃ f : O → Bool, f v₀ = true ∧ f v₁ = false := by
  rintro ⟨f,yes,no⟩
  rw [same,no] at yes
  contradiction

#print axioms factor_lifetime
#print axioms complete_through_cut
#print axioms lease_carries_lifetime
#print axioms no_exact_classifier

end CaptureLifetime
