import Mathlib

namespace SwarmOwnDebit

def seen (cap charge load : Nat) (send : Bool) : Bool :=
  send && decide (load + charge ≤ cap)

def safe (cap duty charge load : Nat) (mark : Bool) : Prop :=
  load + (if mark then charge else 0) + duty ≤ cap

theorem saturation_silent {c m : Nat} (hm : 0 < m) (send : Bool) :
    seen c m c send = false := by
  have h : ¬ c + m ≤ c := by omega
  simp [seen, h]

theorem middle_band_impossible {c d m load : Nat}
    (hm : 0 < m) (hd : 0 < d)
    (bad : c < load + m + d) (low high : Bool)
    (choose : Bool → Bool)
    (guarantee : ∀ k send, (k = load ∧ send = low) ∨
      (k = c ∧ send = high) →
      choose (seen c m k send) = true →
      safe c d m k (seen c m k send)) :
    choose (seen c m load low) = false := by
  have hs := saturation_silent (c := c) hm high
  have hf : choose false = false := by
    cases h : choose false with
    | false => rfl
    | true =>
        have z := guarantee c high (Or.inr ⟨rfl,rfl⟩) (by simpa [hs] using h)
        simp [safe, hs] at z
        omega
  cases he : seen c m load low with
  | false => exact hf
  | true =>
      cases h : choose true with
      | false => rfl
      | true =>
          have z := guarantee load low (Or.inl ⟨rfl,rfl⟩) (by simpa [he] using h)
          simp [safe, he] at z
          omega

theorem marked_boundary {c d m load : Nat}
    (h : load + m + d ≤ c) :
    seen c m load true = true ∧ safe c d m load (seen c m load true) := by
  have h1 : load + m ≤ c := by omega
  simp [seen, h1, safe, h]

end SwarmOwnDebit
