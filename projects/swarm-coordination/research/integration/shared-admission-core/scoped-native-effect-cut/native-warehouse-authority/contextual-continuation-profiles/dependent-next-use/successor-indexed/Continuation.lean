import Mathlib

namespace Continuation

structure Machine (H A O : Type) where
  step : H → A → H × O

def answers {H A O : Type} (m : Machine H A O) (h : H) : List A → List O
  | [] => []
  | a :: as => (m.step h a).2 :: answers m (m.step h a).1 as

def closes {H A O Q : Type} (m : Machine H A O) (q : H → Q) : Prop :=
  ∀ x y, q x = q y → ∀ a,
    (m.step x a).2 = (m.step y a).2 ∧ q (m.step x a).1 = q (m.step y a).1

theorem closes_preserves {H A O Q : Type} (m : Machine H A O) (q : H → Q)
    (hc : closes m q) (acts : List A) :
    ∀ x y, q x = q y → answers m x acts = answers m y acts := by
  induction acts with
  | nil => simp [answers]
  | cons a as ih =>
    intro x y h
    obtain ⟨here, next⟩ := hc x y h a
    simp [answers, here, ih _ _ next]

def residual {H A O : Type} (m : Machine H A O) (h : H) (n : Nat) :
    List A → List O := fun w => if w.length ≤ n then answers m h w else []

theorem successor_criterion {H A O : Type} (m : Machine H A O)
    (x y : H) (n : Nat) :
    residual m x (n+1) = residual m y (n+1) ↔
    ∀ a, (m.step x a).2 = (m.step y a).2 ∧
      residual m (m.step x a).1 n = residual m (m.step y a).1 n := by
  constructor
  · intro h a
    have head : answers m x [a] = answers m y [a] := by
      have hf := congrFun h [a]
      simpa [residual] using hf
    refine ⟨by simpa [answers] using head, ?_⟩
    funext w
    by_cases hw : w.length ≤ n
    · have hf := congrFun h (a :: w)
      have hcons : answers m x (a :: w) = answers m y (a :: w) := by
        simpa [residual, hw] using hf
      have htail := congrArg List.tail hcons
      simpa [residual, answers, hw] using htail
    · simp [residual, hw]
  · intro h
    funext w
    cases w with
    | nil => simp [residual, answers]
    | cons a as =>
      obtain ⟨hn, hs⟩ := h a
      by_cases hw : as.length ≤ n
      · have ht : answers m (m.step x a).1 as = answers m (m.step y a).1 as := by
          simpa [residual, hw] using congrFun hs as
        simp [residual, answers, hw, hn, ht]
      · simp [residual, hw]

-- Finite arithmetic projection of the positive source witness: only a
-- sender, no expiry between successive calls, unlimited receiver headroom.
def debit : Machine Nat Unit Bool where
  step n _ := if n+4 ≤ 12 then (n+4, true) else (n, false)

theorem once_does_not_compose :
    answers debit 4 [()] = answers debit 8 [()] ∧
      answers debit 4 [(),()] ≠ answers debit 8 [(),()] := by
  decide

end Continuation
