import Mathlib

namespace RevivedAuthority
structure Grant where
  actor : Nat
  gen : Nat
  carrier : Nat
  deriving DecidableEq

inductive Reply
  | historical (r : Nat)
  | stale
  | unavailable
  | fresh (r : Nat)
  deriving DecidableEq

def step (leased asked : Grant) (stored : Option Nat)
    (ready : Bool) (result : Nat) : Reply × Option Nat :=
  match stored with
  | some r => (.historical r, some r)
  | none =>
    if asked = leased then
      if ready then (.fresh result, some result) else (.unavailable, none)
    else (.stale, none)

theorem history_survives (g h : Grant) (r a : Nat) (b : Bool) :
    step g h (some r) b a = (.historical r, some r) := rfl

theorem returned_actor_not_old_grant (g h : Grant) (a : Nat) (b : Bool)
    (different : g.gen ≠ h.gen) :
    step g h none b a = (.stale, none) := by
  have hne : h ≠ g := by
    intro he
    exact different (congrArg Grant.gen he).symm
  simp [step, hne]

-- The bounded crash law is old state before commit, post-state after commit.
theorem first_commit_or_retry (g : Grant) (a b : Nat) (survived : Bool) :
    let after := if survived then (step g g none true a).2 else none
    (step g g after true b).2 = some (if survived then a else b) := by
  cases survived <;> simp [step]

theorem fresh_has_eqlive_grant (leased asked : Grant) (b : Bool) (effect v : Nat)
    (law : (step leased asked none b effect).1 = .fresh v) :
    asked = leased ∧ b = true ∧ effect = v := by
  by_cases h : asked = leased
  · cases b <;> simp_all [step]
  · simp [step,h] at law
-- All four delivered frames are live at the second request in the fixed
-- window witness. No claim is made for an adaptive window or other codec.
theorem fixed_window_bound (cap : Nat) :
    (2 ≤ cap ∧ 2 + 2 ≤ cap ∧ 2 + 2 + 2 ≤ cap ∧ 2 + 2 + 2 + 2 ≤ cap) ↔ 8 ≤ cap := by
  omega

end RevivedAuthority
