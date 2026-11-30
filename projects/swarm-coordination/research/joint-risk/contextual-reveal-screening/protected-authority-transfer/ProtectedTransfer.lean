import Mathlib
namespace ProtectedTransfer

structure State where
  oldLive : Bool
  newQ : Option Nat
  otherLive : Bool

def valid (expiry : Nat) (s : State) : Prop :=
  (∀ n, s.newQ = some n → expiry ≤ n) ∧
  (s.oldLive = true → s.newQ = none)

inductive Step (expiry : Nat) : State → State → Prop
  | fence (s : State) : Step expiry s {s with oldLive := false}
  | activateQ (s : State) (off : s.oldLive = false) (fresh : s.newQ = none) :
      Step expiry s {s with newQ := some expiry}
  | activateOther (s : State) : Step expiry s {s with otherLive := true}

theorem preserve {e : Nat} {a b : State} (v : valid e a) (p : Step e a b) :
    valid e b := by
  cases p with
  | fence =>
    exact ⟨v.1, by simp⟩
  | activateQ off fresh =>
    constructor
    · intro n hn
      simp only [Option.some.injEq] at hn
      exact hn ▸ le_rfl
    · simp [off]
  | activateOther =>
    exact v

def issueNew (s : State) (t : Nat) : Option Nat :=
  s.newQ.map (fun n => max n t)

theorem newAmendmentAfter {e t u : Nat} {s : State} (v : valid e s)
    (h : issueNew s t = some u) : e ≤ u := by
  cases ha : s.newQ with
  | none =>
    simp [issueNew, ha] at h
  | some n =>
    simp [issueNew, ha] at h
    exact h ▸ le_trans (v.1 n ha) (le_max_left n t)

theorem independentWhileWaiting (e : Nat) (s : State) :
    ∃ s', Step e s s' ∧ s'.otherLive = true ∧ s'.newQ = s.newQ :=
  ⟨{s with otherLive := true}, Step.activateOther s, rfl, rfl⟩

#print axioms preserve
#print axioms newAmendmentAfter
#print axioms independentWhileWaiting
end ProtectedTransfer
