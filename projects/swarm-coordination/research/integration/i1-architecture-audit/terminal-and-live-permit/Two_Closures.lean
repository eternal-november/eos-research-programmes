import Std
namespace TerminalCase

inductive Record
| paid | absentFenced | open
deriving DecidableEq

def next (l r : Record) (live : Bool) : Bool :=
  decide (l = .absentFenced ∧ r = .absentFenced) && live

theorem no_issue_if_prior_paid (l r : Record) (live : Bool)
    (h : l = .paid ∨ r = .paid) : next l r live = false := by
  rcases h with h|h <;> simp [next,h]

theorem deny_if_either_source_open (l r : Record) (live : Bool)
    (h : l = .open ∨ r = .open) : next l r live = false := by
  rcases h with h|h <;> simp [next,h]

theorem scoped_live_check (l r : Record) (p q : Bool)
    (h₁ : l = .absentFenced) (h₂ : r = .absentFenced) :
    next l r p = p ∧ next l r q = q := by simp [next,h₁,h₂]

theorem clock_bridge_can_change_answer :
    (2 : Int) < 3 ∧ ¬ (2 : Int)+1 < 3 ∧
    ¬ (∀ o : Int, o = 0 ∨ o = 1 → (2 : Int) + o < 3) := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have h₁ := h 1 (Or.inr rfl)
  exact (by decide : ¬ (2 : Int)+1 < 3) h₁

#print axioms no_issue_if_prior_paid
#print axioms deny_if_either_source_open
#print axioms scoped_live_check
#print axioms clock_bridge_can_change_answer
end TerminalCase
