import Std
namespace Contingent
inductive Plan (O A : Type) where
  | done
  | act : A → (O → Plan O A) → Plan O A

variable {S O A : Type}

def Check (obs : S → O) (next : S → A → List S) (paid : S → Prop) :
    Nat → Plan O A → S → Prop
  | _, .done, s => paid s
  | 0, .act _ _, _ => False
  | n+1, .act a branch, s =>
      (∃ s' , s' ∈ next s a) ∧
      ∀ s' ∈ next s a, Check obs next paid n (branch (obs s')) s'

inductive Runs (obs : S → O) (next : S → A → List S) :
    Plan O A → S → Nat → S → Prop
  | done (s) : Runs obs next .done s 0 s
  | act {a q s u v l} (h : u ∈ next s a)
        (tail : Runs obs next (q (obs u)) u l v) :
      Runs obs next (.act a q) s (l+1) v

theorem checked_continuation_settles (obs : S → O)
    (next : S → A → List S) (paid : S → Prop) {plan : Plan O A} {s v : S}
    {length : Nat} (h : Runs obs next plan s length v) :
    ∀ n, Check obs next paid n plan s → paid v ∧ length ≤ n := by
  induction h with
  | done s =>
    intro n hn
    cases n <;> exact ⟨hn, Nat.zero_le _⟩
  | act hm ht ih =>
    intro n hn
    cases n with
    | zero => exact False.elim hn
    | succ n =>
      have t := ih n (hn.2 _ hm)
      exact ⟨t.1,Nat.succ_le_succ t.2⟩

theorem checked_act_has_a_successor (obs : S → O) (next : S → A → List S)
    (paid : S → Prop) (n : Nat) (s : S) (a : A) (q : O → Plan O A)
    (h : Check obs next paid (n+1) (.act a q) s) : (∃ s' , s' ∈ next s a) := h.1

#print axioms checked_continuation_settles
#print axioms checked_act_has_a_successor
-- Bounded fail-safe path for the concrete stop states in this study.
-- Projection tracks only twice the gap; the source replay checks the speeds
-- and the actual grant at the balancing pulse separately.
def fallBackGap (erased : Bool) (cut : Nat) : Int :=
  if erased then 0 else if cut = 1 then 1 else if cut = 2 then 3 else 4

theorem failSafeBound (erased : Bool) (cut : Nat) :
    -8 ≤ fallBackGap erased cut ∧ fallBackGap erased cut ≤ 8 := by
  unfold fallBackGap
  split <;> (try split) <;> (try split) <;> decide

#print axioms failSafeBound
end Contingent

