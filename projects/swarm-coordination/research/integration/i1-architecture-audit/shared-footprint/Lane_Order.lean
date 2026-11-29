import Mathlib

structure Lane where
  side : Nat
  backup : Bool

def backupMove (s : Lane) : Lane :=
  if s.side = 1 then s else { s with backup := true }

def sideMove (s : Lane) : Lane :=
  if s.backup then s else { s with side := min 2 (s.side + 1) }

def emptyLane : Lane := ⟨0,false⟩

theorem backup_first_strands_side :
    (sideMove (sideMove (backupMove emptyLane))).side = 0 := by
  decide

theorem side_first_preserves_both :
    let s := backupMove (sideMove (sideMove emptyLane))
    s.side = 2 ∧ s.backup = true := by
  decide

theorem first_live_commit_escapes_one_loss (first second deadline : Nat)
    (h : first ≤ second) (q : second ≤ deadline) (lost : Bool) :
    (if lost then second else first) ≤ deadline := by
  cases lost <;> simp_all
  omega
