import Mathlib

namespace ReceiverHold

def admit (cap reserved used cost : Nat) : Nat :=
  if used + cost + reserved ≤ cap then used + cost else used

theorem admit_preserves (cap reserved used cost : Nat)
    (safe : used + reserved ≤ cap) :
    admit cap reserved used cost + reserved ≤ cap := by
  unfold admit
  split
  · assumption
  · exact safe

theorem held_through (cap reserved : Nat) (costs : List Nat) (used : Nat)
    (safe : used + reserved ≤ cap) :
    costs.foldl (admit cap reserved) used + reserved ≤ cap := by
  induction costs generalizing used with
  | nil => simpa using safe
  | cons h t ih =>
    exact ih _ (admit_preserves cap reserved used h safe)

theorem held_charge (cap reserved : Nat) (costs : List Nat) (used reply : Nat)
    (safe : used + reserved ≤ cap) (fits : reply ≤ reserved) :
    costs.foldl (admit cap reserved) used + reply ≤ cap := by
  exact (Nat.add_le_add_left fits _).trans (held_through cap reserved costs used safe)

theorem greedy_not_overbroad (cap reserved used cost : Nat)
    (room : used + cost + reserved ≤ cap) :
    admit cap reserved used cost = used + cost := by
  simp [admit,room]

theorem local_finish_keeps_remote_debt (paid path : Bool) :
    paid = true → path = false → (paid && path) = false := by
  simp_all

theorem snapshot_boundary :
    6 + 2 ≤ (8 : Nat) ∧ ¬ (6 + 2 + 2 ≤ (8 : Nat)) ∧
    6 + 2 + 2 ≤ (10 : Nat) := by decide

end ReceiverHold

#print axioms ReceiverHold.held_charge
#print axioms ReceiverHold.greedy_not_overbroad
#print axioms ReceiverHold.snapshot_boundary
