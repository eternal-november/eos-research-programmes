import Mathlib
namespace SwarmFencedNegative

structure Cut where
  settled : Bool
  retired : Bool

def late (x : Cut) : Cut :=
  if x.retired then x else { x with settled := true }

theorem read_empty_not_future_empty :
    ∃ x : Cut, x.settled = false ∧ (late x).settled = true := by
  exact ⟨⟨false,false⟩, rfl,rfl⟩

theorem durable_fence_preserves_negative (x : Cut) (h : x.retired = true) :
    (late x).settled = x.settled := by simp [late,h]

theorem refuse_at_sink_is_not_debit_refund (cap old new : Nat)
    (fit : new ≤ cap) (crowd : cap < old+new) :
    (new ≤ cap) ∧ ¬ (old+new ≤ cap) := ⟨fit, by omega⟩

theorem composable_under_both_negatives (base : Bool) (new cap : Nat) (good : new ≤ cap) :
    (late ⟨base, true⟩).settled = base ∧ ∀ debit : Nat, debit = 0 → debit+new ≤ cap := by
  simpa [late] using good
end SwarmFencedNegative

