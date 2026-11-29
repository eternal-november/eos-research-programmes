import Std
namespace Fence

def successes (paid old right : Bool) : Nat :=
  (if paid || old then 1 else 0) + (if right then 1 else 0)

theorem exact_service_from_terminal_reply
    (paid queued timely : Bool) (fenced : queued = false)
    (complete_if_unpaid : paid = false → timely = true) :
    successes paid queued (!paid && timely) = 1 := by
  subst queued
  cases paid <;> cases timely <;> simp_all [successes]

theorem observation_without_fence_not_terminal :
    successes false true true = 2 := by decide

theorem same_silent_right_view_cannot_choose
    (policy : Unit → Bool)
    (correctAfterPaid : successes true false (policy ()) = 1)
    (correctAfterFencedUnpaid : successes false false (policy ()) = 1) : False := by
  cases h : policy () <;> simp [h,successes] at correctAfterPaid correctAfterFencedUnpaid

#print axioms exact_service_from_terminal_reply
#print axioms observation_without_fence_not_terminal
#print axioms same_silent_right_view_cannot_choose
end Fence
