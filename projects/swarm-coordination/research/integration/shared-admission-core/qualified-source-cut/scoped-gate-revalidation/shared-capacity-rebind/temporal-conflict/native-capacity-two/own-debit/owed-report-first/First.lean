import Mathlib

namespace SwarmReportFirst

theorem matched_silence_cannot_choose
    (trySpill : Bool → Bool)
    (atMostOnce : trySpill false = false)
    (settleOnPrimaryRefusal : trySpill false = true) : False := by
  simp [atMostOnce] at settleOnPrimaryRefusal

theorem same_sender_bound
    (d e T : Nat)
    (short : T < 2*d+e) :
    ¬ (d+d+e ≤ T) := by omega

theorem first_success_and_refusal_have_budget
    (d e T : Nat)
    (enough : 2*d+e ≤ T) :
    d+e ≤ T ∧ d+d+e ≤ T := by omega

theorem randomized_silence_tradeoff
    (retry α β : ℚ) (duplicate : retry ≤ α)
    (miss : 1-retry ≤ β) :
    1 ≤ α+β := by linarith

end SwarmReportFirst

