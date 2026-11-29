import Mathlib

theorem slots_after_decision {h cut remaining : Nat}
    (fit : cut + remaining ≤ h) : remaining ≤ h - cut := by omega

theorem missing_turn_loses_at_five (startExit : Nat)
    (afterWait : 4 ≤ startExit) (fit : startExit + 2 ≤ 5) : False := by omega

theorem wrong_turn_loses_at_six (startExit : Nat)
    (oppositeNeedsTwoTurns : 5 ≤ startExit) (fit : startExit + 2 ≤ 6) : False := by omega

theorem wait_then_prepare_fits_at_six : (4 : Nat) + 2 ≤ 6 := by decide
