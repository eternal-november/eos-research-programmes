inductive Duty where
  | unknown | canceled | owed
  deriving DecidableEq

inductive Decision where
  | withhold | canceled | fresh | historical
  deriving DecidableEq

structure Witness where
  receipt : Option Nat
  readGrant : Bool
  duty : Duty
  closedOld : Bool
  fencedOld : Bool
  currentWriter : Bool

def admit (w : Witness) : Decision :=
  match w.receipt with
  | some _ => if w.readGrant then .historical else .withhold
  | none =>
      match w.duty with
      | .canceled => .canceled
      | .owed =>
          if w.closedOld && w.fencedOld && w.currentWriter then .fresh else .withhold
      | .unknown => .withhold

theorem read_transports_across_duty_update
    (w : Witness) (v : Nat) (hr : w.receipt = some v) (p : w.readGrant = true)
    (d : Duty) (newWriter : Bool) :
    admit {w with duty := d, currentWriter := newWriter} = .historical := by
  simp [admit,hr,p]

theorem closed_history_is_not_positive_authority
    (w : Witness) (hr : w.receipt = none) (hd : w.duty = .unknown) :
    admit {w with closedOld := true, fencedOld := true, currentWriter := true}
      = .withhold := by
  simp [admit,hr,hd]

theorem exact_status_not_decidable_after_erasing_duty
    (w : Witness) (hr : w.receipt = none) (hc : w.closedOld = true)
    (hf : w.fencedOld = true) (hw : w.currentWriter = true) :
    ¬ ∃ choose : Option Nat → Bool → Bool → Bool → Decision,
      ∀ d : Duty, choose w.receipt w.closedOld w.fencedOld w.currentWriter
        = admit {w with duty := d} := by
  intro ⟨choose, ok⟩
  have a := ok Duty.owed
  have b := ok Duty.canceled
  simp [admit,hr,hc,hf,hw] at a b
  have c : Decision.fresh = Decision.canceled := a.symm.trans b
  cases c
