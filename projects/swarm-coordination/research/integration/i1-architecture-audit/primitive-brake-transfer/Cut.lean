import Lean

theorem residual_pulses_need_slots (d n used : Nat)
    (lower : d ≤ used) (upper : used ≤ n) : d ≤ n :=
  Nat.le_trans lower upper

theorem no_idle_at_saturation (d n used : Nat)
    (need : d ≤ used) (slots : n = d) (idle : used < n) : False := by
  omega

def allowed (grant : Bool) (act : Option Bool) : Prop :=
  act = none ∨ act = some grant

theorem hidden_grant_no_progress (act : Option Bool)
    (h₁ : allowed true act) (h₂ : allowed false act) : act = none := by
  cases act with
  | none => rfl
  | some a => cases a <;> simp_all [allowed]

theorem observed_grant_distinguishes (grant : Bool) :
    allowed grant (some grant) := Or.inr rfl
