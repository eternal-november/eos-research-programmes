import Mathlib

namespace EffectAdmission
variable {A V : Type}

def permitted (issued current : A) (callback : Prop) :=
  callback ∧ issued = current

/-- Evidence valid at sampling need not be valid at actual credit. -/
theorem intervening_retirement {issued sampled committed : A}
    (h : issued = sampled) (retired : sampled ≠ committed) :
    permitted issued sampled True ∧ ¬ permitted issued committed True := by
  exact ⟨⟨trivial,h⟩, fun p => retired (h.symm.trans p.2)⟩

theorem raw_arrival_insufficient {W : Type} (view : W → V)
    (issued current : W → A) (x y : W) (same : view x = view y)
    (live : issued x = current x) (revoked : issued y ≠ current y) :
    ¬ ∃ decide : V → Prop, ∀ w, decide (view w) ↔ permitted (issued w) (current w) True := by
  rintro ⟨p,correct⟩
  have px := (correct x).2 ⟨trivial,live⟩
  rw [same] at px
  exact revoked ((correct y).1 px).2

/-- One unspent unit: if this send is still viable, keeping its hold
    protects it against the rival; otherwise the usable rival should win. -/
def optimalHold (viable keep : Bool) : Prop := keep = viable

theorem pre_reveal_conflict {W : Type} (view : W → V) (viable : W → Bool)
    (x y : W) (same : view x = view y) (different : viable x ≠ viable y) :
    ¬ ∃ policy : V → Bool, ∀ w, optimalHold (viable w) (policy (view w)) := by
  rintro ⟨p,good⟩
  have gx := good x
  have gy := good y
  unfold optimalHold at gx gy
  rw [same] at gx
  exact different (gx.symm.trans gy)

#print axioms intervening_retirement
#print axioms raw_arrival_insufficient
#print axioms pre_reveal_conflict
end EffectAdmission
