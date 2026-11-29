import Mathlib

namespace QualifiedExport
variable {H E V K : Type}

def Answers (read : H → E) (truth : H → V) : Prop :=
  ∃ decode : E → V, ∀ h, decode (read h) = truth h

theorem a_shared_view_cannot_answer (read : H → E) (truth : H → V)
    {a b : H} (same : read a = read b) (different : truth a ≠ truth b) :
    ¬ Answers read truth := by
  rintro ⟨decode, ok⟩
  exact different ((ok a).symm.trans ((congrArg decode same).trans (ok b)))

theorem keep_binary_witness {read : H → E} {truth : H → V} {a b : H}
    (same : read a = read b) (different : truth a ≠ truth b)
    (stored : H → Bool) (ok : Answers (fun h => (read h,stored h)) truth) :
    stored a ≠ stored b := by
  intro equalBits
  exact a_shared_view_cannot_answer (fun h => (read h,stored h)) truth
    (Prod.ext same equalBits) different ok

structure Rights (K : Type) where
  mayRead : K → Prop
  mayConfirm : K → Prop

def QualifiedRead (r : Rights K) (truth : K → Option V) (k : K) (v : V) : Prop :=
  r.mayRead k ∧ truth k = some v

def QualifiedConfirm (r : Rights K) (truth arrived : K → Option V)
    (k : K) (v : V) : Prop :=
  r.mayConfirm k ∧ truth k = some v ∧ arrived k = some v

theorem revoke_read_keeps_valid_confirmation (r : Rights K)
    (truth arrived : K → Option V) (k : K) (v : V)
    (valid : QualifiedConfirm r truth arrived k v) :
    let withdrawn : Rights K := {r with mayRead := fun _ => False}
    ¬ QualifiedRead withdrawn truth k v ∧ QualifiedConfirm withdrawn truth arrived k v := by
  exact ⟨fun h => h.1,valid⟩

theorem terminal_truth_does_not_certify_named_delivery (r : Rights K)
    (truth arrived : K → Option V) (k : K) (v : V)
    (notArrived : arrived k = none) : ¬ QualifiedConfirm r truth arrived k v := by
  intro h
  have h' := h.2.2
  rw [notArrived] at h'
  cases h'

end QualifiedExport

#print axioms QualifiedExport.a_shared_view_cannot_answer
#print axioms QualifiedExport.keep_binary_witness
#print axioms QualifiedExport.revoke_read_keeps_valid_confirmation
#print axioms QualifiedExport.terminal_truth_does_not_certify_named_delivery
