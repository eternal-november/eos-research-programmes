import Mathlib

inductive Need | exact | terminal deriving DecidableEq
structure Duty where
  name : Nat
  need : Need
  deadline : Nat
structure Claim where
  name : Nat
  need : Need
  stamp : Nat

def qualifies (d : Duty) (p : Claim) : Prop :=
  d.name = p.name ∧ d.need = p.need ∧ p.stamp ≤ d.deadline

theorem terminal_is_not_exact (d : Duty) (p : Claim)
    (de : d.need = .exact) (pt : p.need = .terminal) :
    ¬ qualifies d p := by
  simp [qualifies,de,pt]

theorem late_same_subject_not_paid (d : Duty) (p : Claim) (l : d.deadline < p.stamp) :
    ¬ qualifies d p := fun q => Nat.not_le_of_gt l q.2.2

theorem trust_boundary {X : Type} (support : Set X) (h : X) (member : h ∈ support)
    (d : Duty) (prediction actual : X → Claim)
    (sound : ∀ x ∈ support, prediction x = actual x)
    (admit : ∀ x ∈ support, qualifies d (prediction x)) :
    qualifies d (actual h) := by
  rw [← sound h member]
  exact admit h member
