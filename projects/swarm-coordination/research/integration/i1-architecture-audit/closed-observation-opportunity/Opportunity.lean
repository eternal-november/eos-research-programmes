import Mathlib
namespace Opportunity
structure Hist where
  pending : Bool
  readCompleted : Bool
  transmitted : Bool
  delivered : Bool

def Rooted (r : Hist) : Prop :=
  r.transmitted = (r.pending && r.readCompleted) ∧
  (r.delivered = true → r.transmitted = true)
def Complete (r : Hist) : Prop :=
  r.readCompleted = true ∧ (r.transmitted = true → r.delivered = true)

theorem positive {r : Hist} (h : Rooted r) (d : r.delivered = true) :
    r.pending = true := by
  rcases r with ⟨p,c,t,d'⟩
  cases p <;> cases c <;> cases t <;> cases d' <;> simp_all [Rooted]

theorem qualifiedAbsence {r : Hist} (h : Rooted r) (c : Complete r)
    (blank : r.delivered = false) : r.pending = false := by
  rcases r with ⟨p,c',t,d⟩
  cases p <;> cases c' <;> cases t <;> cases d <;> simp_all [Rooted,Complete]

theorem bothUnqualifiedFailures :
    ∃ nominal sourceMissing linkMissing : Hist,
      Rooted nominal ∧ Rooted sourceMissing ∧ Rooted linkMissing ∧
      nominal.delivered = sourceMissing.delivered ∧
      nominal.delivered = linkMissing.delivered ∧
      nominal.pending ≠ sourceMissing.pending ∧ nominal.pending ≠ linkMissing.pending := by
  refine ⟨⟨false,true,false,false⟩,⟨true,false,false,false⟩,⟨true,true,true,false⟩,?_⟩
  simp [Rooted]

#print axioms positive
#print axioms qualifiedAbsence
#print axioms bothUnqualifiedFailures
end Opportunity
