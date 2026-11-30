import Mathlib
universe u v w
namespace ResidualCapacity

theorem assemble {D : Type u} {R : Type v} {K : Type w}
    (owner : D → K) (resource : R → K) (ok : D → R → Prop)
    (localPlan : K → D → R)
    (typed : ∀ d : D, resource (localPlan (owner d) d) = owner d)
    (admissible : ∀ d : D, ok d (localPlan (owner d) d))
    (unique : ∀ d e : D, owner d = owner e →
      localPlan (owner d) d = localPlan (owner e) e → d = e) :
    ∃ f : D → R, Function.Injective f ∧ ∀ d : D, ok d (f d) := by
  refine ⟨fun d => localPlan (owner d) d, ?_, admissible⟩
  intro d e he
  exact unique d e ((typed d).symm.trans ((congrArg resource he).trans (typed e))) he

theorem restrict {D : Type u} {R : Type v} {K : Type w}
    (owner : D → K) (resource : R → K) (ok : D → R → Prop)
    (typed : ∀ d r, ok d r → resource r = owner d)
    (f : D → R) (legal : ∀ d, ok d (f d)) (inj : Function.Injective f) :
    ∃ localPlan : K → D → R,
      (∀ d, resource (localPlan (owner d) d) = owner d) ∧
      (∀ d, ok d (localPlan (owner d) d)) ∧
      (∀ d e, owner d = owner e →
        localPlan (owner d) d = localPlan (owner e) e → d = e) := by
  refine ⟨fun _ => f, ?_, legal, ?_⟩
  · intro d
    exact typed d (f d) (legal d)
  · intro d e _ he
    exact inj he

#print axioms assemble
#print axioms restrict
end ResidualCapacity
