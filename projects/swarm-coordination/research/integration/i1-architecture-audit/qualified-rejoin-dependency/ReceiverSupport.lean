universe u v w
namespace ReceiverSupport

theorem retained_profile {E : Type u} {R : Type v}
    (old new : E → R → Prop) (changed : E → Prop) (r : R)
    (complete : ∀ e, ¬ changed e → ∀ q, old e q ↔ new e q)
    (outside : ∀ e, changed e → ¬ old e r ∧ ¬ new e r) :
    (fun e => old e r) = (fun e => new e r) := by
  classical
  funext e
  apply propext
  by_cases touch : changed e
  · exact ⟨fun h => False.elim ((outside e touch).1 h),
            fun h => False.elim ((outside e touch).2 h)⟩
  · exact complete e touch r

theorem retained_check {E : Type u} {R : Type v} {A : Type w}
    (old new : E → R → Prop) (changed : E → Prop) (r : R)
    (complete : ∀ e, ¬ changed e → ∀ q, old e q ↔ new e q)
    (outside : ∀ e, changed e → ¬ old e r ∧ ¬ new e r)
    (certificate : (E → Prop) → A) :
    certificate (fun e => old e r) = certificate (fun e => new e r) :=
  congrArg certificate (retained_profile old new changed r complete outside)

#print axioms retained_profile
#print axioms retained_check
end ReceiverSupport
