import Mathlib

namespace DutyBirth

variable {D : Type}

/-- Semantic frontier only. An admission still validates origin, freshness,
scope of the new duty, and the exact source effect implied by a settlement. -/
structure Delta (D : Type) where
  retire : D → Prop
  activate : D → Prop

def after (delta : Delta D) (owing : D → Prop) (d : D) : Prop :=
  owing d ∧ ¬ delta.retire d ∨ delta.activate d

/-- Sequential effect. Later retirement removes earlier activation;
later activation wins for the frontier. Occurrence validity and protected
transient effects must be checked before this projection is used. -/
def Delta.thenDo (a b : Delta D) : Delta D :=
  ⟨fun d => a.retire d ∨ b.retire d,
   fun d => a.activate d ∧ ¬ b.retire d ∨ b.activate d⟩

theorem frontier_paste (a b : Delta D) (owing : D → Prop) (d : D) :
    after (a.thenDo b) owing d ↔ after b (after a owing) d := by
  simp only [after, Delta.thenDo]
  tauto

theorem no_birth_preserves_old_rule (delta : Delta D) (owing : D → Prop)
    (h : ∀ d, ¬ delta.activate d) (d : D) :
    after delta owing d ↔ owing d ∧ ¬ delta.retire d := by
  simp [after, h d]

theorem unaffected_carries (delta : Delta D) (owing : D → Prop)
    (d : D) (x : ¬ delta.retire d) (y : ¬ delta.activate d) :
    after delta owing d ↔ owing d := by
  simp [after,x,y]

theorem no_subtractive_model (delta : Delta D) (owing : D → Prop)
    (d : D) (new : delta.activate d) (fresh : ¬ owing d) :
    ¬ ∃ drop : D → Prop, ∀ d, after delta owing d ↔ owing d ∧ ¬ drop d := by
  rintro ⟨_,equiv⟩
  exact fresh ((equiv d).mp (Or.inr new)).1

end DutyBirth
#print axioms DutyBirth.frontier_paste
#print axioms DutyBirth.no_birth_preserves_old_rule
#print axioms DutyBirth.unaffected_carries
#print axioms DutyBirth.no_subtractive_model
