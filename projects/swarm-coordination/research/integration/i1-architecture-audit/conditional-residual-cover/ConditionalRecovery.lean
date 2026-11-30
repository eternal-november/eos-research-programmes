import Mathlib

universe u v w z
namespace Recovery
variable {P : Type u} {H : Type v} {O : Type w} {A : Type z}
variable (reaches : P → H → Prop) (observe : H → O) (ok : P → H → A → Prop)

def Cell (p : P) (o : O) := {h : H // reaches p h ∧ observe h = o}

theorem cells_iff
    (default : A) [DecidablePred (fun o : O => Nonempty (Cell reaches observe p o))] :
    (∃ f : O → A, ∀ h, reaches p h → ok p h (f (observe h))) ↔
    Nonempty ((o : O) → Nonempty (Cell reaches observe p o) →
      {a : A // ∀ h : Cell reaches observe p o, ok p h.val a}) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun o _ => ⟨f o, fun ⟨h, hr, ho⟩ => ho ▸ hf h hr⟩⟩
  · rintro ⟨localPlan⟩
    refine ⟨fun o => if hi : Nonempty (Cell reaches observe p o) then
      (localPlan o hi).val else default, ?_⟩
    intro h hr
    have hi : Nonempty (Cell reaches observe p (observe h)) := ⟨⟨h, hr, rfl⟩⟩
    simpa only [dif_pos hi] using (localPlan (observe h) hi).property ⟨h, hr, rfl⟩
end Recovery
#print axioms Recovery.cells_iff
