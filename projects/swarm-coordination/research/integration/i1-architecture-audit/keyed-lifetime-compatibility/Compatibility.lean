import Mathlib

namespace SettlementView
variable {W O A : Type} [Nonempty A]

/-- Under an authorized exact replay law, a previously settled key
    requires no new producer. Each other world has one eligible producer. -/
def accepts (need : W → Option A) (w : W) (choice : A) :=
  ∀ a, need w = some a → choice = a

theorem criterion (need : W → Option A) (obs : W → O) :
    (∃ choose : O → A, ∀ w, accepts need w (choose (obs w))) ↔
      ∀ w₁ w₂ a b, obs w₁ = obs w₂ →
        need w₁ = some a → need w₂ = some b → a = b := by
  classical
  constructor
  · rintro ⟨choose,h⟩ w₁ w₂ a b same ha hb
    exact (h w₁ a ha).symm.trans (same ▸ h w₂ b hb)
  · intro h
    let P := fun o : O => ∃ w a, obs w = o ∧ need w = some a
    let choose := fun o : O =>
      if q : P o then Classical.choose (Classical.choose_spec q)
      else Classical.choice inferInstance
    refine ⟨choose, ?_⟩
    intro w a ha
    have q : P (obs w) := ⟨w,a,rfl,ha⟩
    unfold choose
    rw [dite_eq_left q]
    have spec := Classical.choose_spec (Classical.choose_spec q)
    exact h _ w _ a spec.1 spec.2 ha

/- Different pending requirements cannot share their observer label;
    the settled histories do not induce this count constraint. -/
omit [Nonempty A] in
theorem labels_separate (need : W → Option A) (obs : W → O)
    (choose : O → A) (admitted : ∀ w, accepts need w (choose (obs w)))
    (w₁ w₂ : W) {a b : A} (ha : need w₁ = some a) (hb : need w₂ = some b)
    (hne : a ≠ b) : obs w₁ ≠ obs w₂ := by
  intro same
  apply hne
  have qa := admitted w₁ a ha
  have qb := admitted w₂ b hb
  rw [← same] at qb
  exact qa.symm.trans qb

#print axioms criterion
#print axioms labels_separate
end SettlementView
