import Mathlib
namespace ScheduledAdmission
def earliest (next : Int) (old : Option Int) : Int :=
  old.elim next (min next)

theorem twoSources {next cut : Int} {old : Option Int} :
    cut < earliest next old ↔
    (∀ t : Int, next ≤ t → cut < t) ∧ (∀ t, old = some t → cut < t) := by
  cases old with
  | none =>
    simp only [earliest, Option.elim_none, reduceCtorEq, false_implies, implies_true, and_true]
    exact ⟨fun h t ht => lt_of_lt_of_le h ht, fun h => h next le_rfl⟩
  | some t =>
    simp only [earliest, Option.elim_some, lt_min_iff, Option.some.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨fun u hu => lt_of_lt_of_le h hu, fun u hu => hu ▸ k⟩,
      fun ⟨h,k⟩ => ⟨h next le_rfl,k t rfl⟩⟩

theorem retainOriginal {next old cut : Int} (beforeFresh : cut < next) (oldActive : old ≤ cut) :
    cut < earliest next none ∧ ¬ (cut < earliest next (some old)) := by
  refine ⟨beforeFresh, ?_⟩
  intro h
  exact (not_lt_of_ge oldActive) ((twoSources.mp h).2 old rfl)

#print axioms twoSources
#print axioms retainOriginal
end ScheduledAdmission
