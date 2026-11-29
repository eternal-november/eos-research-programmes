import Mathlib

namespace NativePresence

variable {N : Type}

def missing (registered seen : Set N) := registered \ seen

theorem on_observations (r s batch : Set N) :
    missing r (s ∪ batch) = missing r s \ batch := by
  ext a
  simp only [missing, Set.mem_sdiff, Set.mem_union]
  tauto

theorem on_register (r s : Set N) (i : N) :
    missing (r ∪ {i}) s = missing r s ∪ ({i} \ s) := by
  ext a
  simp only [missing, Set.mem_sdiff, Set.mem_union]
  tauto

theorem on_unregister (r s : Set N) (i : N) :
    missing (r \ {i}) s = missing r s \ {i} := by
  ext a
  simp only [missing, Set.mem_sdiff]
  tauto

theorem ready_iff (r s : Set N) :
    missing r s = ∅ ↔ r ⊆ s := by
  classical
  constructor
  · intro h n hn
    by_contra hbad
    have hm : n ∈ missing r s := ⟨hn,hbad⟩
    rw [h] at hm
    exact hm
  · intro h
    ext a
    simp only [missing, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hr, hs⟩ => hs (h hr)

/-- An affirmative all-ready scan cannot omit any independently variable
    callback bit unless it has another source of authoritative information. -/
theorem opaque_omission (members queried : Set N) (i : N)
    (hm : i ∈ members) (hq : i ∉ queried) :
    ∃ good bad : N → Bool, (∀ n ∈ queried, good n = bad n) ∧
      (∀ n ∈ members, good n = true) ∧ ¬ (∀ n ∈ members, bad n = true) := by
  classical
  refine ⟨fun _ => true, fun n => if n = i then false else true, ?_, ?_, ?_⟩
  · intro n hn
    have hni : n ≠ i := fun e => hq (e ▸ hn)
    simp [hni]
  · simp
  · intro hb
    simpa using hb i hm

#print axioms on_observations
#print axioms on_register
#print axioms on_unregister
#print axioms ready_iff
#print axioms opaque_omission

end NativePresence
