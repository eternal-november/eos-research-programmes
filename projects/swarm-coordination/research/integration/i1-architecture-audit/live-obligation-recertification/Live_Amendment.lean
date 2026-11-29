import Mathlib

namespace LiveAmend

variable {H P D : Type}

/-- The rows represent maximal plays induced by one fixed causal plan, not
choices the worker may make after seeing an evaluator-only history. A stuck
play must be represented; an empty support cannot provide a certificate. -/
structure Envelope (H P D : Type) where
  support : P → Set H
  lawful : P → H → Prop
  served : P → H → Set D

def verified (E : Envelope H P D) (p : P) (duties : Set D) : Prop :=
  (E.support p).Nonempty ∧
  ∀ h ∈ E.support p, E.lawful p h ∧ duties ⊆ E.served p h

def retainable (E : Envelope H P D) (duties : Set D) : Prop :=
  ∃ p, verified E p duties

/-- Carry old proofs only on jointly covered rows for the same plan.
Check new or changed rows separately, including any counted failures. -/
theorem exact_delta (E F : Envelope H P D) (p : P) (duties : Set D)
    (old : verified E p duties) (clean : Set H)
    (lift : ∀ h ∈ F.support p ∩ clean, h ∈ E.support p ∧
      (E.lawful p h → F.lawful p h) ∧ E.served p h ⊆ F.served p h) :
    verified F p duties ↔ (F.support p).Nonempty ∧
      ∀ h ∈ F.support p \ clean, F.lawful p h ∧ duties ⊆ F.served p h := by
  constructor
  · intro ok
    exact ⟨ok.1, fun h hh => ok.2 h hh.1⟩
  · rintro ⟨ne, delta⟩
    refine ⟨ne, ?_⟩
    intro h hh
    by_cases hc : h ∈ clean
    · obtain ⟨he, law, sub⟩ := lift h ⟨hh,hc⟩
      exact ⟨law (old.2 h he).1, (old.2 h he).2.trans sub⟩
    · exact delta h ⟨hh,hc⟩

theorem common_plan (E : Envelope H P D) (p : P) (S T : Set D) :
    verified E p (S ∪ T) ↔ verified E p S ∧ verified E p T := by
  simp only [verified, Set.union_subset_iff]
  constructor
  · intro H
    exact ⟨⟨H.1, fun h hh => ⟨(H.2 h hh).1,(H.2 h hh).2.1⟩⟩,
      ⟨H.1, fun h hh => ⟨(H.2 h hh).1,(H.2 h hh).2.2⟩⟩⟩
  · rintro ⟨hs, ht⟩
    exact ⟨hs.1, fun h hh => ⟨(hs.2 h hh).1,(hs.2 h hh).2,(ht.2 h hh).2⟩⟩

def split : Envelope Unit Bool Bool where
  support := fun _ => Set.univ
  lawful := fun _ _ => True
  served := fun p _ => {p}

theorem different_plans_do_not_compose :
    retainable split {false} ∧ retainable split {true} ∧
    ¬ retainable split ({false} ∪ {true}) := by
  refine ⟨⟨false, ⟨⟨(), by simp [split]⟩, by simp [split]⟩⟩,
    ⟨true, ⟨⟨(), by simp [split]⟩, by simp [split]⟩⟩, ?_⟩
  rintro ⟨p, hp⟩
  have h := (common_plan split p {false} {true}).mp hp
  cases p
  · have bad := (h.2.2 () (by simp [split])).2 (show true ∈ ({true} : Set Bool) by simp)
    simp [split] at bad
  · have bad := (h.1.2 () (by simp [split])).2 (show false ∈ ({false} : Set Bool) by simp)
    simp [split] at bad

/-- Evidence, authority and service forecasts may change. Only a qualified
actual settlement may remove a duty from the carried ledger. -/
def nextOwed (owed settled : Set D) : Set D := owed \ settled

theorem nextOwed_conservation {O S : Set D} {d : D} :
    d ∈ nextOwed O S ↔ d ∈ O ∧ d ∉ S := Iff.rfl

theorem ledger_sequence (O S T : Set D) :
    nextOwed (nextOwed O S) T = nextOwed O (S ∪ T) := by
  ext d
  simp only [nextOwed, Set.mem_sdiff, Set.mem_union, not_or]
  tauto

/-- A disjointly certified subset may still run. Whoever chooses among
incomparable retained bundles must apply an authorized priority law. -/
theorem subset_service (E : Envelope H P D) {p : P} {U V : Set D}
    (h : verified E p V) (sub : U ⊆ V) : verified E p U :=
  ⟨h.1, fun x hx => ⟨(h.2 x hx).1, sub.trans (h.2 x hx).2⟩⟩

/-- Composition of the provenance condition used by exact_delta. -/
def CarriesRow (E F : Envelope H P D) (p : P) (h : H) : Prop :=
  h ∈ F.support p → h ∈ E.support p ∧
    (E.lawful p h → F.lawful p h) ∧ E.served p h ⊆ F.served p h

theorem carry_through (E F G : Envelope H P D) (p : P) (h : H)
    (ef : CarriesRow E F p h) (fg : CarriesRow F G p h) :
    CarriesRow E G p h := by
  intro hg
  obtain ⟨hf, lfg, sfg⟩ := fg hg
  obtain ⟨he, lef, sef⟩ := ef hf
  exact ⟨he, lfg ∘ lef, sef.trans sfg⟩

/-- A current source event cannot be vetoed by a failed service
re-certification. This state is for admission; the effect owner must
check source qualification at the first irreversible effect. -/
structure View (D : Type) where
  revision : Nat
  owed : Set D

def afterEvent (v : View D) (settles : Set D) : View D :=
  ⟨v.revision + 1, nextOwed v.owed settles⟩

def Ticket (E : Envelope H P D) (v : View D) (stamp : Nat)
    (p : P) (duties : Set D) : Prop :=
  stamp = v.revision ∧ duties ⊆ v.owed ∧ verified E p duties

theorem stale_ticket_rejected (E : Envelope H P D) (v : View D)
    (settles : Set D) (p : P) (duties : Set D) :
    ¬ Ticket E (afterEvent v settles) v.revision p duties := by
  intro h
  have eq : v.revision = v.revision + 1 := h.1
  omega

/-- When two physical cuts are indistinguishable at the worker, an
end-to-end guard there cannot be both sound and complete if permission
differs. An effect-local check or a proven hold changes the premise. -/
theorem effect_cut_obstruction {X Obs : Type} (view : X → Obs)
    (allowed : X → Prop) {x y : X} (same : view x = view y)
    (yes : allowed x) (no : ¬ allowed y) :
    ¬ ∃ decideEffect : Obs → Bool,
        ∀ s, decideEffect (view s) = true ↔ allowed s := by
  rintro ⟨test, spec⟩
  apply no
  apply (spec y).mp
  rw [←same]
  exact (spec x).mpr yes

end LiveAmend

#print axioms LiveAmend.exact_delta
#print axioms LiveAmend.common_plan
#print axioms LiveAmend.different_plans_do_not_compose
#print axioms LiveAmend.ledger_sequence
#print axioms LiveAmend.stale_ticket_rejected
#print axioms LiveAmend.carry_through
#print axioms LiveAmend.effect_cut_obstruction
