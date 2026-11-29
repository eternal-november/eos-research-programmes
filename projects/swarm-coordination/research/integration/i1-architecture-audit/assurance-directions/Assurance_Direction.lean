import Mathlib

namespace AssuranceDirection

variable {S K A : Type}

def Agrees (p : K → A) (xs : List (K × A)) : Prop :=
  ∀ d ∈ xs, p d.1 = d.2

/-- The source keeps real state and effects. At a decision it exposes
only the declared local policy index, including permitted memory.
A stopped maximal prefix must be admitted explicitly, not omitted. -/
inductive Trace (view : S → K) (edge : S → A → S → Prop) (terminal : S → Prop) :
    S → List (K × A) → S → Prop
  | finish : terminal s → Trace view edge terminal s [] s
  | move : ¬ terminal s → edge s a t → Trace view edge terminal t xs u →
      Trace view edge terminal s ((view s,a)::xs) u

def Good (actual : S → List (K × A) → S → Prop) (pass : S → Prop)
    (p : K → A) : Prop :=
  ∀ s xs t, actual s xs t → Agrees p xs → pass t

theorem positive_of_cover {T : Type}
    (concrete : S → List (K × A) → S → Prop)
    (outer : T → List (K × A) → T → Prop)
    (required : S → Prop) (abstractOK : T → Prop) (p : K → A)
    (covers : ∀ s xs t, concrete s xs t → Agrees p xs →
      ∃ u v, outer u xs v ∧ (abstractOK v → required t))
    (safe : Good outer abstractOK p) : Good concrete required p := by
  intro s xs t actual policyOK
  obtain ⟨u,v,lift,h⟩ := covers s xs t actual policyOK
  exact h (safe u xs v lift policyOK)

/-- A concrete witness with a truthful violation blocks every candidate
that uses the actions recorded at its visited local sites. -/
theorem block_clause (actual : S → List (K × A) → S → Prop)
    (required : S → Prop) {s t : S} {xs : List (K × A)}
    (real : actual s xs t) (fail : ¬ required t)
    (p : K → A) (accept : Good actual required p) :
    ¬ Agrees p xs := fun agree => fail (accept s xs t real agree)

theorem audited_witnesses_refute {I : Type}
    (actual : S → List (K × A) → S → Prop) (required : S → Prop)
    (cls : (K → A) → Prop)
    (beginAt endAt : I → S) (used : I → List (K × A))
    (witness : ∀ i, actual (beginAt i) (used i) (endAt i) ∧ ¬ required (endAt i))
    (closed : ∀ p, cls p → ∃ i, Agrees p (used i)) :
    ¬ ∃ p, cls p ∧ Good actual required p := by
  rintro ⟨p,inClass,valid⟩
  obtain ⟨i,agree⟩ := closed p inClass
  exact block_clause actual required (witness i).1 (witness i).2 p valid agree

/-- A pure model enlargement may add a bad witness and fail to certify,
even when the concrete policy works. -/
theorem spurious_possible :
    ∃ actual outer : Bool → List (Unit × Unit) → Bool → Prop,
      ∃ required : Bool → Prop,
        (∀ s xs t, actual s xs t → outer s xs t) ∧
        (∀ p : Unit → Unit, Good actual required p) ∧
        ¬ (∀ p : Unit → Unit, Good outer required p) := by
  refine ⟨fun _ xs t => xs = [] ∧ t = true,
          fun _ xs _ => xs = [], (· = true), ?_, ?_, ?_⟩
  · exact fun _ _ _ h => h.1
  · exact fun _ _ _ _ h _ => h.2
  · intro h
    have hf := h id true [] false rfl (by intro d hd; cases hd)
    contradiction

/-- A finer observation can invalidate a coarse refutation even when
the old effect is still possible. Only the lifted coarse policy class
inherits this blocking clause without a new cover of rich policies. -/
theorem project_agreement {J : Type} (project : J → K) (p : K → A)
    (xs : List (J × A)) :
    Agrees p (xs.map (fun d => (project d.1,d.2))) ↔ Agrees (p ∘ project) xs := by
  constructor
  · intro agrees d hd
    exact agrees _ (List.mem_map_of_mem hd)
  · intro agrees d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    exact agrees w hw

end AssuranceDirection

#print axioms AssuranceDirection.positive_of_cover
#print axioms AssuranceDirection.block_clause
#print axioms AssuranceDirection.audited_witnesses_refute
#print axioms AssuranceDirection.spurious_possible
#print axioms AssuranceDirection.project_agreement
