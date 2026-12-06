import Mathlib
set_option autoImplicit false
namespace JointNative
universe u v w

structure Cl (A : Type u) where
  run : Set A → Set A
  ext : ∀ S, S ⊆ run S
  mono : Monotone run
  idem : ∀ S, run (run S) = run S

variable {A : Type u}

def RuleClosed (Rules : Set (Set A × A)) (S : Set A) : Prop :=
  ∀ T a, (T,a) ∈ Rules → T ⊆ S → a ∈ S

def RuleRun (Rules : Set (Set A × A)) (S : Set A) : Set A :=
  {a | ∀ T, S ⊆ T → RuleClosed Rules T → a ∈ T}

theorem rule_run_ext (Rules : Set (Set A × A)) (S : Set A) :
    S ⊆ RuleRun Rules S := by
  intro a ha T hs _
  exact hs ha

theorem rule_run_mono (Rules : Set (Set A × A)) :
    Monotone (RuleRun Rules) := by
  intro S T h a ha U hTU hu
  exact ha U (h.trans hTU) hu

theorem rule_run_closed (Rules : Set (Set A × A)) (S : Set A) :
    RuleClosed Rules (RuleRun Rules S) := by
  intro T a hr hs U hSU hU
  apply hU T a hr
  intro b hb
  exact hs hb U hSU hU

theorem rule_run_least (Rules : Set (Set A × A)) {S T : Set A}
    (hS : S ⊆ T) (ht : RuleClosed Rules T) :
    RuleRun Rules S ⊆ T := by
  intro a ha
  exact ha T hS ht

theorem rule_run_idem (Rules : Set (Set A × A)) (S : Set A) :
    RuleRun Rules (RuleRun Rules S) = RuleRun Rules S :=
  Set.Subset.antisymm
    (rule_run_least Rules Set.Subset.rfl (rule_run_closed Rules S))
    (rule_run_ext Rules _)

def RuleCl (Rules : Set (Set A × A)) : Cl A where
  run := RuleRun Rules
  ext := rule_run_ext Rules
  mono := rule_run_mono Rules
  idem := rule_run_idem Rules

theorem rule_fixed_iff (Rules : Set (Set A × A)) (S : Set A) :
    (RuleCl Rules).run S = S ↔ RuleClosed Rules S := by
  constructor
  · intro h
    have hh := rule_run_closed Rules S
    exact h ▸ hh
  · intro h
    exact Set.Subset.antisymm
      (rule_run_least Rules Set.Subset.rfl h) (rule_run_ext Rules S)

theorem combined_rule_fixed (R T : Set (Set A × A)) (S : Set A) :
    (RuleCl (R∪T)).run S = S ↔ RuleClosed R S ∧ RuleClosed T S := by
  rw [rule_fixed_iff]
  constructor
  · intro h
    exact ⟨fun U a hr hs => h U a (Or.inl hr) hs,
      fun U a hr hs => h U a (Or.inr hr) hs⟩
  · rintro ⟨h,k⟩ U a (hr | ht) hs
    · exact h U a hr hs
    · exact k U a ht hs

def Consequences (C : Cl A) : Set (Set A × A) :=
  {p | p.2 ∈ C.run p.1}

theorem consequence_rule_fixed (C : Cl A) (S : Set A) :
    RuleClosed (Consequences C) S ↔ C.run S = S := by
  constructor
  · intro h
    exact Set.Subset.antisymm (fun a ha => h S a ha Set.Subset.rfl) (C.ext S)
  · intro h T a ha hTS
    change a ∈ C.run T at ha
    rw [← h]
    exact C.mono hTS ha

theorem rule_closure_sup (C : Cl A) (R : Set (Set A × A)) (S : Set A) :
    (RuleCl (Consequences C ∪ R)).run S = S ↔
      C.run S = S ∧ RuleClosed R S := by
  rw [combined_rule_fixed,consequence_rule_fixed]

section ActualContexts
variable {X : Type v} {Y : Type w}
variable (E : X → X → Set A) (F : Y → Y → Set A) (c : X → Y)

def ContextRules : Set (Set A × A) :=
  {p | ∃ x y : X, p.1 = E x y ∧ p.2 ∈ F (c x) (c y)}

theorem context_rule_descent (S : Set A) :
    RuleClosed (ContextRules E F c) S ↔
    ∀ x y, E x y ⊆ S → F (c x) (c y) ⊆ S := by
  constructor
  · intro h x y hs a ha
    exact h _ a ⟨x,y,rfl,ha⟩ hs
  · rintro h T a ⟨x,y,rfl,ha⟩ hs
    exact h x y hs ha

theorem context_quotient_equality (S : Set A)
    (h : RuleClosed (ContextRules E F c) S)
    {x y : X} (he : E x y ⊆ S) :
    F (c x) (c y) ⊆ S :=
  (context_rule_descent E F c S).mp h x y he

end ActualContexts

section GraphLattice
variable {B : Type v} {L : Type w} [CompleteLattice L]
variable (C : Cl A) (E : B → Set A) (p : B → L)

def Read (S : Set A) : L :=
  ⨆ b : B, ⨆ (_ : E b ⊆ S), p b

theorem read_mono : Monotone (Read E p) := by
  intro S T h
  apply iSup_le
  intro b
  apply iSup_le
  intro hb
  exact le_iSup_of_le b (le_iSup_of_le (hb.trans h) le_rfl)

theorem read_pair (b : B) (S : Set A) (h : E b ⊆ S) :
    p b ≤ Read E p S :=
  le_iSup_of_le b (le_iSup_of_le h le_rfl)

def Gen (a : A) : L := Read E p (C.run {a})
def Spread (S : Set A) : L := ⨆ a : A, ⨆ (_ : a ∈ S), Gen C E p a

theorem gen_spread (S : Set A) (a : A) (ha : a ∈ S) :
    Gen C E p a ≤ Spread C E p S :=
  le_iSup_of_le a (le_iSup_of_le ha le_rfl)

theorem spread_mono : Monotone (Spread C E p) := by
  intro S T h
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  exact gen_spread C E p T a (h ha)

theorem spread_le_read_closed (S : Set A) :
    Spread C E p S ≤ Read E p (C.run S) := by
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  exact (read_mono E p) (C.mono (Set.singleton_subset_iff.mpr ha))

theorem read_closure_exact_of_rules
    (Rules : Set (Set A × A))
    (hgen : ∀ S, RuleClosed Rules S ↔ C.run S = S)
    (hr : ∀ T a, (T,a) ∈ Rules →
      Gen C E p a ≤ Spread C E p T)
    (hs : ∀ b, p b ≤ Spread C E p (E b)) :
    ∀ S, Read E p (C.run S) = Spread C E p S := by
  intro S
  apply le_antisymm _ (spread_le_read_closed C E p S)
  let D : Set A := {a | Gen C E p a ≤ Spread C E p S}
  have hSD : S ⊆ D := fun a ha => gen_spread C E p S a ha
  have hD : C.run D = D := (hgen D).mp (by
    intro T a ht hTD
    apply (hr T a ht).trans
    apply iSup_le
    intro b
    apply iSup_le
    intro hb
    exact hTD hb)
  have hCD : C.run S ⊆ D := by
    rw [← hD]
    exact C.mono hSD
  apply iSup_le
  intro b
  apply iSup_le
  intro hb
  apply (hs b).trans
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  exact hCD (hb ha)

theorem read_closure_rule_necessary
    (h : ∀ S, Read E p (C.run S) = Spread C E p S)
    {T : Set A} {a : A} (ha : a ∈ C.run T) :
    Gen C E p a ≤ Spread C E p T := by
  rw [← h T]
  apply read_mono E p
  have hsub : ({a} : Set A) ⊆ C.run T := Set.singleton_subset_iff.mpr ha
  have hh := C.mono hsub
  rw [C.idem] at hh
  exact hh

theorem read_closure_support_necessary
    (h : ∀ S, Read E p (C.run S) = Spread C E p S) (b : B) :
    p b ≤ Spread C E p (E b) := by
  rw [← h (E b)]
  exact read_pair E p b _ (C.ext _)

theorem rule_and_support_iff_exact
    (Rules : Set (Set A × A))
    (hgen : ∀ S, RuleClosed Rules S ↔ C.run S = S) :
    (∀ S, Read E p (C.run S) = Spread C E p S) ↔
    (∀ T a, (T,a) ∈ Rules → Gen C E p a ≤ Spread C E p T) ∧
      (∀ b, p b ≤ Spread C E p (E b)) := by
  constructor
  · intro h
    refine ⟨?_,read_closure_support_necessary C E p h⟩
    intro T a hr
    have hc : RuleClosed Rules (C.run T) :=
      (hgen _).mpr (C.idem _)
    exact read_closure_rule_necessary C E p h (hc T a hr (C.ext _))
  · rintro ⟨hr,hs⟩
    exact read_closure_exact_of_rules C E p Rules hgen hr hs

def Legal (Q : L) (R : Set A) : Prop :=
  C.run R = R ∧ Read E p R ≤ Q

def Great (Q : L) : Prop :=
  ∃ R, Legal C E p Q R ∧ ∀ T, Legal C E p Q T → T ⊆ R

def Poss (Q : L) : Set A := {a | Gen C E p a ≤ Q}

theorem legal_subset_poss (Q : L) {R : Set A} (hR : Legal C E p Q R) :
    R ⊆ Poss C E p Q := by
  intro a ha
  change Gen C E p a ≤ Q
  apply le_trans _ hR.2
  apply read_mono E p
  rw [← hR.1]
  exact C.mono (Set.singleton_subset_iff.mpr ha)

theorem singleton_legal_of_poss (Q : L) {a : A} (ha : a ∈ Poss C E p Q) :
    Legal C E p Q (C.run {a}) :=
  ⟨C.idem _,ha⟩

theorem great_iff_poss_closure (Q : L) :
    Great C E p Q ↔ Read E p (C.run (Poss C E p Q)) ≤ Q := by
  constructor
  · rintro ⟨R,hR,hg⟩
    apply le_trans _ hR.2
    apply read_mono E p
    rw [← hR.1]
    apply C.mono
    intro a ha
    exact hg _ (singleton_legal_of_poss C E p Q ha) (C.ext {a} (by simp))
  · intro h
    refine ⟨C.run (Poss C E p Q),⟨C.idem _,h⟩,?_⟩
    intro R hR
    exact (legal_subset_poss C E p Q hR).trans (C.ext _)

theorem exact_iff_all_target_principal :
    (∀ S, Read E p (C.run S) = Spread C E p S) ↔
    ∀ Q : L, Great C E p Q := by
  constructor
  · intro h Q
    apply (great_iff_poss_closure C E p Q).mpr
    rw [h]
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    exact ha
  · intro h S
    apply le_antisymm _ (spread_le_read_closed C E p S)
    obtain ⟨R,hR,hg⟩ := h (Spread C E p S)
    apply le_trans _ hR.2
    apply read_mono E p
    rw [← hR.1]
    apply C.mono
    intro a ha
    exact hg (C.run {a}) ⟨C.idem _,gen_spread C E p S a ha⟩
      (C.ext {a} (by simp))

theorem poss_fixed_of_great (Q : L) (h : Great C E p Q) :
    C.run (Poss C E p Q) = Poss C E p Q := by
  apply Set.Subset.antisymm _ (C.ext _)
  apply legal_subset_poss C E p Q
  exact ⟨C.idem _,(great_iff_poss_closure C E p Q).mp h⟩

theorem pos_is_great (Q : L) (h : Great C E p Q) :
    Legal C E p Q (Poss C E p Q) ∧
      ∀ R, Legal C E p Q R → R ⊆ Poss C E p Q := by
  refine ⟨⟨poss_fixed_of_great C E p Q h,?_⟩,fun R => legal_subset_poss C E p Q⟩
  have hh := (great_iff_poss_closure C E p Q).mp h
  rwa [poss_fixed_of_great C E p Q h] at hh

theorem poss_mono {Q Q' : L} (h : Q ≤ Q') :
    Poss C E p Q ⊆ Poss C E p Q' := by
  intro a ha
  exact (show Gen C E p a ≤ Q from ha).trans h

theorem poss_saturated (Q : L) (h : ∀ q, Great C E p q) :
    Poss C E p (Read E p (Poss C E p Q)) = Poss C E p Q := by
  have hP := (pos_is_great C E p Q (h Q)).1
  apply Set.Subset.antisymm
  · exact poss_mono C E p hP.2
  · exact legal_subset_poss C E p _ ⟨hP.1,le_rfl⟩

theorem all_target_purity_iff_saturated
    (N : Set A → Prop) (h : ∀ q, Great C E p q) :
    (∀ Q, N (Poss C E p Q)) ↔
    ∀ R, C.run R = R →
      Poss C E p (Read E p R) = R → N R := by
  constructor
  · intro hn R _ hR
    rw [← hR]
    exact hn _
  · intro hs Q
    exact hs _ (poss_fixed_of_great C E p Q (h Q)) (poss_saturated C E p Q h)

theorem saturation_contains (R : Set A) (hR : C.run R = R) :
    R ⊆ Poss C E p (Read E p R) :=
  legal_subset_poss C E p _ ⟨hR,le_rfl⟩

theorem saturation_same_readout (R : Set A) (hR : C.run R = R)
    (h : ∀ q, Great C E p q) :
    Read E p (Poss C E p (Read E p R)) = Read E p R := by
  apply le_antisymm
  · exact (pos_is_great C E p _ (h _)).1.2
  · exact read_mono E p (saturation_contains C E p R hR)

end GraphLattice

section PureGap
variable {L : Type v} [PartialOrder L]
variable (C : Cl A) (R : Set A → L) (hR : Monotone R)
variable (N : Set A → Prop)

def Pure (Q : L) (S : Set A) : Prop :=
  C.run S = S ∧ R S ≤ Q ∧ N S

def PurePossible (Q : L) : Set A :=
  {a | ∃ S, Pure C R N Q S ∧ a ∈ S}

def Envelope (Q : L) : Set A := C.run (PurePossible C R N Q)

theorem pure_subset_envelope (Q : L) {S : Set A}
    (hs : Pure C R N Q S) : S ⊆ Envelope C R N Q := by
  intro a ha
  exact C.ext _ ⟨S,hs,ha⟩

theorem pure_great_iff_envelope (Q : L) :
    (∃ S, Pure C R N Q S ∧ ∀ T, Pure C R N Q T → T ⊆ S) ↔
      R (Envelope C R N Q) ≤ Q ∧ N (Envelope C R N Q) := by
  constructor
  · rintro ⟨S,hS,hg⟩
    have hsub : PurePossible C R N Q ⊆ S := by
      rintro a ⟨T,hT,ha⟩
      exact hg T hT ha
    have eq : Envelope C R N Q = S := by
      apply Set.Subset.antisymm _ (pure_subset_envelope C R N Q hS)
      unfold Envelope
      rw [← hS.1]
      exact C.mono hsub
    rw [eq]
    exact hS.2
  · rintro ⟨hq,hn⟩
    exact ⟨Envelope C R N Q,⟨C.idem _,hq,hn⟩,
      fun T h => pure_subset_envelope C R N Q h⟩

theorem semantic_bound_contains_envelope (Q : L) (S : Set A)
    (hS : C.run S = S)
    (hg : ∀ T, C.run T = T → R T ≤ Q → T ⊆ S) :
    Envelope C R N Q ⊆ S := by
  unfold Envelope
  rw [← hS]
  apply C.mono
  rintro a ⟨T,hT,ha⟩
  exact hg T hT.1 hT.2.1 ha

theorem bounded_semantic_envelope_readout (hm : Monotone R) (Q : L) (S : Set A)
    (hS : C.run S = S) (hq : R S ≤ Q)
    (hg : ∀ T, C.run T = T → R T ≤ Q → T ⊆ S) :
    R (Envelope C R N Q) ≤ Q :=
  (hm (semantic_bound_contains_envelope C R N Q S hS hg)).trans hq

variable {J : Type w}
variable (guard : J → Set A) (fill : J → Set (Set A))

def Coverage (S : Set A) : Prop :=
  ∀ j, guard j ⊆ S → ∃ F ∈ fill j, F ⊆ S

theorem active_unfilled_obstructs_all_extensions
    (Q : L) (j : J) (T : Set A)
    (hguard : guard j ⊆ C.run T)
    (hn : ∀ F ∈ fill j, ¬ F ⊆ Envelope C R (Coverage guard fill) Q) :
    ¬ ∃ S, Pure C R (Coverage guard fill) Q S ∧ T ⊆ S := by
  rintro ⟨S,hS,hTS⟩
  have hCS : C.run T ⊆ S := by
    rw [← hS.1]
    exact C.mono hTS
  obtain ⟨F,hF,hFS⟩ := hS.2.2 j (hguard.trans hCS)
  exact hn F hF (hFS.trans (pure_subset_envelope C R (Coverage guard fill) Q hS))

theorem missing_filler_iff_pure_failure_under_readout
    (Q : L) (hq : R (Envelope C R (Coverage guard fill) Q) ≤ Q) :
    (¬ ∃ S, Pure C R (Coverage guard fill) Q S ∧
       ∀ T, Pure C R (Coverage guard fill) Q T → T ⊆ S) ↔
    ∃ j, guard j ⊆ Envelope C R (Coverage guard fill) Q ∧
      ∀ F ∈ fill j, ¬ F ⊆ Envelope C R (Coverage guard fill) Q := by
  rw [pure_great_iff_envelope]
  simp only [hq,true_and,Coverage]
  push_neg
  rfl


def FinSupported (C : Cl A) : Prop :=
  ∀ S : Set A, ∀ a ∈ C.run S,
    ∃ T : Finset A, (T : Set A) ⊆ S ∧ a ∈ C.run (T : Set A)

theorem finite_guard_supported (hb : FinSupported C) (S : Set A)
    (F : Finset A) (hF : (F : Set A) ⊆ C.run S) :
    ∃ T : Finset A, (T : Set A) ⊆ S ∧ (F : Set A) ⊆ C.run (T : Set A) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert a F hne ih =>
    have ha : a ∈ C.run S := hF (by simp)
    have hprev : (F : Set A) ⊆ C.run S := by
      intro x hx
      exact hF (by simpa using Or.inr hx : x ∈ (↑(insert a F) : Set A))
    obtain ⟨T,hTS,hTF⟩ := ih hprev
    obtain ⟨U,hUS,hUa⟩ := hb S a ha
    refine ⟨T ∪ U,?_,?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hTS hUS
    · intro x hx
      rw [Finset.coe_insert,Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact C.mono (by exact_mod_cast Finset.subset_union_right) hUa
      · exact C.mono (by exact_mod_cast Finset.subset_union_left) (hTF hx)

theorem finite_old_filler_obstruction
    (Q : L)
    (hb : FinSupported C)
    (hf : ∀ j, (guard j).Finite)
    (hq : R (Envelope C R (Coverage guard fill) Q) ≤ Q)
    (h : ¬ ∃ S, Pure C R (Coverage guard fill) Q S ∧
       ∀ T, Pure C R (Coverage guard fill) Q T → T ⊆ S) :
    ∃ T : Finset A, (T : Set A) ⊆ PurePossible C R (Coverage guard fill) Q ∧
      ¬ ∃ S, Pure C R (Coverage guard fill) Q S ∧ (T : Set A) ⊆ S := by
  classical
  obtain ⟨j,hg,hn⟩ :=
    (missing_filler_iff_pure_failure_under_readout C R guard fill Q hq).mp h
  let P := PurePossible C R (Coverage guard fill) Q
  obtain ⟨T,hTP,hT⟩ := finite_guard_supported C hb P (hf j).toFinset (by
    simpa [P,Envelope] using hg)
  refine ⟨T,hTP,?_⟩
  apply active_unfilled_obstructs_all_extensions C R guard fill Q j (T : Set A)
  · simpa using hT
  · exact hn

end PureGap
end JointNative
