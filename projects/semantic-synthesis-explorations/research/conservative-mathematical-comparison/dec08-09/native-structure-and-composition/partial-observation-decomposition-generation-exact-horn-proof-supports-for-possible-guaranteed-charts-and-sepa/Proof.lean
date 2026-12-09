import Mathlib
namespace PartialChart
open Set
variable {Atom : Type*}
abbrev Rules (A : Type*) := Set (Finset A × A)
inductive Derives (facts : Set Atom) (rules : Rules Atom) : Atom → Prop
  | fact {a} (h : a ∈ facts) : Derives facts rules a
  | step {P : Finset Atom} {a} (h : (P,a) ∈ rules)
      (hp : ∀ p ∈ P, Derives facts rules p) : Derives facts rules a
def Closure (facts : Set Atom) (rules : Rules Atom) : Set Atom :=
  {a | Derives facts rules a}
def Model (facts : Set Atom) (rules : Rules Atom) (M : Set Atom) :=
  facts ⊆ M ∧ ∀ P a, (P,a) ∈ rules → (∀ p ∈ P, p ∈ M) → a ∈ M
def Safe (neg M : Set Atom) := ∀ a ∈ neg, a ∉ M
theorem closure_model (facts : Set Atom) (rules : Rules Atom) :
    Model facts rules (Closure facts rules) := by
  exact ⟨fun _ ha => Derives.fact ha,fun _ _ h hp => Derives.step h hp⟩
theorem closure_least (facts : Set Atom) (rules : Rules Atom) {M : Set Atom}
    (hM : Model facts rules M) : Closure facts rules ⊆ M := by
  intro a ha
  change Derives facts rules a at ha
  induction ha with
  | fact h => exact hM.1 h
  | step h hp ih => exact hM.2 _ _ h ih
theorem possible_iff_closure (facts neg : Set Atom) (rules : Rules Atom) :
    (∃ M, Model facts rules M ∧ Safe neg M) ↔ Safe neg (Closure facts rules) := by
  constructor
  · rintro ⟨M,hm,hs⟩ a ha hd
    exact hs a ha (closure_least facts rules hm hd)
  · intro h
    exact ⟨Closure facts rules,closure_model facts rules,h⟩
theorem model_add_facts (facts add : Set Atom) (rules : Rules Atom) (M : Set Atom) :
    Model (facts ∪ add) rules M ↔ Model facts rules M ∧ add ⊆ M := by
  constructor
  · intro h
    exact ⟨⟨fun x hx => h.1 (Or.inl hx),h.2⟩,fun x hx => h.1 (Or.inr hx)⟩
  · rintro ⟨h,ha⟩
    exact ⟨fun _ hx => hx.elim (fun hx => h.1 hx) (fun hx => ha hx),h.2⟩
theorem model_rule_union (facts : Set Atom) (rules extra : Rules Atom) (M : Set Atom) :
    Model facts (rules ∪ extra) M ↔ Model facts rules M ∧ Model facts extra M := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun P a hp => h.2 P a (Or.inl hp)⟩,
      ⟨h.1,fun P a hp => h.2 P a (Or.inr hp)⟩⟩
  · rintro ⟨h1,h2⟩
    refine ⟨h1.1,?_⟩
    intro P a hp h
    exact hp.elim (fun hp => h1.2 P a hp h) (fun hp => h2.2 P a hp h)
theorem entail_rule_iff (facts neg : Set Atom) (rules : Rules Atom)
    (P : Finset Atom) (a : Atom) :
    (∀ M, Model facts rules M → Safe neg M →
      (∀ p ∈ P, p ∈ M) → a ∈ M) ↔
        ¬ Safe neg (Closure (facts ∪ (↑P : Set Atom)) rules) ∨
          a ∈ Closure (facts ∪ (↑P : Set Atom)) rules := by
  classical
  let C := Closure (facts ∪ (↑P : Set Atom)) rules
  constructor
  · intro h
    by_cases hs : Safe neg C
    · right
      have hm := (model_add_facts facts (↑P : Set Atom) rules C).mp
        (closure_model (facts ∪ (↑P : Set Atom)) rules)
      exact h C hm.1 hs (fun p hp => hm.2 hp)
    · exact Or.inl hs
  · rintro (hbad|hd) M hm hs hP
    · exfalso
      apply hbad
      apply (possible_iff_closure _ _ _).mp
      exact ⟨M,(model_add_facts facts (↑P : Set Atom) rules M).mpr ⟨hm,fun _ hp => hP _ hp⟩,hs⟩
    · apply closure_least _ _ ((model_add_facts facts (↑P : Set Atom) rules M).mpr
        ⟨hm,fun _ hp => hP _ hp⟩) hd
theorem closure_mono_rules (facts : Set Atom) {r s : Rules Atom} (h : r ⊆ s) :
    Closure facts r ⊆ Closure facts s := by
  apply closure_least
  have hm := closure_model facts s
  exact ⟨hm.1,fun P a hp => hm.2 P a (h hp)⟩
theorem inconsistency_monotone (facts neg : Set Atom) {r s : Rules Atom} (h : r ⊆ s) :
    ¬ Safe neg (Closure facts r) → ¬ Safe neg (Closure facts s) := by
  intro hbad hs
  apply hbad
  intro a ha hd
  exact hs a ha (closure_mono_rules facts h hd)
theorem joint_family_model {J : Type*} (facts : Set Atom) (r : J → Rules Atom) (M : Set Atom) :
    Model facts (⋃ j, r j) M ↔ facts ⊆ M ∧ ∀ j, Model facts (r j) M := by
  constructor
  · intro h
    refine ⟨h.1,fun j => ⟨h.1,?_⟩⟩
    intro P a hp
    exact h.2 P a (Set.mem_iUnion.mpr ⟨j,hp⟩)
  · rintro ⟨hf,hm⟩
    refine ⟨hf,?_⟩
    intro P a h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact (hm j).2 P a hj
end PartialChart
