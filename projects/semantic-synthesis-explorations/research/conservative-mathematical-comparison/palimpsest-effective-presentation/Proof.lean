import Mathlib

namespace EffectiveInteraction

universe u
/-- A uniformly computable search through actual finite certificate codes. -/
def Certified (R : Nat → Nat → Prop) : Prop :=
  ∃ e : Nat → Nat → Option Nat, Computable₂ e ∧
    ∀ x y, R x y ↔ ∃ n, e x n = some y

def Saturated (E : Nat → Nat → Prop) (R : Nat → Nat → Prop) : Prop :=
  ∀ x x' y, E x x' → R x y → R x' y

def Extensional (E F : Nat → Nat → Prop) (s : Nat → Nat) : Prop :=
  ∀ x x', E x x' → F (s x) (s x')

def DecidableByCode (E : Nat → Nat → Prop) : Prop :=
  ∃ t : Nat → Nat → Bool, Computable₂ t ∧ ∀ x y, t x y = true ↔ E x y

theorem certificate_search_partrec {R : Nat → Nat → Prop}
    (h : Certified R) :
    ∃ s : Nat →. Nat, Partrec s ∧
      (∀ x y, y ∈ s x → R x y) ∧
      (∀ x, (s x).Dom ↔ ∃ y, R x y) := by
  obtain ⟨e,he,hr⟩ := h
  refine ⟨fun x => Nat.rfindOpt (e x), Partrec.rfindOpt he, ?_, ?_⟩
  · intro x y hy
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hy
    exact (hr x y).mpr ⟨n, by simpa using hn⟩
  · intro x
    rw [Nat.rfindOpt_dom]
    constructor
    · rintro ⟨n,y,hy⟩
      exact ⟨y,(hr x y).mpr ⟨n,by simpa using hy⟩⟩
    · rintro ⟨y,hy⟩
      obtain ⟨n,hn⟩ := (hr x y).mp hy
      exact ⟨n,y,by simp [hn]⟩

theorem total_certificate_selector {R : Nat → Nat → Prop}
    (h : Certified R) (hTotal : ∀ x, ∃ y, R x y) :
    ∃ s : Nat → Nat, Computable s ∧ ∀ x, R x (s x) := by
  obtain ⟨p,hp,hs,hd⟩ := certificate_search_partrec h
  have hdom : ∀ x, (p x).Dom := fun x => (hd x).mpr (hTotal x)
  let s : Nat → Nat := fun x => (p x).get (hdom x)
  have hps : ∀ x, p x = Part.some (s x) := fun x => (Part.some_get (hdom x)).symm
  refine ⟨s, hp.of_eq hps, ?_⟩
  intro x
  apply hs
  rw [hps]
  exact Part.mem_some _

theorem unique_grade_uniform_choice {E F R : Nat → Nat → Prop}
    (hc : Certified R) (hTotal : ∀ x, ∃ y, R x y)
    (hInv : Saturated E R)
    (hUni : ∀ x y z, R x y → R x z → F y z) :
    ∃ s : Nat → Nat, Computable s ∧
      (∀ x, R x (s x)) ∧ Extensional E F s := by
  obtain ⟨s,hs,hr⟩ := total_certificate_selector hc hTotal
  refine ⟨s,hs,hr,?_⟩
  intro x x' he
  exact hUni x' (s x) (s x') (hInv x x' (s x) he (hr x)) (hr x')

theorem computable_search_least (t : Nat → Nat → Bool) (ht : Computable₂ t)
    (hTotal : ∀ x, ∃ y, t x y = true) :
    ∃ s : Nat → Nat, Computable s ∧
      ∀ x, t x (s x) = true ∧ ∀ m, m < s x → t x m = false := by
  let p : Nat →. Nat := fun x => Nat.rfind (fun n => Part.some (t x n))
  have hp : Partrec p := Partrec.rfind (show Partrec₂ (fun x n => Part.some (t x n)) from ht)
  have hdom : ∀ x, (p x).Dom := by
    intro x
    obtain ⟨n,hn⟩ := hTotal x
    change (Nat.rfind (fun n => Part.some (t x n))).Dom
    apply Nat.rfind_dom.mpr
    refine ⟨n, by simp [hn], ?_⟩
    intro m _
    simp
  let s : Nat → Nat := fun x => (p x).get (hdom x)
  have hps : ∀ x, p x = Part.some (s x) := fun x => (Part.some_get (hdom x)).symm
  refine ⟨s,hp.of_eq hps,?_⟩
  intro x
  have hm : s x ∈ p x := by rw [hps]; exact Part.mem_some _
  change s x ∈ Nat.rfind (fun n => Part.some (t x n)) at hm
  constructor
  · have he := Nat.rfind_spec hm
    exact (Part.mem_some_iff.mp he).symm
  · intro m hlt
    have he := Nat.rfind_min hm hlt
    exact (Part.mem_some_iff.mp he).symm

theorem canonical_name_of_decidable {E : Nat → Nat → Prop}
    (he : Equivalence E) (hd : DecidableByCode E) :
    ∃ s : Nat → Nat, Computable s ∧ (∀ x, E x (s x)) ∧
      Extensional E Eq s := by
  obtain ⟨t,ht,htE⟩ := hd
  obtain ⟨s,hs,hmin⟩ := computable_search_least t ht
    (fun x => ⟨x,(htE x x).mpr (he.refl x)⟩)
  have hrep : ∀ x, E x (s x) := fun x => (htE x _).mp (hmin x).1
  refine ⟨s,hs,hrep,?_⟩
  intro x y hxy
  rcases lt_trichotomy (s x) (s y) with hlt | hEq | hgt
  · have ht' := (htE y (s x)).mpr (he.trans (he.symm hxy) (hrep x))
    rw [(hmin y).2 (s x) hlt] at ht'
    contradiction
  · exact hEq
  · have ht' := (htE x (s y)).mpr (he.trans hxy (hrep y))
    rw [(hmin x).2 (s y) hgt] at ht'
    contradiction

theorem decidable_of_extensional_name {E : Nat → Nat → Prop}
    (he : Equivalence E) (s : Nat → Nat) (hs : Computable s)
    (hrep : ∀ x, E x (s x)) (hExt : Extensional E Eq s) :
    DecidableByCode E := by
  let t : Nat → Nat → Bool := fun x y => decide (s x = s y)
  have hb : Computable (fun p : Nat × Nat => decide (p.1 = p.2)) := by
    obtain ⟨d,hd⟩ := (Primrec.eq : PrimrecRel (Eq : Nat → Nat → Prop))
    exact hd.to_comp.of_eq (fun p => by
      by_cases h : p.1 = p.2 <;> simp [h])
  have ht : Computable₂ t := by
    change Computable (fun p : Nat × Nat => decide (s p.1 = s p.2))
    exact hb.comp ((hs.comp Computable.fst).pair (hs.comp Computable.snd))
  refine ⟨t,ht,?_⟩
  intro x y
  change decide (s x = s y) = true ↔ E x y
  rw [decide_eq_true_eq]
  constructor
  · intro h
    exact he.trans (hrep x) (he.symm (h ▸ hrep y))
  · exact hExt x y

theorem universal_extensional_choice_iff_decidable
    {E : Nat → Nat → Prop} (he : Equivalence E) (hc : Certified E) :
    (∀ R : Nat → Nat → Prop, Certified R → (∀ x, ∃ y, R x y) →
      Saturated E R →
      ∃ s : Nat → Nat, Computable s ∧ (∀ x, R x (s x)) ∧ Extensional E Eq s) ↔
    DecidableByCode E := by
  constructor
  · intro h
    have hi : Saturated E E := fun x x' y hxx' hxy =>
      he.trans (he.symm hxx') hxy
    obtain ⟨s,hs,hr,hExt⟩ := h E hc (fun x => ⟨x,he.refl x⟩) hi
    exact decidable_of_extensional_name he s hs hr hExt
  · intro hd R hR hTot hInv
    obtain ⟨c,hc',hrc,hExt⟩ := canonical_name_of_decidable he hd
    obtain ⟨s,hs,hr⟩ := total_certificate_selector hR hTot
    refine ⟨fun x => s (c x), hs.comp hc', ?_, ?_⟩
    · intro x
      exact hInv (c x) x (s (c x)) (he.symm (hrc x)) (hr (c x))
    · intro x y hxy
      have h := hExt x y hxy
      exact congrArg s h

theorem effective_relative_inverse_of_matching_certificates
    {E F : Nat → Nat → Prop} (_he : Equivalence E) (hf : Equivalence F)
    (f : Nat → Nat) (_hExt : Extensional E F f)
    (hInj : ∀ x y, F (f x) (f y) → E x y)
    (hSurj : ∀ y, ∃ x, F (f x) y)
    (hMatch : Certified (fun y x => F (f x) y)) :
    ∃ g : Nat → Nat, Computable g ∧ Extensional F E g ∧
      (∀ x, E (g (f x)) x) ∧ (∀ y, F (f (g y)) y) := by
  have hSat : Saturated F (fun y x => F (f x) y) :=
    fun x y z hxy hx => hf.trans hx hxy
  have hUni : ∀ y x z, F (f x) y → F (f z) y → E x z :=
    fun y x z hx hz => hInj x z (hf.trans hx (hf.symm hz))
  obtain ⟨g,hg,hr,hExt'⟩ := unique_grade_uniform_choice hMatch hSurj hSat hUni
  refine ⟨g,hg,hExt',?_,hr⟩
  intro x
  exact hInj _ _ (hr (f x))

theorem computable_equality_test {A : Type} [Primcodable A] [DecidableEq A] :
    Computable (fun p : A × A => decide (p.1 = p.2)) := by
  obtain ⟨d,hd⟩ := (Primrec.eq : PrimrecRel (Eq : A → A → Prop))
  exact hd.to_comp.of_eq (fun p => by
    by_cases h : p.1 = p.2 <;> simp [h])

theorem certified_matching_preimage {F : Nat → Nat → Prop}
    (hF : Certified F) (f : Nat → Nat) (hf : Computable f) :
    Certified (fun y x => F (f x) y) := by
  obtain ⟨e,he,hRel⟩ := hF
  let enum' : Nat → Nat → Option Nat := fun y n =>
    if e (f (Nat.unpair n).1) (Nat.unpair n).2 = some y
      then some (Nat.unpair n).1 else none
  let x : Nat × Nat → Nat := fun p => (Nat.unpair p.2).1
  let k : Nat × Nat → Nat := fun p => (Nat.unpair p.2).2
  have hun : Computable (fun p : Nat × Nat => Nat.unpair p.2) :=
    Primrec.unpair.to_comp.comp Computable.snd
  have hx : Computable x := Computable.fst.comp hun
  have hk : Computable k := Computable.snd.comp hun
  have hleft : Computable (fun p : Nat × Nat => e (f (x p)) (k p)) :=
    he.comp (hf.comp hx) hk
  have hright : Computable (fun p : Nat × Nat => some p.1) :=
    Computable.option_some.comp Computable.fst
  have htest : Computable (fun p : Nat × Nat => decide (e (f (x p)) (k p) = some p.1)) :=
    computable_equality_test.comp (hleft.pair hright)
  have hSome : Computable (fun p : Nat × Nat => some (x p)) :=
    Computable.option_some.comp hx
  have hEnum : Computable₂ enum' := by
    change Computable (fun p : Nat × Nat => enum' p.1 p.2)
    apply (Computable.cond htest hSome (Computable.const (none : Option Nat))).of_eq
    intro p
    unfold enum' x k
    by_cases h : e (f (Nat.unpair p.2).1) (Nat.unpair p.2).2 = some p.1 <;> simp [h]
  refine ⟨enum',hEnum,?_⟩
  intro y x'
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (hRel (f x') y).mp h
    refine ⟨Nat.pair x' n,?_⟩
    simp [enum',Nat.unpair_pair,hn]
  · rintro ⟨n,hn⟩
    unfold enum' at hn
    split at hn
    · rename_i ht
      have heq : (Nat.unpair n).1 = x' := by simpa using hn
      exact (hRel (f x') y).mpr ⟨(Nat.unpair n).2, by simpa [heq] using ht⟩
    · contradiction

theorem effective_inverse_from_computable_forward
    {E F : Nat → Nat → Prop} (he : Equivalence E) (hf : Equivalence F)
    (f : Nat → Nat) (hcomp : Computable f) (hF : Certified F)
    (hExt : Extensional E F f)
    (hInj : ∀ x y, F (f x) (f y) → E x y)
    (hSurj : ∀ y, ∃ x, F (f x) y) :
    ∃ g : Nat → Nat, Computable g ∧ Extensional F E g ∧
      (∀ x, E (g (f x)) x) ∧ (∀ y, F (f (g y)) y) := by
  exact effective_relative_inverse_of_matching_certificates he hf f hExt hInj hSurj
    (certified_matching_preimage hF f hcomp)

/-- Finitary inference closure: local rules may include actual proof/trace
    certificates in the record type. -/
def Step {P : Type u} (R : List P → P → Prop) (S : Set P) : Set P :=
  {p | ∃ ps : List P, R ps p ∧ ∀ q ∈ ps, q ∈ S}

def Stage {P : Type u} (R : List P → P → Prop) : Nat → Set P
  | 0 => ∅
  | n+1 => Step R (Stage R n)

def Generated {P : Type u} (R : List P → P → Prop) : Set P :=
  {p | ∃ n, p ∈ Stage R n}

theorem step_mono {P : Type u} (R : List P → P → Prop) :
    Monotone (Step R) := by
  intro A B h p hp
  obtain ⟨ps,hr,hps⟩ := hp
  exact ⟨ps,hr,fun q hq => h (hps q hq)⟩

theorem stage_succ_mono {P : Type u} (R : List P → P → Prop) (n : Nat) :
    Stage R n ⊆ Stage R (n+1) := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih => exact step_mono R ih

theorem stage_monotone {P : Type u} (R : List P → P → Prop) :
    Monotone (Stage R) := by
  exact monotone_nat_of_le_succ (stage_succ_mono R)

theorem finite_premises_one_stage {P : Type u} (R : List P → P → Prop)
    (ps : List P) (h : ∀ q ∈ ps, q ∈ Generated R) :
    ∃ n, ∀ q ∈ ps, q ∈ Stage R n := by
  induction ps with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨m,hm⟩ := h a (by simp)
    obtain ⟨n,hn⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨max m n,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with hqa | hqas
    · rw [hqa]
      exact stage_monotone R (le_max_left _ _) hm
    · exact stage_monotone R (le_max_right _ _) (hn q hqas)

theorem generated_closed {P : Type u} (R : List P → P → Prop) :
    Step R (Generated R) ⊆ Generated R := by
  intro p hp
  obtain ⟨ps,hr,hps⟩ := hp
  obtain ⟨n,hn⟩ := finite_premises_one_stage R ps hps
  exact ⟨n+1, ⟨ps,hr,hn⟩⟩

theorem generated_fixed {P : Type u} (R : List P → P → Prop) :
    Step R (Generated R) = Generated R := by
  apply Set.Subset.antisymm (generated_closed R)
  intro p hp
  obtain ⟨n,hn⟩ := hp
  cases n with
  | zero => simp [Stage] at hn
  | succ n =>
    have hsub : Stage R n ⊆ Generated R := fun q hq => ⟨n,hq⟩
    exact step_mono R hsub hn

theorem generated_least {P : Type u} (R : List P → P → Prop) (S : Set P)
    (h : Step R S ⊆ S) :
    Generated R ⊆ S := by
  have hi : ∀ n, Stage R n ⊆ S := by
    intro n
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih => exact Set.Subset.trans (step_mono R ih) h
  rintro p ⟨n,hn⟩
  exact hi n hn

theorem forward_stage_transport {P Q : Type u}
    (R : List P → P → Prop) (T : List Q → Q → Prop) (f : P → Q)
    (h : ∀ ps p, R ps p → T (ps.map f) (f p)) :
    ∀ n p, p ∈ Stage R n → f p ∈ Stage T n := by
  intro n
  induction n with
  | zero => intro p hp; simp [Stage] at hp
  | succ n ih =>
    intro p hp
    obtain ⟨ps,hr,hm⟩ := hp
    refine ⟨ps.map f,h ps p hr,?_⟩
    intro q hq
    obtain ⟨a,ha,hf⟩ := List.mem_map.mp hq
    rw [← hf]
    exact ih a (hm a ha)

theorem backward_stage_transport {P Q : Type u}
    (R : List P → P → Prop) (T : List Q → Q → Prop) (f : P → Q)
    (h : ∀ qs p, T qs (f p) → ∃ ps, R ps p ∧ qs = ps.map f) :
    ∀ n p, f p ∈ Stage T n → p ∈ Stage R n := by
  intro n
  induction n with
  | zero => intro p hp; simp [Stage] at hp
  | succ n ih =>
    intro p hp
    obtain ⟨qs,ht,hqs⟩ := hp
    obtain ⟨ps,hr,he⟩ := h qs p ht
    refine ⟨ps,hr,?_⟩
    intro a ha
    apply ih
    apply hqs
    rw [he]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem generated_transport_iff {P Q : Type u}
    (R : List P → P → Prop) (T : List Q → Q → Prop) (f : P → Q)
    (hF : ∀ ps p, R ps p → T (ps.map f) (f p))
    (hB : ∀ qs p, T qs (f p) → ∃ ps, R ps p ∧ qs = ps.map f)
    (p : P) :
    p ∈ Generated R ↔ f p ∈ Generated T := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,forward_stage_transport R T f hF n p h⟩
  · rintro ⟨n,h⟩
    exact ⟨n,backward_stage_transport R T f hB n p h⟩

theorem stage_rule_mono {P : Type u} (R T : List P → P → Prop)
    (h : ∀ ps p, R ps p → T ps p) (n : Nat) :
    Stage R n ⊆ Stage T n := by
  induction n with
  | zero => exact Set.Subset.refl _
  | succ n ih =>
    intro p hp
    obtain ⟨ps,hr,hm⟩ := hp
    exact ⟨ps,h ps p hr,fun q hq => ih (hm q hq)⟩

def WithPremises {P : Type u} (R : List P → P → Prop) (A : Set P) :
    List P → P → Prop := fun ps p => R ps p ∨ (ps = [] ∧ p ∈ A)

theorem generated_cut {P : Type u} (R : List P → P → Prop) (A : Set P)
    (hA : A ⊆ Generated R) :
    Generated (WithPremises R A) ⊆ Generated R := by
  apply generated_least
  intro p hp
  obtain ⟨ps,hR,hm⟩ := hp
  rcases hR with h | ⟨_,ha⟩
  · exact generated_closed R ⟨ps,h,hm⟩
  · exact hA ha

/-- Source rules may be realized by finite target derivations, not just one
    target rule.  The actual translated premises are discharged by cut. -/
theorem macro_transport_generated {P Q : Type u}
    (R : List P → P → Prop) (T : List Q → Q → Prop) (f : P → Q)
    (h : ∀ ps p, R ps p →
      f p ∈ Generated (WithPremises T {q | q ∈ ps.map f})) :
    ∀ p, p ∈ Generated R → f p ∈ Generated T := by
  have hstage : ∀ n p, p ∈ Stage R n → f p ∈ Generated T := by
    intro n
    induction n with
    | zero => intro p hp; simp [Stage] at hp
    | succ n ih =>
      intro p hp
      obtain ⟨ps,hr,hm⟩ := hp
      have hA : {q | q ∈ ps.map f} ⊆ Generated T := by
        intro q hq
        obtain ⟨a,ha,hfa⟩ := List.mem_map.mp hq
        rw [← hfa]
        exact ih a (hm a ha)
      exact generated_cut T _ hA (h ps p hr)
  rintro p ⟨n,hn⟩
  exact hstage n p hn

universe w
def Activated {I : Type w} {P : Type u}
    (R : List I → List P → P → Prop) (X : Set I) :
    List P → P → Prop :=
  fun ps p => ∃ xs, R xs ps p ∧ ∀ x ∈ xs, x ∈ X

def ListSupport {I : Type w} (xs : List I) : Set I := {x | x ∈ xs}

theorem activated_stage_mono {I : Type w} {P : Type u}
    (R : List I → List P → P → Prop) (n : Nat) :
    Monotone fun X : Set I => Stage (Activated R X) n := by
  intro A B h
  apply stage_rule_mono
  rintro ps p ⟨xs,hr,hm⟩
  exact ⟨xs,hr,fun x hx => h (hm x hx)⟩

theorem finite_support_union {I : Type w} {P : Type u}
    (S : Set I → Set P) (hm : Monotone S) (X : Set I)
    (ps : List P)
    (h : ∀ p ∈ ps, ∃ xs : List I, ListSupport xs ⊆ X ∧ p ∈ S (ListSupport xs)) :
    ∃ ys : List I, ListSupport ys ⊆ X ∧ ∀ p ∈ ps, p ∈ S (ListSupport ys) := by
  induction ps with
  | nil => exact ⟨[],by simp [ListSupport],by simp⟩
  | cons a as ih =>
    obtain ⟨xs,hxs,ha⟩ := h a (by simp)
    obtain ⟨ys,hys,hy⟩ := ih (fun p hp => h p (by simp [hp]))
    have hx' : ListSupport xs ⊆ ListSupport (xs ++ ys) := by
      intro x hx
      exact List.mem_append.mpr (Or.inl hx)
    have hy' : ListSupport ys ⊆ ListSupport (xs ++ ys) := by
      intro x hx
      exact List.mem_append.mpr (Or.inr hx)
    refine ⟨xs ++ ys, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hxs h1
      · exact hys h2
    · intro p hp
      rcases List.mem_cons.mp hp with h1 | h2
      · rw [h1]
        exact hm hx' ha
      · exact hm hy' (hy p h2)

theorem finite_input_support_stage {I : Type w} {P : Type u}
    (R : List I → List P → P → Prop) (X : Set I) :
    ∀ n p, p ∈ Stage (Activated R X) n →
      ∃ xs : List I, ListSupport xs ⊆ X ∧ p ∈ Stage (Activated R (ListSupport xs)) n := by
  intro n
  induction n with
  | zero => intro p hp; simp [Stage] at hp
  | succ n ih =>
    intro p hp
    obtain ⟨ps,⟨xs,hr,hxs⟩,hm⟩ := hp
    obtain ⟨ys,hys,hy⟩ := finite_support_union
      (fun Y => Stage (Activated R Y) n) (activated_stage_mono R n) X ps
      (fun q hq => ih q (hm q hq))
    have hsub : ListSupport ys ⊆ ListSupport (xs ++ ys) := by
      intro x hx
      exact List.mem_append.mpr (Or.inr hx)
    refine ⟨xs ++ ys, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hxs x h1
      · exact hys h2
    · refine ⟨ps, ⟨xs,hr,?_⟩,?_⟩
      · intro x hx
        exact List.mem_append.mpr (Or.inl hx)
      · intro q hq
        exact activated_stage_mono R n hsub (hy q hq)

theorem generated_finite_input_support_iff {I : Type w} {P : Type u}
    (R : List I → List P → P → Prop) (X : Set I) (p : P) :
    p ∈ Generated (Activated R X) ↔
      ∃ xs : List I, ListSupport xs ⊆ X ∧ p ∈ Generated (Activated R (ListSupport xs)) := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨xs,hxs,hp⟩ := finite_input_support_stage R X n p hn
    exact ⟨xs,hxs,⟨n,hp⟩⟩
  · rintro ⟨xs,hxs,n,hn⟩
    exact ⟨n,activated_stage_mono R n hxs hn⟩

end EffectiveInteraction
