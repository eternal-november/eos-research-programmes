import Mathlib
open Set
namespace NativeAmalgam

universe u v w z
section GroundTerms
variable {X : Type u} {O : Type v} {P : Type w} (ar : O → ℕ) (pr : P → ℕ)

inductive Term (X : Type u) (O : Type v) (ar : O → ℕ) where
  | named : X → Term X O ar
  | op (o : O) : (Fin (ar o) → Term X O ar) → Term X O ar

def Term.eval {B : Type*} (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (val : X → B) : Term X O ar → B
  | .named x => val x
  | .op o t => ops o (fun i => Term.eval ops val (t i))

inductive Atom (X : Type u) (O : Type v) (P : Type w) (ar : O → ℕ) (pr : P → ℕ) where
  | eq : Term X O ar → Term X O ar → Atom X O P ar pr
  | rel (r : P) : (Fin (pr r) → Term X O ar) → Atom X O P ar pr

structure Rule (A : Type*) where
  premise : List A
  concl : A

def Truth {B : Type*} (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (rels : ∀ r : P, (Fin (pr r) → B) → Prop) (val : X → B) :
    Atom X O P ar pr → Prop
  | .eq s t => Term.eval ar ops val s = Term.eval ar ops val t
  | .rel r t => rels r (fun i => Term.eval ar ops val (t i))

inductive Derive (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) : Atom X O P ar pr → Prop
  | fact {a} : a ∈ D → Derive D H a
  | refl (t) : Derive D H (.eq t t)
  | symm {s t} : Derive D H (.eq s t) → Derive D H (.eq t s)
  | trans {s t u} : Derive D H (.eq s t) → Derive D H (.eq t u) → Derive D H (.eq s u)
  | opCong (o : O) {s t : Fin (ar o) → Term X O ar} :
      (∀ i, Derive D H (.eq (s i) (t i))) → Derive D H (.eq (.op o s) (.op o t))
  | relSubst (r : P) {s t : Fin (pr r) → Term X O ar} :
      Derive D H (.rel r s) → (∀ i, Derive D H (.eq (s i) (t i))) →
        Derive D H (.rel r t)
  | horn (r : Rule (Atom X O P ar pr)) : r ∈ H →
      (∀ p ∈ r.premise, Derive D H p) → Derive D H r.concl

theorem derive_sound {B : Type*} (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (rels : ∀ r : P, (Fin (pr r) → B) → Prop) (val : X → B)
    (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr)))
    (hD : ∀ a ∈ D, Truth ar pr ops rels val a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr ops rels val p) →
      Truth ar pr ops rels val r.concl) :
    ∀ a, Derive ar pr D H a → Truth ar pr ops rels val a := by
  intro a h
  induction h with
  | fact hf => exact hD _ hf
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | opCong o _ ih =>
    change ops o _ = ops o _
    congr 1
    funext i
    exact ih i
  | relSubst r _ _ ihr ihe =>
    change rels r _ at ihr ⊢
    convert ihr using 1
    funext i
    exact (ihe i).symm
  | horn r hr _ ih => exact hH r hr ih

theorem derive_mono {D D' : Set (Atom X O P ar pr)}
    {H H' : Set (Rule (Atom X O P ar pr))}
    (hD : D ⊆ D') (hH : H ⊆ H') :
    ∀ a, Derive ar pr D H a → Derive ar pr D' H' a := by
  intro a h
  induction h with
  | fact hf => exact Derive.fact (hD hf)
  | refl t => exact Derive.refl t
  | symm _ ih => exact Derive.symm ih
  | trans _ _ ih₁ ih₂ => exact Derive.trans ih₁ ih₂
  | opCong o _ ih => exact Derive.opCong o ih
  | relSubst r _ _ ihr ihe => exact Derive.relSubst r ihr ihe
  | horn r hr _ ih => exact Derive.horn r (hH hr) ih

def DerivedEq (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr))) :
    Setoid (Term X O ar) where
  r s t := Derive ar pr D H (.eq s t)
  iseqv := ⟨Derive.refl,Derive.symm,Derive.trans⟩

abbrev Glue (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr))) :=
  Quotient (DerivedEq ar pr D H)

def qterm (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr)))
    (t : Term X O ar) : Glue ar pr D H :=
  Quotient.mk _ t

theorem qterm_eq_iff (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr)))
    (s t : Term X O ar) : qterm ar pr D H s = qterm ar pr D H t ↔ Derive ar pr D H (.eq s t) :=
  Quotient.eq

noncomputable def glueOps (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) (o : O)
    (q : Fin (ar o) → Glue ar pr D H) : Glue ar pr D H :=
  qterm ar pr D H (.op o (fun i => Quotient.out (q i)))

theorem glueOps_mk (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) (o : O)
    (t : Fin (ar o) → Term X O ar) :
    glueOps ar pr D H o (fun i => qterm ar pr D H (t i)) =
      qterm ar pr D H (.op o t) := by
  apply (qterm_eq_iff ar pr D H _ _).mpr
  apply Derive.opCong o
  intro i
  apply (qterm_eq_iff ar pr D H _ _).mp
  exact Quotient.out_eq _

noncomputable def glueRels (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) (r : P)
    (q : Fin (pr r) → Glue ar pr D H) : Prop :=
  Derive ar pr D H (.rel r (fun i => Quotient.out (q i)))

theorem glueRels_mk (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) (r : P)
    (t : Fin (pr r) → Term X O ar) :
    glueRels ar pr D H r (fun i => qterm ar pr D H (t i)) ↔
      Derive ar pr D H (.rel r t) := by
  have he : ∀ i, Derive ar pr D H (.eq (Quotient.out (qterm ar pr D H (t i))) (t i)) :=
    fun i => (qterm_eq_iff ar pr D H _ _).mp (Quotient.out_eq _)
  constructor
  · intro h
    exact Derive.relSubst r h he
  · intro h
    exact Derive.relSubst r h (fun i => Derive.symm (he i))

theorem glue_evaluation (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) (t : Term X O ar) :
    Term.eval ar (glueOps ar pr D H) (fun x => qterm ar pr D H (.named x)) t =
      qterm ar pr D H t := by
  induction t with
  | named x => rfl
  | op o ts ih =>
    change glueOps ar pr D H o (fun i => Term.eval ar _ _ (ts i)) = _
    simp_rw [ih]
    exact glueOps_mk ar pr D H o ts

theorem glue_truth_exact (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) (a : Atom X O P ar pr) :
    Truth ar pr (glueOps ar pr D H) (glueRels ar pr D H)
      (fun x => qterm ar pr D H (.named x)) a ↔ Derive ar pr D H a := by
  cases a with
  | eq s t =>
    change Term.eval ar _ _ s = Term.eval ar _ _ t ↔ _
    rw [glue_evaluation,glue_evaluation,qterm_eq_iff]
  | rel r t =>
    change glueRels ar pr D H r (fun i => Term.eval ar _ _ (t i)) ↔ _
    simp_rw [glue_evaluation]
    exact glueRels_mk ar pr D H r t

theorem actual_glue_ground_model (D : Set (Atom X O P ar pr))
    (H : Set (Rule (Atom X O P ar pr))) :
    (∀ a ∈ D, Truth ar pr (glueOps ar pr D H) (glueRels ar pr D H)
      (fun x => qterm ar pr D H (.named x)) a) ∧
    (∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr (glueOps ar pr D H) (glueRels ar pr D H)
      (fun x => qterm ar pr D H (.named x)) p) →
      Truth ar pr (glueOps ar pr D H) (glueRels ar pr D H)
        (fun x => qterm ar pr D H (.named x)) r.concl) := by
  refine ⟨?_,?_⟩
  · intro a ha
    exact (glue_truth_exact ar pr D H a).mpr (Derive.fact ha)
  · intro r hr hp
    exact (glue_truth_exact ar pr D H r.concl).mpr
      (Derive.horn r hr (fun a ha => (glue_truth_exact ar pr D H a).mp (hp a ha)))

end GroundTerms
end NativeAmalgam



namespace NativeAmalgam
section GroundModelMaps
variable {X : Type u} {O : Type v} {P : Type w} (ar : O → ℕ) (pr : P → ℕ)
variable {B A : Type*}
variable (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr)))

def EvalGlue (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (rels : ∀ r : P, (Fin (pr r) → B) → Prop) (val : X → B)
    (hD : ∀ a ∈ D, Truth ar pr ops rels val a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr ops rels val p) →
      Truth ar pr ops rels val r.concl) :
    Glue ar pr D H → B :=
  Quotient.lift (Term.eval ar ops val)
    (fun s t h => derive_sound ar pr ops rels val D H hD hH (.eq s t) h)

theorem eval_glue_mk (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (rels : ∀ r : P, (Fin (pr r) → B) → Prop) (val : X → B)
    (hD : ∀ a ∈ D, Truth ar pr ops rels val a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr ops rels val p) →
      Truth ar pr ops rels val r.concl) (t : Term X O ar) :
    EvalGlue ar pr D H ops rels val hD hH (qterm ar pr D H t) =
      Term.eval ar ops val t := rfl

theorem eval_glue_ops (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (rels : ∀ r : P, (Fin (pr r) → B) → Prop) (val : X → B)
    (hD : ∀ a ∈ D, Truth ar pr ops rels val a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr ops rels val p) →
      Truth ar pr ops rels val r.concl) (o : O) (q : Fin (ar o) → Glue ar pr D H) :
    EvalGlue ar pr D H ops rels val hD hH (glueOps ar pr D H o q) =
      ops o (fun i => EvalGlue ar pr D H ops rels val hD hH (q i)) := by
  rw [glueOps,eval_glue_mk]
  change ops o _ = ops o _
  congr 1
  funext i
  rw [← eval_glue_mk ar pr D H ops rels val hD hH]
  congr 1
  exact Quotient.out_eq _

theorem eval_glue_rel (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (rels : ∀ r : P, (Fin (pr r) → B) → Prop) (val : X → B)
    (hD : ∀ a ∈ D, Truth ar pr ops rels val a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr ops rels val p) →
      Truth ar pr ops rels val r.concl) (r : P) (q : Fin (pr r) → Glue ar pr D H)
    (hr : glueRels ar pr D H r q) :
    rels r (fun i => EvalGlue ar pr D H ops rels val hD hH (q i)) := by
  have h := derive_sound ar pr ops rels val D H hD hH _ hr
  change rels r (fun i => Term.eval ar ops val (Quotient.out (q i))) at h
  convert h using 1
  funext i
  rw [← eval_glue_mk ar pr D H ops rels val hD hH]
  congr 1
  exact (Quotient.out_eq _).symm

theorem actual_names_no_false_identification
    (ops : ∀ o : O, (Fin (ar o) → A) → A)
    (rels : ∀ r : P, (Fin (pr r) → A) → Prop) (val : X → A)
    (hD : ∀ a ∈ D, Truth ar pr ops rels val a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr ops rels val p) →
      Truth ar pr ops rels val r.concl) (hinj : Function.Injective val) :
    Function.Injective (fun x : X => qterm ar pr D H (.named x)) := by
  intro x y he
  apply hinj
  exact derive_sound ar pr ops rels val D H hD hH _
    ((qterm_eq_iff ar pr D H (.named x) (.named y)).mp he)

theorem glue_map_unique (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (val : X → B) (f g : Glue ar pr D H → B)
    (hf : ∀ x, f (qterm ar pr D H (.named x)) = val x)
    (hg : ∀ x, g (qterm ar pr D H (.named x)) = val x)
    (hfop : ∀ o q, f (glueOps ar pr D H o q) = ops o (fun i => f (q i)))
    (hgop : ∀ o q, g (glueOps ar pr D H o q) = ops o (fun i => g (q i))) :
    f = g := by
  funext q
  refine Quotient.inductionOn q ?_
  intro t
  induction t with
  | named x => exact (hf x).trans (hg x).symm
  | op o t ih =>
    change f (qterm ar pr D H (.op o t)) = g (qterm ar pr D H (.op o t))
    rw [← glueOps_mk,hfop,hgop]
    congr 1
    funext i
    exact ih i

theorem universal_actual_glue_map (ops : ∀ o : O, (Fin (ar o) → B) → B)
    (rels : ∀ r : P, (Fin (pr r) → B) → Prop) (val : X → B)
    (hD : ∀ a ∈ D, Truth ar pr ops rels val a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr ops rels val p) →
      Truth ar pr ops rels val r.concl) :
    ∃! f : Glue ar pr D H → B,
      (∀ x, f (qterm ar pr D H (.named x)) = val x) ∧
      (∀ o q, f (glueOps ar pr D H o q) = ops o (fun i => f (q i))) ∧
      (∀ r q, glueRels ar pr D H r q → rels r (fun i => f (q i))) := by
  refine ⟨EvalGlue ar pr D H ops rels val hD hH,
    ⟨fun x => rfl,eval_glue_ops ar pr D H ops rels val hD hH,
      eval_glue_rel ar pr D H ops rels val hD hH⟩,?_⟩
  intro f hf
  exact glue_map_unique ar pr D H ops val f _
    hf.1 (fun _ => rfl) hf.2.1 (eval_glue_ops ar pr D H ops rels val hD hH)

variable (opsA : ∀ o : O, (Fin (ar o) → A) → A)
variable (relsA : ∀ r : P, (Fin (pr r) → A) → Prop)
variable (valA : X → A) (rep : A → Term X O ar)

def NameBasis : Prop :=
  ∀ x, Derive ar pr D H (.eq (.named x) (rep (valA x)))

def OpBasis : Prop :=
  ∀ o (a : Fin (ar o) → A), Derive ar pr D H
      (.eq (.op o (fun i => rep (a i))) (rep (opsA o a)))

def RelBasis : Prop :=
  ∀ r (a : Fin (pr r) → A), relsA r a →
    Derive ar pr D H (.rel r (fun i => rep (a i)))

theorem native_normalization (hn : NameBasis ar pr D H valA rep)
    (ho : OpBasis ar pr D H opsA rep) (t : Term X O ar) :
    Derive ar pr D H (.eq t (rep (Term.eval ar opsA valA t))) := by
  induction t with
  | named x => exact hn x
  | op o ts ih =>
    change Derive ar pr D H (.eq (.op o ts)
      (rep (opsA o (fun i => Term.eval ar opsA valA (ts i)))))
    apply Derive.trans (Derive.opCong o ih)
    exact ho o (fun i => Term.eval ar opsA valA (ts i))

theorem operation_table_basis_exact
    (hD : ∀ a ∈ D, Truth ar pr opsA relsA valA a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr opsA relsA valA p) →
      Truth ar pr opsA relsA valA r.concl)
    (hn : NameBasis ar pr D H valA rep) (ho : OpBasis ar pr D H opsA rep)
    (hr : RelBasis ar pr D H relsA rep) (a : Atom X O P ar pr) :
    Derive ar pr D H a ↔ Truth ar pr opsA relsA valA a := by
  constructor
  · exact derive_sound ar pr opsA relsA valA D H hD hH a
  · intro h
    cases a with
    | eq s t =>
      have hs := native_normalization ar pr D H opsA valA rep hn ho s
      have ht := native_normalization ar pr D H opsA valA rep hn ho t
      change Term.eval ar opsA valA s = Term.eval ar opsA valA t at h
      rw [h] at hs
      exact Derive.trans hs (Derive.symm ht)
    | rel r ts =>
      have hRel := hr r (fun i => Term.eval ar opsA valA (ts i)) h
      exact Derive.relSubst r hRel
        (fun i => Derive.symm (native_normalization ar pr D H opsA valA rep hn ho (ts i)))

theorem actual_eval_glue_bijective
    (hD : ∀ a ∈ D, Truth ar pr opsA relsA valA a)
    (hH : ∀ r ∈ H, (∀ p ∈ r.premise, Truth ar pr opsA relsA valA p) →
      Truth ar pr opsA relsA valA r.concl)
    (hrep : ∀ a, Term.eval ar opsA valA (rep a) = a)
    (hn : NameBasis ar pr D H valA rep) (ho : OpBasis ar pr D H opsA rep) :
    Function.Bijective (EvalGlue ar pr D H opsA relsA valA hD hH) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro s t he
    apply (qterm_eq_iff ar pr D H s t).mpr
    have hs := native_normalization ar pr D H opsA valA rep hn ho s
    have ht := native_normalization ar pr D H opsA valA rep hn ho t
    change Term.eval ar opsA valA s = Term.eval ar opsA valA t at he
    rw [he] at hs
    exact Derive.trans hs (Derive.symm ht)
  · intro a
    exact ⟨qterm ar pr D H (rep a),hrep a⟩

theorem table_basis_necessary (hrep : ∀ a, Term.eval ar opsA valA (rep a) = a)
    (hexact : ∀ a, Truth ar pr opsA relsA valA a → Derive ar pr D H a) :
    NameBasis ar pr D H valA rep ∧ OpBasis ar pr D H opsA rep ∧
      RelBasis ar pr D H relsA rep := by
  refine ⟨?_,?_,?_⟩
  · intro x
    apply hexact
    change valA x = Term.eval ar opsA valA (rep (valA x))
    rw [hrep]
  · intro o a
    apply hexact
    change opsA o (fun i => Term.eval ar opsA valA (rep (a i))) =
      Term.eval ar opsA valA (rep (opsA o a))
    simp_rw [hrep]
  · intro r a h
    apply hexact
    change relsA r (fun i => Term.eval ar opsA valA (rep (a i)))
    simp_rw [hrep]
    exact h

end GroundModelMaps
end NativeAmalgam



namespace NativeAmalgam
section RelativeMap
variable {X : Type u} {O : Type v} {P : Type w} (ar : O → ℕ) (pr : P → ℕ)
variable {A B : Type*} (opA : ∀ o : O, (Fin (ar o) → A) → A)
    (relA : ∀ r : P, (Fin (pr r) → A) → Prop) (vA : X → A)
    (opB : ∀ o : O, (Fin (ar o) → B) → B)
    (relB : ∀ r : P, (Fin (pr r) → B) → Prop) (vB : X → B)
    (rep : A → Term X O ar)

def Preserves (h : A → B) : Prop :=
  (∀ o a, h (opA o a) = opB o (fun i => h (a i))) ∧
    ∀ r a, relA r a → relB r (fun i => h (a i))

theorem hom_commutes_terms (h : A → B)
    (hp : Preserves ar pr opA relA opB relB h)
    (hv : ∀ x, h (vA x) = vB x) (t : Term X O ar) :
    h (Term.eval ar opA vA t) = Term.eval ar opB vB t := by
  induction t with
  | named x => exact hv x
  | op o ts ih =>
    rw [show Term.eval ar opA vA (.op o ts) = opA o (fun i => Term.eval ar opA vA (ts i)) from rfl,
      hp.1]
    change opB o _ = opB o _
    congr 1
    funext i
    exact ih i

def TargetBasis : Prop :=
  (∀ x, vB x = Term.eval ar opB vB (rep (vA x))) ∧
  (∀ o (a : Fin (ar o) → A),
    opB o (fun i => Term.eval ar opB vB (rep (a i))) =
      Term.eval ar opB vB (rep (opA o a))) ∧
  (∀ r (a : Fin (pr r) → A), relA r a →
    relB r (fun i => Term.eval ar opB vB (rep (a i))))

theorem target_relative_extension_iff
    (hrep : ∀ a, Term.eval ar opA vA (rep a) = a) :
    TargetBasis ar pr opA relA vA opB relB vB rep ↔
      ∃! f : A → B, Preserves ar pr opA relA opB relB f ∧
        ∀ x, f (vA x) = vB x := by
  constructor
  · rintro ⟨hn,ho,hr⟩
    let f := fun a => Term.eval ar opB vB (rep a)
    refine ⟨f,⟨⟨fun o a => (ho o a).symm,hr⟩,fun x => (hn x).symm⟩,?_⟩
    intro g hg
    funext a
    have h := hom_commutes_terms ar pr opA relA vA opB relB vB g hg.1 hg.2 (rep a)
    rw [hrep] at h
    exact h
  · rintro ⟨f,⟨hf,hv⟩,_⟩
    have hfr : ∀ a, f a = Term.eval ar opB vB (rep a) := by
      intro a
      have h := hom_commutes_terms ar pr opA relA vA opB relB vB f hf hv (rep a)
      rwa [hrep] at h
    refine ⟨?_,?_,?_⟩
    · intro x
      rw [← hfr,hv]
    · intro o a
      simp_rw [← hfr]
      exact (hf.1 o a).symm
    · intro r a ha
      simp_rw [← hfr]
      exact hf.2 r a ha

end RelativeMap

section ScopedProof
variable {I A : Type*}

structure ScopeRule (I A : Type*) where
  guard : Finset I
  prem : Finset A
  out : A

inductive ScopedProof (R : Set (ScopeRule I A)) (J : Set I) : A → Prop
  | step (r : ScopeRule I A) : r ∈ R → (∀ i ∈ r.guard, i ∈ J) →
      (∀ a ∈ r.prem, ScopedProof R J a) → ScopedProof R J r.out

theorem scoped_proof_mono (R : Set (ScopeRule I A)) {J K : Set I}
    (h : J ⊆ K) : ∀ a, ScopedProof R J a → ScopedProof R K a := by
  intro a ha
  induction ha with
  | step r hr hguard _ ih => exact ScopedProof.step r hr (fun i hi => h (hguard i hi)) ih

theorem finite_actual_support (R : Set (ScopeRule I A)) (J : Set I) :
    ∀ a, ScopedProof R J a ↔ ∃ F : Finset I, (F : Set I) ⊆ J ∧ ScopedProof R (F : Set I) a := by
  intro a
  constructor
  · intro h
    classical
    induction h with
    | step r hr hguard hp ih =>
      choose f hsub hproof using fun t : r.prem => ih t.1 t.2
      let C : Finset I := r.guard ∪ (r.prem.attach.biUnion f)
      have hcs : (C : Set I) ⊆ J := by
        intro i hi
        have hmem : i ∈ C := hi
        rcases Finset.mem_union.mp hmem with hg | hu
        · exact hguard i hg
        · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hu
          exact hsub a ha
      refine ⟨C,hcs,ScopedProof.step r hr ?_ ?_⟩
      · intro i hi
        exact Finset.mem_union_left _ hi
      · intro b hb
        let a : r.prem := ⟨b,hb⟩
        exact scoped_proof_mono R (fun i hi => Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a,Finset.mem_attach _ _,hi⟩)) b (hproof a)
  · rintro ⟨F,hF,h⟩
    exact scoped_proof_mono R hF a h

def MinimalSupport (R : Set (ScopeRule I A)) (a : A) (F : Finset I) : Prop :=
  ScopedProof R (F : Set I) a ∧
    ∀ G : Finset I, G ⊂ F → ¬ ScopedProof R (G : Set I) a

theorem minimal_support_exists (R : Set (ScopeRule I A)) (a : A) (F : Finset I)
    (h : ScopedProof R (F : Set I) a) :
    ∃ G : Finset I, G ⊆ F ∧ MinimalSupport R a G := by
  classical
  let Candidates : Finset (Finset I) := F.powerset.filter (fun G : Finset I => ScopedProof R (G : Set I) a)
  have hn : Candidates.Nonempty :=
    ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),h⟩⟩
  obtain ⟨G,hG,hmin⟩ := Finset.exists_min_image Candidates Finset.card hn
  obtain ⟨hGF,hp⟩ := Finset.mem_filter.mp hG
  have hsub := Finset.mem_powerset.mp hGF
  refine ⟨G,hsub,hp,?_⟩
  intro G' hlt hp'
  have hG' : G' ∈ Candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hlt.1.trans hsub),hp'⟩
  exact (not_lt_of_ge (hmin G' hG')) (Finset.card_lt_card hlt)

theorem proof_support_antichain_exact (R : Set (ScopeRule I A)) (J : Set I) (a : A) :
    ScopedProof R J a ↔ ∃ F : Finset I, (F : Set I) ⊆ J ∧ MinimalSupport R a F := by
  constructor
  · intro h
    obtain ⟨F,hF,hp⟩ := (finite_actual_support R J a).mp h
    obtain ⟨G,hGF,hmin⟩ := minimal_support_exists R a F hp
    exact ⟨G,fun x hx => hF (hGF hx),hmin⟩
  · rintro ⟨F,hF,hmin⟩
    exact scoped_proof_mono R hF a hmin.1

theorem minimal_support_incomparable (R : Set (ScopeRule I A)) (a : A)
    {F G : Finset I} (hF : MinimalSupport R a F) (hG : MinimalSupport R a G)
    (h : F ⊆ G) : F = G := by
  classical
  by_contra hn
  exact hG.2 F (Finset.ssubset_iff_subset_ne.mpr ⟨h,hn⟩) hF.1

end ScopedProof
end NativeAmalgam



namespace NativeAmalgam
section Anchoring
variable {X : Type u} {O : Type v} {P : Type w} {G A : Type*}
    (ar : O → ℕ) (pr : P → ℕ)

def renameTerm (ι : G → X) : Term G O ar → Term X O ar
  | .named g => .named (ι g)
  | .op o ts => .op o (fun i => renameTerm ι (ts i))

theorem rename_eval (ι : G → X) (ops : ∀ o : O, (Fin (ar o) → A) → A)
    (v : X → A) (t : Term G O ar) :
    Term.eval ar ops v (renameTerm ar ι t) = Term.eval ar ops (v ∘ ι) t := by
  induction t with
  | named g => rfl
  | op o ts ih =>
    change ops o (fun i => Term.eval ar ops v (renameTerm ar ι (ts i))) =
      ops o (fun i => Term.eval ar ops (v ∘ ι) (ts i))
    congr 1
    funext i
    exact ih i

theorem generator_terms_normalize
    (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr)))
    (ι : G → X) (ops : ∀ o : O, (Fin (ar o) → A) → A) (v : X → A)
    (rep : A → Term X O ar)
    (hg : ∀ g, Derive ar pr D H (.eq (.named (ι g)) (rep (v (ι g)))))
    (ho : OpBasis ar pr D H ops rep) (t : Term G O ar) :
    Derive ar pr D H (.eq (renameTerm ar ι t)
        (rep (Term.eval ar ops (v ∘ ι) t))) := by
  induction t with
  | named g => exact hg g
  | op o ts ih =>
    change Derive ar pr D H (.eq (.op o (fun i => renameTerm ar ι (ts i)))
      (rep (ops o (fun i => Term.eval ar ops (v ∘ ι) (ts i)))))
    exact Derive.trans (Derive.opCong o ih)
      (ho o (fun i => Term.eval ar ops (v ∘ ι) (ts i)))

theorem anchors_discharge_new_names
    (D : Set (Atom X O P ar pr)) (H : Set (Rule (Atom X O P ar pr)))
    (ι : G → X) (ops : ∀ o : O, (Fin (ar o) → A) → A) (v : X → A)
    (rep : A → Term X O ar)
    (hg : ∀ g, Derive ar pr D H (.eq (.named (ι g)) (rep (v (ι g)))))
    (ho : OpBasis ar pr D H ops rep)
    (ha : ∀ x, ∃ t : Term G O ar, Term.eval ar ops (v ∘ ι) t = v x ∧
      Derive ar pr D H (.eq (.named x) (renameTerm ar ι t))) :
    NameBasis ar pr D H v rep := by
  intro x
  obtain ⟨t,ht,he⟩ := ha x
  have hn := generator_terms_normalize ar pr D H ι ops v rep hg ho t
  rw [ht] at hn
  exact Derive.trans he hn

end Anchoring

section LiteralOverlap
variable {I A B : Type*}

def UnionCarrier (U : I → Set A) := {a : A // ∃ i, a ∈ U i}

def Agree (U : I → Set A) (f : ∀ i, {a // a ∈ U i} → B) : Prop :=
  ∀ i j a (hi : a ∈ U i) (hj : a ∈ U j), f i ⟨a,hi⟩ = f j ⟨a,hj⟩

def restrictToPieces (U : I → Set A) (g : UnionCarrier U → B) :
    {f : ∀ i, {a // a ∈ U i} → B // Agree U f} :=
  ⟨fun i a => g ⟨a.1, i,a.2⟩, by intro i j a hi hj; rfl⟩

noncomputable def extendPieces (U : I → Set A)
    (f : {f : ∀ i, {a // a ∈ U i} → B // Agree U f})
    (a : UnionCarrier U) : B :=
  f.1 (Classical.choose a.2) ⟨a.1,Classical.choose_spec a.2⟩

theorem extendPieces_on_actual (U : I → Set A)
    (f : {f : ∀ i, {a // a ∈ U i} → B // Agree U f})
    (i : I) (a : A) (h : a ∈ U i) :
    extendPieces U f ⟨a,i,h⟩ = f.1 i ⟨a,h⟩ :=
  f.2 _ i a _ h

noncomputable def overlapFunctionEquiv (U : I → Set A) :
    (UnionCarrier U → B) ≃ {f : ∀ i, {a // a ∈ U i} → B // Agree U f} where
  toFun := restrictToPieces U
  invFun := extendPieces U
  left_inv g := by
    funext a
    rcases a with ⟨a,ha⟩
    rfl
  right_inv f := by
    apply Subtype.ext
    funext i a
    exact extendPieces_on_actual U f i a.1 a.2

end LiteralOverlap

section ContextualSeam
variable {I A B W : Type*} {C : I → Type*} (U : I → Set A)
    (parent : I → Type*) (pRead : ∀ i, parent i → {a // a ∈ U i} → B)
    (assemble : ∀ i, C i ≃ parent i)

def ParentAgree (h : ∀ i, parent i) : Prop :=
  ∀ i j a (hi : a ∈ U i) (hj : a ∈ U j), pRead i (h i) ⟨a,hi⟩ = pRead j (h j) ⟨a,hj⟩

def InheritedSeam (c : ∀ i, C i) : Prop :=
  ∀ i j a (hi : a ∈ U i) (hj : a ∈ U j),
    pRead i (assemble i (c i)) ⟨a,hi⟩ = pRead j (assemble j (c j)) ⟨a,hj⟩

def contextualSeamEquiv :
    {h : ∀ i, parent i // ParentAgree U parent pRead h} ≃
      {c : ∀ i, C i // InheritedSeam U parent pRead assemble c} where
  toFun h := ⟨fun i => (assemble i).symm (h.1 i),by
    intro i j a hi hj
    simpa using h.2 i j a hi hj⟩
  invFun c := ⟨fun i => assemble i (c.1 i),c.2⟩
  left_inv h := by
    apply Subtype.ext
    funext i
    simp
  right_inv c := by
    apply Subtype.ext
    funext i
    simp

def flattenAllWitnesses (root : W ≃ {h : ∀ i, parent i // ParentAgree U parent pRead h}) :
    W ≃ {c : ∀ i, C i // InheritedSeam U parent pRead assemble c} :=
  root.trans (contextualSeamEquiv U parent pRead assemble)

theorem inherited_seams_necessary_sufficient
    (root : W ≃ {h : ∀ i, parent i // ParentAgree U parent pRead h})
    (c : ∀ i, C i) :
    (∃ w : W, ∀ i, (assemble i).symm ((root w).1 i) = c i) ↔
      InheritedSeam U parent pRead assemble c := by
  constructor
  · rintro ⟨w,hw⟩ i j a hi hj
    have he := (root w).2 i j a hi hj
    have hi' := congrArg (assemble i) (hw i)
    have hj' := congrArg (assemble j) (hw j)
    simp only [Equiv.apply_symm_apply] at hi' hj'
    rwa [hi',hj'] at he
  · intro h
    let u : {c : ∀ i, C i // InheritedSeam U parent pRead assemble c} := ⟨c,h⟩
    let w := (flattenAllWitnesses U parent pRead assemble root).symm u
    have he := (flattenAllWitnesses U parent pRead assemble root).apply_symm_apply u
    refine ⟨w,?_⟩
    intro i
    exact congrArg (fun v => v.1 i) he

end ContextualSeam
end NativeAmalgam



namespace NativeAmalgam
section AdditiveDefect
variable {L V M J : Type*} [AddCommGroup L] [AddCommGroup V]
    [AddCommGroup M] [AddCommGroup J]
    (q : L →+ M) (i : V →+ M) (α : J →+ L) (β : J →+ V)

def OldCycle := {p : L // q p = 0}
def Cycle := {p : L × V // q p.1 + i p.2 = 0}
def Overlap := {v : V // ∃ p, q p = i v}

def OldRel (p r : OldCycle q) : Prop :=
  ∃ j, β j = 0 ∧ p.1 - r.1 = α j

def CycleRel (p r : Cycle q i) : Prop :=
  ∃ j, p.1.1-r.1.1=α j ∧ p.1.2-r.1.2=-(β j)

def OverlapRel (v w : Overlap q i) : Prop :=
  ∃ j, v.1-w.1=β j

theorem killed_old_cycles_are_cycles (hcomm : ∀ j, q (α j) = i (β j)) (j : J) (hj : β j=0) : q (α j)=0 := by
  rw [hcomm j,hj,map_zero]

def OldDefectSetoid : Setoid (OldCycle q) where
  r := OldRel q α β
  iseqv := by
    constructor
    · intro p
      exact ⟨0,by simp,by simp⟩
    · rintro p r ⟨j,hβ,hα⟩
      refine ⟨-j,by simp [hβ],?_⟩
      rw [map_neg,← hα]
      abel
    · rintro p r s ⟨j,hβ,hα⟩ ⟨k,hβ',hα'⟩
      refine ⟨j+k,by simp [hβ,hβ'],?_⟩
      rw [map_add,← hα,← hα']
      abel

def NewDefectSetoid : Setoid (Cycle q i) where
  r := CycleRel q i α β
  iseqv := by
    constructor
    · intro p
      exact ⟨0,by simp,by simp⟩
    · rintro p r ⟨j,hα,hβ⟩
      refine ⟨-j,?_,?_⟩
      · rw [map_neg,← hα]; abel
      · rw [map_neg,← neg_eq_iff_eq_neg.mpr hβ]; abel
    · rintro p r s ⟨j,hα,hβ⟩ ⟨k,hα',hβ'⟩
      refine ⟨j+k,?_,?_⟩
      · rw [map_add,← hα,← hα']; abel
      · calc
          p.1.2-s.1.2 = (p.1.2-r.1.2)+(r.1.2-s.1.2) := by abel
          _ = -(β (j+k)) := by rw [hβ,hβ',map_add]; abel

def OverlapSetoid : Setoid (Overlap q i) where
  r := OverlapRel q i β
  iseqv := by
    constructor
    · intro v
      exact ⟨0,by simp⟩
    · rintro v w ⟨j,hj⟩
      refine ⟨-j,?_⟩
      rw [map_neg,← hj]; abel
    · rintro v w a ⟨j,hj⟩ ⟨k,hk⟩
      refine ⟨j+k,?_⟩
      rw [map_add,← hj,← hk]; abel

def oldToCycle (p : OldCycle q) : Cycle q i :=
  ⟨(p.1,0),by simp [p.2]⟩

def cycleToOverlap (c : Cycle q i) : Overlap q i :=
  ⟨-c.1.2,c.1.1,by rw [map_neg]; exact eq_neg_of_add_eq_zero_left c.2⟩

theorem old_cycle_rel_iff (p r : OldCycle q) :
    CycleRel q i α β (oldToCycle q i p) (oldToCycle q i r) ↔ OldRel q α β p r := by
  constructor
  · rintro ⟨j,h₁,h₂⟩
    have hβ : β j=0 := by
      change (0:V)-0 = -β j at h₂
      simpa using h₂.symm
    exact ⟨j,hβ,h₁⟩
  · rintro ⟨j,hβ,hα⟩
    exact ⟨j,hα,by simp [oldToCycle,hβ]⟩

theorem cycle_projection_respects (p r : Cycle q i)
    (h : CycleRel q i α β p r) :
    OverlapRel q i β (cycleToOverlap q i p) (cycleToOverlap q i r) := by
  obtain ⟨j,_,h⟩ := h
  refine ⟨j,?_⟩
  change -p.1.2 - (-r.1.2)=β j
  have he : -p.1.2 - (-r.1.2) = -(p.1.2-r.1.2) := by abel
  rw [he,h,neg_neg]

def defectInj : Quotient (OldDefectSetoid q α β) →
    Quotient (NewDefectSetoid q i α β) :=
  Quotient.map' (oldToCycle q i) (fun p r h => (old_cycle_rel_iff q i α β p r).mpr h)

def defectProj : Quotient (NewDefectSetoid q i α β) →
    Quotient (OverlapSetoid q i β) :=
  Quotient.map' (cycleToOverlap q i) (fun p r h =>
    cycle_projection_respects q i α β p r h)

theorem defectInj_injective : Function.Injective (defectInj q i α β) := by
  intro p r
  refine Quotient.inductionOn₂ p r ?_
  intro x y he
  apply Quotient.sound
  exact (old_cycle_rel_iff q i α β x y).mp (Quotient.exact he)

theorem overlap_projection_surjective : Function.Surjective (defectProj q i α β) := by
  intro v
  refine Quotient.inductionOn v ?_
  intro v
  obtain ⟨p,hp⟩ := v.2
  let c : Cycle q i := ⟨(p,-v.1),by rw [hp,map_neg,add_neg_cancel]⟩
  refine ⟨Quotient.mk _ c,?_⟩
  apply Quotient.sound
  refine ⟨0,?_⟩
  change -(-v.1)-v.1=β 0
  simp

def zeroOverlap : Overlap q i := ⟨0,0,by simp⟩

theorem defect_projection_kernel_exact (hcomm : ∀ j, q (α j) = i (β j)) (c : Cycle q i) :
    defectProj q i α β (Quotient.mk _ c) =
      Quotient.mk _ (zeroOverlap q i) ↔
    ∃ h : OldCycle q, defectInj q i α β (Quotient.mk _ h) = Quotient.mk _ c := by
  constructor
  · intro he
    have hr : OverlapRel q i β (cycleToOverlap q i c) (zeroOverlap q i) :=
      Quotient.exact he
    obtain ⟨j,hj⟩ := hr
    change -c.1.2 - 0 = β j at hj
    rw [sub_zero] at hj
    let h : OldCycle q := ⟨c.1.1-α j,by
      rw [map_sub,hcomm j,← hj,map_neg]
      rw [sub_neg_eq_add]
      exact c.2⟩
    refine ⟨h,?_⟩
    apply Quotient.sound
    refine ⟨-j,?_,?_⟩
    · change (c.1.1-α j)-c.1.1=α (-j)
      rw [map_neg]
      abel
    · change (0:V)-c.1.2=-(β (-j))
      rw [map_neg,neg_neg,← hj,zero_sub]
  · rintro ⟨h,he⟩
    have eq := congrArg (defectProj q i α β) he
    rw [← eq]
    apply Quotient.sound
    exact ⟨0,by change -(0:V)-0=β 0; simp⟩

theorem defect_exact_on_quotient (hcomm : ∀ j, q (α j) = i (β j))
    (c : Quotient (NewDefectSetoid q i α β)) :
    defectProj q i α β c = Quotient.mk _ (zeroOverlap q i) ↔
      c ∈ Set.range (defectInj q i α β) := by
  refine Quotient.inductionOn c ?_
  intro x
  rw [defect_projection_kernel_exact q i α β hcomm x]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨Quotient.mk _ h,he⟩
  · rintro ⟨h,he⟩
    refine Quotient.inductionOn h ?_ he
    intro y hy
    exact ⟨y,hy⟩

end AdditiveDefect
end NativeAmalgam



namespace NativeAmalgam
section AdditiveExample

abbrev Trip := ℤ × ℤ × ℤ
abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

def leftPlane (x : ℤ × ℤ) : Trip := (x.1,x.2,0)
def rightPlane (x : ℤ × ℤ) : Trip := (x.1,x.1,x.2)
def flatSum (x : Quad) : Trip :=
  (x.1.1+x.2.1,x.1.2+x.2.1,x.2.2)

theorem actual_parent_overlap (a b c d : ℤ) :
    leftPlane (a,b) = rightPlane (c,d) ↔ a=c ∧ b=c ∧ d=0 := by
  simp [leftPlane,rightPlane,eq_comm]

theorem parent_planes_generate (t : Trip) :
    ∃ x, flatSum x=t := by
  refine ⟨((t.1,t.2.1),(0,t.2.2)),?_⟩
  rcases t with ⟨a,b,c⟩
  simp [flatSum]

theorem flat_four_lines_exact_kernel (x : Quad) :
    flatSum x = (0,0,0) ↔ ∃ c : ℤ, x=((-c,-c),(c,0)) := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [flatSum,Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have ha : a = -c := by omega
    have hb : b = -c := by omega
    exact ⟨c,by simp [ha,hb,h₃]⟩
  · rintro ⟨r,hr⟩
    simp_all

theorem flat_four_lines_not_injective : ¬Function.Injective flatSum := by
  intro h
  have he : flatSum (((-1,-1),(1,0)):Quad) = flatSum ((0,0),(0,0)) := by
    norm_num [flatSum]
  have hh := h he
  have h₁ := congrArg (fun p : Quad => p.2.1) hh
  norm_num at h₁

theorem inherited_seam_exactly_repairs_quad (x y : Quad) :
    flatSum x = flatSum y ↔
      ∃ c : ℤ, x.1.1-y.1.1 = -c ∧ x.1.2-y.1.2= -c ∧
        x.2.1-y.2.1=c ∧ x.2.2=y.2.2 := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨a',b'⟩,⟨c',d'⟩⟩
  simp only [flatSum,Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨c-c',by omega,by omega,rfl,h₃⟩
  · rintro ⟨r,h₁,h₂,h₃,h₄⟩
    omega

def lineVec (j : Fin 4) (t : ℤ) : Trip :=
  if j=0 then (t,0,0) else if j=1 then (0,t,0)
  else if j=2 then (t,t,0) else (0,0,t)

theorem four_literal_line_intersections_zero (j k : Fin 4) (hne : j ≠ k)
    (s t : ℤ) (he : lineVec j s = lineVec k t) : s=0 ∧ t=0 := by
  fin_cases j <;> fin_cases k <;> simp_all [lineVec] <;> omega

theorem flat_maps_can_disagree_on_derived_parent_overlap :
    (∀ j k : Fin 4, j ≠ k → ∀ s t : ℤ,
      lineVec j s = lineVec k t →
      (if j=2 then s else 0) = (if k=2 then t else 0)) ∧
    ¬ ∃ h : Trip →+ ℤ, h (1,0,0)=0 ∧ h (0,1,0)=0 ∧ h (1,1,0)=1 := by
  refine ⟨?_,?_⟩
  · intro j k hn s t he
    obtain ⟨rfl,rfl⟩ := four_literal_line_intersections_zero j k hn s t he
    split <;> split <;> rfl
  · rintro ⟨h,h₁,h₂,h₃⟩
    have hs := map_add h ((1,0,0):Trip) (0,1,0)
    have he : ((1,0,0):Trip)+(0,1,0)=(1,1,0) := by norm_num
    rw [he,h₁,h₂,h₃] at hs
    norm_num at hs

end AdditiveExample

section OverlapOptimization
variable {Z I W : Type*} {O : I → Type*}

def ScopeReading (ρ : ∀ i, Z → O i) (S : Set I) (z : Z) : ∀ i : S, O i.1 :=
  fun i => ρ i.1 z

def ProjectedConstraint (ρ : ∀ i, Z → O i) (A : Set Z) (S : Set I) : Set Z :=
  {z | ScopeReading ρ S z ∈ ScopeReading ρ S '' A}

def DistinguishingScopes (ρ : ∀ i, Z → O i) (A : Set Z)
    (Library : Set (Set I)) (z : Z) : Set (Set I) :=
  {S | S ∈ Library ∧ z ∉ ProjectedConstraint ρ A S}

theorem actual_projection_inflates (ρ : ∀ i, Z → O i) (A : Set Z) (S : Set I) :
    A ⊆ ProjectedConstraint ρ A S :=
  fun z hz => ⟨z,hz,rfl⟩

theorem overlap_exclusion_exact (ρ : ∀ i, Z → O i) (A : Set Z)
    (Library U : Set (Set I)) (hU : U ⊆ Library) :
    A = {z | ∀ S ∈ U, z ∈ ProjectedConstraint ρ A S} ↔
      ∀ z ∉ A, (U ∩ DistinguishingScopes ρ A Library z).Nonempty := by
  classical
  constructor
  · intro h z hz
    by_contra hn
    have hyes : z ∈ A := by
      rw [h]
      intro S hS
      by_contra hs
      exact hn ⟨S,hS,hU hS,hs⟩
    exact hz hyes
  · intro h
    apply Set.Subset.antisymm
    · intro z hz S _
      exact actual_projection_inflates ρ A S hz
    · intro z hz
      by_contra hn
      obtain ⟨S,hS,_,he⟩ := h z hn
      exact he (hz S hS)

theorem native_scope_refinement (ρ : ∀ i, Z → O i) (A : Set Z)
    {S T : Set I} (h : S ⊆ T) :
    ProjectedConstraint ρ A T ⊆ ProjectedConstraint ρ A S := by
  rintro z ⟨a,ha,he⟩
  refine ⟨a,ha,?_⟩
  funext s
  exact congrFun he (⟨s.1,h s.2⟩ : T)

theorem unresolved_scope_obstruction (ρ : ∀ i, Z → O i) (A : Set Z)
    (Library : Set (Set I)) (z : Z) (hz : z ∉ A)
    (hn : DistinguishingScopes ρ A Library z = ∅) :
    ¬∃ U ⊆ Library, A={w | ∀ S ∈ U, w ∈ ProjectedConstraint ρ A S} := by
  rintro ⟨U,hU,he⟩
  have hf := (overlap_exclusion_exact ρ A Library U hU).mp he z hz
  simp [hn] at hf

def Winners (A : Set Z) (R : Z → Z → Prop) : Set Z :=
  {a | a ∈ A ∧ ∀ b ∈ A, R a b}

def PairProjection (ρ : ∀ i, Z → O i) (A : Set Z) (R : Z → Z → Prop)
    (S T : Set I) : Set ((∀ i : S, O i.1) × (∀ i : T, O i.1)) :=
  (fun p : Z×Z => (ScopeReading ρ S p.1,ScopeReading ρ T p.2)) ''
    {p | p.1 ∈ A ∧ p.2 ∈ A ∧ R p.1 p.2}

def LocalSurvive (ρ : ∀ i, Z → O i) (A : Set Z) (R : Z → Z → Prop)
    (S T : Set I) : Set (∀ i : S, O i.1) :=
  {u | ∀ v ∈ ScopeReading ρ T '' A, (u,v) ∈ PairProjection ρ A R S T}

theorem overlap_complete_optimizers (ρ : ∀ i, Z → O i) (A : Set Z)
    (R : Z → Z → Prop) (Lib : Set (Set I × Set I))
    (hR : ∀ a ∈ A, ∀ b ∈ A, R a b ↔ ∀ p ∈ Lib,
      (ScopeReading ρ p.1 a, ScopeReading ρ p.2 b) ∈ PairProjection ρ A R p.1 p.2) :
    Winners A R = {a ∈ A | ∀ p ∈ Lib,
          ScopeReading ρ p.1 a ∈ LocalSurvive ρ A R p.1 p.2} := by
  ext a
  constructor
  · rintro ⟨ha,hwin⟩
    refine ⟨ha,?_⟩
    intro p hp v hv
    obtain ⟨b,hb,rfl⟩ := hv
    exact (hR a ha b hb).mp (hwin b hb) p hp
  · rintro ⟨ha,hs⟩
    refine ⟨ha,?_⟩
    intro b hb
    apply (hR a ha b hb).mpr
    intro p hp
    exact hs p hp _ ⟨b,hb,rfl⟩

theorem all_original_proof_fibres (q : W → Z) (S : Set W)
    (R : Z → Z → Prop) :
    {w ∈ S | ∀ b ∈ S, R (q w) (q b)} =
      {w ∈ S | q w ∈ Winners (q '' S) R} := by
  ext w
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨hw,⟨⟨w,hw,rfl⟩,?_⟩⟩
    rintro _ ⟨v,hv,rfl⟩
    exact h v hv
  · rintro ⟨hw,_,h⟩
    exact ⟨hw,fun v hv => h (q v) ⟨v,hv,rfl⟩⟩

end OverlapOptimization
end NativeAmalgam



namespace NativeAmalgam
section CategorySeam
open CategoryTheory
variable {C : Type*} [Category C] {I : Type*} {J : I → Type*}
  (A Q : C) (P : I → C) (U : ∀ i, J i → C) (O : I → I → C)
  (p : ∀ i, P i ⟶ A) (k : ∀ i j, U i j ⟶ P i)
  (t : ∀ i j, U i j ⟶ Q) (b : ∀ i j, O i j ⟶ P i)
  (b' : ∀ i j, O i j ⟶ P j) (q : Q ⟶ A) (h : ∀ i, P i ⟶ Q)

def CompatibleArrows (B : C) (f : ∀ i, P i ⟶ B) : Prop :=
  ∀ i j, b i j ≫ f i = b' i j ≫ f j

def CoequalizesSeam (B : C) (f : Q ⟶ B) : Prop :=
  ∀ i j, b i j ≫ h i ≫ f = b' i j ≫ h j ≫ f

theorem inherited_native_q_coequalizes
    (hhq : ∀ i, h i ≫ q = p i)
    (hp : ∀ i j, b i j ≫ p i = b' i j ≫ p j) :
    CoequalizesSeam Q P O b b' h A q := by
  intro i j
  rw [hhq,hhq]
  exact hp i j

theorem categorical_inherited_seam_coequalizer
    (hhq : ∀ i, h i ≫ q = p i) (hkt : ∀ i j, k i j ≫ h i = t i j)
    (parentUniversal : ∀ (B : C) (f : ∀ i, P i ⟶ B),
      CompatibleArrows P O b b' B f → ∃! g : A ⟶ B, ∀ i, p i ≫ g = f i)
    (flatUnique : ∀ (B : C) (f g : Q ⟶ B), (∀ i j, t i j ≫ f=t i j ≫ g) → f=g)
    (B : C) (f : Q ⟶ B) (hf : CoequalizesSeam Q P O b b' h B f) :
    ∃! g : A ⟶ B, q ≫ g=f := by
  obtain ⟨g,hg,hu⟩ := parentUniversal B (fun i => h i ≫ f) hf
  refine ⟨g,?_ ,?_⟩
  · apply flatUnique B
    intro i j
    rw [← hkt i j,Category.assoc,← Category.assoc (h i) q g,hhq,hg]
    simp
  · intro g' hg'
    apply hu g'
    intro i
    rw [← hhq,Category.assoc,hg']

theorem equal_seam_implies_actual_inverse
    (hhq : ∀ i, h i ≫ q = p i) (hkt : ∀ i j, k i j ≫ h i=t i j)
    (parentUniversal : ∀ (B : C) (f : ∀ i, P i ⟶ B),
      CompatibleArrows P O b b' B f → ∃! g : A ⟶ B, ∀ i, p i ≫ g=f i)
    (flatUnique : ∀ (B : C) (f g : Q ⟶ B), (∀ i j, t i j ≫ f=t i j ≫ g) → f=g)
    (hseam : ∀ i j, b i j ≫ h i = b' i j ≫ h j)
    (hp : CompatibleArrows P O b b' A p) :
    ∃ g : A ⟶ Q, q ≫ g=𝟙 Q ∧ g ≫ q=𝟙 A := by
  have hf : CoequalizesSeam Q P O b b' h Q (𝟙 Q) := by
    intro i j
    simpa only [Category.comp_id] using hseam i j
  obtain ⟨g,hg,_⟩ := categorical_inherited_seam_coequalizer A Q P U O p k t b b' q h
    hhq hkt parentUniversal flatUnique Q (𝟙 Q) hf
  refine ⟨g,hg,?_⟩
  obtain ⟨z,hz,hu⟩ := parentUniversal A p hp
  have hi : 𝟙 A = z := hu _ (by intro i; simp)
  have hq : g≫q=z := by
    apply hu
    intro i
    rw [←hhq i,Category.assoc,← Category.assoc q g q,hg]
    simp [hhq]
  exact hq.trans hi.symm

theorem actual_inverse_implies_equal_seams
    (hhq : ∀ i, h i ≫ q=p i) (hp : CompatibleArrows P O b b' A p)
    (g : A ⟶ Q) (hg : q≫g=𝟙 Q) :
    ∀ i j, b i j≫h i=b' i j≫h j := by
  intro i j
  calc
    b i j≫h i = b i j≫h i≫q≫g := by simp [hg]
    _ = b' i j≫h j≫q≫g := by
      rw [← Category.assoc (h i) q g,← Category.assoc (h j) q g,hhq,hhq,
        ←Category.assoc,←Category.assoc,hp i j]
    _ = b' i j≫h j := by simp [hg]

end CategorySeam

section ActualMapProbes
variable {X I : Type*} {Y : I → Type*}

def RestrictScope (ρ : ∀ i, X→Y i) (J : Set I) (x : X) : ∀ i : J, Y i.1 :=
  fun i => ρ i.1 x

theorem unique_map_disagreement_exact (ρ : ∀ i, X→Y i) (J : Set I) :
    Function.Injective (RestrictScope ρ J) ↔
      ∀ x y : X, x≠y → ∃ i∈J, ρ i x≠ρ i y := by
  classical
  constructor
  · intro h x y hxy
    by_contra hn
    apply hxy
    apply h
    funext i
    by_contra hc
    exact hn ⟨i.1,i.2,hc⟩
  · intro h x y he
    by_contra hne
    obtain ⟨i,hi,hn⟩ := h x y hne
    exact hn (congrFun he ⟨i,hi⟩)

theorem compact_map_witness_criterion [TopologicalSpace X] [CompactSpace X]
    (ρ : ∀ i, X→Y i) (v : ∀ i, Y i)
    (hc : ∀ i, IsClosed {x : X | ρ i x=v i}) :
    (∃ x : X, ∀ i, ρ i x=v i) ↔
      ∀ F : Finset I, ∃ x : X, ∀ i∈F, ρ i x=v i := by
  classical
  constructor
  · rintro ⟨x,h⟩ F
    exact ⟨x,fun i _ => h i⟩
  · intro h
    let K : Finset I → Set X := fun F => ⋂ i : F, {x | ρ i.1 x=v i.1}
    have hcl : ∀ F, IsClosed (K F) := fun F => isClosed_iInter (fun i => hc i.1)
    have hnon : ∀ F, (K F).Nonempty := by
      intro F
      obtain ⟨x,hx⟩ := h F
      exact ⟨x,mem_iInter.mpr (fun i => hx i.1 i.2)⟩
    have hdir : Directed (fun A B => A ⊇ B) K := by
      intro F G
      refine ⟨F∪G,?_,?_⟩
      · intro x hx
        apply mem_iInter.mpr
        intro i
        exact mem_iInter.mp hx ⟨i.1,Finset.mem_union_left _ i.2⟩
      · intro x hx
        apply mem_iInter.mpr
        intro i
        exact mem_iInter.mp hx ⟨i.1,Finset.mem_union_right _ i.2⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
      hdir hnon (fun F => (hcl F).isCompact) hcl
    refine ⟨x,?_⟩
    intro i
    exact mem_iInter.mp (mem_iInter.mp hx ({i}:Finset I)) ⟨i,Finset.mem_singleton_self i⟩

theorem fixed_two_point_probe_detects_bijective {A B : Type*} (q : A → B) :
    Function.Bijective q ↔ Function.Bijective (fun f : B→Bool => f ∘ q) := by
  classical
  constructor
  · intro h
    let e := Equiv.ofBijective q h
    constructor
    · intro f g he
      funext b
      obtain ⟨a,rfl⟩ := h.2 b
      exact congrFun he a
    · intro f
      refine ⟨f ∘ e.symm,?_⟩
      funext a
      change f (e.symm (e a)) = f a
      rw [Equiv.symm_apply_apply]
  · rintro ⟨hinj,hsurj⟩
    constructor
    · intro a b he
      by_contra hn
      let f : A → Bool := fun x => if x=a then true else false
      obtain ⟨g,hg⟩ := hsurj f
      have ha := congrFun hg a
      have hb := congrFun hg b
      change g (q a)=f a at ha
      change g (q b)=f b at hb
      have hfa : f a=true := by simp [f]
      have hfb : f b=false := by simp [f,Ne.symm hn]
      rw [he,hfa] at ha
      rw [hfb] at hb
      simp_all
    · intro b
      by_contra hn
      let f : B→Bool := fun _ => false
      let g : B→Bool := fun y => if y=b then true else false
      have he : f ∘ q=g ∘ q := by
        funext a
        have hne : q a≠b := fun h => hn ⟨a,h⟩
        simp [f,g,hne]
      have hh := congrFun (hinj he) b
      simp [f,g] at hh

end ActualMapProbes
end NativeAmalgam
