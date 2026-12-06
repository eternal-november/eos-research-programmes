import Mathlib

/- Abstract finite-arity many-sorted algebras and their generated product.
   This core treats explicitly partial operations with domain-preserving homs; doctrine representation is external. -/
namespace PalimpsestPartial

universe u

structure Signature where
  S : Type u
  Op : Type u
  ar : Op → ℕ
  src : (o : Op) → Fin (ar o) → S
  tgt : Op → S

structure Algebra (sig : Signature.{u}) where
  C : sig.S → Type u
  dom : (o : sig.Op) → ((i : Fin (sig.ar o)) → C (sig.src o i)) → Prop
  op : (o : sig.Op) → (a : (i : Fin (sig.ar o)) → C (sig.src o i)) → dom o a → C (sig.tgt o)

structure Hom {sig : Signature.{u}} (A B : Algebra sig) where
  f : (s : sig.S) → A.C s → B.C s
  dom_pres : ∀ o a, A.dom o a → B.dom o (fun i => f (sig.src o i) (a i))
  op_pres : ∀ o a (d : A.dom o a), f (sig.tgt o) (A.op o a d) =
    B.op o (fun i => f (sig.src o i) (a i)) (dom_pres o a d)

@[ext] theorem Hom.ext {sig : Signature.{u}} {A B : Algebra sig} {f g : Hom A B}
    (h : ∀ s x, f.f s x = g.f s x) : f = g := by
  cases f
  cases g
  congr
  funext s x
  exact h s x

def Hom.id {sig : Signature.{u}} (A : Algebra sig) : Hom A A :=
  ⟨fun _ x => x,fun _ _ d => d,fun _ _ _ => rfl⟩

def Hom.comp {sig : Signature.{u}} {A B C : Algebra sig} (g : Hom B C) (f : Hom A B) :
    Hom A C where
  f s x := g.f s (f.f s x)
  dom_pres o a d := g.dom_pres o _ (f.dom_pres o a d)
  op_pres := by
    intro o a d
    rw [f.op_pres, g.op_pres]

theorem comp_assoc {sig : Signature.{u}} {A B C D : Algebra sig}
    (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    Hom.comp (Hom.comp h g) f = Hom.comp h (Hom.comp g f) := by rfl

def Product {sig : Signature.{u}} {K : Type u} (M : K → Algebra sig) : Algebra sig where
  C s := ∀ k, (M k).C s
  dom o a := ∀ k, (M k).dom o (fun i => a i k)
  op o a d k := (M k).op o (fun i => a i k) (d k)

def proj {sig : Signature.{u}} {K : Type u} (M : K → Algebra sig) (k : K) :
    Hom (Product M) (M k) := ⟨fun _ x => x k,fun _ _ d => d k,fun _ _ _ => rfl⟩

def diagonal {sig : Signature.{u}} {U : Algebra sig} {K : Type u} {M : K → Algebra sig}
    (h : ∀ k, Hom U (M k)) : Hom U (Product M) where
  f s x k := (h k).f s x
  dom_pres o a d k := (h k).dom_pres o a d
  op_pres := by
    intro o a d
    funext k
    exact (h k).op_pres o a d

theorem product_ext {sig : Signature.{u}} {U : Algebra sig} {K : Type u}
    {M : K → Algebra sig} {g h : Hom U (Product M)}
    (eq : ∀ k, Hom.comp (proj M k) g = Hom.comp (proj M k) h) : g = h := by
  ext s x
  funext k
  exact congrArg (fun a => a.f s x) (eq k)

inductive Generated {sig : Signature.{u}} {U M : Algebra sig} (h : Hom U M) :
    (s : sig.S) → M.C s → Prop where
  | base (s : sig.S) (x : U.C s) : Generated h s (h.f s x)
  | operation (o : sig.Op) (a : (i : Fin (sig.ar o)) → M.C (sig.src o i))
      (d : M.dom o a) (ok : ∀ i, Generated h (sig.src o i) (a i)) :
      Generated h (sig.tgt o) (M.op o a d)

def Gen {sig : Signature.{u}} {U M : Algebra sig} (h : Hom U M) : Algebra sig where
  C s := {x : M.C s // Generated h s x}
  dom o a := M.dom o (fun i => (a i).val)
  op o a d := ⟨M.op o (fun i => (a i).val) d,Generated.operation o _ d (fun i => (a i).property)⟩

def incl {sig : Signature.{u}} {U M : Algebra sig} (h : Hom U M) : Hom (Gen h) M :=
  ⟨fun _ x => x.val,fun _ _ d => d,fun _ _ _ => rfl⟩

def toGen {sig : Signature.{u}} {U M : Algebra sig} (h : Hom U M) : Hom U (Gen h) where
  f s x := ⟨h.f s x,Generated.base s x⟩
  dom_pres o a d := h.dom_pres o a d
  op_pres := by
    intro o a d
    apply Subtype.ext
    exact h.op_pres o a d

theorem incl_toGen {sig : Signature.{u}} {U M : Algebra sig} (h : Hom U M) :
    Hom.comp (incl h) (toGen h) = h := by rfl

theorem generated_maps_unique {sig : Signature.{u}} {U M N : Algebra sig} {h : Hom U M}
    {g k : Hom (Gen h) N} (eq : Hom.comp g (toGen h) = Hom.comp k (toGen h)) :
    g = k := by
  ext s x
  obtain ⟨x, hx⟩ := x
  induction hx with
  | base s x => exact congrArg (fun f => f.f s x) eq
  | operation o a d ok ih =>
    have e := show ∀ i, g.f (sig.src o i) ⟨a i,ok i⟩ =
      k.f (sig.src o i) ⟨a i,ok i⟩ from ih
    have gop := g.op_pres o (fun i => ⟨a i,ok i⟩) d
    have kop := k.op_pres o (fun i => ⟨a i,ok i⟩) d
    have ee := funext e
    have op_eq (v w : (i : Fin (sig.ar o)) → N.C (sig.src o i))
        (dv : N.dom o v) (dw : N.dom o w) (e : v = w) : N.op o v dv = N.op o w dw := by
      subst w
      rfl
    exact gop.trans ((op_eq _ _ _ _ ee).trans kop.symm)

def Fiber {sig : Signature.{u}} {P Q M : Algebra sig} (v : Hom P Q) (a : Hom P M) :=
  {f : Hom Q M // Hom.comp f v = a}

def fiberMap {sig : Signature.{u}} {P Q M N : Algebra sig} {v : Hom P Q} {a : Hom P M}
    (h : Hom M N) : Fiber v a → Fiber v (Hom.comp h a) :=
  fun f => ⟨Hom.comp h f.val, by
    rw [comp_assoc, f.property]⟩

theorem fiberMap_incl_inj {sig : Signature.{u}} {U M P Q : Algebra sig}
    (h : Hom U M) (v : Hom P Q) (a : Hom P (Gen h)) :
    Function.Injective (fiberMap (v := v) (a := a) (incl h)) := by
  intro x y e
  apply Subtype.ext
  ext s z
  apply Subtype.ext
  exact congrArg (fun t => t.val.f s z) e

structure OldTest {sig : Signature.{u}} (U : Algebra sig) where
  Old : Algebra sig
  P : Algebra sig
  Q : Algebra sig
  j : Hom Old U
  v : Hom P Q
  a : Hom P Old

def oldFiber {sig : Signature.{u}} {U : Algebra sig} (t : OldTest U) := Fiber t.v t.a

def newFiber {sig : Signature.{u}} {U M : Algebra sig} (t : OldTest U) (h : Hom U M) :=
  Fiber t.v (Hom.comp (Hom.comp h t.j) t.a)

def oldToNew {sig : Signature.{u}} {U M : Algebra sig} (t : OldTest U) (h : Hom U M) :
    oldFiber t → newFiber t h := fiberMap (Hom.comp h t.j)

def Conservative {sig : Signature.{u}} {U M : Algebra sig} {T : Type u}
    (tests : T → OldTest U) (h : Hom U M) : Prop :=
  ∀ t, Function.Bijective (oldToNew (tests t) h)

theorem conserve_generated {sig : Signature.{u}} {U M : Algebra sig} {T : Type u}
    (tests : T → OldTest U) (h : Hom U M) (hc : Conservative tests h) :
    Conservative tests (toGen h) := by
  intro t
  constructor
  · intro x y e
    apply (hc t).1
    apply Subtype.ext
    exact congrArg (fun f => Hom.comp (incl h) f.val) e
  · intro x
    let y : newFiber (tests t) h := ⟨Hom.comp (incl h) x.val, by
      rw [comp_assoc, x.property]
      rfl⟩
    obtain ⟨old,ho⟩ := (hc t).2 y
    refine ⟨old,?_⟩
    apply Subtype.ext
    ext s z
    apply Subtype.ext
    exact congrArg (fun f => f.val.f s z) ho


def jointProj {sig : Signature.{u}} {U : Algebra sig} {K : Type u} {M : K → Algebra sig}
    (h : ∀ k, Hom U (M k)) (k : K) : Hom (Gen (diagonal h)) (M k) :=
  Hom.comp (proj M k) (incl (diagonal h))

theorem joint_proj_over {sig : Signature.{u}} {U : Algebra sig} {K : Type u} {M : K → Algebra sig}
    (h : ∀ k, Hom U (M k)) (k : K) :
    Hom.comp (jointProj h k) (toGen (diagonal h)) = h k := by rfl

def CommonLabels {sig : Signature.{u}} {U : Algebra sig} {K T : Type u}
    {M : K → Algebra sig} (h : ∀ k, Hom U (M k)) (tests : T → OldTest U) : Prop :=
  ∀ t (x : newFiber (tests t) (toGen (diagonal h))),
    ∃ old : oldFiber (tests t), ∀ k,
      Hom.comp (jointProj h k) x.val = (oldToNew (tests t) (h k) old).val

theorem consensus_iff {sig : Signature.{u}} {U : Algebra sig} {K T : Type u}
    [Nonempty K] {M : K → Algebra sig} (h : ∀ k, Hom U (M k)) (tests : T → OldTest U)
    (hc : ∀ k, Conservative tests (h k)) :
    Conservative tests (toGen (diagonal h)) ↔ CommonLabels h tests := by
  constructor
  · intro H t x
    obtain ⟨old,e⟩ := (H t).2 x
    refine ⟨old,fun k => ?_⟩
    rw [←e]
    rfl
  · intro H t
    constructor
    · intro a b e
      obtain ⟨k⟩ := ‹Nonempty K›
      apply (hc k t).1
      apply Subtype.ext
      exact congrArg (fun x => Hom.comp (jointProj h k) x.val) e
    · intro x
      obtain ⟨old,ho⟩ := H t x
      refine ⟨old,?_⟩
      apply Subtype.ext
      ext s z
      apply Subtype.ext
      funext k
      exact (congrArg (fun f => f.f s z) (ho k)).symm

def Initial {sig : Signature.{u}} {U I : Algebra sig} {T : Type u}
    (tests : T → OldTest U) (a : Hom U I) : Prop :=
  Conservative tests a ∧ ∀ (N : Algebra sig) (b : Hom U N), Conservative tests b →
    ∃! f : Hom I N, Hom.comp f a = b

theorem consensus_initial {sig : Signature.{u}} {U : Algebra sig} {K T : Type u}
    {M : K → Algebra sig} (h : ∀ k, Hom U (M k)) (tests : T → OldTest U)
    (reps : ∀ (N : Algebra sig) (b : Hom U N), Conservative tests b →
      ∃ k, ∃ f : Hom (M k) N, Hom.comp f (h k) = b)
    (hc : Conservative tests (toGen (diagonal h))) :
    Initial tests (toGen (diagonal h)) := by
  refine ⟨hc,?_⟩
  intro N b hN
  obtain ⟨k,f,e⟩ := reps N b hN
  let g := Hom.comp f (jointProj h k)
  have hg : Hom.comp g (toGen (diagonal h)) = b := by
    rw [comp_assoc, joint_proj_over]
    exact e
  exact ⟨g,hg,fun z hz => generated_maps_unique (hz.trans hg.symm)⟩

theorem generated_maps_into_generated {sig : Signature.{u}} {U M N : Algebra sig}
    {a : Hom U M} {b : Hom U N} (f : Hom M N) (e : Hom.comp f a = b)
    (s : sig.S) (x : M.C s) (hx : Generated a s x) :
    Generated b s (f.f s x) := by
  induction hx with
  | base s x =>
    have h := congrArg (fun g => g.f s x) e
    change f.f s (a.f s x) = b.f s x at h
    rw [h]
    exact Generated.base s x
  | operation o args d _ ih =>
    rw [f.op_pres]
    exact Generated.operation o _ (f.dom_pres o args d) ih

def liftGen {sig : Signature.{u}} {U M N : Algebra sig}
    {a : Hom U M} {b : Hom U N} (f : Hom M N) (e : Hom.comp f a = b) :
    Hom (Gen a) (Gen b) where
  f s x := ⟨f.f s x.val, generated_maps_into_generated f e s x.val x.property⟩
  dom_pres o a d := f.dom_pres o _ d
  op_pres := by
    intro o args d
    apply Subtype.ext
    exact f.op_pres o _ d

theorem liftGen_over {sig : Signature.{u}} {U M N : Algebra sig}
    {a : Hom U M} {b : Hom U N} (f : Hom M N) (e : Hom.comp f a = b) :
    Hom.comp (liftGen f e) (toGen a) = toGen b := by
  ext s x
  apply Subtype.ext
  exact congrArg (fun g => g.f s x) e

theorem conservative_retract {sig : Signature.{u}} {U A B : Algebra sig} {T : Type u}
    (tests : T → OldTest U) (a : Hom U A) (b : Hom U B)
    (f : Hom A B) (g : Hom B A) (ef : Hom.comp f a = b) (eg : Hom.comp g b = a)
    (ret : Hom.comp g f = Hom.id A) (hb : Conservative tests b) :
    Conservative tests a := by
  intro t
  constructor
  · intro x y e
    apply (hb t).1
    apply Subtype.ext
    have w := congrArg (fun z => Hom.comp f z.val) e
    change Hom.comp f (Hom.comp (Hom.comp a (tests t).j) x.val) =
      Hom.comp f (Hom.comp (Hom.comp a (tests t).j) y.val) at w
    simp only [←comp_assoc,ef] at w
    exact w
  · intro x
    let x' : newFiber (tests t) b := ⟨Hom.comp f x.val,by
      rw [comp_assoc,x.property,←comp_assoc,←comp_assoc,ef]⟩
    obtain ⟨old,ho⟩ := (hb t).2 x'
    refine ⟨old,?_⟩
    apply Subtype.ext
    have w := congrArg (fun z => Hom.comp g z.val) ho
    change Hom.comp g (Hom.comp (Hom.comp b (tests t).j) old.val) =
      Hom.comp g (Hom.comp f x.val) at w
    simp only [←comp_assoc,eg,ret] at w
    exact w

theorem initial_forces_consensus {sig : Signature.{u}} {U I : Algebra sig} {K T : Type u}
    {M : K → Algebra sig} (h : ∀ k, Hom U (M k)) (tests : T → OldTest U)
    (reps : ∀ (N : Algebra sig) (b : Hom U N), Conservative tests b →
      ∃ k, ∃ f : Hom (M k) N, Hom.comp f (h k) = b)
    (hc : ∀ k, Conservative tests (h k)) (a : Hom U I) (ini : Initial tests a) :
    Conservative tests (toGen (diagonal h)) := by
  classical
  obtain ⟨tt,e_to,_⟩ := ini.2 (Gen a) (toGen a) (conserve_generated tests a ini.1)
  have fam (k : K) : ∃ f : Hom I (M k), Hom.comp f a = h k :=
    (ini.2 _ _ (hc k)).exists
  choose f hf using fam
  have e : Hom.comp (diagonal f) a = diagonal h := by
    ext s x
    funext k
    exact congrArg (fun g => g.f s x) (hf k)
  let j := Hom.comp (liftGen (diagonal f) e) tt
  have ej : Hom.comp j a = toGen (diagonal h) := by
    rw [comp_assoc,e_to,liftGen_over]
  obtain ⟨k,r,er⟩ := reps I a ini.1
  let p := Hom.comp r (jointProj h k)
  have ep : Hom.comp p (toGen (diagonal h)) = a := by
    rw [comp_assoc,joint_proj_over,er]
  have ret : Hom.comp j p = Hom.id (Gen (diagonal h)) := by
    apply generated_maps_unique
    rw [comp_assoc,ep,ej]
    rfl
  exact conservative_retract tests _ _ p j ep ej ret ini.1

theorem universal_conservative_completion {sig : Signature.{u}} {U : Algebra sig} {K T : Type u}
    [Nonempty K] {M : K → Algebra sig} (h : ∀ k, Hom U (M k)) (tests : T → OldTest U)
    (reps : ∀ (N : Algebra sig) (b : Hom U N), Conservative tests b →
      ∃ k, ∃ f : Hom (M k) N, Hom.comp f (h k) = b)
    (hc : ∀ k, Conservative tests (h k)) :
    (∃ (I : Algebra sig) (a : Hom U I), Initial tests a) ↔ CommonLabels h tests := by
  constructor
  · rintro ⟨I,a,ini⟩
    exact (consensus_iff h tests hc).mp (initial_forces_consensus h tests reps hc a ini)
  · intro hl
    exact ⟨_,_,consensus_initial h tests reps ((consensus_iff h tests hc).mpr hl)⟩


def Admissible {sig : Signature.{u}} {U M : Algebra sig} {T : Type u}
    (L : Algebra sig → Prop) (tests : T → OldTest U) (h : Hom U M) : Prop :=
  L M ∧ Conservative tests h

def InitialAllowed {sig : Signature.{u}} {U I : Algebra sig} {T : Type u}
    (L : Algebra sig → Prop) (tests : T → OldTest U) (a : Hom U I) : Prop :=
  Admissible L tests a ∧ ∀ (N : Algebra sig) (b : Hom U N), Admissible L tests b →
    ∃! f : Hom I N, Hom.comp f a = b

/-- The actual doctrine may prescribe additional laws. Their closure
    under the generated substructure and the relevant product is explicit. -/
theorem universal_completion_in_doctrine {sig : Signature.{u}} {U : Algebra sig} {K T : Type u}
    [Nonempty K] {M : K → Algebra sig} (h : ∀ k, Hom U (M k))
    (L : Algebra sig → Prop) (tests : T → OldTest U)
    (genLaw : ∀ (N : Algebra sig) (b : Hom U N), L N → L (Gen b))
    (prodLaw : (∀ k, L (M k)) → L (Product M))
    (reps : ∀ (N : Algebra sig) (b : Hom U N), Admissible L tests b →
      ∃ k, ∃ f : Hom (M k) N, Hom.comp f (h k) = b)
    (hc : ∀ k, Admissible L tests (h k)) :
    (∃ (I : Algebra sig) (a : Hom U I), InitialAllowed L tests a) ↔ CommonLabels h tests := by
  have genAdm : ∀ (N : Algebra sig) (b : Hom U N), Admissible L tests b →
      Admissible L tests (toGen b) :=
    fun N b hh => ⟨genLaw N b hh.1,conserve_generated tests b hh.2⟩
  have lawG : L (Gen (diagonal h)) :=
    genLaw _ _ (prodLaw (fun k => (hc k).1))
  have jointCons : Conservative tests (toGen (diagonal h)) ↔ CommonLabels h tests :=
    consensus_iff h tests (fun k => (hc k).2)
  constructor
  · rintro ⟨I,a,ini⟩
    classical
    obtain ⟨tt,e_to,_⟩ := ini.2 (Gen a) (toGen a) (genAdm I a ini.1)
    have fam (k : K) : ∃ f : Hom I (M k), Hom.comp f a = h k :=
      (ini.2 _ _ (hc k)).exists
    choose f hf using fam
    have e : Hom.comp (diagonal f) a = diagonal h := by
      ext s x
      funext k
      exact congrArg (fun g => g.f s x) (hf k)
    let j := Hom.comp (liftGen (diagonal f) e) tt
    have ej : Hom.comp j a = toGen (diagonal h) := by
      rw [comp_assoc,e_to,liftGen_over]
    obtain ⟨k,r,er⟩ := reps I a ini.1
    let p := Hom.comp r (jointProj h k)
    have ep : Hom.comp p (toGen (diagonal h)) = a := by
      rw [comp_assoc,joint_proj_over,er]
    have ret : Hom.comp j p = Hom.id (Gen (diagonal h)) := by
      apply generated_maps_unique
      rw [comp_assoc,ep,ej]
      rfl
    exact jointCons.mp (conservative_retract tests _ _ p j ep ej ret ini.1.2)
  · intro H
    refine ⟨_,_,⟨lawG,jointCons.mpr H⟩,?_⟩
    intro N b hN
    obtain ⟨k,f,e⟩ := reps N b hN
    let g := Hom.comp f (jointProj h k)
    have hg : Hom.comp g (toGen (diagonal h)) = b := by
      rw [comp_assoc,joint_proj_over]
      exact e
    exact ⟨g,hg,fun z hz => generated_maps_unique (hz.trans hg.symm)⟩

end PalimpsestPartial
