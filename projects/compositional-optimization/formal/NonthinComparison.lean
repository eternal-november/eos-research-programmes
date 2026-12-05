import Mathlib

namespace Prism.Nonthin

universe u v w u' v' w' z

open Relation

def Connected {X : Type u} (r : X → X → Prop) : Prop :=
  Nonempty X ∧ ∀ x y, EqvGen r x y

theorem zigzag_map {X : Type u} {Y : Type v} {r : X → X → Prop}
    {s : Y → Y → Prop} (p : X → Y)
    (h : ∀ x y, r x y → s (p x) (p y)) {x y : X}
    (e : EqvGen r x y) : EqvGen s (p x) (p y) := by
  induction e with
  | rel x y a => exact .rel _ _ (h x y a)
  | refl x => exact .refl _
  | symm x y a ih => exact .symm _ _ ih
  | trans x y z a b ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem zigzag_constant {X : Type u} {Y : Type v} {r : X → X → Prop}
    (p : X → Y) (h : ∀ x y, r x y → p x = p y)
    {x y : X} (e : EqvGen r x y) : p x = p y := by
  induction e with
  | rel x y a => exact h x y a
  | refl x => rfl
  | symm x y a ih => exact ih.symm
  | trans x y z a b ih₁ ih₂ => exact ih₁.trans ih₂

def componentMap {X : Type u} {Y : Type v} (r : X → X → Prop)
    (p : X → Y) (h : ∀ x y, r x y → p x = p y) :
    Quotient (EqvGen.setoid r) → Y :=
  Quotient.lift p (fun _ _ e => zigzag_constant p h e)

theorem componentMap_surj {X : Type u} {Y : Type v} {r : X → X → Prop}
    (p : X → Y) (h : ∀ x y, r x y → p x = p y) :
    Function.Surjective (componentMap r p h) ↔ Function.Surjective p := by
  constructor
  · intro H y
    obtain ⟨q,hq⟩ := H y
    exact Quotient.inductionOn q (fun x hx => ⟨x,hx⟩) hq
  · intro H y
    obtain ⟨x,hx⟩ := H y
    exact ⟨Quotient.mk _ x,hx⟩

theorem componentMap_inj {X : Type u} {Y : Type v} {r : X → X → Prop}
    (p : X → Y) (h : ∀ x y, r x y → p x = p y) :
    Function.Injective (componentMap r p h) ↔
      ∀ x y, p x = p y → EqvGen r x y := by
  constructor
  · intro H x y hp
    exact Quotient.exact (H (a₁ := Quotient.mk _ x) (a₂ := Quotient.mk _ y) hp)
  · intro H a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        intro eq
        exact Quotient.sound (H x y eq)

theorem componentMap_bij_iff_fibres {X : Type u} {Y : Type v}
    {r : X → X → Prop} (p : X → Y) (h : ∀ x y, r x y → p x = p y) :
    Function.Bijective (componentMap r p h) ↔
      (∀ y, ∃ x, p x = y) ∧ (∀ x x', p x = p x' → EqvGen r x x') := by
  rw [Function.Bijective, componentMap_inj, componentMap_surj]
  exact and_comm

theorem zigzag_lift {X : Type u} {Y : Type v}
    {r : X → X → Prop} {s : Y → Y → Prop} (p : X → Y)
    (hf : ∀ a b, p a = p b → EqvGen r a b)
    (he : ∀ y z, s y z → ∃ a b, p a = y ∧ p b = z ∧ r a b)
    (hsurj : Function.Surjective p)
    {y z : Y} (path : EqvGen s y z) :
      ∀ a b, p a = y → p b = z → EqvGen r a b := by
  induction path with
  | rel y z edge =>
    rintro a b ha hb
    obtain ⟨a',b',ha',hb',h⟩ := he y z edge
    exact .trans _ _ _ (hf a a' (ha.trans ha'.symm))
      (.trans _ _ _ (.rel _ _ h) (hf b' b (hb'.trans hb.symm)))
  | refl y =>
    intro a b ha hb
    exact hf a b (ha.trans hb.symm)
  | symm y z path ih =>
    intro a b ha hb
    exact .symm _ _ (ih b a hb ha)
  | trans y z w p₁ p₂ ih₁ ih₂ =>
    intro a b ha hb
    obtain ⟨c,hc⟩ := hsurj z
    exact .trans _ _ _ (ih₁ a c ha hc) (ih₂ c b hc hb)

theorem connected_quotient_iff {X : Type u} {Y : Type v}
    {r : X → X → Prop} {s : Y → Y → Prop} (p : X → Y)
    (hmap : ∀ a b, r a b → s (p a) (p b))
    (hf : ∀ a b, p a = p b → EqvGen r a b)
    (he : ∀ y z, s y z → ∃ a b, p a = y ∧ p b = z ∧ r a b)
    (hsurj : Function.Surjective p) : Connected r ↔ Connected s := by
  constructor
  · rintro ⟨⟨a⟩,h⟩
    refine ⟨⟨p a⟩,?_⟩
    intro y z
    obtain ⟨b,rfl⟩ := hsurj y
    obtain ⟨c,rfl⟩ := hsurj z
    exact zigzag_map p hmap (h b c)
  · rintro ⟨⟨y⟩,h⟩
    obtain ⟨a,ha⟩ := hsurj y
    refine ⟨⟨a⟩,?_⟩
    intro b c
    exact zigzag_lift p hf he hsurj (h (p b) (p c)) b c rfl rfl

-- A small category represented by one arrow carrier; multiplication on noncomposable pairs is unused.
structure NativeCat where
  O : Type u
  A : Type v
  s : A → O
  t : A → O
  idn : O → A
  mul : A → A → A
  sid : ∀ x, s (idn x) = x
  tid : ∀ x, t (idn x) = x
  smul : ∀ f g, t f = s g → s (mul f g) = s f
  tmul : ∀ f g, t f = s g → t (mul f g) = t g
  lid : ∀ f, mul (idn (s f)) f = f
  rid : ∀ f, mul f (idn (t f)) = f
  assoc : ∀ f g h, t f = s g → t g = s h →
    mul (mul f g) h = mul f (mul g h)

structure NativeFun (C : NativeCat.{u,v}) (D : NativeCat.{u',v'}) where
  O : C.O → D.O
  A : C.A → D.A
  src : ∀ f, D.s (A f) = O (C.s f)
  tgt : ∀ f, D.t (A f) = O (C.t f)
  ident : ∀ x, A (C.idn x) = D.idn (O x)
  comp : ∀ f g, C.t f = C.s g → A (C.mul f g) = D.mul (A f) (A g)

namespace NativeFun

variable {C : NativeCat.{u,v}} {D : NativeCat.{u',v'}}
variable {E : NativeCat.{w,w'}}

def thenF (F : NativeFun C D) (G : NativeFun D E) : NativeFun C E where
  O := G.O ∘ F.O
  A := G.A ∘ F.A
  src f := by simp [Function.comp_apply, F.src, G.src]
  tgt f := by simp [Function.comp_apply, F.tgt, G.tgt]
  ident x := by simp [Function.comp_apply,F.ident,G.ident]
  comp f g h := by
    simp only [Function.comp_apply,F.comp f g h]
    apply G.comp
    rw [F.tgt,F.src,h]

structure Factor (F : NativeFun C D) (f : C.A) (g h : D.A) where
  a : C.A
  b : C.A
  sa : C.s a = C.s f
  tb : C.t b = C.t f
  middle : C.t a = C.s b
  combine : C.mul a b = f
  ga : F.A a = g
  hb : F.A b = h

theorem factor_ext {F : NativeFun C D} {f : C.A} {g h : D.A}
    {p q : Factor F f g h} (ha : p.a = q.a) (hb : p.b = q.b) : p = q := by
  cases p
  cases q
  congr

def Feasible (F : NativeFun C D) (f : C.A) (g h : D.A) : Prop :=
  D.s g = F.O (C.s f) ∧ D.t h = F.O (C.t f) ∧
  D.t g = D.s h ∧ D.mul g h = F.A f

theorem factor_feasible {F : NativeFun C D} {f : C.A} {g h : D.A}
    (p : Factor F f g h) : Feasible F f g h := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← p.ga,F.src,p.sa]
  · rw [← p.hb,F.tgt,p.tb]
  · calc
      D.t g = D.t (F.A p.a) := congrArg D.t p.ga.symm
      _ = F.O (C.t p.a) := F.tgt _
      _ = F.O (C.s p.b) := congrArg F.O p.middle
      _ = D.s (F.A p.b) := (F.src _).symm
      _ = D.s h := congrArg D.s p.hb
  · calc
      D.mul g h = D.mul (F.A p.a) (F.A p.b) := congrArg₂ D.mul p.ga.symm p.hb.symm
      _ = F.A (C.mul p.a p.b) := (F.comp _ _ p.middle).symm
      _ = F.A f := congrArg F.A p.combine

def Step {F : NativeFun C D} {f : C.A} {g h : D.A}
    (p q : Factor F f g h) : Prop :=
  ∃ v : C.A, C.s v = C.t p.a ∧ C.t v = C.t q.a ∧
    F.A v = D.idn (D.t g) ∧ C.mul p.a v = q.a ∧ C.mul v q.b = p.b

def Exact (F : NativeFun C D) : Prop :=
  ∀ f g h, Feasible F f g h → Connected (@Step _ _ F f g h)

def project (F : NativeFun C D) (G : NativeFun D E)
    {f : C.A} {g h : E.A} (p : Factor (F.thenF G) f g h) :
    Factor G (F.A f) g h where
  a := F.A p.a
  b := F.A p.b
  sa := by rw [F.src,F.src,p.sa]
  tb := by rw [F.tgt,F.tgt,p.tb]
  middle := by rw [F.tgt,F.src,p.middle]
  combine := by rw [← F.comp _ _ p.middle,p.combine]
  ga := p.ga
  hb := p.hb

theorem project_step (F : NativeFun C D) (G : NativeFun D E)
    {f : C.A} {g h : E.A} {p q : Factor (F.thenF G) f g h}
    (e : Step p q) : Step (F.project G p) (F.project G q) := by
  obtain ⟨v,hs,ht,hid,ha,hb⟩ := e
  refine ⟨F.A v,?_,?_,hid,?_,?_⟩
  · change D.s (F.A v) = D.t (F.A p.a)
    rw [F.src,F.tgt,hs]
  · change D.t (F.A v) = D.t (F.A q.a)
    rw [F.tgt,F.tgt,ht]
  · change D.mul (F.A p.a) (F.A v) = F.A q.a
    rw [← F.comp _ _ hs.symm,ha]
  · change D.mul (F.A v) (F.A q.b) = F.A p.b
    rw [← F.comp _ _ (ht.trans q.middle),hb]

def forgetFine (F : NativeFun C D) (G : NativeFun D E)
    {f : C.A} {i j : D.A} {g h : E.A}
    (hi : G.A i = g) (hj : G.A j = h)
    (p : Factor F f i j) : Factor (F.thenF G) f g h where
  a := p.a
  b := p.b
  sa := p.sa
  tb := p.tb
  middle := p.middle
  combine := p.combine
  ga := by change G.A (F.A p.a) = g; rw [p.ga,hi]
  hb := by change G.A (F.A p.b) = h; rw [p.hb,hj]

theorem forget_step (F : NativeFun C D) (G : NativeFun D E)
    {f : C.A} {i j : D.A} {g h : E.A}
    (hi : G.A i = g) (hj : G.A j = h)
    {p q : Factor F f i j} (e : Step p q) :
    Step (F.forgetFine G hi hj p) (F.forgetFine G hi hj q) := by
  obtain ⟨v,hs,ht,hid,ha,hb⟩ := e
  refine ⟨v,hs,ht,?_,ha,hb⟩
  change G.A (F.A v) = E.idn (E.t g)
  rw [hid,G.ident,← hi,G.tgt]

theorem project_surj (F : NativeFun C D) (G : NativeFun D E)
    (hx : Exact F) (f : C.A) (g h : E.A) :
    Function.Surjective (F.project G (f := f) (g := g) (h := h)) := by
  intro y
  have hf : Feasible F f y.a y.b := by
    exact ⟨by rw [y.sa,F.src],by rw [y.tb,F.tgt],y.middle,y.combine⟩
  obtain ⟨⟨p⟩,hc⟩ := hx f y.a y.b hf
  refine ⟨F.forgetFine G y.ga y.hb p,?_⟩
  exact factor_ext p.ga p.hb

theorem project_fibre_connected (F : NativeFun C D) (G : NativeFun D E)
    (hx : Exact F) {f : C.A} {g h : E.A}
    (p q : Factor (F.thenF G) f g h)
    (eq : F.project G p = F.project G q) : EqvGen Step p q := by
  have ea : F.A p.a = F.A q.a := congrArg Factor.a eq
  have eb : F.A p.b = F.A q.b := congrArg Factor.b eq
  let pp : Factor F f (F.A p.a) (F.A p.b) :=
    ⟨p.a,p.b,p.sa,p.tb,p.middle,p.combine,rfl,rfl⟩
  let qq : Factor F f (F.A p.a) (F.A p.b) :=
    ⟨q.a,q.b,q.sa,q.tb,q.middle,q.combine,ea.symm,eb.symm⟩
  have path := (hx _ _ _ (factor_feasible pp)).2 pp qq
  have lift := zigzag_map (F.forgetFine G p.ga p.hb)
    (fun _ _ e => F.forget_step G p.ga p.hb e) path
  have hpp : F.forgetFine G p.ga p.hb pp = p := factor_ext rfl rfl
  have hqq : F.forgetFine G p.ga p.hb qq = q := factor_ext rfl rfl
  rwa [hpp,hqq] at lift

-- Edge lifting uses two independent binary factorization obligations, not a choice of a global lift.
theorem project_edge_lift (F : NativeFun C D) (G : NativeFun D E)
    (hx : Exact F) {f : C.A} {g h : E.A}
    {y z : Factor G (F.A f) g h} (e : Step y z) :
    ∃ p q : Factor (F.thenF G) f g h,
      F.project G p = y ∧ F.project G q = z ∧ Step p q := by
  obtain ⟨v,hs,ht,hid,ha,hb⟩ := e
  have hfy : Feasible F f y.a y.b :=
    ⟨by rw [y.sa,F.src],by rw [y.tb,F.tgt],y.middle,y.combine⟩
  obtain ⟨⟨r⟩,hr⟩ := hx _ _ _ hfy
  have hf2 : Feasible F r.b v z.b := by
    refine ⟨?_,?_,ht.trans z.middle,?_⟩
    · calc
        D.s v = D.t y.a := hs
        _ = D.t (F.A r.a) := congrArg D.t r.ga.symm
        _ = F.O (C.t r.a) := F.tgt _
        _ = F.O (C.s r.b) := congrArg F.O r.middle
    · calc
        D.t z.b = D.t (F.A f) := z.tb
        _ = D.t y.b := y.tb.symm
        _ = D.t (F.A r.b) := congrArg D.t r.hb.symm
        _ = F.O (C.t r.b) := F.tgt _
    · rw [hb,r.hb]
  obtain ⟨⟨s⟩,ht2⟩ := hx _ _ _ hf2
  have match₁ : C.t r.a = C.s s.a := r.middle.trans s.sa.symm
  have match₂ : C.t (C.mul r.a s.a) = C.s s.b := (C.tmul _ _ match₁).trans s.middle
  have hqgrade : F.A (C.mul r.a s.a) = z.a := by
    rw [F.comp _ _ match₁,r.ga,s.ga,ha]
  let p := F.forgetFine G y.ga y.hb r
  let q : Factor (F.thenF G) f g h := {
    a := C.mul r.a s.a
    b := s.b
    sa := (C.smul _ _ match₁).trans r.sa
    tb := s.tb.trans r.tb
    middle := match₂
    combine := by rw [C.assoc _ _ _ match₁ s.middle,s.combine,r.combine]
    ga := by change G.A (F.A (C.mul r.a s.a)) = g; rw [hqgrade,z.ga]
    hb := by change G.A (F.A s.b) = h; rw [s.hb,z.hb] }
  refine ⟨p,q, factor_ext r.ga r.hb, factor_ext hqgrade s.hb,?_⟩
  refine ⟨s.a,match₁.symm,?_,?_,rfl,s.combine⟩
  · exact (C.tmul _ _ match₁).symm
  · change G.A (F.A s.a) = E.idn (E.t g)
    rw [s.ga,hid]

theorem relative_factor_connected_iff
    (F : NativeFun C D) (G : NativeFun D E) (hx : Exact F)
    (f : C.A) (g h : E.A) :
    Connected (@Step _ _ (F.thenF G) f g h) ↔
      Connected (@Step _ _ G (F.A f) g h) := by
  apply connected_quotient_iff (F.project G)
  · intro _ _ e
    exact F.project_step G e
  · exact F.project_fibre_connected G hx
  · intro _ _ e
    exact F.project_edge_lift G hx e
  · exact F.project_surj G hx f g h

theorem compositional_exact_iff_relative
    (F : NativeFun C D) (G : NativeFun D E) (hx : Exact F) :
    Exact (F.thenF G) ↔
      ∀ f g h, Feasible G (F.A f) g h →
        Connected (@Step _ _ G (F.A f) g h) := by
  have same (f : C.A) (g h : E.A) :
      Feasible (F.thenF G) f g h ↔ Feasible G (F.A f) g h := by
    simp only [Feasible,thenF,Function.comp_apply,F.src,F.tgt]
  constructor
  · intro H f g h hf
    exact (F.relative_factor_connected_iff G hx f g h).1 (H f g h ((same f g h).2 hf))
  · intro H f g h hf
    exact (F.relative_factor_connected_iff G hx f g h).2 (H f g h ((same f g h).1 hf))

theorem exact_composite (F : NativeFun C D) (G : NativeFun D E)
    (hf : Exact F) (hg : Exact G) : Exact (F.thenF G) :=
  (F.compositional_exact_iff_relative G hf).2 (fun f g h e => hg (F.A f) g h e)

theorem exact_coarse_of_surj (F : NativeFun C D) (G : NativeFun D E)
    (hf : Exact F) (hs : Function.Surjective F.A) (hc : Exact (F.thenF G)) :
    Exact G := by
  intro f g h e
  obtain ⟨a,rfl⟩ := hs f
  exact (F.compositional_exact_iff_relative G hf).1 hc a g h e

end NativeFun

-- The curried arrow-probe check really needs the varying-object action on the other arrow.
section Curried
variable {C : NativeCat.{u,v}} {D : NativeCat.{u',v'}} {E : NativeCat.{w,w'}}

structure MixedFunctor (C : NativeCat.{u,v}) (D : NativeCat.{u',v'})
    (E : NativeCat.{w,w'}) where
  O : C.O → D.O → E.O
  A : C.A → D.A → E.A
  sA : ∀ a b, E.s (A a b) = O (C.s a) (D.s b)
  tA : ∀ a b, E.t (A a b) = O (C.t a) (D.t b)
  ids : ∀ x y, A (C.idn x) (D.idn y) = E.idn (O x y)
  comp : ∀ a a' b b', C.t a = C.s a' → D.t b = D.s b' →
    A (C.mul a a') (D.mul b b') = E.mul (A a b) (A a' b')

namespace MixedFunctor

theorem decompose_left (M : MixedFunctor C D E) (a : C.A) (b : D.A) :
    M.A a b =
      E.mul (M.A a (D.idn (D.s b))) (M.A (C.idn (C.t a)) b) := by
  rw [← M.comp _ _ _ _ (C.sid _).symm (D.tid _),C.rid,D.lid]

theorem decompose_right (M : MixedFunctor C D E) (a : C.A) (b : D.A) :
    M.A a b =
      E.mul (M.A (C.idn (C.s a)) b) (M.A a (D.idn (D.t b))) := by
  rw [← M.comp _ _ _ _ (C.tid _) (D.sid _).symm,C.lid,D.rid]

theorem curry_left_eq (M : MixedFunctor C D E) {a a' : C.A}
    (hc : ∀ y, M.A a (D.idn y) = M.A a' (D.idn y))
    (ho : ∀ b, M.A (C.idn (C.t a)) b = M.A (C.idn (C.t a')) b) :
    ∀ b, M.A a b = M.A a' b := by
  intro b
  rw [M.decompose_left a b,M.decompose_left a' b,hc,ho]

theorem curry_right_eq (M : MixedFunctor C D E) {b b' : D.A}
    (hc : ∀ x, M.A (C.idn x) b = M.A (C.idn x) b')
    (ho : ∀ a, M.A a (D.idn (D.t b)) = M.A a (D.idn (D.t b'))) :
    ∀ a, M.A a b = M.A a b' := by
  intro a
  rw [M.decompose_right a b,M.decompose_right a b',hc,ho]

theorem curry_mixed_eq (M : MixedFunctor C D E)
    {a a' : C.A} {b b' : D.A}
    (hc : ∀ y, M.A a (D.idn y) = M.A a' (D.idn y))
    (ho : ∀ d, M.A (C.idn (C.t a)) d = M.A (C.idn (C.t a')) d)
    (hd : ∀ x, M.A (C.idn x) b = M.A (C.idn x) b')
    (ht : ∀ c, M.A c (D.idn (D.t b)) = M.A c (D.idn (D.t b'))) :
    M.A a b = M.A a' b' :=
  (M.curry_left_eq hc ho b).trans (M.curry_right_eq hd ht a')

end MixedFunctor
end Curried

section Balanced
variable {X : Type u} {Y : Type v} {Z : Type w} {r : X → X → Prop}

theorem balanced_factor_unique (p : X → Y) (hs : Function.Surjective p)
    (hc : ∀ a b, p a = p b → EqvGen r a b)
    (w : X → Z) (hw : ∀ a b, r a b → w a = w b) :
    ∃! v : Y → Z, ∀ a, v (p a) = w a := by
  classical
  let v : Y → Z := fun y => w (Classical.choose (hs y))
  have hv : ∀ a, v (p a) = w a := by
    intro a
    exact zigzag_constant w hw (hc _ _ (Classical.choose_spec (hs (p a))))
  refine ⟨v,hv,?_⟩
  intro v' hv'
  funext y
  obtain ⟨a,rfl⟩ := hs y
  exact (hv' a).trans (hv a).symm

theorem balanced_iff_factors (p : X → Y) (hs : Function.Surjective p)
    (hm : ∀ a b, r a b → p a = p b)
    (hc : ∀ a b, p a = p b → EqvGen r a b) (w : X → Z) :
    (∀ a b, r a b → w a = w b) ↔ ∃! v : Y → Z, ∀ a, v (p a) = w a := by
  constructor
  · exact balanced_factor_unique p hs hc w
  · rintro ⟨v,hv,-⟩ a b e
    rw [← hv a,← hv b,hm a b e]

def fineComponent (p : X → Y) :=
  Quotient (EqvGen.setoid (fun a b : X => r a b ∧ p a = p b))

def componentProjection (p : X → Y) (a : X) : fineComponent (r := r) p :=
  Quotient.mk _ a

def componentEdge (p : X → Y) (x y : fineComponent (r := r) p) : Prop :=
  ∃ a b, componentProjection (r := r) p a = x ∧
    componentProjection (r := r) p b = y ∧ r a b

theorem connected_component_reduction (p : X → Y) :
    Connected r ↔ Connected (componentEdge (r := r) p) := by
  apply connected_quotient_iff (componentProjection (r := r) p)
  · intro a b e
    exact ⟨a,b,rfl,rfl,e⟩
  · intro a b e
    exact (Quotient.exact e : EqvGen (fun a b => r a b ∧ p a = p b) a b).mono
      (fun _ _ h => h.1)
  · intro a b e
    exact e
  · intro q
    exact Quotient.inductionOn q (fun a => ⟨a,rfl⟩)

theorem restricted_fibre_exact {A : Type z} (p : X → Y)
    (hs : Function.Surjective p) (q : A → Y) :
    ∀ a, ∃ x, p x = q a := fun a => hs (q a)

def pullbackRecord {A : Type z} (p : X → Y) (q : A → Y) :=
  { x : X × A // p x.1 = q x.2 }

def fibre {A : Type z} {B : Type w} (s : A → B) (b : B) := { a : A // s a = b }

def pullbackFibreEquiv {A : Type z} (p : X → Y) (q : A → Y) (a : A) :
    { w : pullbackRecord p q // w.val.2 = a } ≃ { x : X // p x = q a } where
  toFun w := ⟨w.val.val.1,w.val.property.trans (congrArg q w.property)⟩
  invFun x := ⟨⟨(x.val,a),x.property⟩,rfl⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl w.property.symm
  right_inv x := rfl

end Balanced

section Optimization

variable {X : Type u} {Y : Type v} [Preorder Y]

def Coinitial (p : X → Y) : Prop := ∀ y, ∃ x, p x ≤ y

theorem coinitial_iff_monotone_tests (p : X → Y) :
    Coinitial p ↔
      ∀ P : Y → Prop, (∀ a b, a ≤ b → P a → P b) →
        ((∀ x, P (p x)) ↔ ∀ y, P y) := by
  constructor
  · intro h P hmono
    constructor
    · intro hall y
      obtain ⟨x,hx⟩ := h y
      exact hmono _ _ hx (hall x)
    · exact fun h x => h (p x)
  · classical
    intro h y
    by_contra hn
    let P : Y → Prop := fun y' => ¬ y' ≤ y
    have hm : ∀ a b, a ≤ b → P a → P b := by
      intro a b hab ha hb
      exact ha (hab.trans hb)
    have hall : ∀ x, P (p x) := by
      intro x hx
      exact hn ⟨x,hx⟩
    exact (h P hm).1 hall y le_rfl

theorem coinitial_inf {L : Type w} [CompleteLattice L]
    (p : X → Y) (h : Coinitial p) (v : Y → L) (hv : Monotone v) :
    (⨅ x, v (p x)) = ⨅ y, v y := by
  apply le_antisymm
  · apply le_iInf
    intro y
    obtain ⟨x,hx⟩ := h y
    exact (iInf_le _ x).trans (hv hx)
  · apply le_iInf
    intro x
    exact iInf_le _ (p x)

theorem coinitial_attained {L : Type w} [Preorder L]
    (p : X → Y) (h : Coinitial p) (f : Y → L) (hf : Monotone f)
    {y : Y} (hy : ∀ y', f y ≤ f y') :
    ∃ x, f (p x) ≤ f y ∧ f y ≤ f (p x) := by
  obtain ⟨x,hx⟩ := h y
  exact ⟨x,hf hx,hy _⟩

def MinimalY (y : Y) := ∀ y', y' ≤ y → y ≤ y'
def MinimalImage (p : X → Y) (x : X) := ∀ z, p z ≤ p x → p x ≤ p z

theorem coinitial_pareto (p : X → Y) (h : Coinitial p) (x : X) :
    MinimalImage p x ↔ MinimalY (p x) := by
  constructor
  · intro hx y hy
    obtain ⟨z,hz⟩ := h y
    exact (hx z (hz.trans hy)).trans hz
  · intro hx z hz
    exact hx (p z) hz

theorem coinitial_pareto_representative (p : X → Y) (h : Coinitial p)
    {y : Y} (hy : MinimalY y) :
    ∃ x, MinimalImage p x ∧ p x ≤ y ∧ y ≤ p x := by
  obtain ⟨x,hx⟩ := h y
  have hrev := hy _ hx
  refine ⟨x,?_,hx,hrev⟩
  intro z hz
  exact hx.trans (hy _ (hz.trans hx))

theorem all_minimal_witnesses_requires_surj (p : X → Y)
    (h : ∀ f : Y → ℕ, Monotone f →
      ∀ y, (∀ z, f y ≤ f z) → ∃ x, p x = y) : Function.Surjective p :=
  fun y => h (fun _ => 0) (fun _ _ _ => le_rfl) y (fun _ => le_rfl)

end Optimization

section JointRepair
variable {X : Type u} {R : X → X → Prop}

theorem connected_of_surj_map {Y : Type v} {S : Y → Y → Prop}
    (p : X → Y) (hp : Function.Surjective p)
    (he : ∀ a b, R a b → S (p a) (p b))
    (hc : Connected R) : Connected S := by
  obtain ⟨⟨x⟩,h⟩ := hc
  refine ⟨⟨p x⟩,?_⟩
  intro a b
  obtain ⟨x,rfl⟩ := hp a
  obtain ⟨y,rfl⟩ := hp b
  exact zigzag_map p he (h x y)

def JointVertex (P Q : X → Prop) := {x : X // P x ∧ Q x}
def JointEdge {P Q : X → Prop} (EP EQ : X → X → Prop)
    (a b : JointVertex P Q) := EP a.val b.val ∧ EQ a.val b.val

theorem joint_repair_connected
    (P Q : X → Prop) (EP EQ : X → X → Prop)
    (l r : X → X)
    (hc : Connected R)
    (lp : ∀ x, P (l x))
    (rq : ∀ x, Q (r x))
    (le : ∀ a b, R a b → EP (l a) (l b))
    (er : ∀ a b, EP a b → EQ (r a) (r b))
    (rp : ∀ x, P x → P (r x))
    (re : ∀ a b, EP a b → EP (r a) (r b))
    (fixl : ∀ x, P x → l x = x)
    (fixr : ∀ x, Q x → r x = x) :
    Connected (JointEdge (P := P) (Q := Q) EP EQ) := by
  let f : X → JointVertex P Q := fun x => ⟨r (l x),rp _ (lp x),rq _⟩
  refine connected_of_surj_map f ?_ ?_ hc
  · intro z
    refine ⟨z.val, Subtype.ext ?_⟩
    change r (l z.val) = z.val
    rw [fixl _ z.property.1,fixr _ z.property.2]
  · intro a b e
    exact ⟨re _ _ (le a b e), er _ _ (le a b e)⟩

end JointRepair

-- A categorical obstruction to using only object-valued observations and fixed-object whiskers.
abbrev DiscTwo : NativeCat.{0,0} where
  O := Bool
  A := Bool
  s := id
  t := id
  idn := id
  mul := fun a _ => a
  sid _ := rfl
  tid _ := rfl
  smul _ _ _ := rfl
  tmul _ _ h := h
  lid _ := rfl
  rid _ := rfl
  assoc _ _ _ _ _ := rfl

abbrev GroupTwo : NativeCat.{0,0} where
  O := Unit
  A := ZMod 2
  s := fun _ => ()
  t := fun _ => ()
  idn := fun _ => 0
  mul := (· + ·)
  sid x := by cases x; rfl
  tid x := by cases x; rfl
  smul _ _ _ := rfl
  tmul _ _ _ := rfl
  lid f := zero_add f
  rid f := add_zero f
  assoc f g h _ _ := add_assoc f g h

def switchAction : MixedFunctor DiscTwo GroupTwo GroupTwo where
  O := fun _ _ => ()
  A := fun a b => if a then b else 0
  sA _ _ := rfl
  tA _ _ := rfl
  ids x y := by cases x <;> rfl
  comp a a' b b' ha _ := by
    change a = a' at ha
    subst a'
    change (if a then b+b' else 0) =
      (if a then b else 0) + (if a then b' else 0)
    cases a <;> simp

theorem switch_objects_equal :
    switchAction.O false () = switchAction.O true () := rfl

theorem ordinary_whisker_loses_switch :
    switchAction.A false (GroupTwo.idn ()) = switchAction.A true (GroupTwo.idn ()) := rfl

theorem curried_arrow_separates_switch :
    switchAction.A false (1 : ZMod 2) ≠ switchAction.A true (1 : ZMod 2) := by
  change (0 : ZMod 2) ≠ 1
  decide

end Prism.Nonthin
