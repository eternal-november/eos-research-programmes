import Mathlib
open CategoryTheory
namespace ProofRecord
universe u v w z
section Family
variable {C : Type u} [Category.{v} C]
variable {I : Type w} {J : Type z} {K : Type*}
def Terms (A : I → C) (X : C) := Σ i : I, A i ⟶ X
def generic (A : I → C) (i : I) : Terms A (A i) := ⟨i, 𝟙 _⟩
def post (A : I → C) {X Y : C} (f : X ⟶ Y) (t : Terms A X) : Terms A Y :=
  ⟨t.1, t.2 ≫ f⟩

theorem post_id (A : I → C) {X : C} (t : Terms A X) :
    post A (𝟙 X) t = t := by
  cases t with
  | mk i f => simp [post]
theorem post_comp (A : I → C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (t : Terms A X) : post A (f ≫ g) t = post A g (post A f t) := by
  cases t with
  | mk i h => simp [post, Category.assoc]
theorem post_generic (A : I → C) (i : I) {X : C} (f : A i ⟶ X) :
    post A f (generic A i) = (⟨i,f⟩ : Terms A X) := by
  simp [post,generic]

structure FamMap (A : I → C) (B : J → C) where
  tag : I → J
  leg : ∀ i, B (tag i) ⟶ A i
def FamMap.act {A : I → C} {B : J → C} (m : FamMap A B) {X : C} (t : Terms A X) :
    Terms B X := ⟨m.tag t.1,m.leg t.1 ≫ t.2⟩
def FamMap.generics {A : I → C} {B : J → C} (m : FamMap A B) (i : I) : Terms B (A i) :=
    ⟨m.tag i,m.leg i⟩
theorem act_generic {A : I → C} {B : J → C} (m : FamMap A B) (i : I) :
    m.act (generic A i) = m.generics i := by
  simp [FamMap.act,FamMap.generics,generic]
theorem act_post {A : I → C} {B : J → C} (m : FamMap A B) {X Y : C}
    (f : X ⟶ Y) (t : Terms A X) : m.act (post A f t) = post B f (m.act t) := by
  cases t with
  | mk i h => simp [FamMap.act,post,Category.assoc]
def ofGenerics {A : I → C} {B : J → C} (g : ∀ i, Terms B (A i)) : FamMap A B :=
  ⟨fun i => (g i).1,fun i => (g i).2⟩
theorem ofGenerics_act {A : I → C} {B : J → C} (g : ∀ i, Terms B (A i)) (i : I) {X : C}
    (f : A i ⟶ X) : (ofGenerics g).act (⟨i,f⟩ : Terms A X) = post B f (g i) := rfl
theorem natural_from_generic {A : I → C} {B : J → C}
    (h : ∀ X : C, Terms A X → Terms B X)
    (hn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t, h Y (post A f t) = post B f (h X t))
    (X : C) (t : Terms A X) :
    (ofGenerics (fun i => h (A i) (generic A i))).act t = h X t := by
  rcases t with ⟨i,f⟩
  rw [ofGenerics_act, ← hn f (generic A i),post_generic]
theorem generic_determines {A : I → C} {B : J → C} (m n : FamMap A B)
    (h : ∀ i,m.generics i = n.generics i) {X : C} (t : Terms A X) : m.act t = n.act t := by
  rcases t with ⟨i,f⟩
  rw [← post_generic A i f,act_post,act_post,act_generic,act_generic,h]
theorem generic_surj_iff {A : I → C} {B : J → C} (m : FamMap A B) :
    (∀ X : C, Function.Surjective (@FamMap.act _ _ _ _ _ _ m X)) ↔
      (∀ j,∃ t : Terms A (B j),m.act t = generic B j) := by
  constructor
  · intro h j
    exact h (B j) (generic B j)
  · intro h X t
    rcases t with ⟨j,f⟩
    obtain ⟨v,hv⟩ := h j
    exact ⟨post A f v,by rw [act_post,hv,post_generic]⟩
theorem generic_section {A : I → C} {B : J → C} (m : FamMap A B)
    (g : ∀ j, Terms A (B j)) (hg : ∀ j,m.act (g j)=generic B j)
    {X : C} (t : Terms B X) : m.act ((ofGenerics g).act t) = t := by
  rcases t with ⟨j,f⟩
  rw [ofGenerics_act,act_post,hg,post_generic]
theorem generic_section_exists {A : I → C} {B : J → C} (m : FamMap A B)
    (h : ∀ X : C, Function.Surjective (@FamMap.act _ _ _ _ _ _ m X)) :
    ∃ s : FamMap B A, ∀ (X : C) (t : Terms B X),m.act (s.act t)=t := by
  classical
  choose g hg using (generic_surj_iff m).1 h
  exact ⟨ofGenerics g,fun _ t => generic_section m g hg t⟩
theorem generic_mark_agreement {A : I → C} {B : J → C} {P : K → C}
    (s : FamMap B A) (p : FamMap P B) (l : FamMap P A)
    (h : ∀ k,s.act (p.generics k)=l.generics k)
    {X : C} (t : Terms P X) : s.act (p.act t)=l.act t := by
  rcases t with ⟨i,f⟩
  rw [← post_generic P i f,act_post,act_generic,act_post,h,act_post,act_generic]
end Family

section Presentation
variable {C : Type u} [Category.{v} C] {I : Type w} {J : Type z}
structure Relations (A : I → C) where
  R : Type*
  src : R → I
  tgt : R → I
  obj : R → C
  left : ∀ r,A (src r) ⟶ obj r
  right : ∀ r,A (tgt r) ⟶ obj r
def Relations.step {A : I → C} (P : Relations A) (X : C)
    (a b : Terms A X) : Prop :=
  ∃ r : P.R, ∃ f : P.obj r ⟶ X,
    a = ⟨P.src r,P.left r ≫ f⟩ ∧ b = ⟨P.tgt r,P.right r ≫ f⟩
def Relations.eqv {A : I → C} (P : Relations A) (X : C) :=
  Relation.EqvGen (P.step X)
theorem step_post {A : I → C} (P : Relations A) {X Y : C} {a b : Terms A X}
    (h : P.step X a b) (f : X ⟶ Y) : P.step Y (post A f a) (post A f b) := by
  obtain ⟨r,g,rfl,rfl⟩ := h
  exact ⟨r,g ≫ f,by simp [post,Category.assoc],by simp [post,Category.assoc]⟩
theorem eqv_post {A : I → C} (P : Relations A) {X Y : C} {a b : Terms A X}
    (h : P.eqv X a b) (f : X ⟶ Y) : P.eqv Y (post A f a) (post A f b) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (step_post P h f)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b h ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c h h' ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
def Relations.setoid {A : I → C} (P : Relations A) (X : C) : Setoid (Terms A X) where
  r := P.eqv X
  iseqv := ⟨fun a => Relation.EqvGen.refl a,
    fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩
def Records {A : I → C} (P : Relations A) (X : C) := Quotient (P.setoid X)
def record {A : I → C} (P : Relations A) {X : C} (t : Terms A X) : Records P X :=
  Quotient.mk _ t
def rgeneric {A : I → C} (P : Relations A) (i : I) : Records P (A i) :=
  record P (generic A i)
theorem record_sound {A : I → C} (P : Relations A) {X : C} {a b : Terms A X}
    (h : P.eqv X a b) : record P a = record P b := Quotient.sound h
theorem record_exact {A : I → C} (P : Relations A) {X : C} {a b : Terms A X}
    (h : record P a = record P b) : P.eqv X a b := Quotient.exact h
def rpost {A : I → C} (P : Relations A) {X Y : C} (f : X ⟶ Y) : Records P X → Records P Y :=
  Quotient.map (post A f) (fun _ _ h => eqv_post P h f)
theorem rpost_mk {A : I → C} (P : Relations A) {X Y : C} (f : X ⟶ Y) (t : Terms A X) :
    rpost P f (record P t) = record P (post A f t) := rfl
theorem rpost_id {A : I → C} (P : Relations A) {X : C} (x : Records P X) :
    rpost P (𝟙 X) x=x := by
  induction x using Quotient.inductionOn with
  | h t =>
    change rpost P (𝟙 X) (record P t) = record P t
    rw [rpost_mk,post_id]
theorem rpost_comp {A : I → C} (P : Relations A) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Records P X) : rpost P (f ≫ g) x = rpost P g (rpost P f x) := by
  induction x using Quotient.inductionOn with
  | h t =>
    change rpost P (f ≫ g) (record P t) = rpost P g (rpost P f (record P t))
    rw [rpost_mk,rpost_mk,rpost_mk,post_comp]
theorem rpost_generic {A : I → C} (P : Relations A) (i : I) {X : C}
    (f : A i ⟶ X) : rpost P f (rgeneric P i) = record P (⟨i,f⟩ : Terms A X) := by
  rw [rgeneric,rpost_mk,post_generic]
theorem raw_relation {A : I → C} (P : Relations A) (r : P.R) :
    rpost P (P.left r) (rgeneric P (P.src r)) =
      rpost P (P.right r) (rgeneric P (P.tgt r)) := by
  rw [rpost_generic,rpost_generic]
  apply record_sound P
  apply Relation.EqvGen.rel
  exact ⟨r,𝟙 _,by simp,by simp⟩
variable {A : I → C} {B : J → C} (P : Relations A) (Q : Relations B)
def Values := ∀ i, Records Q (A i)
def respects (v : Values Q (A:=A)) : Prop :=
  ∀ r : P.R, rpost Q (P.left r) (v (P.src r)) = rpost Q (P.right r) (v (P.tgt r))
def rawEval (v : Values Q (A:=A)) {X : C} (t : Terms A X) : Records Q X :=
  rpost Q t.2 (v t.1)
theorem rawEval_step (v : Values Q (A:=A)) (hv : respects P Q v) {X : C}
    {a b : Terms A X} (h : P.step X a b) : rawEval Q v a=rawEval Q v b := by
  obtain ⟨r,f,rfl,rfl⟩ := h
  simp only [rawEval,rpost_comp]
  rw [hv r]
theorem rawEval_eqv (v : Values Q (A:=A)) (hv : respects P Q v) {X : C}
    {a b : Terms A X} (h : P.eqv X a b) : rawEval Q v a=rawEval Q v b := by
  induction h with
  | rel a b h => exact rawEval_step P Q v hv h
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h h' ih ih' => exact ih.trans ih'
def eval (v : Values Q (A:=A)) (hv : respects P Q v) (X : C) :
    Records P X → Records Q X :=
  Quotient.lift (rawEval Q v) (fun _ _ h => rawEval_eqv P Q v hv h)
theorem eval_record (v : Values Q (A:=A)) (hv : respects P Q v) {X : C}
    (t : Terms A X) : eval P Q v hv X (record P t) = rawEval Q v t := rfl
theorem eval_generic (v : Values Q (A:=A)) (hv : respects P Q v) (i : I) :
    eval P Q v hv (A i) (rgeneric P i)=v i := by
  rw [rgeneric,eval_record]
  exact rpost_id Q (v i)
theorem eval_natural (v : Values Q (A:=A)) (hv : respects P Q v) {X Y : C}
    (f : X ⟶ Y) (t : Records P X) :
    eval P Q v hv Y (rpost P f t)=rpost Q f (eval P Q v hv X t) := by
  induction t using Quotient.inductionOn with
  | h t =>
    change eval P Q v hv Y (rpost P f (record P t))=rpost Q f (eval P Q v hv X (record P t))
    rw [rpost_mk,eval_record,eval_record]
    cases t with
    | mk i g => exact rpost_comp Q g f (v i)
theorem natural_respects (h : ∀ X : C,Records P X → Records Q X)
    (hn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,h Y (rpost P f t)=rpost Q f (h X t)) :
    respects P Q (fun i => h (A i) (rgeneric P i)) := by
  intro r
  rw [← hn (P.left r),← hn (P.right r),raw_relation]
theorem eval_unique (h : ∀ X : C,Records P X → Records Q X)
    (hn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,h Y (rpost P f t)=rpost Q f (h X t))
    (X : C) (t : Records P X) :
    eval P Q (fun i => h (A i) (rgeneric P i)) (natural_respects P Q h @hn) X t = h X t := by
  induction t using Quotient.inductionOn with
  | h t =>
    rcases t with ⟨i,f⟩
    change eval P Q (fun i => h (A i) (rgeneric P i)) (natural_respects P Q h @hn) X (record P ⟨i,f⟩) = h X (record P ⟨i,f⟩)
    rw [← rpost_generic P i f,eval_natural,eval_generic,hn]
theorem natural_eq_generic (h k : ∀ X : C, Records P X → Records Q X)
    (hn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,h Y (rpost P f t)=rpost Q f (h X t))
    (kn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,k Y (rpost P f t)=rpost Q f (k X t))
    (hg : ∀ i,h (A i) (rgeneric P i)=k (A i) (rgeneric P i))
    (X : C) (t : Records P X) : h X t=k X t := by
  induction t using Quotient.inductionOn with
  | h t =>
    rcases t with ⟨i,f⟩
    change h X (record P ⟨i,f⟩)=k X (record P ⟨i,f⟩)
    rw [← rpost_generic P i f,hn,kn,hg]
theorem natural_surj_generic (h : ∀ X : C, Records P X → Records Q X)
    (hn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,h Y (rpost P f t)=rpost Q f (h X t)) :
    (∀ X,Function.Surjective (h X)) ↔
      (∀ j,∃ x : Records P (B j),h (B j) x=rgeneric Q j) := by
  constructor
  · intro hs j
    exact hs (B j) (rgeneric Q j)
  · intro hg X t
    induction t using Quotient.inductionOn with
    | h t =>
      rcases t with ⟨j,f⟩
      obtain ⟨x,hx⟩ := hg j
      exact ⟨rpost P f x,by rw [hn,hx,rpost_generic]; rfl⟩
end Presentation
section GenericComparisons
variable {C : Type u} [Category.{v} C] {I : Type w} {J : Type z} {K : Type*}
variable {A : I → C} {B : J → C} (P : Relations A) (Q : Relations B)
variable (h : ∀ X : C, Records P X → Records Q X)
variable (hn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,h Y (rpost P f t)=rpost Q f (h X t))
include hn
theorem quotient_section_generics (g : Values P (A:=B)) (hg : respects Q P g)
    (hl : ∀ j,h (B j) (g j) = rgeneric Q j) (X : C) (t : Records Q X) :
    h X (eval Q P g hg X t)=t := by
  induction t using Quotient.inductionOn with
  | h t =>
    rcases t with ⟨j,f⟩
    change h X (eval Q P g hg X (record Q ⟨j,f⟩)) = record Q ⟨j,f⟩
    rw [← rpost_generic Q j f,eval_natural,eval_generic,hn,hl]
theorem quotient_section_iff :
    (∃ s : ∀ X : C,Records Q X → Records P X,
      (∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,s Y (rpost Q f t)=rpost P f (s X t)) ∧
      (∀ X t,h X (s X t)=t)) ↔
    (∃ g : Values P (A:=B), respects Q P g ∧ ∀ j,h (B j) (g j)=rgeneric Q j) := by
  constructor
  · rintro ⟨s,sn,hs⟩
    exact ⟨fun j => s (B j) (rgeneric Q j),natural_respects Q P s @sn,
      fun j=>hs (B j) (rgeneric Q j)⟩
  · rintro ⟨g,hg,hl⟩
    exact ⟨eval Q P g hg,fun f t=>eval_natural Q P g hg f t,
      fun X t=>quotient_section_generics P Q h @hn g hg hl X t⟩
theorem quotient_inverse_generics (k : ∀ X : C,Records Q X→Records P X)
    (kn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,k Y (rpost Q f t)=rpost P f (k X t))
    (hi : ∀ i,k (A i) (h (A i) (rgeneric P i))=rgeneric P i)
    (hj : ∀ j,h (B j) (k (B j) (rgeneric Q j))=rgeneric Q j) :
    (∀ X t,k X (h X t)=t) ∧ (∀ X t,h X (k X t)=t) := by
  constructor
  · intro X t
    exact natural_eq_generic P P (fun X t=>k X (h X t)) (fun _ t=>t)
      (fun f t=>by dsimp; rw [hn,kn]) (fun f t=>rfl) hi X t
  · intro X t
    exact natural_eq_generic Q Q (fun X t=>h X (k X t)) (fun _ t=>t)
      (fun f t=>by dsimp; rw [kn,hn]) (fun f t=>rfl) hj X t
theorem quotient_mark_test {D : K → C} (R : Relations D)
    (p : ∀ X : C,Records R X → Records P X)
    (q : ∀ X : C,Records R X → Records Q X)
    (pn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,p Y (rpost R f t)=rpost P f (p X t))
    (qn : ∀ {X Y : C}, (f : X ⟶ Y) → ∀ t,q Y (rpost R f t)=rpost Q f (q X t))
    (hm : ∀ i,h (D i) (p (D i) (rgeneric R i))=q (D i) (rgeneric R i))
    (X : C) (t : Records R X) : h X (p X t)=q X t :=
  natural_eq_generic R Q (fun X t=>h X (p X t)) q
    (fun f t => by dsimp; rw [pn,hn]) @qn hm X t

-- A weak cocone family carrying every actual equality derivation.
variable {L : Type*} (W : L → C)
variable (a b : ∀ l, Records P (W l))
omit hn in
theorem collision_cover_injective
    (hc : ∀ l,h (W l) (a l)=h (W l) (b l))
    (cover : ∀ (X : C) (x y : Records P X),h X x=h X y →
      ∃ l,∃ f : W l ⟶ X,rpost P f (a l)=x ∧ rpost P f (b l)=y) :
    (∀ X,Function.Injective (h X)) ↔ (∀ l,a l=b l) := by
  constructor
  · intro hin l
    exact hin (W l) (hc l)
  · intro hg X x y hxy
    obtain ⟨l,f,ha,hb⟩ := cover X x y hxy
    rw [← ha,← hb,hg]
end GenericComparisons

section Retract
variable {C : Type u} [Category.{v} C] {I : Type w}
variable {A : I → C} (P : Relations A) (i0 : I)
variable (k : ∀ i, A i0 ⟶ A i)
def stageRespects : Prop :=
  ∀ r : P.R,k (P.src r) ≫ P.left r=k (P.tgt r) ≫ P.right r
def stageRaw {X : C} (t : Terms A X) : A i0 ⟶ X := k t.1 ≫ t.2
theorem stageRaw_step (hr : stageRespects P i0 k) {X : C} {a b : Terms A X}
    (h : P.step X a b) : stageRaw i0 k a=stageRaw i0 k b := by
  obtain ⟨r,f,rfl,rfl⟩ := h
  simp only [stageRaw,← Category.assoc]
  rw [hr r]
theorem stageRaw_eqv (hr : stageRespects P i0 k) {X : C} {a b : Terms A X}
    (h : P.eqv X a b) : stageRaw i0 k a=stageRaw i0 k b := by
  induction h with
  | rel a b h => exact stageRaw_step P i0 k hr h
  | refl _ => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h h' ih ih' => exact ih.trans ih'
def stageSection (hr : stageRespects P i0 k) {X : C} :
    Records P X → (A i0 ⟶ X) :=
  Quotient.lift (stageRaw i0 k) (fun _ _ h=>stageRaw_eqv P i0 k hr h)
def stageToRecord {X : C} (f : A i0 ⟶ X) : Records P X :=
  record P ⟨i0,f⟩
theorem stageSection_record (hr : stageRespects P i0 k) {X : C} (t : Terms A X) :
    stageSection P i0 k hr (record P t)=stageRaw i0 k t := rfl
theorem stageSection_generic (hr : stageRespects P i0 k) (i : I) :
    stageSection P i0 k hr (rgeneric P i)=k i := by
  rw [rgeneric,stageSection_record]
  simp [stageRaw,generic]
theorem stageSection_post (hr : stageRespects P i0 k) {X Y : C} (f : X ⟶ Y)
    (t : Records P X) :
    stageSection P i0 k hr (rpost P f t)=stageSection P i0 k hr t ≫ f := by
  induction t using Quotient.inductionOn with
  | h t =>
    change stageSection P i0 k hr (rpost P f (record P t)) = stageSection P i0 k hr (record P t) ≫ f
    rw [rpost_mk,stageSection_record,stageSection_record]
    cases t with
    | mk i g => simp [stageRaw,post,Category.assoc]
theorem stageToRecord_post {X Y : C} (f : X ⟶ Y) (g : A i0 ⟶ X) :
    rpost P f (stageToRecord P i0 g)=stageToRecord P i0 (g ≫ f) := rfl
theorem stage_section (hr : stageRespects P i0 k)
    (hg : ∀ i,stageToRecord P i0 (k i)=rgeneric P i) {X : C} (t : Records P X) :
    stageToRecord P i0 (stageSection P i0 k hr t)=t := by
  induction t using Quotient.inductionOn with
  | h t =>
    rcases t with ⟨i,f⟩
    change stageToRecord P i0 (stageSection P i0 k hr (record P ⟨i,f⟩)) = record P ⟨i,f⟩
    rw [← rpost_generic P i f,stageSection_post,stageSection_generic,← stageToRecord_post,hg]
theorem stage_composite (hr : stageRespects P i0 k) {X : C} (f : A i0 ⟶ X) :
    stageSection P i0 k hr (stageToRecord P i0 f)=k i0 ≫ f := rfl
theorem stage_idempotent (hr : stageRespects P i0 k)
    (hg : ∀ i,stageToRecord P i0 (k i)=rgeneric P i) :
    k i0 ≫ k i0=k i0 := by
  have h := congrArg (stageSection P i0 k hr) (hg i0)
  rwa [stage_composite,stageSection_generic] at h
theorem stage_image_fixed (hr : stageRespects P i0 k)
    (hg : ∀ i,stageToRecord P i0 (k i)=rgeneric P i) {X : C} (t : Records P X) :
    k i0 ≫ stageSection P i0 k hr t=stageSection P i0 k hr t := by
  have h := congrArg (stageSection P i0 k hr) (stage_section P i0 k hr hg t)
  rwa [stage_composite] at h
variable (D : C) (r : A i0 ⟶ D) (s : D ⟶ A i0)
def toRepresentable (hr : stageRespects P i0 k) {X : C} (t : Records P X) : D ⟶ X :=
  s ≫ stageSection P i0 k hr t
def fromRepresentable {X : C} (f : D ⟶ X) : Records P X :=
  stageToRecord P i0 (r ≫ f)
theorem split_to_from (hr : stageRespects P i0 k)
    (he : r ≫ s = k i0) (hs : s ≫ r = 𝟙 D) {X : C} (f : D ⟶ X) :
    toRepresentable P i0 k D s hr (fromRepresentable P i0 D r f)=f := by
  rw [toRepresentable,fromRepresentable,stage_composite,← he]
  simp [← Category.assoc,hs]
theorem split_from_to (hr : stageRespects P i0 k)
    (hg : ∀ i,stageToRecord P i0 (k i)=rgeneric P i)
    (he : r ≫ s = k i0) {X : C} (t : Records P X) :
    fromRepresentable P i0 D r (toRepresentable P i0 k D s hr t)=t := by
  rw [fromRepresentable,toRepresentable,← Category.assoc,he,stage_image_fixed P i0 k hr hg,
    stage_section P i0 k hr hg]
theorem split_natural (hr : stageRespects P i0 k) {X Y : C} (f : X ⟶ Y) (t : Records P X) :
    toRepresentable P i0 k D s hr (rpost P f t)=toRepresentable P i0 k D s hr t ≫ f := by
  rw [toRepresentable,stageSection_post,toRepresentable,Category.assoc]
end Retract

section CategoryLift
variable {A : Type u} {B : Type w} [Category.{v} A] [Category.{z} B]
variable (F : A ⥤ B)
variable (full : ∀ (a a' : A) (f : F.obj a ⟶ F.obj a'), ∃ g : a ⟶ a', F.map g=f)
variable (faith : ∀ (a a' : A) (g h : a ⟶ a'),F.map g = F.map h → g = h)
noncomputable def preimage {a a' : A} (f : F.obj a ⟶ F.obj a') : a ⟶ a' :=
  Classical.choose (full a a' f)
theorem preimage_spec {a a' : A} (f : F.obj a ⟶ F.obj a') :
    F.map (preimage F full f)=f := Classical.choose_spec (full a a' f)
variable (S : B → A) (beta : ∀ b : B,F.obj (S b) ≅ b)
noncomputable def liftArrow {b b' : B} (f : b ⟶ b') : S b ⟶ S b' :=
  preimage F full ((beta b).hom ≫ f ≫ (beta b').inv)
theorem liftArrow_spec {b b' : B} (f : b ⟶ b') :
    F.map (liftArrow F full S beta f)=(beta b).hom ≫ f ≫ (beta b').inv :=
  preimage_spec F full _
theorem counit_square {b b' : B} (f : b ⟶ b') :
    F.map (liftArrow F full S beta f) ≫ (beta b').hom=(beta b).hom ≫ f := by
  rw [liftArrow_spec]
  simp [Category.assoc]
include faith
theorem liftArrow_id (b : B) : liftArrow F full S beta (𝟙 b)=𝟙 (S b) := by
  apply faith
  rw [liftArrow_spec]
  simp
theorem liftArrow_comp {b b' b'' : B} (f : b ⟶ b') (g : b' ⟶ b'') :
    liftArrow F full S beta (f ≫ g)=liftArrow F full S beta f ≫ liftArrow F full S beta g := by
  apply faith
  rw [Functor.map_comp,liftArrow_spec,liftArrow_spec,liftArrow_spec]
  simp [Category.assoc]
theorem liftArrow_unique {b b' : B} (f : b ⟶ b') (g : S b ⟶ S b')
    (h : F.map g ≫ (beta b').hom=(beta b).hom ≫ f) :
    g=liftArrow F full S beta f := by
  apply faith
  rw [liftArrow_spec,← Category.assoc,← h]
  simp [Category.assoc]
noncomputable def liftedFunctor : B ⥤ A where
  obj := S
  map f := liftArrow F full S beta f
  map_id b := liftArrow_id F full faith S beta b
  map_comp f g := liftArrow_comp F full faith S beta f g
theorem liftedFunctor_obj (b : B) :
    (liftedFunctor F full faith S beta).obj b=S b := rfl
theorem liftedFunctor_map {b b' : B} (f : b ⟶ b') :
    (liftedFunctor F full faith S beta).map f=liftArrow F full S beta f := rfl

noncomputable def unitHom (a : A) : a ⟶ S (F.obj a) :=
  preimage F full (beta (F.obj a)).inv
noncomputable def unitInv (a : A) : S (F.obj a) ⟶ a :=
  preimage F full (beta (F.obj a)).hom
omit faith in
theorem unitHom_spec (a : A) :
    F.map (unitHom F full S beta a)=(beta (F.obj a)).inv := preimage_spec F full _
omit faith in
theorem unitInv_spec (a : A) :
    F.map (unitInv F full S beta a)=(beta (F.obj a)).hom := preimage_spec F full _
theorem unit_inv_law (a : A) :
    unitHom F full S beta a ≫ unitInv F full S beta a=𝟙 a := by
  apply faith
  rw [Functor.map_comp,unitHom_spec,unitInv_spec]
  simp
theorem unit_hom_law (a : A) :
    unitInv F full S beta a ≫ unitHom F full S beta a=𝟙 (S (F.obj a)) := by
  apply faith
  rw [Functor.map_comp,unitHom_spec,unitInv_spec]
  simp
theorem unit_natural {a a' : A} (f : a ⟶ a') :
    f ≫ unitHom F full S beta a'=unitHom F full S beta a ≫ liftArrow F full S beta (F.map f) := by
  apply faith
  rw [Functor.map_comp,Functor.map_comp,unitHom_spec,unitHom_spec,liftArrow_spec]
  simp
omit faith in
theorem triangle_one (a : A) :
    F.map (unitHom F full S beta a) ≫ (beta (F.obj a)).hom=𝟙 (F.obj a) := by
  rw [unitHom_spec]
  simp
theorem triangle_two (b : B) :
    unitHom F full S beta (S b) ≫ liftArrow F full S beta (beta b).hom=𝟙 (S b) := by
  apply faith
  rw [Functor.map_comp,unitHom_spec,liftArrow_spec]
  simp
noncomputable def derivedCounit : liftedFunctor F full faith S beta ⋙ F ≅ 𝟭 B :=
  NatIso.ofComponents beta (by
    intro b b' f
    change F.map (liftArrow F full S beta f) ≫ (beta b').hom=(beta b).hom ≫ f
    exact counit_square F full S beta f)
noncomputable def derivedUnit : 𝟭 A ≅ F ⋙ liftedFunctor F full faith S beta :=
  NatIso.ofComponents (fun a=>⟨unitHom F full S beta a,unitInv F full S beta a,
    unit_inv_law F full faith S beta a,unit_hom_law F full faith S beta a⟩) (by
      intro a a' f
      change f ≫ unitHom F full S beta a'=unitHom F full S beta a ≫ liftArrow F full S beta (F.map f)
      exact unit_natural F full faith S beta f)
end CategoryLift

section Symmetry
def complementPair (p : Bool × Bool) : Bool × Bool := (!p.1,!p.2)
theorem complementPair_ne (p : Bool × Bool) : complementPair p ≠ p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide
def mixedPair (p : Bool × Bool) : Prop := p.1≠p.2
theorem complementPair_mixed (p : Bool × Bool) :
    mixedPair (complementPair p) ↔ mixedPair p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [mixedPair,complementPair]
theorem no_fixed_selector (s : Unit → Bool × Bool)
    (h : ∀ t, complementPair (s t)=s t) : False := (complementPair_ne (s ())) (h ())
theorem no_equivariant_split (s : Bool→Bool×Bool)
    (he : complementPair (s true)=s true) : False := complementPair_ne (s true) he
end Symmetry

end ProofRecord
