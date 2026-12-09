import Mathlib
open CategoryTheory
namespace RelativeWitness

section Relations
variable {X Y : Type*} (R : X → X → Prop) (S : Y → Y → Prop) (p : X → Y)

theorem path_map (hmap : ∀ x x', R x x' → S (p x) (p x'))
    {x x' : X} (h : Relation.EqvGen R x x') :
    Relation.EqvGen S (p x) (p x') := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (hmap a b h)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b h ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c h h' ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem edge_classes_lift (hlift : ∀ x y, S (p x) y → ∃ z, p z = y ∧ R x z)
    (hconn : ∀ x z, p x = p z → Relation.EqvGen R x z)
    {x z : X} (h : S (p x) (p z)) :
    Relation.EqvGen R x z := by
  obtain ⟨w, hw, hr⟩ := hlift x (p z) h
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hr) (hconn w z hw)

theorem path_reflect (hsurj : Function.Surjective p)
    (hlift : ∀ x y, S (p x) y → ∃ z, p z = y ∧ R x z)
    (hconn : ∀ x z, p x = p z → Relation.EqvGen R x z)
    {x z : X} (h : Relation.EqvGen S (p x) (p z)) :
    Relation.EqvGen R x z := by
  have general : ∀ a b, Relation.EqvGen S a b →
      ∀ u v, p u = a → p v = b → Relation.EqvGen R u v := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      intro u v hu hv
      apply edge_classes_lift R S p hlift hconn
      simpa [hu, hv] using hr
    | refl a =>
      intro u v hu hv
      exact hconn u v (hu.trans hv.symm)
    | symm a b hr ih =>
      intro u v hu hv
      exact Relation.EqvGen.symm _ _ (ih v u hv hu)
    | trans a b c hab hbc ih ih' =>
      intro u v hu hv
      obtain ⟨w, hw⟩ := hsurj b
      exact Relation.EqvGen.trans _ _ _ (ih u w hu hw) (ih' w v hw hv)
  exact general _ _ h x z rfl rfl

theorem exact_paths (hmap : ∀ x x', R x x' → S (p x) (p x'))
    (hsurj : Function.Surjective p)
    (hlift : ∀ x y, S (p x) y → ∃ z, p z = y ∧ R x z)
    (hconn : ∀ x z, p x = p z → Relation.EqvGen R x z)
    (x z : X) :
    Relation.EqvGen R x z ↔ Relation.EqvGen S (p x) (p z) :=
  ⟨path_map R S p hmap, path_reflect R S p hsurj hlift hconn⟩

def pathSetoid {A : Type*} (R : A → A → Prop) : Setoid A where
  r := Relation.EqvGen R
  iseqv := ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h k => Relation.EqvGen.trans _ _ _ h k⟩

def classMap (hmap : ∀ x x', R x x' → S (p x) (p x')) :
    Quotient (pathSetoid R) → Quotient (pathSetoid S) :=
  Quotient.map p (fun {_ _} h => path_map R S p hmap h)

theorem classMap_surjective (hmap : ∀ x x', R x x' → S (p x) (p x'))
    (hsurj : Function.Surjective p) : Function.Surjective (classMap R S p hmap) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨Quotient.mk _ x, by subst y; rfl⟩

theorem classMap_injective (hmap : ∀ x x', R x x' → S (p x) (p x'))
    (hsurj : Function.Surjective p)
    (hlift : ∀ x y, S (p x) y → ∃ z, p z = y ∧ R x z)
    (hconn : ∀ x z, p x = p z → Relation.EqvGen R x z) :
    Function.Injective (classMap R S p hmap) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  apply Quotient.sound
  exact path_reflect R S p hsurj hlift hconn (Quotient.exact h)

theorem classMap_bijective (hmap : ∀ x x', R x x' → S (p x) (p x'))
    (hsurj : Function.Surjective p)
    (hlift : ∀ x y, S (p x) y → ∃ z, p z = y ∧ R x z)
    (hconn : ∀ x z, p x = p z → Relation.EqvGen R x z) :
    Function.Bijective (classMap R S p hmap) :=
  ⟨classMap_injective R S p hmap hsurj hlift hconn, classMap_surjective R S p hmap hsurj⟩

theorem path_constant {A : Type*} (g : X → A)
    (h : ∀ x y, R x y → g x = g y)
    {x y : X} (hr : Relation.EqvGen R x y) : g x = g y := by
  induction hr with
  | rel a b hr => exact h a b hr
  | refl a => rfl
  | symm a b hr ih => exact ih.symm
  | trans a b c hr hs ih ih' => exact ih.trans ih'

theorem mark_descends_iff {A : Type*} (g : X → A) :
    (∃ k : Quotient (pathSetoid R) → A, ∀ x, k (Quotient.mk _ x) = g x) ↔
      ∀ x y, R x y → g x = g y := by
  constructor
  · rintro ⟨k, hk⟩ x y h
    rw [← hk x, ← hk y]
    congr 1
    exact Quotient.sound (Relation.EqvGen.rel _ _ h)
  · intro h
    exact ⟨Quotient.lift g (fun _ _ hr => path_constant R g h hr), fun x => rfl⟩

theorem restricted_path {A : Type*} (g : X → A) (h : ∀ x y, R x y → g x = g y)
    {a : A} {x y : {x : X // g x = a}}
    (hr : Relation.EqvGen R x.val y.val) :
    Relation.EqvGen (fun x y : {x : X // g x = a} => R x.val y.val) x y := by
  have aux : ∀ s t, Relation.EqvGen R s t →
      ∀ (hs : g s = a) (ht : g t = a),
      Relation.EqvGen (fun x y : {x : X // g x = a} => R x.val y.val)
        ⟨s,hs⟩ ⟨t,ht⟩ := by
    intro s t hst
    induction hst with
    | rel s t hst =>
      intro hs ht
      exact Relation.EqvGen.rel _ _ hst
    | refl s =>
      intro hs ht
      exact Relation.EqvGen.refl _
    | symm s t hst ih =>
      intro ht hs
      exact Relation.EqvGen.symm _ _ (ih hs ht)
    | trans s t u hst htu ih ih' =>
      intro hs hu
      have ht : g t = a := (path_constant R g h hst).symm.trans hs
      exact Relation.EqvGen.trans _ _ _ (ih hs ht) (ih' ht hu)
  exact aux _ _ hr x.property y.property
end Relations

section Categories
variable {C D E : Type*} [Category C] [Category D] [Category E]

structure Fact (q : C ⥤ D) {a b : D} (f : a ⟶ b) where
  mid : C
  left : a ⟶ q.obj mid
  right : q.obj mid ⟶ b
  factor : left ≫ right = f

def FactStep {q : C ⥤ D} {a b : D} {f : a ⟶ b} (u v : Fact q f) : Prop :=
  ∃ h : u.mid ⟶ v.mid, u.left ≫ q.map h = v.left ∧ q.map h ≫ v.right = u.right

theorem factStep_refl {q : C ⥤ D} {a b : D} {f : a ⟶ b} (u : Fact q f) :
    FactStep u u := by
  exact ⟨𝟙 _, by simp, by simp⟩

theorem factStep_trans {q : C ⥤ D} {a b : D} {f : a ⟶ b} {u v w : Fact q f}
    (h : FactStep u v) (k : FactStep v w) : FactStep u w := by
  obtain ⟨h, hl, hr⟩ := h
  obtain ⟨k, kl, kr⟩ := k
  refine ⟨h ≫ k, ?_, ?_⟩
  · rw [q.map_comp, ← Category.assoc, hl, kl]
  · rw [q.map_comp, Category.assoc, kr, hr]

theorem retract_factors_all {q : C ⥤ D}
    (h : ∀ a : D, Nonempty (Fact q (𝟙 a))) {a b : D} (f : a ⟶ b) :
    Nonempty (Fact q f) := by
  obtain ⟨u⟩ := h a
  exact ⟨⟨u.mid,u.left,u.right ≫ f,by rw [← Category.assoc,u.factor,Category.id_comp]⟩⟩

theorem full_retract_star {q : C ⥤ D} [q.Full] {a b : D} (f : a ⟶ b)
    (u : Fact q (𝟙 a)) :
    ∃ v : Fact q f, ∀ w : Fact q f, FactStep v w := by
  let v : Fact q f := ⟨u.mid,u.left,u.right ≫ f,by rw [← Category.assoc,u.factor,Category.id_comp]⟩
  refine ⟨v,fun w => ?_⟩
  refine ⟨q.preimage (u.right ≫ w.left), ?_, ?_⟩
  · change u.left ≫ q.map (q.preimage (u.right ≫ w.left)) = w.left
    rw [q.map_preimage,← Category.assoc,u.factor,Category.id_comp]
  · change q.map (q.preimage (u.right ≫ w.left)) ≫ w.right = u.right ≫ f
    rw [q.map_preimage,Category.assoc,w.factor]

theorem full_retract_connected {q : C ⥤ D} [q.Full]
    (h : ∀ a : D, Nonempty (Fact q (𝟙 a))) {a b : D} (f : a ⟶ b)
    (v w : Fact q f) : Relation.EqvGen FactStep v w := by
  obtain ⟨u⟩ := h a
  obtain ⟨m, hm⟩ := full_retract_star f u
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hm v)))
    (Relation.EqvGen.rel _ _ (hm w))

structure Split (p : E ⥤ D) {a b : E} (f : a ⟶ b)
    {d : D} (l : p.obj a ⟶ d) (r : d ⟶ p.obj b) where
  mid : E
  align : p.obj mid = d
  left : a ⟶ mid
  right : mid ⟶ b
  factor : left ≫ right = f
  left_eq : p.map left ≫ eqToHom align = l
  right_eq : eqToHom align.symm ≫ p.map right = r

theorem Split.base_comp {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    {d : D} {l : p.obj a ⟶ d} {r : d ⟶ p.obj b}
    (x : Split p f l r) : l ≫ r = p.map f := by
  calc
    l ≫ r = (p.map x.left ≫ eqToHom x.align) ≫
        (eqToHom x.align.symm ≫ p.map x.right) := by rw [x.left_eq,x.right_eq]
    _ = p.map x.left ≫ p.map x.right := by
      rw [Category.assoc,← Category.assoc (eqToHom x.align),eqToHom_trans,
        eqToHom_refl,Category.id_comp]
    _ = p.map f := by rw [← p.map_comp,x.factor]

theorem Split.right_transport {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    {d : D} {l : p.obj a ⟶ d} {r : d ⟶ p.obj b}
    (x : Split p f l r) : eqToHom x.align ≫ r = p.map x.right := by
  calc
    eqToHom x.align ≫ r = eqToHom x.align ≫ (eqToHom x.align.symm ≫ p.map x.right) :=
      congrArg (fun k => eqToHom x.align ≫ k) x.right_eq.symm
    _ = p.map x.right := by rw [← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]

theorem Split.left_transport {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    {d : D} {l : p.obj a ⟶ d} {r : d ⟶ p.obj b}
    (x : Split p f l r) : l ≫ eqToHom x.align.symm = p.map x.left := by
  calc
    l ≫ eqToHom x.align.symm = (p.map x.left ≫ eqToHom x.align) ≫ eqToHom x.align.symm :=
      congrArg (fun k => k ≫ eqToHom x.align.symm) x.left_eq.symm
    _ = p.map x.left := by rw [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]

def SplitStep {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    {d : D} {l : p.obj a ⟶ d} {r : d ⟶ p.obj b}
    (x y : Split p f l r) : Prop :=
  ∃ h : x.mid ⟶ y.mid, x.left ≫ h = y.left ∧ h ≫ y.right = x.right ∧
    p.map h ≫ eqToHom y.align = eqToHom x.align

def MarkedFact (q : C ⥤ D) (p : E ⥤ D) {a b : E} (f : a ⟶ b) :=
  Σ u : Fact q (p.map f), Split p f u.left u.right

def markedProj {q : C ⥤ D} {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    (x : MarkedFact q p f) : Fact q (p.map f) := x.1

def MarkedStep {q : C ⥤ D} {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    (x y : MarkedFact q p f) : Prop :=
  ∃ (h : x.1.mid ⟶ y.1.mid) (g : x.2.mid ⟶ y.2.mid),
    x.1.left ≫ q.map h = y.1.left ∧ q.map h ≫ y.1.right = x.1.right ∧
    x.2.left ≫ g = y.2.left ∧ g ≫ y.2.right = x.2.right ∧
    p.map g ≫ eqToHom y.2.align = eqToHom x.2.align ≫ q.map h

def HasSplits (p : E ⥤ D) : Prop :=
  ∀ {a b : E} (f : a ⟶ b) {d : D} (l : p.obj a ⟶ d) (r : d ⟶ p.obj b),
    l ≫ r = p.map f → Nonempty (Split p f l r)

def ConnectedSplits (p : E ⥤ D) : Prop :=
  ∀ {a b : E} (f : a ⟶ b) {d : D} (l : p.obj a ⟶ d) (r : d ⟶ p.obj b)
    (x y : Split p f l r), Relation.EqvGen SplitStep x y

theorem marked_map {q : C ⥤ D} {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    (x y : MarkedFact q p f) (h : MarkedStep x y) :
    FactStep (markedProj x) (markedProj y) := by
  obtain ⟨h,g,hl,hr,_,_,_⟩ := h
  exact ⟨h,hl,hr⟩

theorem marked_surj {q : C ⥤ D} {p : E ⥤ D} (hp : HasSplits p)
    {a b : E} (f : a ⟶ b) :
    Function.Surjective (markedProj (q := q) (p := p) (f := f)) := by
  intro u
  obtain ⟨x⟩ := hp f u.left u.right u.factor
  exact ⟨⟨u,x⟩,rfl⟩

theorem residual_split {q : C ⥤ D} {p : E ⥤ D} (hp : HasSplits p)
    {a b : E} {f : a ⟶ b} (x : MarkedFact q p f)
    (v : Fact q (p.map f)) (h : FactStep x.1 v) :
    ∃ y : MarkedFact q p f, markedProj y = v ∧ MarkedStep x y := by
  obtain ⟨h,hl,hr⟩ := h
  have hh : (eqToHom x.2.align ≫ q.map h) ≫ v.right = p.map x.2.right := by
    rw [Category.assoc,hr,x.2.right_transport]
  obtain ⟨w⟩ := hp x.2.right (eqToHom x.2.align ≫ q.map h) v.right hh
  let y : Split p f v.left v.right := {
    mid := w.mid
    align := w.align
    left := x.2.left ≫ w.left
    right := w.right
    factor := by rw [Category.assoc,w.factor,x.2.factor]
    left_eq := by
      rw [p.map_comp,Category.assoc,w.left_eq,← Category.assoc,x.2.left_eq,hl]
    right_eq := w.right_eq
  }
  refine ⟨⟨v,y⟩,rfl,h,w.left,hl,hr,rfl,w.factor,w.left_eq⟩

theorem vertical_step {q : C ⥤ D} {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    (u : Fact q (p.map f)) (x y : Split p f u.left u.right)
    (h : SplitStep x y) : MarkedStep (⟨u,x⟩ : MarkedFact q p f) ⟨u,y⟩ := by
  obtain ⟨g,hl,hr,hg⟩ := h
  refine ⟨𝟙 _,g,by simp,by simp,hl,hr,?_⟩
  simpa using hg

theorem marked_vertical_path {q : C ⥤ D} {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    (u : Fact q (p.map f)) {x y : Split p f u.left u.right}
    (h : Relation.EqvGen SplitStep x y) :
    Relation.EqvGen MarkedStep (⟨u,x⟩ : MarkedFact q p f) ⟨u,y⟩ :=
  path_map SplitStep MarkedStep (fun x => (⟨u,x⟩ : MarkedFact q p f))
    (vertical_step u) h

theorem marked_fiber_connected {q : C ⥤ D} {p : E ⥤ D} (hp : ConnectedSplits p)
    {a b : E} {f : a ⟶ b} (x y : MarkedFact q p f)
    (h : markedProj x = markedProj y) : Relation.EqvGen MarkedStep x y := by
  rcases x with ⟨u,x⟩
  rcases y with ⟨v,y⟩
  change u = v at h
  subst v
  exact marked_vertical_path u (hp f u.left u.right x y)

theorem marked_exact_paths {q : C ⥤ D} {p : E ⥤ D}
    (hs : HasSplits p) (hc : ConnectedSplits p)
    {a b : E} {f : a ⟶ b} (x y : MarkedFact q p f) :
    Relation.EqvGen MarkedStep x y ↔
    Relation.EqvGen FactStep (markedProj x) (markedProj y) :=
  exact_paths MarkedStep FactStep markedProj marked_map (marked_surj hs f)
    (residual_split hs) (marked_fiber_connected hc) x y

theorem marked_class_bijective {q : C ⥤ D} {p : E ⥤ D}
    (hs : HasSplits p) (hc : ConnectedSplits p)
    {a b : E} (f : a ⟶ b) :
    Function.Bijective (classMap MarkedStep FactStep
      (markedProj (q := q) (p := p) (f := f)) marked_map) :=
  classMap_bijective _ _ _ marked_map (marked_surj hs f) (residual_split hs)
    (marked_fiber_connected hc)


def singleBasis (d : D) : Discrete PUnit.{1} ⥤ D :=
  (Functor.const (Discrete PUnit.{1})).obj d

theorem singleBasis_steps_equal {a b d : D} {f : a ⟶ b}
    (x y : Fact (singleBasis d) f) (h : FactStep x y) : x = y := by
  obtain ⟨h,hl,hr⟩ := h
  have hm : x.mid = y.mid := Subsingleton.elim _ _
  rcases x with ⟨x,xl,xr,xf⟩
  rcases y with ⟨y,yl,yr,yf⟩
  change x = y at hm
  cases hm
  simp [singleBasis] at hl hr
  cases hl
  cases hr
  rfl

theorem singleBasis_paths_equal {a b d : D} {f : a ⟶ b}
    {x y : Fact (singleBasis d) f} (h : Relation.EqvGen FactStep x y) : x = y :=
  path_constant FactStep id singleBasis_steps_equal h

theorem singleBasis_surj_implies_splits {p : E ⥤ D}
    (h : ∀ (a b : E) (f : a ⟶ b) (d : D),
      Function.Surjective (markedProj (q := singleBasis d) (p := p) (f := f))) :
    HasSplits p := by
  intro a b f d l r hf
  let u : Fact (singleBasis d) (p.map f) := ⟨Discrete.mk PUnit.unit,l,r,hf⟩
  obtain ⟨x,hx⟩ := h a b f d u
  rcases x with ⟨v,x⟩
  change v = u at hx
  subst v
  exact ⟨x⟩

def markedFiberExtract {q : C ⥤ D} {p : E ⥤ D} {a b : E} {f : a ⟶ b}
    (u : Fact q (p.map f))
    (x : {x : MarkedFact q p f // markedProj x = u}) : Split p f u.left u.right :=
  Eq.ndrec (motive := fun v : Fact q (p.map f) => Split p f v.left v.right) x.val.2 x.property

theorem singleBasis_extract_step {p : E ⥤ D} {a b : E} {f : a ⟶ b} {d : D}
    (u : Fact (singleBasis d) (p.map f))
    (x y : {x : MarkedFact (singleBasis d) p f // markedProj x = u})
    (h : MarkedStep x.val y.val) :
    SplitStep (markedFiberExtract u x) (markedFiberExtract u y) := by
  rcases x with ⟨⟨v,x⟩,hx⟩
  rcases y with ⟨⟨w,y⟩,hy⟩
  change v = u at hx
  change w = u at hy
  subst v
  subst w
  obtain ⟨k,g,hl,hr,xl,xr,hg⟩ := h
  change SplitStep x y
  refine ⟨g,xl,xr,?_⟩
  simpa [singleBasis] using hg

theorem singleBasis_inj_implies_connected_splits {p : E ⥤ D}
    (h : ∀ (a b : E) (f : a ⟶ b) (d : D),
      Function.Injective (classMap MarkedStep FactStep
        (markedProj (q := singleBasis d) (p := p) (f := f)) marked_map)) :
    ConnectedSplits p := by
  intro a b f d l r x y
  let u : Fact (singleBasis d) (p.map f) := ⟨Discrete.mk PUnit.unit,l,r,x.base_comp⟩
  let X : MarkedFact (singleBasis d) p f := ⟨u,x⟩
  let Y : MarkedFact (singleBasis d) p f := ⟨u,y⟩
  have heq : (Quotient.mk (pathSetoid MarkedStep) X) =
      Quotient.mk (pathSetoid MarkedStep) Y := h a b f d rfl
  have hp : Relation.EqvGen MarkedStep X Y := Quotient.exact heq
  have hr : Relation.EqvGen
      (fun x y : {x : MarkedFact (singleBasis d) p f // markedProj x = u} =>
        MarkedStep x.val y.val) ⟨X,rfl⟩ ⟨Y,rfl⟩ :=
    restricted_path MarkedStep markedProj
      (fun x y h => singleBasis_steps_equal _ _ (marked_map x y h)) hp
  exact path_map _ SplitStep (markedFiberExtract u) (singleBasis_extract_step u) hr

theorem singleBasis_class_surj_implies_object_surj {p : E ⥤ D} {a b : E}
    (f : a ⟶ b) (d : D)
    (h : Function.Surjective (classMap MarkedStep FactStep
      (markedProj (q := singleBasis d) (p := p) (f := f)) marked_map)) :
    Function.Surjective (markedProj (q := singleBasis d) (p := p) (f := f)) := by
  intro u
  obtain ⟨v,hv⟩ := h (Quotient.mk _ u)
  revert hv
  refine Quotient.inductionOn v ?_
  intro x hx
  exact ⟨x,singleBasis_paths_equal (Quotient.exact hx)⟩

theorem singleBasis_object_test {p : E ⥤ D} :
    HasSplits p ↔ ∀ (a b : E) (f : a ⟶ b) (d : D),
      Function.Surjective (markedProj (q := singleBasis d) (p := p) (f := f)) :=
  ⟨fun h _ _ f _ => marked_surj h f, singleBasis_surj_implies_splits⟩

theorem singleBasis_class_test {p : E ⥤ D} :
    HasSplits p ∧ ConnectedSplits p ↔ ∀ (a b : E) (f : a ⟶ b) (d : D),
      Function.Bijective (classMap MarkedStep FactStep
        (markedProj (q := singleBasis d) (p := p) (f := f)) marked_map) := by
  constructor
  · rintro ⟨hs,hc⟩ a b f d
    exact marked_class_bijective hs hc f
  · intro h
    exact ⟨singleBasis_surj_implies_splits (fun a b f d =>
      singleBasis_class_surj_implies_object_surj f d (h a b f d).2),
      singleBasis_inj_implies_connected_splits (fun a b f d => (h a b f d).1)⟩

end Categories


section Coends
universe uC vC uD vD uU uV
variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]

structure Cov (D : Type uD) [Category.{vD} D] where
  obj : D → Type uU
  act : ∀ {a b : D}, (a ⟶ b) → obj a → obj b
  act_id : ∀ (a : D) (x : obj a), act (𝟙 a) x = x
  act_comp : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : obj a),
    act (f ≫ g) x = act g (act f x)

structure Contra (D : Type uD) [Category.{vD} D] where
  obj : D → Type uV
  act : ∀ {a b : D}, (a ⟶ b) → obj b → obj a
  act_id : ∀ (a : D) (x : obj a), act (𝟙 a) x = x
  act_comp : ∀ {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (x : obj c),
    act (f ≫ g) x = act f (act g x)

def restrictCov (q : C ⥤ D) (U : Cov.{uD,vD,uU} D) :
    Cov.{uC,vC,uU} C where
  obj c := U.obj (q.obj c)
  act f := U.act (q.map f)
  act_id c x := by rw [q.map_id,U.act_id]
  act_comp f g x := by rw [q.map_comp,U.act_comp]

def restrictContra (q : C ⥤ D) (V : Contra.{uD,vD,uV} D) :
    Contra.{uC,vC,uV} C where
  obj c := V.obj (q.obj c)
  act f := V.act (q.map f)
  act_id c x := by rw [q.map_id,V.act_id]
  act_comp f g x := by rw [q.map_comp,V.act_comp]

def Pair (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :=
  Σ d : D, U.obj d × V.obj d

def PairStep {U : Cov.{uD,vD,uU} D} {V : Contra.{uD,vD,uV} D}
    (x y : Pair U V) : Prop :=
  ∃ (a b : D) (f : a ⟶ b) (u : U.obj a) (v : V.obj b),
    x = ⟨a,u,V.act f v⟩ ∧ y = ⟨b,U.act f u,v⟩

def pairMap (q : C ⥤ D) (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :
    Pair (restrictCov q U) (restrictContra q V) → Pair U V :=
  fun x => ⟨q.obj x.1,x.2⟩

theorem pairMap_step (q : C ⥤ D) (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D)
    (x y : Pair (restrictCov q U) (restrictContra q V)) (h : PairStep x y) :
    PairStep (pairMap q U V x) (pairMap q U V y) := by
  obtain ⟨a,b,f,u,v,rfl,rfl⟩ := h
  exact ⟨q.obj a,q.obj b,q.map f,u,v,rfl,rfl⟩

def coendMap (q : C ⥤ D) (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :
    Quotient (pathSetoid (@PairStep C _ (restrictCov q U) (restrictContra q V))) →
    Quotient (pathSetoid (@PairStep D _ U V)) :=
  classMap PairStep PairStep (pairMap q U V) (pairMap_step q U V)

def pairThrough {q : C ⥤ D} {U : Cov.{uD,vD,uU} D} {V : Contra.{uD,vD,uV} D}
    {a b : D} {f : a ⟶ b} (t : Fact q f) (u : U.obj a) (v : V.obj b) :
    Pair (restrictCov q U) (restrictContra q V) :=
  ⟨t.mid,U.act t.left u,V.act t.right v⟩

theorem pairThrough_step {q : C ⥤ D} {U : Cov.{uD,vD,uU} D} {V : Contra.{uD,vD,uV} D}
    {a b : D} {f : a ⟶ b} (u : U.obj a) (v : V.obj b)
    (x y : Fact q f) (h : FactStep x y) :
    PairStep (pairThrough (U := U) (V := V) x u v) (pairThrough y u v) := by
  obtain ⟨k,hl,hr⟩ := h
  refine ⟨x.mid,y.mid,k,U.act x.left u,V.act y.right v,?_,?_⟩
  · change (⟨x.mid,U.act x.left u,V.act x.right v⟩ :
        Pair (restrictCov q U) (restrictContra q V)) =
      ⟨x.mid,U.act x.left u,V.act (q.map k) (V.act y.right v)⟩
    rw [← V.act_comp,hr]
  · change (⟨y.mid,U.act y.left u,V.act y.right v⟩ :
        Pair (restrictCov q U) (restrictContra q V)) =
      ⟨y.mid,U.act (q.map k) (U.act x.left u),V.act y.right v⟩
    rw [← U.act_comp,hl]

theorem pairThrough_path {q : C ⥤ D} {U : Cov.{uD,vD,uU} D} {V : Contra.{uD,vD,uV} D}
    {a b : D} {f : a ⟶ b} (u : U.obj a) (v : V.obj b)
    {x y : Fact q f} (h : Relation.EqvGen FactStep x y) :
    Relation.EqvGen PairStep (pairThrough (U := U) (V := V) x u v) (pairThrough y u v) :=
  path_map FactStep PairStep (fun t => pairThrough t u v) (pairThrough_step u v) h

def postFactor {q : C ⥤ D} {a b : D} (f : a ⟶ b) (t : Fact q (𝟙 a)) :
    Fact q f :=
  ⟨t.mid,t.left,t.right ≫ f,by rw [← Category.assoc,t.factor,Category.id_comp]⟩

def preFactor {q : C ⥤ D} {a b : D} (f : a ⟶ b) (t : Fact q (𝟙 b)) :
    Fact q f :=
  ⟨t.mid,f ≫ t.left,t.right,by rw [Category.assoc,t.factor,Category.comp_id]⟩

theorem pairThrough_post {q : C ⥤ D} {U : Cov.{uD,vD,uU} D} {V : Contra.{uD,vD,uV} D}
    {a b : D} (f : a ⟶ b) (u : U.obj a) (v : V.obj b) (t : Fact q (𝟙 a)) :
    pairThrough (U := U) (V := V) t u (V.act f v) = pairThrough (postFactor f t) u v := by
  simp [pairThrough,postFactor,V.act_comp]

theorem pairThrough_pre {q : C ⥤ D} {U : Cov.{uD,vD,uU} D} {V : Contra.{uD,vD,uV} D}
    {a b : D} (f : a ⟶ b) (u : U.obj a) (v : V.obj b) (t : Fact q (𝟙 b)) :
    pairThrough (U := U) (V := V) t (U.act f u) v = pairThrough (preFactor f t) u v := by
  simp [pairThrough,preFactor,U.act_comp]

theorem through_id_path {q : C ⥤ D} {U : Cov.{uD,vD,uU} D} {V : Contra.{uD,vD,uV} D}
    {a : D} (u : U.obj a) (v : V.obj a) (t : Fact q (𝟙 a)) :
    PairStep (⟨a,u,v⟩ : Pair U V) (pairMap q U V (pairThrough t u v)) := by
  refine ⟨a,q.obj t.mid,t.left,u,V.act t.right v,?_,rfl⟩
  have h : V.act t.left (V.act t.right v) = v := by
    rw [← V.act_comp,t.factor,V.act_id]
  rw [h]

def MutualCoverage (q : C ⥤ D) : Prop :=
  ∀ d : D, ∃ c : C, Nonempty (d ⟶ q.obj c) ∧ Nonempty (q.obj c ⟶ d)

def RetractionCoverage (q : C ⥤ D) : Prop := ∀ d : D, Nonempty (Fact q (𝟙 d))

def ConnectedFacts (q : C ⥤ D) : Prop :=
  ∀ {a b : D} (f : a ⟶ b) (x y : Fact q f), Relation.EqvGen FactStep x y

theorem retraction_mutual {q : C ⥤ D} (h : RetractionCoverage q) : MutualCoverage q := by
  intro d
  obtain ⟨t⟩ := h d
  exact ⟨t.mid,⟨t.left⟩,⟨t.right⟩⟩

theorem mutual_support {q : C ⥤ D} (h : MutualCoverage q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :
    Nonempty (Pair (restrictCov q U) (restrictContra q V)) ↔ Nonempty (Pair U V) := by
  constructor
  · rintro ⟨x⟩
    exact ⟨pairMap q U V x⟩
  · rintro ⟨⟨d,u,v⟩⟩
    obtain ⟨c,⟨l⟩,⟨r⟩⟩ := h d
    exact ⟨⟨c,U.act l u,V.act r v⟩⟩

def homCov (a : D) : Cov.{uD,vD,vD} D where
  obj b := a ⟶ b
  act f u := u ≫ f
  act_id _ _ := Category.comp_id _
  act_comp _ _ _ := (Category.assoc _ _ _).symm

def homContra (b : D) : Contra.{uD,vD,vD} D where
  obj a := a ⟶ b
  act f v := f ≫ v
  act_id _ _ := Category.id_comp _
  act_comp _ _ _ := Category.assoc _ _ _

theorem support_test_implies_mutual {q : C ⥤ D}
    (h : ∀ d : D, Nonempty (Pair (restrictCov q (homCov d)) (restrictContra q (homContra d)))) :
    MutualCoverage q := by
  intro d
  obtain ⟨⟨c,l,r⟩⟩ := h d
  exact ⟨c,⟨l⟩,⟨r⟩⟩

theorem retract_coend_surj {q : C ⥤ D} (h : RetractionCoverage q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :
    Function.Surjective (coendMap q U V) := by
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  rcases x with ⟨d,u,v⟩
  obtain ⟨t⟩ := h d
  refine ⟨Quotient.mk _ (pairThrough t u v),?_⟩
  apply Quotient.sound
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (through_id_path u v t))

noncomputable def retractionRep {q : C ⥤ D} (h : RetractionCoverage q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :
    Pair U V → Pair (restrictCov q U) (restrictContra q V) :=
  fun x => pairThrough (Classical.choice (h x.1)) x.2.1 x.2.2

theorem retractionRep_step {q : C ⥤ D} (h : RetractionCoverage q) (hc : ConnectedFacts q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D)
    {x y : Pair U V} (hs : PairStep x y) :
    Relation.EqvGen PairStep (retractionRep h U V x) (retractionRep h U V y) := by
  obtain ⟨a,b,f,u,v,rfl,rfl⟩ := hs
  change Relation.EqvGen PairStep
    (pairThrough (Classical.choice (h a)) u (V.act f v))
    (pairThrough (Classical.choice (h b)) (U.act f u) v)
  rw [pairThrough_post,pairThrough_pre]
  exact pairThrough_path u v (hc f _ _)

theorem retractionRep_path {q : C ⥤ D} (h : RetractionCoverage q) (hc : ConnectedFacts q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D)
    {x y : Pair U V} (hs : Relation.EqvGen PairStep x y) :
    Relation.EqvGen PairStep (retractionRep h U V x) (retractionRep h U V y) := by
  induction hs with
  | rel a b hstep => exact retractionRep_step h hc U V hstep
  | refl a => exact Relation.EqvGen.refl _
  | symm a b hstep ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c hstep hstep' ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem retractionRep_raw {q : C ⥤ D} (h : RetractionCoverage q) (hc : ConnectedFacts q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D)
    (x : Pair (restrictCov q U) (restrictContra q V)) :
    Relation.EqvGen PairStep (retractionRep h U V (pairMap q U V x)) x := by
  rcases x with ⟨c,u,v⟩
  let t : Fact q (𝟙 (q.obj c)) := ⟨c,𝟙 _,𝟙 _,by simp⟩
  have ht : pairThrough (U := U) (V := V) t u v =
      (⟨c,u,v⟩ : Pair (restrictCov q U) (restrictContra q V)) := by
    change (⟨c,U.act (𝟙 _) u,V.act (𝟙 _) v⟩ :
      Pair (restrictCov q U) (restrictContra q V)) = ⟨c,u,v⟩
    rw [U.act_id,V.act_id]
  have hpath : Relation.EqvGen PairStep
      (pairThrough (U := U) (V := V) (Classical.choice (h (q.obj c))) u v)
      (pairThrough t u v) :=
    pairThrough_path (q := q) (U := U) (V := V) u v (hc _ _ _)
  rw [ht] at hpath
  exact hpath

theorem connected_coend_inj {q : C ⥤ D} (h : RetractionCoverage q) (hc : ConnectedFacts q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :
    Function.Injective (coendMap q U V) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro u v hv
  have hp : Relation.EqvGen PairStep (pairMap q U V u) (pairMap q U V v) :=
    Quotient.exact hv
  apply Quotient.sound
  apply Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (retractionRep_raw h hc U V u))
  exact Relation.EqvGen.trans _ _ _ (retractionRep_path h hc U V hp)
    (retractionRep_raw h hc U V v)

theorem connected_coend_bij {q : C ⥤ D} (h : RetractionCoverage q) (hc : ConnectedFacts q)
    (U : Cov.{uD,vD,uU} D) (V : Contra.{uD,vD,uV} D) :
    Function.Bijective (coendMap q U V) :=
  ⟨connected_coend_inj h hc U V,retract_coend_surj h U V⟩

def compositeMark {a b : D} (x : Pair (homCov a) (homContra b)) : a ⟶ b :=
  x.2.1 ≫ x.2.2

theorem compositeMark_step {a b : D} {x y : Pair (homCov a) (homContra b)}
    (h : PairStep x y) : compositeMark x = compositeMark y := by
  obtain ⟨c,d,f,u,v,rfl,rfl⟩ := h
  exact (Category.assoc u f v).symm

theorem coend_surj_test_retract {q : C ⥤ D}
    (h : ∀ d : D, Function.Surjective (coendMap q (homCov d) (homContra d))) :
    RetractionCoverage q := by
  intro d
  let x : Pair (homCov d) (homContra d) := ⟨d,𝟙 d,𝟙 d⟩
  obtain ⟨c,hc⟩ := h d (Quotient.mk _ x)
  revert hc
  refine Quotient.inductionOn c ?_
  intro raw hr
  have hp : Relation.EqvGen PairStep (pairMap q (homCov d) (homContra d) raw) x :=
    Quotient.exact hr
  have hm := path_constant PairStep compositeMark (fun _ _ => compositeMark_step) hp
  exact ⟨⟨raw.1,raw.2.1,raw.2.2,by simpa [compositeMark,x,pairMap] using hm⟩⟩

def rawCompositeMark (q : C ⥤ D) {a b : D}
    (x : Pair (restrictCov q (homCov a)) (restrictContra q (homContra b))) : a ⟶ b :=
  x.2.1 ≫ x.2.2

theorem rawCompositeMark_step {q : C ⥤ D} {a b : D}
    {x y : Pair (restrictCov q (homCov a)) (restrictContra q (homContra b))}
    (h : PairStep x y) : rawCompositeMark q x = rawCompositeMark q y :=
  compositeMark_step (pairMap_step q (homCov a) (homContra b) x y h)

def factRawPair {q : C ⥤ D} {a b : D} {f : a ⟶ b} (x : Fact q f) :
    Pair (restrictCov q (homCov a)) (restrictContra q (homContra b)) :=
  ⟨x.mid,x.left,x.right⟩

def factRawFiber {q : C ⥤ D} {a b : D} {f : a ⟶ b} (x : Fact q f) :
    {x : Pair (restrictCov q (homCov a)) (restrictContra q (homContra b)) //
      rawCompositeMark q x = f} :=
  ⟨factRawPair x,x.factor⟩

def rawFiberFact {q : C ⥤ D} {a b : D} {f : a ⟶ b}
    (x : {x : Pair (restrictCov q (homCov a)) (restrictContra q (homContra b)) //
      rawCompositeMark q x = f}) : Fact q f :=
  ⟨x.val.1,x.val.2.1,x.val.2.2,x.property⟩

theorem rawFiberFact_roundtrip {q : C ⥤ D} {a b : D} {f : a ⟶ b}
    (x : Fact q f) : rawFiberFact (factRawFiber x) = x := by
  cases x
  rfl

theorem rawFiberFact_step {q : C ⥤ D} {a b : D} {f : a ⟶ b}
    (x y : {x : Pair (restrictCov q (homCov a)) (restrictContra q (homContra b)) //
      rawCompositeMark q x = f}) (h : PairStep x.val y.val) :
    FactStep (rawFiberFact x) (rawFiberFact y) := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  obtain ⟨c,d,k,l,r,xe,ye⟩ := h
  change x = _ at xe
  change y = _ at ye
  subst x
  subst y
  exact ⟨k,rfl,rfl⟩

theorem native_fact_canonical_step {q : C ⥤ D} {a b : D} {f : a ⟶ b}
    (x : Fact q f) :
    PairStep (⟨a,𝟙 a,f⟩ : Pair (homCov a) (homContra b))
      (pairMap q (homCov a) (homContra b) (factRawPair x)) := by
  refine ⟨a,q.obj x.mid,x.left,𝟙 a,x.right,?_,?_⟩
  · change (⟨a,𝟙 a,f⟩ : Pair (homCov a) (homContra b)) =
      ⟨a,𝟙 a,x.left ≫ x.right⟩
    rw [x.factor]
  · change (⟨q.obj x.mid,x.left,x.right⟩ : Pair (homCov a) (homContra b)) =
      ⟨q.obj x.mid,𝟙 a ≫ x.left,x.right⟩
    rw [Category.id_comp]

theorem coend_inj_test_connected {q : C ⥤ D}
    (h : ∀ a b : D, Function.Injective (coendMap q (homCov a) (homContra b))) :
    ConnectedFacts q := by
  intro a b f x y
  have hn : Relation.EqvGen PairStep
      (pairMap q (homCov a) (homContra b) (factRawPair x))
      (pairMap q (homCov a) (homContra b) (factRawPair y)) :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (native_fact_canonical_step x)))
      (Relation.EqvGen.rel _ _ (native_fact_canonical_step y))
  have heq : coendMap q (homCov a) (homContra b) (Quotient.mk _ (factRawPair x)) =
      coendMap q (homCov a) (homContra b) (Quotient.mk _ (factRawPair y)) :=
    Quotient.sound hn
  have hr : Relation.EqvGen PairStep (factRawPair x) (factRawPair y) :=
    Quotient.exact (h a b heq)
  have hf : Relation.EqvGen
      (fun x y : {x : Pair (restrictCov q (homCov a)) (restrictContra q (homContra b)) //
        rawCompositeMark q x = f} => PairStep x.val y.val)
      (factRawFiber x) (factRawFiber y) :=
    restricted_path PairStep (rawCompositeMark q) (fun _ _ => rawCompositeMark_step) hr
  have ht := path_map _ FactStep rawFiberFact rawFiberFact_step hf
  simpa only [rawFiberFact_roundtrip] using ht

theorem representable_bijective_test {q : C ⥤ D}
    (h : ∀ a b : D, Function.Bijective (coendMap q (homCov a) (homContra b))) :
    RetractionCoverage q ∧ ConnectedFacts q :=
  ⟨coend_surj_test_retract (fun d => (h d d).2),
    coend_inj_test_connected (fun a b => (h a b).1)⟩

end Coends
end RelativeWitness
