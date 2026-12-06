import Mathlib

open CategoryTheory
open Relation
universe u v w i j

namespace Palimpsest.P12

variable {C : Type u} [Category.{v} C]

-- A functor presented by generators represented in C and relation generators.
structure Pres (C : Type u) [Category.{v} C] where
  I : Type i
  J : Type j
  A : I → C
  B : J → C
  left : J → I
  right : J → I
  lmap : (k : J) → A (left k) ⟶ B k
  rmap : (k : J) → A (right k) ⟶ B k

namespace Pres
variable (P : Pres.{u,v,i,j} C)

abbrev Rep (X : C) := Σ a : P.I, P.A a ⟶ X

inductive Edge (X : C) : P.Rep X → P.Rep X → Prop
| mk (k : P.J) (f : P.B k ⟶ X) :
  Edge X ⟨P.left k, P.lmap k ≫ f⟩ ⟨P.right k, P.rmap k ≫ f⟩

def setoid (X : C) : Setoid (P.Rep X) where
  r := EqvGen (P.Edge X)
  iseqv := ⟨fun x => EqvGen.refl x, fun h => EqvGen.symm _ _ h, fun h g => EqvGen.trans _ _ _ h g⟩

abbrev Q (X : C) := Quotient (P.setoid X)

def cls {X : C} (r : P.Rep X) : P.Q X := Quotient.mk _ r

theorem cls_eq_iff {X : C} (r s : P.Rep X) :
    P.cls r = P.cls s ↔ EqvGen (P.Edge X) r s := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (s := P.setoid X) h

theorem cls_related {X : C} {r s : P.Rep X} (h : P.Edge X r s) :
    P.cls r = P.cls s := by
  exact (P.cls_eq_iff r s).2 (EqvGen.rel _ _ h)

def post {X Y : C} (f : X ⟶ Y) (r : P.Rep X) : P.Rep Y :=
  ⟨r.1, r.2 ≫ f⟩

theorem post_edge {X Y : C} (f : X ⟶ Y) {r s : P.Rep X}
    (h : P.Edge X r s) : P.Edge Y (P.post f r) (P.post f s) := by
  cases h with
  | mk k g =>
    simpa [post, Category.assoc] using Edge.mk (P := P) k (g ≫ f)

theorem post_eqv {X Y : C} (f : X ⟶ Y) {r s : P.Rep X}
    (h : EqvGen (P.Edge X) r s) : EqvGen (P.Edge Y) (P.post f r) (P.post f s) := by
  induction h with
  | rel x y h => exact EqvGen.rel _ _ (P.post_edge f h)
  | refl x => exact EqvGen.refl _
  | symm x y h ih => exact EqvGen.symm _ _ ih
  | trans x y z h k ih ik => exact EqvGen.trans _ _ _ ih ik

def push {X Y : C} (f : X ⟶ Y) : P.Q X → P.Q Y :=
  Quotient.map (P.post f) (fun _ _ h => P.post_eqv f h)

theorem push_cls {X Y : C} (f : X ⟶ Y) (r : P.Rep X) :
    P.push f (P.cls r) = P.cls (P.post f r) := by rfl

theorem push_id {X : C} (q : P.Q X) : P.push (𝟙 X) q = q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨a, f⟩
  change P.cls ⟨a, f ≫ 𝟙 X⟩ = P.cls ⟨a, f⟩
  rw [Category.comp_id]

theorem push_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (q : P.Q X) :
    P.push (f ≫ g) q = P.push g (P.push f q) := by
  refine Quotient.inductionOn q ?_
  rintro ⟨a, h⟩
  change P.cls ⟨a, h ≫ (f ≫ g)⟩ = P.cls ⟨a, (h ≫ f) ≫ g⟩
  rw [Category.assoc]

def functor : C ⥤ Type (max i v) where
  obj := P.Q
  map := P.push
  map_id _ := funext (P.push_id)
  map_comp f g := funext (P.push_comp f g)

def generic (a : P.I) : P.Q (P.A a) := P.cls ⟨a, 𝟙 _⟩

theorem generic_post {X : C} (a : P.I) (f : P.A a ⟶ X) :
    P.push f (P.generic a) = P.cls ⟨a, f⟩ := by
  change P.cls ⟨a, 𝟙 _ ≫ f⟩ = _
  rw [Category.id_comp]

theorem generic_relation (k : P.J) :
    P.push (P.lmap k) (P.generic (P.left k)) =
      P.push (P.rmap k) (P.generic (P.right k)) := by
  rw [P.generic_post, P.generic_post]
  apply P.cls_related
  simpa using Edge.mk (P := P) k (𝟙 (P.B k))

-- The codomain is an arbitrary Set-valued functor of the same output universe.
variable {W : C ⥤ Type (max i v)}

structure Data (W : C ⥤ Type w) where
  value : (a : P.I) → W.obj (P.A a)
  law : (k : P.J) →
    W.map (P.lmap k) (value (P.left k)) =
      W.map (P.rmap k) (value (P.right k))

variable (d : P.Data W)

def valueAt {X : C} (r : P.Rep X) : W.obj X :=
  W.map r.2 (d.value r.1)

theorem value_edge {X : C} {r s : P.Rep X} (h : P.Edge X r s) :
    P.valueAt d r = P.valueAt d s := by
  cases h with
  | mk k f =>
    change W.map (P.lmap k ≫ f) (d.value (P.left k)) =
      W.map (P.rmap k ≫ f) (d.value (P.right k))
    rw [W.map_comp, W.map_comp]
    exact congrArg (W.map f) (d.law k)

theorem value_eqv {X : C} {r s : P.Rep X}
    (h : EqvGen (P.Edge X) r s) :
    P.valueAt d r = P.valueAt d s := by
  induction h with
  | rel x y h => exact P.value_edge d h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h k ih ik => exact ih.trans ik

def descAt (X : C) : P.Q X → W.obj X :=
  Quotient.lift (P.valueAt d) (fun _ _ h => P.value_eqv d h)

theorem descAt_cls {X : C} (r : P.Rep X) :
    P.descAt d X (P.cls r) = P.valueAt d r := by rfl

theorem descAt_natural {X Y : C} (f : X ⟶ Y) (q : P.Q X) :
    P.descAt d Y (P.push f q) = W.map f (P.descAt d X q) := by
  refine Quotient.inductionOn q ?_
  rintro ⟨a, g⟩
  change W.map (g ≫ f) (d.value a) = W.map f (W.map g (d.value a))
  rw [W.map_comp]
  rfl

def desc : P.functor ⟶ W where
  app := P.descAt d
  naturality := by
    intro X Y f
    exact funext (P.descAt_natural d f)

def restrict (η : P.functor ⟶ W) : P.Data W where
  value a := η.app _ (P.generic a)
  law k := by
    have l := congrFun (η.naturality (P.lmap k)) (P.generic (P.left k))
    have r := congrFun (η.naturality (P.rmap k)) (P.generic (P.right k))
    change η.app _ (P.push (P.lmap k) (P.generic (P.left k))) = W.map (P.lmap k) (η.app _ (P.generic (P.left k))) at l
    change η.app _ (P.push (P.rmap k) (P.generic (P.right k))) = W.map (P.rmap k) (η.app _ (P.generic (P.right k))) at r
    rw [← l, ← r, P.generic_relation]

theorem desc_generic (a : P.I) :
    (P.desc d).app _ (P.generic a) = d.value a := by
  change W.map (𝟙 _) (d.value a) = _
  rw [W.map_id]
  rfl

theorem data_ext (d e : P.Data W) (h : ∀ a, d.value a = e.value a) : d = e := by
  cases d
  cases e
  congr
  exact funext h

theorem restrict_desc : P.restrict (P.desc d) = d := by
  apply P.data_ext
  exact P.desc_generic d

theorem desc_restrict_point (η : P.functor ⟶ W) (X : C) (q : P.Q X) :
    (P.desc (P.restrict η)).app X q = η.app X q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨a, f⟩
  change W.map f (η.app _ (P.generic a)) = η.app _ (P.cls ⟨a, f⟩)
  rw [← P.generic_post]
  exact (congrFun (η.naturality f) (P.generic a)).symm

theorem desc_restrict (η : P.functor ⟶ W) :
    P.desc (P.restrict η) = η := by
  ext X q
  exact P.desc_restrict_point η X q

def genericEquiv : (P.functor ⟶ W) ≃ P.Data W where
  toFun := P.restrict
  invFun := P.desc
  left_inv := P.desc_restrict
  right_inv := P.restrict_desc

theorem maps_eq_iff_generic (η θ : P.functor ⟶ W) :
    η = θ ↔ ∀ a, η.app _ (P.generic a) = θ.app _ (P.generic a) := by
  constructor
  · intro h
    rw [h]
    intro a
    rfl
  · intro h
    apply (P.genericEquiv).injective
    change P.restrict η = P.restrict θ
    apply P.data_ext
    exact h

-- An actual requirement on every represented boundary need only be checked
-- on the generic records if preserved by all genuine reindexings.
theorem all_boundary_requirements_iff
    (η : P.functor ⟶ W)
    (R : (X : C) → P.Q X → W.obj X → Prop)
    (stable : ∀ {X Y : C} (f : X ⟶ Y) (p : P.Q X) (w : W.obj X),
      R X p w → R Y (P.push f p) (W.map f w)) :
    (∀ X q, R X q (η.app X q)) ↔
    (∀ a, R (P.A a) (P.generic a) (η.app _ (P.generic a))) := by
  constructor
  · intro h a
    exact h _ _
  · intro h X q
    refine Quotient.inductionOn q ?_
    rintro ⟨a, f⟩
    have k := stable f _ _ (h a)
    rw [P.generic_post] at k
    have z := congrFun (η.naturality f) (P.generic a)
    change η.app _ (P.push f (P.generic a)) = W.map f (η.app _ (P.generic a)) at z
    rw [P.generic_post] at z
    rwa [← z] at k

-- Same protected boundary: one actual natural lift is a compatible set of
-- generic witnesses, not merely an unindexed existence assertion.
variable {V : C ⥤ Type (max i v)}

theorem lift_iff_generic (b : W ⟶ V) (p : P.functor ⟶ V) :
    (∃ η : P.functor ⟶ W, η ≫ b = p) ↔
    (∃ d : P.Data W, ∀ a, b.app _ (d.value a) = p.app _ (P.generic a)) := by
  constructor
  · rintro ⟨η, h⟩
    refine ⟨P.restrict η, ?_⟩
    intro a
    exact congrFun (congrArg (fun k => k.app (P.A a)) h) (P.generic a)
  · rintro ⟨d,h⟩
    refine ⟨P.desc d, (P.maps_eq_iff_generic _ _).2 ?_⟩
    intro a
    change b.app _ ((P.desc d).app _ (P.generic a)) = _
    rw [P.desc_generic]
    exact h a

-- Existence at each generator is precisely pointwise coverage everywhere;
-- compatibility is an additional condition for a natural choice.
theorem pointwise_surjective_iff_generic (b : W ⟶ P.functor) :
    (∀ X, Function.Surjective (b.app X)) ↔
    (∀ a, ∃ w : W.obj (P.A a), b.app _ w = P.generic a) := by
  constructor
  · intro h a
    exact h _ _
  · intro h X q
    refine Quotient.inductionOn q ?_
    rintro ⟨a,f⟩
    obtain ⟨w,hw⟩ := h a
    refine ⟨W.map f w, ?_⟩
    have hnat := congrFun (b.naturality f) w
    change b.app X (W.map f w) = P.push f (b.app _ w) at hnat
    rw [hnat,hw,P.generic_post]
    rfl

theorem section_iff_generic (b : W ⟶ P.functor) :
    (∃ η : P.functor ⟶ W, η ≫ b = 𝟙 _) ↔
    (∃ d : P.Data W, ∀ a, b.app _ (d.value a) = P.generic a) := by
  simpa using P.lift_iff_generic b (𝟙 P.functor)

theorem unrelated_cover_splits [IsEmpty P.J] (b : W ⟶ P.functor)
    (h : ∀ X, Function.Surjective (b.app X)) :
    ∃ η : P.functor ⟶ W, η ≫ b = 𝟙 _ := by
  apply (P.section_iff_generic b).2
  have hv := (P.pointwise_surjective_iff_generic b).1 h
  choose w hw using hv
  exact ⟨⟨w, fun k => isEmptyElim k⟩,hw⟩

-- Canonical free representative cover, and exact splitting criterion for
-- pointwise surjective witness maps, for arbitrary presented input.
def free : C ⥤ Type (max i v) where
  obj := P.Rep
  map := P.post
  map_id X := by
    funext r
    rcases r with ⟨a,f⟩
    change (⟨a,f ≫ 𝟙 X⟩ : P.Rep X) = ⟨a,f⟩
    rw [Category.comp_id]
  map_comp f g := by
    funext r
    rcases r with ⟨a,h⟩
    change (⟨a,h ≫ (f ≫ g)⟩ : P.Rep _) = ⟨a,(h ≫ f) ≫ g⟩
    rw [Category.assoc]

def freeGeneric (a : P.I) : P.Rep (P.A a) := ⟨a,𝟙 _⟩

theorem freeGeneric_post {X : C} (a : P.I) (f : P.A a ⟶ X) :
    P.post f (P.freeGeneric a) = ⟨a,f⟩ := by
  change (⟨a,𝟙 _ ≫ f⟩ : P.Rep X) = ⟨a,f⟩
  rw [Category.id_comp]

def cover : P.free ⟶ P.functor where
  app _ := P.cls
  naturality := by
    intro X Y f
    funext r
    rfl

theorem cover_pointwise_surjective (X : C) :
    Function.Surjective (P.cover.app X) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro r
  exact ⟨r,rfl⟩

theorem free_lift_of_pointwise_surj
    (p : P.free ⟶ V) (b : W ⟶ V) (h : ∀ X, Function.Surjective (b.app X)) :
    ∃ η : P.free ⟶ W, η ≫ b = p := by
  have hw : ∀ a : P.I, ∃ w : W.obj (P.A a),
      b.app _ w = p.app _ (P.freeGeneric a) := fun a => h _ _
  choose w hw using hw
  let η : P.free ⟶ W := {
    app := fun X r => W.map r.2 (w r.1)
    naturality := by
      intro X Y f
      funext r
      rcases r with ⟨a,g⟩
      change W.map (g ≫ f) (w a) = W.map f (W.map g (w a))
      rw [W.map_comp]
      rfl }
  refine ⟨η,?_⟩
  ext X r
  rcases r with ⟨a,f⟩
  change b.app X (W.map f (w a)) = p.app X ⟨a,f⟩
  have hb := congrFun (b.naturality f) (w a)
  change b.app X (W.map f (w a)) = V.map f (b.app _ (w a)) at hb
  rw [hb,hw]
  have hp := congrFun (p.naturality f) (P.freeGeneric a)
  change p.app X (P.post f (P.freeGeneric a)) =
    V.map f (p.app _ (P.freeGeneric a)) at hp
  rw [P.freeGeneric_post] at hp
  exact hp.symm

theorem splitting_cover_gives_lift
    (s : P.functor ⟶ P.free) (hs : s ≫ P.cover = 𝟙 _)
    (p : P.functor ⟶ V) (b : W ⟶ V)
    (h : ∀ X, Function.Surjective (b.app X)) :
    ∃ η : P.functor ⟶ W, η ≫ b = p := by
  obtain ⟨η,hη⟩ := P.free_lift_of_pointwise_surj (P.cover ≫ p) b h
  refine ⟨s ≫ η,?_⟩
  rw [Category.assoc,hη,← Category.assoc,hs,Category.id_comp]

theorem pointwise_projective_iff_cover_splits :
    (∀ (W : C ⥤ Type (max i v)) (b : W ⟶ P.functor),
      (∀ X, Function.Surjective (b.app X)) →
        ∃ η : P.functor ⟶ W, η ≫ b = 𝟙 _) ↔
    (∃ s : P.functor ⟶ P.free, s ≫ P.cover = 𝟙 _) := by
  constructor
  · intro h
    exact h _ P.cover P.cover_pointwise_surjective
  · rintro ⟨s,hs⟩ W b h
    exact P.splitting_cover_gives_lift s hs (𝟙 _) b h

theorem free_endomorphism_generic (e : P.free ⟶ P.free) (a : P.I) {X : C}
    (f : P.A a ⟶ X) :
    e.app X ⟨a,f⟩ = P.post f (e.app _ (P.freeGeneric a)) := by
  have h := congrFun (e.naturality f) (P.freeGeneric a)
  change e.app X (P.post f (P.freeGeneric a)) =
    P.post f (e.app _ (P.freeGeneric a)) at h
  rwa [P.freeGeneric_post] at h

def tag (e : P.free ⟶ P.free) (a : P.I) : P.I :=
  (e.app _ (P.freeGeneric a)).1

theorem free_endomorphism_tag (e : P.free ⟶ P.free) {X : C} (r : P.Rep X) :
    (e.app X r).1 = P.tag e r.1 := by
  rcases r with ⟨a,f⟩
  rw [P.free_endomorphism_generic e a f]
  rfl

theorem idempotent_tag (e : P.free ⟶ P.free) (he : e ≫ e = e) (a : P.I) :
    P.tag e (P.tag e a) = P.tag e a := by
  change P.tag e (e.app _ (P.freeGeneric a)).1 = _
  rw [← P.free_endomorphism_tag e]
  have h := congrFun (congrArg (fun k => k.app (P.A a)) he) (P.freeGeneric a)
  change e.app _ (e.app _ (P.freeGeneric a)) = e.app _ (P.freeGeneric a) at h
  rw [h]
  rfl

theorem fixed_image_has_fixed_tag (e : P.free ⟶ P.free) {X : C}
    (r : P.Rep X) (h : e.app X r = r) : P.tag e r.1 = r.1 := by
  rw [← P.free_endomorphism_tag e,h]

abbrev FixedTag (e : P.free ⟶ P.free) := {a : P.I // P.tag e a = a}

def fixedArrow (e : P.free ⟶ P.free) (a : P.FixedTag e) :
    P.A a.val ⟶ P.A a.val :=
  cast (congrArg (fun t : P.I => P.A t ⟶ P.A a.val) a.property)
    ((e.app _ (P.freeGeneric a.val)).2)

theorem fixedGeneric (e : P.free ⟶ P.free) (a : P.FixedTag e) :
    e.app _ (P.freeGeneric a.val) = ⟨a.val,P.fixedArrow e a⟩ := by
  apply Sigma.ext a.property
  exact HEq.symm (cast_heq _ _)

theorem fixedArrow_idempotent (e : P.free ⟶ P.free) (he : e ≫ e = e)
    (a : P.FixedTag e) :
    P.fixedArrow e a ≫ P.fixedArrow e a = P.fixedArrow e a := by
  have h := congrFun (congrArg (fun k => k.app (P.A a.val)) he)
    (P.freeGeneric a.val)
  change e.app _ (e.app _ (P.freeGeneric a.val)) = e.app _ (P.freeGeneric a.val) at h
  rw [P.fixedGeneric e a] at h
  rw [P.free_endomorphism_generic e a.val (P.fixedArrow e a), P.fixedGeneric e a] at h
  change (⟨a.val,P.fixedArrow e a ≫ P.fixedArrow e a⟩ : P.Rep (P.A a.val)) =
    ⟨a.val,P.fixedArrow e a⟩ at h
  exact eq_of_heq (Sigma.ext_iff.mp h).2

theorem fixed_of_tag_arrow (e : P.free ⟶ P.free) (a : P.FixedTag e)
    {X : C} (f : P.A a.val ⟶ X) :
    e.app X ⟨a.val,f⟩ = ⟨a.val,f⟩ ↔ P.fixedArrow e a ≫ f = f := by
  rw [P.free_endomorphism_generic e a.val f,P.fixedGeneric e a]
  change (⟨a.val,P.fixedArrow e a ≫ f⟩ : P.Rep X) = ⟨a.val,f⟩ ↔ _
  constructor
  · exact fun h => eq_of_heq (Sigma.ext_iff.mp h).2
  · intro h
    rw [h]

-- A family of actual splittings gives an exact decomposition of the image
-- into one representable for each fixed tag; no choice per arbitrary X.
variable (e : P.free ⟶ P.free)
variable (B : P.FixedTag e → C)
variable (p : (a : P.FixedTag e) → P.A a.val ⟶ B a)
variable (m : (a : P.FixedTag e) → B a ⟶ P.A a.val)
variable (hp : ∀ a, p a ≫ m a = P.fixedArrow e a)
variable (hm : ∀ a, m a ≫ p a = 𝟙 (B a))

def splitImageMap (X : C) :
    (Σ a : P.FixedTag e, B a ⟶ X) → {r : P.Rep X // e.app X r = r} :=
  fun q => ⟨⟨q.1.val,p q.1 ≫ q.2⟩,
    (P.fixed_of_tag_arrow e q.1 _).2 (by
      rw [← hp q.1,Category.assoc,← Category.assoc (m q.1) (p q.1),
        hm q.1,Category.id_comp])⟩

theorem splitImageMap_injective (X : C) :
    Function.Injective (P.splitImageMap e B p m hp hm X) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ h
  have hs := congrArg Subtype.val h
  change (⟨a.val,p a ≫ f⟩ : P.Rep X) = ⟨b.val,p b ≫ g⟩ at hs
  have ht : a = b := Subtype.ext (congrArg Sigma.fst hs)
  subst b
  have hh : p a ≫ f = p a ≫ g := eq_of_heq (Sigma.ext_iff.mp hs).2
  have hk := congrArg (fun k => m a ≫ k) hh
  change m a ≫ (p a ≫ f) = m a ≫ (p a ≫ g) at hk
  rw [← Category.assoc,← Category.assoc,hm a,Category.id_comp,Category.id_comp] at hk
  subst g
  rfl

theorem splitImageMap_surjective (X : C) :
    Function.Surjective (P.splitImageMap e B p m hp hm X) := by
  rintro ⟨⟨a,f⟩,h⟩
  let a' : P.FixedTag e := ⟨a,P.fixed_image_has_fixed_tag e _ h⟩
  refine ⟨⟨a', m a' ≫ f⟩,?_⟩
  apply Subtype.ext
  change (⟨a,p a' ≫ (m a' ≫ f)⟩ : P.Rep X) = ⟨a,f⟩
  rw [← Category.assoc,hp a']
  exact congrArg (fun k => (⟨a,k⟩ : P.Rep X)) ((P.fixed_of_tag_arrow e a' f).1 h)

theorem splitImageMap_bijective (X : C) :
    Function.Bijective (P.splitImageMap e B p m hp hm X) :=
  ⟨P.splitImageMap_injective e B p m hp hm X,
    P.splitImageMap_surjective e B p m hp hm X⟩

theorem splitImageMap_natural {X Y : C} (f : X ⟶ Y)
    (r : Σ a : P.FixedTag e, B a ⟶ X) :
    (P.splitImageMap e B p m hp hm Y ⟨r.1,r.2 ≫ f⟩).val =
      P.post f (P.splitImageMap e B p m hp hm X r).val := by
  rcases r with ⟨a,h⟩
  change (⟨a.val,p a ≫ (h ≫ f)⟩ : P.Rep Y) = ⟨a.val,(p a ≫ h) ≫ f⟩
  rw [Category.assoc]

section Coequalizers

open CategoryTheory.Limits

variable [HasCoequalizers C]
variable (he : e ≫ e = e)

noncomputable def splitObj (a : P.FixedTag e) : C :=
  coequalizer (P.fixedArrow e a) (𝟙 _)

noncomputable def splitProjection (a : P.FixedTag e) : P.A a.val ⟶ P.splitObj e a :=
  coequalizer.π _ _

noncomputable def splitInclusion (a : P.FixedTag e) : P.splitObj e a ⟶ P.A a.val :=
  coequalizer.desc (P.fixedArrow e a) (by
    rw [P.fixedArrow_idempotent e he a,Category.id_comp])

theorem splitProjection_inclusion (a : P.FixedTag e) :
    P.splitProjection e a ≫ P.splitInclusion e he a = P.fixedArrow e a := by
  apply coequalizer.π_desc

theorem splitInclusion_projection (a : P.FixedTag e) :
    P.splitInclusion e he a ≫ P.splitProjection e a = 𝟙 _ := by
  apply coequalizer.hom_ext
  change P.splitProjection e a ≫ (P.splitInclusion e he a ≫ P.splitProjection e a) =
    P.splitProjection e a ≫ 𝟙 _
  rw [← Category.assoc, P.splitProjection_inclusion e he a,Category.comp_id]
  exact (coequalizer.condition (P.fixedArrow e a) (𝟙 _)).trans (Category.id_comp _)

theorem fixed_image_representable_decomposition (X : C) :
    Function.Bijective
      (P.splitImageMap e (P.splitObj e) (P.splitProjection e)
        (P.splitInclusion e he) (P.splitProjection_inclusion e he)
        (P.splitInclusion_projection e he) X) :=
  P.splitImageMap_bijective _ _ _ _ _ _ _

end Coequalizers

-- A section of the canonical cover identifies the presented functor with
-- the fixed image of a genuine natural idempotent of its free cover.
variable (s : P.functor ⟶ P.free)
variable (hs : s ≫ P.cover = 𝟙 _)

include hs in
theorem section_image_idempotent : (P.cover ≫ s) ≫ (P.cover ≫ s) = P.cover ≫ s := by
  rw [Category.assoc,← Category.assoc s P.cover s,hs,Category.id_comp]

def sectionImage (X : C) : P.Q X → {r : P.Rep X // (P.cover ≫ s).app X r = r} :=
  fun q => ⟨s.app X q, by
    have h := congrFun (congrArg (fun k => k.app X) hs) q
    change P.cover.app X (s.app X q) = q at h
    change s.app X (P.cover.app X (s.app X q)) = _
    rw [h]⟩

theorem sectionImage_bijective (X : C) :
    Function.Bijective (P.sectionImage s hs X) := by
  have law (q : P.Q X) : P.cover.app X (s.app X q) = q :=
    congrFun (congrArg (fun k => k.app X) hs) q
  constructor
  · intro q q' h
    have h' := congrArg (fun x => P.cover.app X x.val) h
    change P.cover.app X (s.app X q) = P.cover.app X (s.app X q') at h'
    simpa only [law] using h'
  · rintro ⟨r,hr⟩
    refine ⟨P.cover.app X r,?_⟩
    apply Subtype.ext
    exact hr

section ProjectiveDecomposition

open CategoryTheory.Limits

variable [HasCoequalizers C]

noncomputable def splitSum : C ⥤ Type (max i v) where
  obj X := Σ a : P.FixedTag (P.cover ≫ s), P.splitObj (P.cover ≫ s) a ⟶ X
  map f r := ⟨r.1,r.2 ≫ f⟩
  map_id X := by
    funext r
    rcases r with ⟨a,f⟩
    change (⟨a,f ≫ 𝟙 X⟩ : Σ a : P.FixedTag (P.cover ≫ s),
      P.splitObj (P.cover ≫ s) a ⟶ X) = ⟨a,f⟩
    rw [Category.comp_id]
  map_comp f g := by
    funext r
    rcases r with ⟨a,h⟩
    change (⟨a,h ≫ (f ≫ g)⟩ : Σ a : P.FixedTag (P.cover ≫ s),
      P.splitObj (P.cover ≫ s) a ⟶ _) = ⟨a,(h ≫ f) ≫ g⟩
    rw [Category.assoc]

noncomputable def toFixedImage (X : C) :
    (P.splitSum s).obj X → {r : P.Rep X // (P.cover ≫ s).app X r = r} :=
  P.splitImageMap (P.cover ≫ s) (P.splitObj (P.cover ≫ s))
    (P.splitProjection (P.cover ≫ s))
    (P.splitInclusion (P.cover ≫ s) (P.section_image_idempotent s hs))
    (P.splitProjection_inclusion (P.cover ≫ s) (P.section_image_idempotent s hs))
    (P.splitInclusion_projection (P.cover ≫ s) (P.section_image_idempotent s hs)) X

theorem toFixedImage_bijective (X : C) :
    Function.Bijective (P.toFixedImage s hs X) :=
  P.fixed_image_representable_decomposition _ _ _

noncomputable def sumComponent (X : C) :
    (P.splitSum s).obj X → P.Q X :=
  fun r => P.cover.app X (P.toFixedImage s hs X r).val

theorem sumComponent_bijective (X : C) :
    Function.Bijective (P.sumComponent s hs X) := by
  have law (q : P.Q X) : P.cover.app X (s.app X q) = q :=
    congrFun (congrArg (fun k => k.app X) hs) q
  constructor
  · intro x y h
    apply (P.toFixedImage_bijective s hs X).1
    apply Subtype.ext
    have hx := (P.toFixedImage s hs X x).property
    have hy := (P.toFixedImage s hs X y).property
    change s.app X (P.cover.app X (P.toFixedImage s hs X x).val) = _ at hx
    change s.app X (P.cover.app X (P.toFixedImage s hs X y).val) = _ at hy
    rw [← hx,← hy]
    exact congrArg (s.app X) h
  · intro q
    obtain ⟨r,hr⟩ := (P.toFixedImage_bijective s hs X).2 (P.sectionImage s hs X q)
    refine ⟨r,?_⟩
    change P.cover.app X (P.toFixedImage s hs X r).val = q
    rw [hr]
    exact law q

theorem sumComponent_natural {X Y : C} (f : X ⟶ Y) (r : (P.splitSum s).obj X) :
    P.sumComponent s hs Y ((P.splitSum s).map f r) =
      P.push f (P.sumComponent s hs X r) := by
  change P.cls (P.toFixedImage s hs Y ⟨r.1,r.2 ≫ f⟩).val =
    P.push f (P.cls (P.toFixedImage s hs X r).val)
  rw [P.push_cls]
  apply congrArg P.cls
  exact P.splitImageMap_natural _ _ _ _ _ _ f r

noncomputable def sectionDecomposition : P.splitSum s ≅ P.functor :=
  NatIso.ofComponents
    (fun X => (Equiv.ofBijective _ (P.sumComponent_bijective s hs X)).toIso)
    (by
      intro X Y f
      funext r
      exact P.sumComponent_natural s hs f r)

theorem projective_has_representable_decomposition
    (h : ∀ (W : C ⥤ Type (max i v)) (b : W ⟶ P.functor),
      (∀ X, Function.Surjective (b.app X)) →
        ∃ η : P.functor ⟶ W, η ≫ b = 𝟙 _) :
    ∃ s : P.functor ⟶ P.free, Nonempty (P.splitSum s ≅ P.functor) := by
  obtain ⟨s,hs⟩ := (P.pointwise_projective_iff_cover_splits).1 h
  exact ⟨s,⟨P.sectionDecomposition s hs⟩⟩

noncomputable def splitPres : Pres.{u,v,i,j} C where
  I := P.FixedTag (P.cover ≫ s)
  J := PEmpty
  A := P.splitObj (P.cover ≫ s)
  B x := PEmpty.elim x
  left x := PEmpty.elim x
  right x := PEmpty.elim x
  lmap x := PEmpty.elim x
  rmap x := PEmpty.elim x

omit [HasCoequalizers C] in
theorem free_iso_gives_projective (Q : Pres.{u,v,i,j} C)
    (iso : Q.free ≅ P.functor) :
    (∀ (W : C ⥤ Type (max i v)) (b : W ⟶ P.functor),
      (∀ X, Function.Surjective (b.app X)) →
        ∃ η : P.functor ⟶ W, η ≫ b = 𝟙 _) := by
  intro W b h
  obtain ⟨η,hη⟩ := Q.free_lift_of_pointwise_surj iso.hom b h
  exact ⟨iso.inv ≫ η, by rw [Category.assoc,hη,iso.inv_hom_id]⟩

theorem projective_iff_coproduct_of_representables :
    (∀ (W : C ⥤ Type (max i v)) (b : W ⟶ P.functor),
      (∀ X, Function.Surjective (b.app X)) →
        ∃ η : P.functor ⟶ W, η ≫ b = 𝟙 _) ↔
    ∃ Q : Pres.{u,v,i,j} C, Nonempty (Q.free ≅ P.functor) := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (P.pointwise_projective_iff_cover_splits).1 h
    refine ⟨P.splitPres s, ⟨?_⟩⟩
    exact P.sectionDecomposition s hs
  · rintro ⟨Q,⟨iso⟩⟩
    exact P.free_iso_gives_projective Q iso

end ProjectiveDecomposition

end Pres

section FinitePath

variable {A : Type u} (r : A → A → Prop)

abbrev SymEdge : A → A → Prop := fun a b => r a b ∨ r b a

theorem symEdge_reverse {a b : A} : SymEdge r a b → SymEdge r b a := by
  exact Or.symm

theorem chain_reverse {a b : A} (h : ReflTransGen (SymEdge r) a b) :
    ReflTransGen (SymEdge r) b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact (ReflTransGen.single (symEdge_reverse r e)).trans ih

theorem eqv_iff_finite_chain {a b : A} :
    EqvGen r a b ↔ ReflTransGen (SymEdge r) a b := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact .single (Or.inl h)
    | refl _ => exact .refl
    | symm x y h ih => exact chain_reverse r ih
    | trans x y z h k ih ik => exact ih.trans ik
  · intro h
    induction h with
    | refl => exact EqvGen.refl _
    | tail _ e ih =>
      apply EqvGen.trans _ _ _ ih
      rcases e with e|e
      · exact EqvGen.rel _ _ e
      · exact EqvGen.symm _ _ (EqvGen.rel _ _ e)

theorem quotient_equality_finite_chain (P : Pres.{u,v,i,j} C) {X : C}
    (r s : P.Rep X) :
    P.cls r = P.cls s ↔ ReflTransGen (SymEdge (P.Edge X)) r s := by
  exact (P.cls_eq_iff r s).trans (eqv_iff_finite_chain (P.Edge X))

end FinitePath

section QuotientEqualizer

variable {A : Type u} {B : Type v} (S : Setoid A) (T : Setoid B)
variable (f g : A → B) (hf : ∀ a b, S.r a b → T.r (f a) (f b))
variable (hg : ∀ a b, S.r a b → T.r (g a) (g b))

abbrev Lift := {a : A // T.r (f a) (g a)}

def liftSetoid : Setoid (Lift T f g) where
  r a b := S.r a.val b.val
  iseqv := ⟨fun _ => S.refl _, fun h => S.symm h, fun h k => S.trans h k⟩

def qf : Quotient S → Quotient T := Quotient.map f hf

def qg : Quotient S → Quotient T := Quotient.map g hg

abbrev Equalizer := {a : Quotient S // qf S T f hf a = qg S T g hg a}

def erase : Quotient (liftSetoid S T f g) → Equalizer S T f g hf hg :=
  Quotient.lift (fun a : Lift T f g =>
    ⟨Quotient.mk _ a.val, Quotient.sound a.property⟩)
    (fun _ _ h => Subtype.ext (Quotient.sound h))

theorem erase_mk (a : Lift T f g) :
    (erase S T f g hf hg (Quotient.mk _ a)).val = Quotient.mk _ a.val := by rfl

theorem erase_injective : Function.Injective (erase S T f g hf hg) := by
  intro a b h
  revert h
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y h
  apply Quotient.sound
  change S.r x.val y.val
  apply Quotient.exact (s := S)
  exact congrArg (fun p : Equalizer S T f g hf hg => p.val) h

theorem erase_surjective : Function.Surjective (erase S T f g hf hg) := by
  rintro ⟨a, h⟩
  revert h
  refine Quotient.inductionOn a ?_
  intro x h
  let r : Lift T f g := ⟨x, Quotient.exact h⟩
  refine ⟨Quotient.mk _ r, ?_⟩
  apply Subtype.ext
  rfl

theorem erase_bijective : Function.Bijective (erase S T f g hf hg) := by
  exact ⟨erase_injective S T f g hf hg, erase_surjective S T f g hf hg⟩

noncomputable def equalizerEquiv :
    Quotient (liftSetoid S T f g) ≃ Equalizer S T f g hf hg :=
  Equiv.ofBijective _ (erase_bijective S T f g hf hg)

end QuotientEqualizer

end Palimpsest.P12
