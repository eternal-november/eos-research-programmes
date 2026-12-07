import Mathlib

open CategoryTheory
universe u v

namespace DependentWeighted

section Dependent
variable {B G : Type*} (E W : B → Type*)
variable (R S : ∀ b, E b → Type*) (a : G → B)
variable (f : ∀ b e, R b e → S b e)

def WeightedRecord (b : B) := W b → ∀ e : E b, R b e
def MarkedFamily := ∀ g : G, WeightedRecord E W R (a g)
def JointIndex := Σ g : G,W (a g) × E (a g)
def JointRecord := ∀ j : JointIndex E W a, R (a j.1) j.2.2

def flatten :
    MarkedFamily E W R a ≃ JointRecord E W R a where
  toFun x j := x j.1 j.2.1 j.2.2
  invFun x g w e := x ⟨g,w,e⟩
  left_inv x := rfl
  right_inv x := by funext ⟨g,w,e⟩; rfl

def mapMarked : MarkedFamily E W R a → MarkedFamily E W S a :=
  fun x g w e => f (a g) e (x g w e)

def mapJoint : JointRecord E W R a → JointRecord E W S a :=
  fun x j => f (a j.1) j.2.2 (x j)

theorem flatten_intertwines (x : MarkedFamily E W R a) :
    flatten E W S a (mapMarked E W R S a f x) =
      mapJoint E W R S a f (flatten E W R a x) := rfl

theorem flatten_exact_iff (x y : MarkedFamily E W R a) :
    flatten E W R a x = flatten E W R a y ↔ x = y :=
  (flatten E W R a).injective.eq_iff

theorem flattened_inj_iff :
    Function.Injective (mapMarked E W R S a f) ↔
      Function.Injective (mapJoint E W R S a f) := by
  constructor
  · intro h x y he
    obtain ⟨x',rfl⟩ := (flatten E W R a).surjective x
    obtain ⟨y',rfl⟩ := (flatten E W R a).surjective y
    apply congrArg (flatten E W R a)
    apply h
    apply (flatten E W S a).injective
    simpa only [flatten_intertwines] using he
  · intro h x y he
    apply (flatten E W R a).injective
    apply h
    simpa only [← flatten_intertwines] using congrArg (flatten E W S a) he

theorem flattened_surj_iff :
    Function.Surjective (mapMarked E W R S a f) ↔
      Function.Surjective (mapJoint E W R S a f) := by
  constructor
  · intro h y
    obtain ⟨y',rfl⟩ := (flatten E W S a).surjective y
    obtain ⟨x,hx⟩ := h y'
    exact ⟨flatten E W R a x,by rw [← flatten_intertwines,hx]⟩
  · intro h y
    obtain ⟨x,hx⟩ := h (flatten E W S a y)
    obtain ⟨x',rfl⟩ := (flatten E W R a).surjective x
    exact ⟨x',(flatten E W S a).injective
      ((flatten_intertwines E W R S a f x').trans hx)⟩

theorem flattened_bijective_iff :
    Function.Bijective (mapMarked E W R S a f) ↔
      Function.Bijective (mapJoint E W R S a f) := by
  unfold Function.Bijective
  rw [flattened_inj_iff,flattened_surj_iff]

def LiftFibre (s : MarkedFamily E W S a) :=
  {r : MarkedFamily E W R a // mapMarked E W R S a f r = s}

def LocalLift (s : MarkedFamily E W S a) (j : JointIndex E W a) :=
  {x : R (a j.1) j.2.2 // f (a j.1) j.2.2 x = s j.1 j.2.1 j.2.2}

def actualLiftEquiv (s : MarkedFamily E W S a) :
    LiftFibre E W R S a f s ≃ (∀ j,LocalLift E W R S a f s j) where
  toFun x j := ⟨x.val j.1 j.2.1 j.2.2,
    congrFun (congrFun (congrFun x.property j.1) j.2.1) j.2.2⟩
  invFun x := ⟨fun g w e => (x ⟨g,w,e⟩).val,
    funext (fun g => funext (fun w => funext (fun e => (x ⟨g,w,e⟩).property)))⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by funext ⟨g,w,e⟩; apply Subtype.ext; rfl

theorem actual_lift_exists_iff (s : MarkedFamily E W S a) :
    Nonempty (LiftFibre E W R S a f s) ↔
      ∀ j,Nonempty (LocalLift E W R S a f s j) := by
  constructor
  · rintro ⟨x⟩ j
    exact ⟨actualLiftEquiv E W R S a f s x j⟩
  · intro h
    exact ⟨(actualLiftEquiv E W R S a f s).symm
      (fun j => Classical.choice (h j))⟩

theorem exact_lifts_local_subsingleton (s : MarkedFamily E W S a)
    (h : ∀ j,Subsingleton (LocalLift E W R S a f s j)) :
    Subsingleton (LiftFibre E W R S a f s) := by
  constructor
  intro x y
  apply (actualLiftEquiv E W R S a f s).injective
  funext j
  exact (h j).elim _ _

theorem actual_domain_empty_has_unique_record
    (h : IsEmpty (JointIndex E W a)) (s : MarkedFamily E W S a) :
    Nonempty (LiftFibre E W R S a f s) ∧
      Subsingleton (LiftFibre E W R S a f s) := by
  constructor
  · rw [actual_lift_exists_iff]
    exact fun j => (h.false j).elim
  · apply exact_lifts_local_subsingleton
    intro j
    exact (h.false j).elim

end Dependent

section CategoryLifting
variable {C : Type u} [Category.{v} C]

def WeakRelative {A B X Y : C} (i : A ⟶ B) (e : X ⟶ Y) : Prop :=
  ∀ a : A ⟶ X, ∀ b : B ⟶ Y, a ≫ e = i ≫ b →
    ∃ l : B ⟶ X, i ≫ l = a ∧ l ≫ e = b

theorem has_lifting_property_iff_weak {A B X Y : C}
    (i : A ⟶ B) (e : X ⟶ Y) :
    HasLiftingProperty i e ↔ WeakRelative i e := by
  constructor
  · intro h a b hab
    let sq : CommSq a i e b := ⟨hab⟩
    letI : HasLiftingProperty i e := h
    letI : sq.HasLift := HasLiftingProperty.sq_hasLift sq
    exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩
  · intro h
    constructor
    intro a b sq
    obtain ⟨l,hl,hr⟩ := h a b sq.w
    exact ⟨⟨l,hl,hr⟩⟩

theorem relative_lifting_retract {A B K X Y : C}
    (u : A ⟶ B) (cell : A ⟶ K) (s : B ⟶ K) (r : K ⟶ B)
    (hs : u ≫ s = cell) (hr : s ≫ r = 𝟙 B)
    (e : X ⟶ Y) (hc : WeakRelative cell e) :
    WeakRelative u e := by
  intro a b h
  have hcomp : cell ≫ r = u := by rw [← hs,Category.assoc,hr,Category.comp_id]
  have h' : a ≫ e = cell ≫ (r ≫ b) := by
    rw [← Category.assoc,hcomp,← h]
  obtain ⟨l,hl,he⟩ := hc a (r ≫ b) h'
  exact ⟨s ≫ l,by rw [← Category.assoc,hs,hl],
    by rw [Category.assoc,he,← Category.assoc,hr,Category.id_comp]⟩

theorem relative_retract_from_lift {A B K : C}
    (u : A ⟶ B) (cell : A ⟶ K) (r : K ⟶ B)
    (h : cell ≫ r = u) (hu : WeakRelative u r) :
    ∃ s : B ⟶ K, u ≫ s = cell ∧ s ≫ r = 𝟙 B := by
  exact hu cell (𝟙 B) (by rw [h,Category.comp_id])

theorem relative_lifts_comp {A B K X Y : C}
    (i : A ⟶ B) (j : B ⟶ K) (e : X ⟶ Y)
    (hi : WeakRelative i e) (hj : WeakRelative j e) :
    WeakRelative (i ≫ j) e := by
  intro a b he
  obtain ⟨x,hx,hxe⟩ := hi a (j ≫ b) (by simpa only [Category.assoc] using he)
  obtain ⟨l,hl,he⟩ := hj x b hxe
  exact ⟨l,by rw [Category.assoc,hl,hx],he⟩

theorem arrow_left_context {D R S : C} (e : R ⟶ S)
    (a : D ⟶ R) :
    ∃ h : Arrow.mk (𝟙 D) ⟶ Arrow.mk e, h.left = a ∧ h.right = a ≫ e := by
  exact ⟨Arrow.homMk a (a ≫ e) (by simp),rfl,rfl⟩

theorem arrow_context_lifts_exactly {D R S : C} (e : R ⟶ S) (s : D ⟶ S) :
    (∃ h : Arrow.mk (𝟙 D) ⟶ Arrow.mk e, h.right = s) ↔
      ∃ a : D ⟶ R, a ≫ e = s := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h.left,by have h' := Arrow.w h; simpa [hh] using h'⟩
  · rintro ⟨a,ha⟩
    obtain ⟨h,_,hh⟩ := arrow_left_context e a
    exact ⟨h,hh.trans ha⟩

end CategoryLifting

section PresheafProjectivity
variable {C : Type u} [SmallCategory C]
abbrev Psh (C : Type u) [SmallCategory C] := C ⥤ Type u

def Cover (F : Psh C) : Psh C where
  obj Y := Σ j : (Σ X : C,F.obj X), j.1 ⟶ Y
  map {Y Z} h := fun x => ⟨x.1,x.2 ≫ h⟩
  map_id X := by funext ⟨j,f⟩; simp
  map_comp f g := by funext ⟨j,h⟩; simp [Category.assoc]

def coverEval (F : Psh C) : Cover F ⟶ F where
  app Y x := F.map x.2 x.1.2
  naturality X Y f := by
    funext ⟨j,h⟩
    change F.map (h ≫ f) j.2 = F.map f (F.map h j.2)
    rw [F.map_comp]
    rfl

def PointwiseSurj {A B : Psh C} (e : A ⟶ B) : Prop :=
  ∀ X,Function.Surjective (e.app X)

theorem canonical_cover_surj (F : Psh C) : PointwiseSurj (coverEval F) := by
  intro X x
  refine ⟨⟨⟨X,x⟩,𝟙 X⟩,?_⟩
  change F.map (𝟙 X) x = x
  rw [F.map_id]
  rfl

def ProjectivePsh (F : Psh C) : Prop :=
  ∀ {A B : Psh C} (e : A ⟶ B), PointwiseSurj e →
     ∀ a : F ⟶ B, ∃ l : F ⟶ A,l ≫ e = a

noncomputable def coverLift {F A B : Psh C} (e : A ⟶ B)
    (h : PointwiseSurj e) (a : Cover F ⟶ B) : Cover F ⟶ A where
  app Y x := A.map x.2 (Classical.choose
    (h x.1.1 (a.app x.1.1 ⟨x.1,𝟙 x.1.1⟩)))
  naturality X Y f := by
    funext ⟨j,jx⟩
    change A.map (jx ≫ f) _ = A.map f (A.map jx _)
    rw [A.map_comp]
    rfl

theorem cover_lift_factor {F A B : Psh C} (e : A ⟶ B)
    (h : PointwiseSurj e) (a : Cover F ⟶ B) :
    coverLift e h a ≫ e = a := by
  ext Y ⟨j,f⟩
  change e.app Y (A.map f (Classical.choose
    (h j.1 (a.app j.1 ⟨j,𝟙 j.1⟩)))) = a.app Y ⟨j,f⟩
  have hn := congrFun (e.naturality f) (Classical.choose
    (h j.1 (a.app j.1 ⟨j,𝟙 j.1⟩)))
  change e.app Y (A.map f _) = B.map f (e.app j.1 _) at hn
  rw [hn,Classical.choose_spec (h j.1 (a.app j.1 ⟨j,𝟙 j.1⟩))]
  have ha := congrFun (a.naturality f) (⟨j,𝟙 j.1⟩ : (Cover F).obj j.1)
  change a.app Y ⟨j,𝟙 j.1 ≫ f⟩ = B.map f (a.app j.1 ⟨j,𝟙 j.1⟩) at ha
  simpa using ha.symm

theorem covariant_cover_projective (F : Psh C) : ProjectivePsh (Cover F) :=
  fun e h a => ⟨coverLift e h a,cover_lift_factor e h a⟩

theorem retract_projective {F P : Psh C} (s : F ⟶ P) (r : P ⟶ F)
    (h : s ≫ r = 𝟙 F) (hp : ProjectivePsh P) : ProjectivePsh F := by
  intro A B e he a
  obtain ⟨l,hl⟩ := hp e he (r ≫ a)
  exact ⟨s ≫ l,by rw [Category.assoc,hl,← Category.assoc,h,Category.id_comp]⟩

theorem projective_iff_canonical_cover_splits (F : Psh C) :
    ProjectivePsh F ↔ ∃ s : F ⟶ Cover F,s ≫ coverEval F = 𝟙 F := by
  constructor
  · intro h
    exact h (coverEval F) (canonical_cover_surj F) (𝟙 F)
  · rintro ⟨s,hs⟩
    exact retract_projective s (coverEval F) hs (covariant_cover_projective F)

theorem failure_of_projectivity_has_actual_cover_obstruction (F : Psh C)
    (h : ¬ ProjectivePsh F) :
    PointwiseSurj (coverEval F) ∧
      ¬ ∃ s : F ⟶ Cover F,s ≫ coverEval F = 𝟙 F :=
  ⟨canonical_cover_surj F,fun hs => h ((projective_iff_canonical_cover_splits F).mpr hs)⟩

end PresheafProjectivity

section ActualSemanticImage
variable {C : Type u} [SmallCategory C]

def semanticImage {A B : Psh C} (e : A ⟶ B) : Psh C where
  obj X := Set.range (e.app X)
  map {X Y} f x := ⟨B.map f x.val,by
    obtain ⟨a,ha⟩ := x.property
    refine ⟨A.map f a,?_⟩
    have hn := congrFun (e.naturality f) a
    rw [← ha]
    exact hn⟩
  map_id x := by funext a; apply Subtype.ext; simp
  map_comp f g := by funext a; apply Subtype.ext; simp

def semanticInclusion {A B : Psh C} (e : A ⟶ B) : semanticImage e ⟶ B where
  app _ := Subtype.val
  naturality _ _ _ := rfl

def semanticFactor {A B : Psh C} (e : A ⟶ B) : A ⟶ semanticImage e where
  app X a := ⟨e.app X a,⟨a,rfl⟩⟩
  naturality X Y f := by
    funext x
    apply Subtype.ext
    exact congrFun (e.naturality f) x

theorem native_image_is_actual_factorization {A B : Psh C} (e : A ⟶ B) :
    semanticFactor e ≫ semanticInclusion e = e := by ext X x; rfl

theorem native_image_factor_pointwise_surj {A B : Psh C} (e : A ⟶ B) :
    PointwiseSurj (semanticFactor e) := by
  intro X y
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

theorem native_image_inclusion_monic_on_points {A B : Psh C} (e : A ⟶ B) (X : C) :
    Function.Injective ((semanticInclusion e).app X) := Subtype.val_injective

noncomputable def pointwiseSurjImageReturn {A B : Psh C} (e : A ⟶ B)
    (he : PointwiseSurj e) : B ⟶ semanticImage e where
  app X b := ⟨b,he X b⟩
  naturality _ _ _ := rfl

theorem pointwise_surj_image_return {A B : Psh C} (e : A ⟶ B) (he : PointwiseSurj e) :
    pointwiseSurjImageReturn e he ≫ semanticInclusion e = 𝟙 B := by ext X x; rfl

theorem projective_repairs_all_images (F : Psh C) (h : ProjectivePsh F)
    {A B : Psh C} (e : A ⟶ B) (a : F ⟶ semanticImage e) :
    ∃ l : F ⟶ A,l ≫ semanticFactor e = a :=
  h (semanticFactor e) (native_image_factor_pointwise_surj e) a

theorem universal_image_formation_iff_projective (F : Psh C) :
    (∀ {A B : Psh C} (e : A ⟶ B) (a : F ⟶ semanticImage e),
      ∃ l : F ⟶ A,l ≫ semanticFactor e = a) ↔ ProjectivePsh F := by
  constructor
  · intro h A B e he a
    obtain ⟨l,hl⟩ := h e (a ≫ pointwiseSurjImageReturn e he)
    refine ⟨l,?_⟩
    calc
      l ≫ e = l ≫ (semanticFactor e ≫ semanticInclusion e) := by rw [native_image_is_actual_factorization]
      _ = a := by rw [← Category.assoc,hl,Category.assoc,pointwise_surj_image_return,Category.comp_id]
  · intro h A B e a
    exact projective_repairs_all_images F h e a

theorem failure_image_formation_iff_cover_not_split (F : Psh C) :
    (¬ ∀ {A B : Psh C} (e : A ⟶ B) (a : F ⟶ semanticImage e),
       ∃ l : F ⟶ A,l ≫ semanticFactor e = a) ↔
      ¬ ∃ s : F ⟶ Cover F,s ≫ coverEval F = 𝟙 F := by
  rw [universal_image_formation_iff_projective,projective_iff_canonical_cover_splits]

end ActualSemanticImage

section LocalGroupObstruction
def q42 : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom
theorem q42_surjective : Function.Surjective q42 := by
  intro x
  fin_cases x
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩
theorem q42_no_homomorphic_section :
    ¬ ∃ s : ZMod 2 →+ ZMod 4, ∀ x,q42 (s x) = x := by
  rintro ⟨s,hs⟩
  have h : s 1 + s 1 = 0 := by
    rw [← s.map_add]
    have he : (1 : ZMod 2) + 1 = 0 := by decide
    rw [he,s.map_zero]
  have hq := hs 1
  generalize he : s 1 = x at h hq
  fin_cases x
  · exact (by decide : q42 0 ≠ 1) hq
  · exact (by decide : (1 : ZMod 4) + 1 ≠ 0) h
  · exact (by decide : q42 2 ≠ 1) hq
  · exact (by decide : (3 : ZMod 4) + 3 ≠ 0) h
end LocalGroupObstruction

end DependentWeighted
