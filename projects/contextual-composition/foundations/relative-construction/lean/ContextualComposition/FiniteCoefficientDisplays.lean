module
public import ContextualComposition.NativeContextExtension
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
set_option backward.isDefEq.respectTransparency false
universe u v t w s
variable {X : Type v} [Category.{t} X] {Y : Type w} [Category.{s} Y]
variable (P : NativeProjectionClass.{u}) (A : Type u)

/-- Only the total raw projection is tested. The coefficient and index universes may differ. -/
def allowed (c : X ⥤ Type) : ObjectProperty (A → X) :=
  fun D => P.admissible (Sigma.fst : (Σ a, ULift.{u} (c.obj (D a))) → A)

abbrev Display (c : X ⥤ Type) := (allowed P A c).FullSubcategory

def displayExtension (c : X ⥤ Type) : Display P A c ⥤ Type u where
  obj D := Σ a, ULift.{u} (c.obj (D.obj a))
  map p := TypeCat.ofHom fun x => ⟨x.1, ⟨(c.map (p.hom x.1)) x.2.down⟩⟩
  map_id D := by
    apply ConcreteCategory.hom_ext
    intro x
    change (⟨x.1, ⟨(c.map (𝟙 (D.obj x.1))) x.2.down⟩⟩ : Σ a, ULift.{u} (c.obj (D.obj a))) = x
    rw [c.map_id]
    rfl
  map_comp {D E G} p q := by
    apply ConcreteCategory.hom_ext
    intro x
    change (⟨x.1, ⟨(c.map (p.hom x.1 ≫ q.hom x.1)) x.2.down⟩⟩ : Σ a, ULift.{u} (c.obj (G.obj a))) = _
    rw [c.map_comp]
    rfl

variable (J : X ⥤ Y) (c : Y ⥤ Type)

def displayInclusion : Display P A (J ⋙ c) ⥤ Display P A c where
  obj D := ⟨fun a => J.obj (D.obj a), D.property⟩
  map p := ObjectProperty.homMk (fun a => J.map (p.hom a))
  map_id D := ObjectProperty.hom_ext _ (funext fun a => J.map_id (D.obj a))
  map_comp p q := ObjectProperty.hom_ext _ (funext fun a => J.map_comp (p.hom a) (q.hom a))

def displayFullyFaithful (h : J.FullyFaithful) : (displayInclusion P A J c).FullyFaithful where
  preimage p := ObjectProperty.homMk (fun a => h.preimage (p.hom a))
  map_preimage p := ObjectProperty.hom_ext _ (funext fun a => h.map_preimage (p.hom a))
  preimage_map p := ObjectProperty.hom_ext _ (funext fun a => h.preimage_map (p.hom a))

theorem displayInclusion_extension :
    displayInclusion P A J c ⋙ displayExtension P A c = displayExtension P A (J ⋙ c) := rfl

variable {A} {B : Type u}

def pullDisplay (r : X ⥤ Type) (u : A → B) : Display P B r ⥤ Display P A r where
  obj D := by
    refine ⟨fun a => D.obj (u a), ?_⟩
    let V := fun b : B => ULift.{u} (r.obj (D.obj b))
    let e : (Σ a, V (u a)) ≃ {t : A × (Σ b, V b) // u t.1 = t.2.1} :=
      { toFun := fun x => ⟨(x.1,⟨u x.1,x.2⟩),rfl⟩
        invFun := fun t => ⟨t.1.1, cast (congrArg V t.property.symm) t.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨a,⟨b,i⟩⟩,h⟩; change u a = b at h; subst b; rfl }
    exact P.comp (f:=e) (g:=fun z => z.val.1) (P.equiv e)
      (P.pullback u (Sigma.fst : (Σ b, V b) → B) D.property)
  map p := ObjectProperty.homMk (fun a => p.hom (u a))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem displayInclusion_reindex (u : A → B) :
    pullDisplay P (J ⋙ c) u ⋙ displayInclusion P A J c =
      displayInclusion P B J c ⋙ pullDisplay P c u := rfl

def changeBaseExtension (r : X ⥤ Type) (u : A → B) (D : Display P B r) :
    (displayExtension P A r).obj ((pullDisplay P r u).obj D) ⟶ (displayExtension P B r).obj D :=
  TypeCat.ofHom fun x => ⟨u x.1,x.2⟩

theorem displayInclusion_change (u : A → B) (D : Display P B (J ⋙ c)) :
    changeBaseExtension P (J ⋙ c) u D = changeBaseExtension P c u ((displayInclusion P B J c).obj D) := rfl

end ContextualComposition.FiniteCoefficientFamilies
