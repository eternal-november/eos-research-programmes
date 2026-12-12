module
public import ContextualComposition.FiniteCoefficientDisplays
public import ContextualComposition.FiniteCoefficientSliceEquivalence

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (P : NativeProjectionClass.{u}) (A : Type u) (I : C)

/-- At matching universes the independent-index presentation retains precisely the original admissible families. -/
def nativeDisplay : IndexedNativeFamily.Admissible (C:=C) (A:=A) (I:=I) P ≌ Display P A (nativeCarrier I) where
  functor := {
    obj D := ⟨D.obj,D.property⟩
    map p := ObjectProperty.homMk p.hom
    map_id _ := rfl
    map_comp _ _ := rfl }
  inverse := {
    obj D := ⟨D.obj,D.property⟩
    map p := ObjectProperty.homMk p.hom
    map_id _ := rfl
    map_comp _ _ := rfl }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp; rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp; rfl)
  functor_unitIso_comp _ := by simp; rfl

theorem nativeDisplay_extension (D : IndexedNativeFamily.Admissible (C:=C) (A:=A) (I:=I) P) :
    (displayExtension P A (nativeCarrier I)).obj ((nativeDisplay P A I).functor.obj D) = D.obj.Extension := rfl

theorem nativeDisplay_map {D E : IndexedNativeFamily.Admissible (C:=C) (A:=A) (I:=I) P} (f : D ⟶ E) :
    ((nativeDisplay P A I).functor ⋙ displayExtension P A (nativeCarrier I)).map f =
      TypeCat.ofHom (IndexedNativeFamily.extensionMap f.hom) := rfl

theorem nativeDisplay_reindex {B : Type u} (u : A → B) :
    IndexedNativeFamily.admissibleReindex (I:=I) P u ⋙ (nativeDisplay P A I).functor =
      (nativeDisplay P B I).functor ⋙ pullDisplay P (nativeCarrier I) u := rfl

end ContextualComposition.FiniteCoefficientFamilies
