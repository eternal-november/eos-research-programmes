module
public import ContextualComposition.CocartesianDayMap
public import Mathlib.CategoryTheory.Monoidal.DayConvolution.Braided

@[expose] public section
namespace ContextualComposition.CocartesianBaseDay
open CategoryTheory MonoidalCategory BraidedCategory
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
universe v u w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (c : CocartesianTensor C)
variable {V : Type t} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- The braiding of the cocartesian source exchanges the two summands. -/
theorem braidingCopair (x y : C) :
    (β_ y x).hom = copair c (inr c.initial x y) (inl c.initial x y) := by
  have h : copair c (inl c.initial x y) (inr c.initial x y) = 𝟙 _ :=
    hom_ext c (by simp) (by simp)
  rw [← swap_copair, h, Category.comp_id]

/-- The pointwise braiding satisfies the Kan-unit identity defining the Day braiding. -/
theorem binaryUnit_braiding (F G : C ⥤ V) (x y : C) :
    (binaryUnit c F G).app (x,y) ≫ (β_ F G).hom.app (x ⊗ y) =
      (β_ (F.obj x) (G.obj y)).hom ≫ (binaryUnit c G F).app (y,x) ≫ (G ⊗ F).map (β_ y x).hom := by
  change (F.map (inl c.initial x y) ⊗ₘ G.map (inr c.initial x y)) ≫ (β_ _ _).hom =
    (β_ (F.obj x) (G.obj y)).hom ≫ (G.map (inl c.initial y x) ⊗ₘ F.map (inr c.initial y x)) ≫
      (G.map (β_ y x).hom ⊗ₘ F.map (β_ y x).hom)
  rw [braiding_naturality, tensorHom_comp_tensorHom, ← G.map_comp, ← F.map_comp,
    braidingCopair c, inl_copair, inr_copair]

/-- The constructed binary extensions give precisely the pointwise braiding. -/
theorem binaryBraiding (F G : C ⥤ V) :
    letI := binary c F G
    letI := binary c G F
    DayConvolution.braiding F G = β_ F G := by
  let := binary c F G
  let := binary c G F
  apply Iso.ext
  apply Functor.hom_ext_of_isLeftKanExtension _ (DayConvolution.unit F G)
  ext ⟨x,y⟩
  exact (DayConvolution.unit_app_braiding_hom_app F G x y).trans (binaryUnit_braiding c F G x y).symm

/-- For arbitrary Day choices the same Kan comparisons intertwine the Day and pointwise braidings. -/
theorem binaryIso_braiding (F G : C ⥤ V) [D : DayConvolution F G] [D' : DayConvolution G F] :
    (DayConvolution.braiding F G).hom ≫ (binaryIso c G F D').hom =
      (binaryIso c F G D).hom ≫ (β_ F G).hom := by
  apply Functor.hom_ext_of_isLeftKanExtension _ (DayConvolution.unit F G)
  ext ⟨x,y⟩
  change D.unit.app (x,y) ≫ (DayConvolution.braiding F G).hom.app (x ⊗ y) ≫
      (binaryIso c G F D').hom.app (x ⊗ y) =
    D.unit.app (x,y) ≫ (binaryIso c F G D).hom.app (x ⊗ y) ≫ (β_ F G).hom.app (x ⊗ y)
  rw [← Category.assoc, DayConvolution.unit_app_braiding_hom_app, Category.assoc, Category.assoc,
    (binaryIso c G F D').hom.naturality, ← Category.assoc (D'.unit.app (y,x))]
  erw [binaryIso_unit c D' y x,
    ← Category.assoc (D.unit.app (x,y)), binaryIso_unit c D, binaryUnit_braiding]

end ContextualComposition.CocartesianBaseDay
