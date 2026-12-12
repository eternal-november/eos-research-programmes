module
public import ContextualComposition.CocartesianBaseDay

@[expose] public section
namespace ContextualComposition.CocartesianBaseDay
open CategoryTheory MonoidalCategory
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
universe v u w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : CocartesianTensor C)
variable {V : Type t} [Category.{w} V] [MonoidalCategory V]
variable {F G F' G' : C ⥤ V} (f : F ⟶ F') (g : G ⟶ G')

/-- Naturality of the Day unit in its two functors reduces to naturality at the two native coprojections. -/
theorem binaryUnit_map (x y : C) :
    (binaryUnit c F G).app (x,y) ≫ (f ⊗ₘ g).app (x ⊗ y) =
      (f.app x ⊗ₘ g.app y) ≫ (binaryUnit c F' G').app (x,y) := by
  change (F.map (inl c.initial x y) ⊗ₘ G.map (inr c.initial x y)) ≫ (f.app _ ⊗ₘ g.app _) =
    (f.app x ⊗ₘ g.app y) ≫ (F'.map (inl c.initial x y) ⊗ₘ G'.map (inr c.initial x y))
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.naturality, g.naturality]

/-- For the constructed Day extensions, the map induced by the Kan property is the pointwise tensor of transformations. -/
theorem binaryMap :
    letI := binary c F G
    letI := binary c F' G'
    DayConvolution.map f g = f ⊗ₘ g := by
  let := binary c F G
  let := binary c F' G'
  apply Functor.hom_ext_of_isLeftKanExtension _ (DayConvolution.unit F G)
  ext ⟨x,y⟩
  exact (DayConvolution.unit_app_map_app f g x y).trans (binaryUnit_map c f g x y).symm

/-- The original Kan comparison takes the given Day unit to the constructed unit on each pair. -/
theorem binaryIso_unit (D : DayConvolution F G) (x y : C) :
    D.unit.app (x,y) ≫ (binaryIso c F G D).hom.app (x ⊗ y) = (binaryUnit c F G).app (x,y) :=
  NatTrans.congr_app (D.unit_uniqueUpToIso_hom (binary c F G)) (x,y)

/-- The comparison square commutes for arbitrary choices of the source and target Day extensions. -/
theorem binaryIso_naturality [D : DayConvolution F G] [D' : DayConvolution F' G'] :
    DayConvolution.map f g ≫ (binaryIso c F' G' D').hom =
      (binaryIso c F G D).hom ≫ (f ⊗ₘ g) := by
  apply Functor.hom_ext_of_isLeftKanExtension _ (DayConvolution.unit F G)
  ext ⟨x,y⟩
  change D.unit.app (x,y) ≫ (DayConvolution.map f g).app (x ⊗ y) ≫ (binaryIso c F' G' D').hom.app (x ⊗ y) =
    D.unit.app (x,y) ≫ (binaryIso c F G D).hom.app (x ⊗ y) ≫ (f ⊗ₘ g).app (x ⊗ y)
  rw [← Category.assoc, DayConvolution.unit_app_map_app, Category.assoc, binaryIso_unit c D',
    ← Category.assoc (D.unit.app (x,y)), binaryIso_unit c D, binaryUnit_map]

end ContextualComposition.CocartesianBaseDay
