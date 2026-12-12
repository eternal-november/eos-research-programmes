module
public import ContextualComposition.CocartesianDayMap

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

/-- The inverse associator is the copair of the three inclusions in the left-associated coproduct. -/
theorem associatorInvCopair (x y z : C) :
    (α_ x y z).inv =
      copair c (inl c.initial x y ≫ inl c.initial (x ⊗ y) z)
        (copair c (inr c.initial x y ≫ inl c.initial (x ⊗ y) z) (inr c.initial (x ⊗ y) z)) := by
  have h : copair c (inl c.initial x y ≫ inl c.initial (x ⊗ y) z)
      (inr c.initial x y ≫ inl c.initial (x ⊗ y) z) = inl c.initial (x ⊗ y) z :=
    hom_ext c (by simp) (by simp)
  have k : copair c (inl c.initial (x ⊗ y) z) (inr c.initial (x ⊗ y) z) = 𝟙 _ :=
    hom_ext c (by simp) (by simp)
  rw [← assoc_copair, h, k, Category.comp_id]

/-- The pointwise associator satisfies the Day comparison on all three variables. -/
theorem binaryUnit_associator (F G H : C ⥤ V) (x y z : C) :
    (binaryUnit c F G).app (x,y) ▷ H.obj z ≫ (binaryUnit c (F ⊗ G) H).app (x ⊗ y,z) ≫
      (α_ F G H).hom.app ((x ⊗ y) ⊗ z) =
    (α_ (F.obj x) (G.obj y) (H.obj z)).hom ≫ F.obj x ◁ (binaryUnit c G H).app (y,z) ≫
      (binaryUnit c F (G ⊗ H)).app (x,y ⊗ z) ≫ (F ⊗ G ⊗ H).map (α_ x y z).inv := by
  simp only [binaryUnit, Monoidal.tensorObj_map, Monoidal.associator_hom_app]
  rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp]
  erw [associator_naturality, ← id_tensorHom]
  simp only [tensorHom_comp_tensorHom, Category.id_comp, ← F.map_comp, ← G.map_comp, ← H.map_comp,
    associatorInvCopair c, inl_copair, inr_copair]

/-- The existing pointwise monoidal structure is lawful for the specified covariant Day extensions. -/
@[instance_reducible]
def lawfulDay : LawfulDayConvolutionMonoidalCategoryStruct C V (C ⥤ V) where
  ι := 𝟭 _
  convolutionExtensionUnit F G := binaryUnit c F G
  isPointwiseLeftKanExtensionConvolutionExtensionUnit F G := (binary c F G).isPointwiseLeftKanExtensionUnit
  unitUnit := 𝟙 (𝟙_ V)
  isPointwiseLeftKanExtensionUnitUnit := (nullary (V := V) c).isPointwiseLeftKanExtensionCan
  convolutionExtensionUnit_comp_ι_map_tensorHom_app f g x y := binaryUnit_map c f g x y
  convolutionExtensionUnit_comp_ι_map_whiskerLeft_app F _ _ g x y := by
    simpa using binaryUnit_map c (𝟙 F) g x y
  convolutionExtensionUnit_comp_ι_map_whiskerRight_app f G x y := by
    simpa using binaryUnit_map c f (𝟙 G) x y
  associator_hom_unit_unit F G H x y z := binaryUnit_associator c F G H x y z
  leftUnitor_hom_unit_app F y := by
    have h : inr c.initial (𝟙_ C) y = (λ_ y).inv := by
      unfold inr
      rw [c.initial.hom_ext (c.initial.to (𝟙_ C)) (𝟙 _)]
      simp
    change 𝟙 (𝟙_ V) ▷ F.obj y ≫ (𝟙 (𝟙_ V) ⊗ₘ F.map (inr c.initial (𝟙_ C) y)) ≫ (λ_ _).hom =
      (λ_ (F.obj y)).hom ≫ F.map (λ_ y).inv
    rw [id_whiskerRight, Category.id_comp, id_tensorHom, leftUnitor_naturality, h]
  rightUnitor_hom_unit_app F y := by
    have h : inl c.initial y (𝟙_ C) = (ρ_ y).inv := by
      unfold inl
      rw [c.initial.hom_ext (c.initial.to (𝟙_ C)) (𝟙 _)]
      simp
    change F.obj y ◁ 𝟙 (𝟙_ V) ≫ (F.map (inl c.initial y (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ V)) ≫ (ρ_ _).hom =
      (ρ_ (F.obj y)).hom ≫ F.map (ρ_ y).inv
    rw [whiskerLeft_id, Category.id_comp, tensorHom_id, rightUnitor_naturality, h]

/-- Extracting the bundled binary extension preserves the original Day data definitionally. -/
theorem lawfulDay_binary (F G : C ⥤ V) :
    letI := lawfulDay (V := V) c
    LawfulDayConvolutionMonoidalCategoryStruct.convolution C V (C ⥤ V) F G = binary c F G := rfl

/-- Extracting the bundled nullary extension preserves the original Day data definitionally. -/
theorem lawfulDay_nullary :
    letI := lawfulDay (V := V) c
    LawfulDayConvolutionMonoidalCategoryStruct.convolutionUnit C V (C ⥤ V) = nullary (V := V) c := rfl

end ContextualComposition.CocartesianBaseDay
