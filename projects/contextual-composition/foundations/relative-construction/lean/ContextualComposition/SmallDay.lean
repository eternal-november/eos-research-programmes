module
public import Mathlib.CategoryTheory.Monoidal.DayConvolution.Braided
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Colimits

@[expose] public section
noncomputable section
namespace ContextualComposition.SmallDay
open CategoryTheory MonoidalCategory Limits Functor
open scoped MonoidalCategory ExternalProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
set_option maxHeartbeats 450000

universe u a b
variable {C : Type u} [SmallCategory C] [MonoidalCategory C]

/-- The binary extension exists for arbitrary inputs on a small monoidal base. -/
@[instance_reducible]
def binary (F G : C ⥤ Type u) : DayConvolution F G where
  convolution := (tensor C).pointwiseLeftKanExtension (F ⊠ G)
  unit := (tensor C).pointwiseLeftKanExtensionUnit (F ⊠ G)
  isPointwiseLeftKanExtensionUnit := (tensor C).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (F ⊠ G)

variable (C)

/-- The unit is the pointwise left Kan extension from the source unit. -/
def unit : C ⥤ Type u :=
  (Functor.fromPUnit.{0} (𝟙_ C)).pointwiseLeftKanExtension (Functor.fromPUnit.{0} (𝟙_ (Type u)))

@[instance_reducible]
def nullary : DayConvolutionUnit (unit C) where
  can := ((Functor.fromPUnit.{0} (𝟙_ C)).pointwiseLeftKanExtensionUnit (Functor.fromPUnit.{0} (𝟙_ (Type u)))).app ⟨PUnit.unit⟩
  isPointwiseLeftKanExtensionCan :=
    (Functor.fromPUnit.{0} (𝟙_ C)).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (Functor.fromPUnit.{0} (𝟙_ (Type u)))

attribute [local instance] binary

/-- Tensoring types on the right preserves colimits by symmetry and the left product adjunction. -/
theorem rightPreserves (X : Type u) : PreservesColimitsOfSize.{a,b} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

attribute [local instance] rightPreserves nullary

/-- The actual Kan choices on the functor category, with no transport through a wrapper. -/
@[instance_reducible]
def tensorData : MonoidalCategoryStruct (C ⥤ Type u) where
  tensorObj F G := (binary F G).convolution
  tensorHom f g := DayConvolution.map f g
  whiskerLeft F _ _ g := DayConvolution.map (𝟙 F) g
  whiskerRight f G := DayConvolution.map f (𝟙 G)
  tensorUnit := unit C
  associator F G H := DayConvolution.associator F G H
  leftUnitor F := DayConvolutionUnit.leftUnitor (unit C) F
  rightUnitor F := DayConvolutionUnit.rightUnitor (unit C) F

attribute [local instance] tensorData

/-- Interpret the Day operations by the identity on the original functor category. -/
@[instance_reducible]
def laws : LawfulDayConvolutionMonoidalCategoryStruct C (Type u) (C ⥤ Type u) where
    ι := 𝟭 _
    convolutionExtensionUnit F G := (binary F G).unit
    isPointwiseLeftKanExtensionConvolutionExtensionUnit F G := (binary F G).isPointwiseLeftKanExtensionUnit
    unitUnit := (nullary C).can
    isPointwiseLeftKanExtensionUnitUnit := (nullary C).isPointwiseLeftKanExtensionCan
    convolutionExtensionUnit_comp_ι_map_tensorHom_app f g x y := DayConvolution.unit_app_map_app f g x y
    convolutionExtensionUnit_comp_ι_map_whiskerLeft_app F _ _ g x y := by
      have h := DayConvolution.unit_app_map_app (𝟙 F) g x y
      rw [NatTrans.id_app, id_tensorHom] at h
      exact h
    convolutionExtensionUnit_comp_ι_map_whiskerRight_app f G x y := by
      have h := DayConvolution.unit_app_map_app f (𝟙 G) x y
      rw [NatTrans.id_app, tensorHom_id] at h
      exact h
    associator_hom_unit_unit F G H x y z := DayConvolution.associator_hom_unit_unit F G H x y z
    leftUnitor_hom_unit_app F x := DayConvolutionUnit.leftUnitor_hom_unit_app (unit C) F x
    rightUnitor_hom_unit_app F x := DayConvolutionUnit.rightUnitor_hom_unit_app (unit C) F x

/-- The monoidal structure for the chosen covariant Day product. Install locally to distinguish it from pointwise product. -/
@[instance_reducible]
def monoidal : MonoidalCategory (C ⥤ Type u) :=
  letI := laws C
  monoidalOfLawfulDayConvolutionMonoidalCategoryStruct C (Type u) (C ⥤ Type u)

attribute [local instance] monoidal

@[instance_reducible]
def lawful :
    letI : MonoidalCategoryStruct (C ⥤ Type u) := (monoidal C).toMonoidalCategoryStruct
    LawfulDayConvolutionMonoidalCategoryStruct C (Type u) (C ⥤ Type u) :=
  laws C

/-- Day braiding is computed by swapping the two Kan inputs and applying the source braiding. -/
@[instance_reducible]
def braided [BraidedCategory C] : BraidedCategory (C ⥤ Type u) where
  braiding F G := DayConvolution.braiding F G
  braiding_naturality_right H _ _ f := DayConvolution.braiding_naturality_right H f
  braiding_naturality_left f H := DayConvolution.braiding_naturality_left f H
  hexagon_forward F G H := DayConvolution.hexagon_forward F G H
  hexagon_reverse F G H := DayConvolution.hexagon_reverse F G H

/-- The chosen Day product is symmetric when the source is symmetric. -/
@[instance_reducible]
def symmetric [SymmetricCategory C] : SymmetricCategory (C ⥤ Type u) where
  toBraidedCategory := braided C
  symmetry F G := DayConvolution.symmetry F G

end ContextualComposition.SmallDay
