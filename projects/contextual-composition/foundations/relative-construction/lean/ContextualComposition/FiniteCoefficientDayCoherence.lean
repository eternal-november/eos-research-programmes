module
public import ContextualComposition.FiniteCoefficientDayPasting
public import ContextualComposition.FiniteCoefficientDayAssociator

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory MonoidalCategory RepresentableDay Opposite
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {C : Type u} [SmallCategory C] [MonoidalCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.laws
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))



def dayCore (C : Type u) [SmallCategory C] [MonoidalCategory C] : (coyoneda (C:=C)).rightOp.CoreMonoidal where
  εIso := dayUnitIso C
  μIso := dayTensorator
  μIso_hom_natural_left f X := by
    simpa only [CategoryTheory.Functor.map_id, tensorHom_id] using dayTensorator_naturality f (𝟙 X)
  μIso_hom_natural_right X f := by
    simpa only [CategoryTheory.Functor.map_id, id_tensorHom] using dayTensorator_naturality (𝟙 X) f
  associativity := dayTensorator_assoc
  left_unitality := dayTensorator_left
  right_unitality := dayTensorator_right

@[instance_reducible] def dayMonoidal (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    (coyoneda (C:=C)).rightOp.Monoidal := (dayCore C).toMonoidal

attribute [local instance] SmallDay.braided
variable [BraidedCategory C]

theorem dayTensorator_braided (A B : C) :
    (dayTensorator A B).hom ≫ (𝓨).map (β_ A B).hom =
      (β_ ((𝓨).obj A) ((𝓨).obj B)).hom ≫ (dayTensorator B A).hom := by
  apply detectedAtIdentity
  change (binaryIso A B (SmallDay.binary _ _)).inv.app _ ((β_ A B).hom ≫ 𝟙 _) =
    (β_ (represented B) (represented A)).hom.app _ ((dayTensorator B A).hom.unop.app (B ⊗ A) (𝟙 _))
  rw [Category.comp_id, binaryIso_inv, dayTensorator_gen]
  exact (ConcreteCategory.congr_hom (CC:=fun Z => Z)
    (DayConvolution.unit_app_braiding_hom_app (represented B) (represented A) B A) (𝟙 B, 𝟙 A)).symm

/-- Strong braided co-Yoneda into the opposite all-functor Day category on a small braided base. -/
@[instance_reducible] def dayBraided (C : Type u) [SmallCategory C] [MonoidalCategory C] [BraidedCategory C] :
    (coyoneda (C:=C)).rightOp.Braided where
  toMonoidal := dayMonoidal C
  braided := dayTensorator_braided

end ContextualComposition.FiniteCoefficientFamilies
