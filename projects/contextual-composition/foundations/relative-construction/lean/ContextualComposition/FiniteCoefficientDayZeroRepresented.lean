module
public import ContextualComposition.FiniteCoefficientDayZero
public import ContextualComposition.FiniteCoefficientDayTensorator

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory RepresentableDay Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {C : Type u} [SmallCategory C]
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))

private theorem point_leg (S : MonoidalCategory C) {b : C} (h : unitObj S ⟶ b) :
    (dayUnitIso C).hom.unop.app b h = (zeroDay S).map h (zeroPoint S) := by
  let := SmallDay.nullary C
  exact nullaryIso_inv (SmallDay.unit C) h

private theorem point_unit (S : MonoidalCategory C) :
    (dayUnitIso C).hom.unop.app (unitObj S) (𝟙 _) = zeroPoint S := dayUnit_gen C

private theorem tensorator_pair (T : MonoidalCategory C) (a b : C) :
    (dayTensorator a b).hom.unop.app (combine T a b) (𝟙 _) =
      generator T (represented a) (represented b) a b (𝟙 a) (𝟙 b) := dayTensorator_gen a b

variable {S T : MonoidalCategory C}

/-- The right-zero contraction agrees as a morphism with the represented base arrow after the two specified Day comparisons. -/
theorem contractRightZero_represented (r : RightZero S T) (a : C) :
    contractRightZero r (represented a) ≫
      (convolutionMap T (𝟙 (represented a)) (@dayUnitIso C _ S).hom.unop).op ≫
      (@dayTensorator C _ T a (unitObj S)).hom =
        (@dayUnitIso C _ S).hom ≫ (𝓨).map (r.arrow a) := by
  apply detectedAtIdentity
  change (expandRightZero r (represented a)).app _
    ((convolutionMap T (𝟙 (represented a)) (@dayUnitIso C _ S).hom.unop).app _
      ((@dayTensorator C _ T a (unitObj S)).hom.unop.app (combine T a (unitObj S)) (𝟙 _))) =
    (@dayUnitIso C _ S).hom.unop.app _ (r.arrow a ≫ 𝟙 _)
  erw [tensorator_pair T a (unitObj S), convolutionMap_generator, point_unit S, NatTrans.id_app,
    expandRightZero_point, Category.comp_id, point_leg S]

/-- The left-zero contraction agrees as a morphism with the represented base arrow after the two specified Day comparisons. -/
theorem contractLeftZero_represented (l : LeftZero S T) (a : C) :
    contractLeftZero l (represented a) ≫
      (convolutionMap T (@dayUnitIso C _ S).hom.unop (𝟙 (represented a))).op ≫
      (@dayTensorator C _ T (unitObj S) a).hom =
        (@dayUnitIso C _ S).hom ≫ (𝓨).map (l.arrow a) := by
  apply detectedAtIdentity
  change (expandLeftZero l (represented a)).app _
    ((convolutionMap T (@dayUnitIso C _ S).hom.unop (𝟙 (represented a))).app _
      ((@dayTensorator C _ T (unitObj S) a).hom.unop.app (combine T (unitObj S) a) (𝟙 _))) =
    (@dayUnitIso C _ S).hom.unop.app _ (l.arrow a ≫ 𝟙 _)
  erw [tensorator_pair T (unitObj S) a, convolutionMap_generator, point_unit S, NatTrans.id_app,
    expandLeftZero_point, Category.comp_id, point_leg S]

end ContextualComposition.FiniteCoefficientFamilies.Expansion
