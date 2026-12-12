module
public import ContextualComposition.FiniteCoefficientDayUnitAction

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} (δ : Distributor S T) (r : RightZero S T) (F G : C ⥤ Type u)

/-- The chosen Day expansion preserves the left additive unitor in its second variable. -/
theorem expand_leftUnit (h : LeftUnitLaw δ r) :
    expand δ F (zeroDay S) G ≫
      convolutionMap S (expandRightZero r F) (𝟙 (convolution T F G)) ≫ leftDay S (convolution T F G) =
    convolutionMap T (𝟙 F) (leftDay S G) := by
  apply outer_leftUnit_ext (S:=S) (T:=T) (F:=F) (G:=G) (R:=convolution T F G)
  intro a b x y
  have e := leftDay_action (G:=convolution T F G) (expandRightZero r F)
    (generator T F (zeroDay S) a (unitObj S) x (zeroPoint S)) (generator T F G a b x y)
    (r.arrow a) (expandRightZero_point r F a x) (δ.arrow a (unitObj S) b)
  rw [h a b, generator_map, F.map_id] at e
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, expand_generator,
    convolutionMap_generator T (𝟙 F) (leftDay S G), leftDay_generator]
  exact e

/-- The chosen Day expansion preserves the right additive unitor in its second variable. -/
theorem expand_rightUnit (h : RightUnitLaw δ r) :
    expand δ F G (zeroDay S) ≫
      convolutionMap S (𝟙 (convolution T F G)) (expandRightZero r F) ≫ rightDay S (convolution T F G) =
    convolutionMap T (𝟙 F) (rightDay S G) := by
  apply outer_rightUnit_ext (S:=S) (T:=T) (F:=F) (G:=G) (R:=convolution T F G)
  intro a b x y
  have e := rightDay_action (G:=convolution T F G) (expandRightZero r F)
    (generator T F (zeroDay S) a (unitObj S) x (zeroPoint S)) (generator T F G a b x y)
    (r.arrow a) (expandRightZero_point r F a x) (δ.arrow a b (unitObj S))
  rw [h a b, generator_map, F.map_id] at e
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, expand_generator,
    convolutionMap_generator T (𝟙 F) (rightDay S G), rightDay_generator]
  exact e

end ContextualComposition.FiniteCoefficientFamilies.Expansion
