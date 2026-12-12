module
public import ContextualComposition.FiniteCoefficientDayMap

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable (T : MonoidalCategory C) [BraidedCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided

abbrev swapBase (a b : C) : combine T a b ⟶ combine T b a := (β_ a b).hom

/-- Use the Day braiding associated to the chosen tensor, independently of the other tensor. -/
def swapDay (F G : C ⥤ Type u) : convolution T F G ⟶ convolution T G F := (β_ F G).hom

theorem swapDay_generator (F G : C ⥤ Type u) (a b : C) (x : F.obj a) (y : G.obj b) :
    (swapDay T F G).app (combine T a b) (generator T F G a b x y) =
      (convolution T G F).map (swapBase T b a) (generator T G F b a y x) :=
  ConcreteCategory.congr_hom (CC:=fun Z => Z) (DayConvolution.unit_app_braiding_hom_app F G a b) (x,y)

theorem swapDay_natural {F G F' G' : C ⥤ Type u} (f : F ⟶ F') (g : G ⟶ G') :
    convolutionMap T f g ≫ swapDay T F' G' = swapDay T F G ≫ convolutionMap T g f :=
  BraidedCategory.braiding_naturality f g

end ContextualComposition.FiniteCoefficientFamilies.Expansion
