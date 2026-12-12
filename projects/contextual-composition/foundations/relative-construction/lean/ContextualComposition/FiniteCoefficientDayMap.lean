module
public import ContextualComposition.FiniteCoefficientDayExtension

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C] (M : MonoidalCategory C)
variable {F F' G G' : C ⥤ Type u} (f : F ⟶ F') (g : G ⟶ G')

/-- The map of the chosen Day product, with the indexing tensor explicit. -/
abbrev convolutionMap : convolution M F G ⟶ convolution M F' G' := by
  letI := SmallDay.binary F G
  letI := SmallDay.binary F' G'
  exact DayConvolution.map f g

theorem convolutionMap_generator (a b : C) (x : F.obj a) (y : G.obj b) :
    (convolutionMap M f g).app (combine M a b) (generator M F G a b x y) =
      generator M F' G' a b (f.app a x) (g.app b y) := by
  let := SmallDay.binary F G
  let := SmallDay.binary F' G'
  exact ConcreteCategory.congr_hom (CC:=fun X => X) (DayConvolution.unit_app_map_app f g a b) (x,y)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
