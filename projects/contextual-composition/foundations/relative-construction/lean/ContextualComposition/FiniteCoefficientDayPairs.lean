module
public import ContextualComposition.FiniteCoefficientDayGenerators
public import ContextualComposition.SmallDay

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

/-- The generic pair of the chosen pointwise Kan extension. -/
def dayPair (F G : C ⥤ Type u) (A B : C) (x : F.obj A) (y : G.obj B) : (F ⊗ G).obj (A ⊗ B) :=
  (SmallDay.binary F G).unit.app (A,B) (x,y)

def dayPoint (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    (𝟙_ (C ⥤ Type u)).obj (𝟙_ C) := (SmallDay.nullary C).can PUnit.unit

theorem dayPair_map {F G F' G' : C ⥤ Type u} (f : F ⟶ F') (g : G ⟶ G') (A B : C) (x : F.obj A) (y : G.obj B) :
    (f ⊗ₘ g).app (A ⊗ B) (dayPair F G A B x y) = dayPair F' G' A B (f.app A x) (g.app B y) :=
  ConcreteCategory.congr_hom (CC:=fun Z => Z) (DayConvolution.unit_app_map_app f g A B) (x,y)

theorem dayPair_assoc (F G H : C ⥤ Type u) (A B D : C) (x : F.obj A) (y : G.obj B) (z : H.obj D) :
    (α_ F G H).hom.app ((A ⊗ B) ⊗ D) (dayPair (F ⊗ G) H (A ⊗ B) D (dayPair F G A B x y) z) =
      (F ⊗ G ⊗ H).map (α_ A B D).inv (dayPair F (G ⊗ H) A (B ⊗ D) x (dayPair G H B D y z)) :=
  ConcreteCategory.congr_hom (CC:=fun Z => Z)
    (LawfulDayConvolutionMonoidalCategoryStruct.associator_hom_unit_unit (Type u) F G H A B D) ((x,y),z)

theorem dayPair_left (F : C ⥤ Type u) (A : C) (x : F.obj A) :
    (λ_ F).hom.app ((𝟙_ C) ⊗ A) (dayPair (𝟙_ _) F (𝟙_ C) A (dayPoint C) x) = F.map (λ_ A).inv x :=
  ConcreteCategory.congr_hom (CC:=fun Z => Z)
    (LawfulDayConvolutionMonoidalCategoryStruct.leftUnitor_hom_unit_app (Type u) F A) (PUnit.unit,x)

theorem dayPair_right (F : C ⥤ Type u) (A : C) (x : F.obj A) :
    (ρ_ F).hom.app (A ⊗ (𝟙_ C)) (dayPair F (𝟙_ _) A (𝟙_ C) x (dayPoint C)) = F.map (ρ_ A).inv x :=
  ConcreteCategory.congr_hom (CC:=fun Z => Z)
    (LawfulDayConvolutionMonoidalCategoryStruct.rightUnitor_hom_unit_app (Type u) F A) (x,PUnit.unit)

end ContextualComposition.FiniteCoefficientFamilies
