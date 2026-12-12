module
public import ContextualComposition.FiniteCoefficientDayRepresentedExpansion

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory RepresentableDay
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable (M : MonoidalCategory C)
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal

theorem convolutionMap_isIso {F G F' G' : C ⥤ Type u} (f : F ⟶ F') (g : G ⟶ G') [IsIso f] [IsIso g] :
    IsIso (convolutionMap M f g) := by
  change IsIso (f ⊗ₘ g)
  infer_instance

variable (S T : MonoidalCategory C) (a b d : C)

theorem substitution_isIso : IsIso (substitution S T a b d) := by
  unfold substitution
  let := convolutionMap_isIso T (𝟙 (represented a)) (present S b d).hom
  infer_instance

theorem branches_isIso : IsIso (branches S T a b d) := by
  unfold branches
  let := convolutionMap_isIso S (present T a b).hom (present T a d).hom
  infer_instance

end ContextualComposition.FiniteCoefficientFamilies.Expansion
