module
public import ContextualComposition.FiniteCoefficientDaySwap
public import ContextualComposition.FiniteCoefficientDayZero

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} [BraidedCategory C]
variable (r : RightZero S T) (l : LeftZero S T)

/-- A base equation relating the two independently supplied nullary comparisons. -/
def ZeroSwapLaw : Prop := ∀ a : C, l.arrow a = r.arrow a ≫ swapBase T a (unitObj S)

variable (h : ZeroSwapLaw r l)
include h

/-- Transport the base comparison along the actual index of the chosen zero element. -/
theorem zero_leg_swap {a : C} (b : C) (z : (zeroDay S).obj a) :
    l.leg b z = r.leg b z ≫ swapBase T b a := by
  have w : pairMap T (𝟙 b) (zeroIndex S z) ≫ swapBase T b a =
      swapBase T b (unitObj S) ≫ pairMap T (zeroIndex S z) (𝟙 b) :=
    BraidedCategory.braiding_naturality (𝟙 b) (zeroIndex S z)
  unfold LeftZero.leg RightZero.leg
  rw [h b, Category.assoc, Category.assoc, w]

variable (F : C ⥤ Type u)

/-- The covariant Day braiding uses the base braiding with reversed object arguments on generators. -/
theorem expandLeftZero_swap :
    expandLeftZero l F = swapDay T (zeroDay S) F ≫ expandRightZero r F := by
  apply generator_ext T
  intro a b z x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, swapDay_generator,
    NatTrans.naturality_apply, expandRightZero_generator, expandLeftZero_generator,
    ← act_twice, zero_leg_swap r l h b z]

/-- In the opposite envelope, the contraction comes before the opposite swap. -/
theorem contractLeftZero_swap :
    contractLeftZero l F = contractRightZero r F ≫ (swapDay T (zeroDay S) F).op :=
  Quiver.Hom.unop_inj (expandLeftZero_swap r l h F)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
