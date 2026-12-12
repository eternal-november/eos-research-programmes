module
public import ContextualComposition.FiniteCoefficientDayNaturality
public import ContextualComposition.FiniteCoefficientDaySwap

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {T S : MonoidalCategory C} [BraidedCategory C] (δ : Distributor S T)
variable (F G H : C ⥤ Type u)

/-- Compatibility of contraction with the additive braid before passing to the Day envelope. -/
def BraidLaw : Prop := ∀ a b d : C,
  swapBase S (combine T a d) (combine T a b) ≫ δ.arrow a b d =
    δ.arrow a d b ≫ pairMap T (𝟙 a) (swapBase S d b)

private theorem swapped (T S : MonoidalCategory C) [BraidedCategory C] (a b d : C)
    (x : F.obj a) (y : G.obj b) (z : H.obj d) :
    (convolutionMap T (𝟙 F) (swapDay S G H)).app _
      (generator T F (convolution S G H) a _ x (generator S G H b d y z)) =
    (convolution T F (convolution S H G)).map (pairMap T (𝟙 a) (swapBase S d b))
      (generator T F (convolution S H G) a _ x (generator S H G d b z y)) := by
  rw [convolutionMap_generator, swapDay_generator, generator_map, F.map_id]
  rfl

/-- For a fixed first coefficient, expansion intertwines the additive braidings on arbitrary inputs. -/
theorem expand_braiding (h : BraidLaw δ) :
    expand δ F G H ≫ swapDay S (convolution T F G) (convolution T F H) =
      convolutionMap T (𝟙 F) (swapDay S G H) ≫ expand δ F H G := by
  apply triple_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H)
  intro a b d x y z
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  erw [expand_generator, swapped F G H T S a b d x y z]
  unfold diagonal
  erw [NatTrans.naturality_apply, swapDay_generator, NatTrans.naturality_apply, expand_generator]
  unfold diagonal
  erw [← act_twice, ← act_twice, h]

end ContextualComposition.FiniteCoefficientFamilies.Expansion
