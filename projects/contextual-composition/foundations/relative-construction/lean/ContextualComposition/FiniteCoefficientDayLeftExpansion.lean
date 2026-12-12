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
theorem convolutionMap_comp (M : MonoidalCategory C) {U V W X Y Z : C ⥤ Type u}
    (p : U ⟶ V) (q : W ⟶ X) (p' : V ⟶ Y) (q' : X ⟶ Z) :
    convolutionMap M p q ≫ convolutionMap M p' q' = convolutionMap M (p ≫ p') (q ≫ q') := by
  apply generator_ext M
  intro a b x y
  change (convolutionMap M p' q').app _ ((convolutionMap M p q).app _ (generator M U W a b x y)) =
    (convolutionMap M (p ≫ p') (q ≫ q')).app _ (generator M U W a b x y)
  rw [convolutionMap_generator, convolutionMap_generator, convolutionMap_generator]
  rfl

variable {S T : MonoidalCategory C} [BraidedCategory C] (δ : Distributor S T)
variable (F G H : C ⥤ Type u)

/-- The base arrow induced by moving the sum past the unchanged tensor factor. -/
def leftArrow (a b d : C) : combine S (combine T a d) (combine T b d) ⟶ combine T (combine S a b) d :=
  pairMap S (swapBase T a d) (swapBase T b d) ≫ δ.arrow d a b ≫ swapBase T d (combine S a b)

abbrev leftResult (S T : MonoidalCategory C) (F G H : C ⥤ Type u) :=
  convolution S (convolution T F H) (convolution T G H)

def expandLeft : convolution T (convolution S F G) H ⟶ leftResult S T F G H :=
  swapDay T (convolution S F G) H ≫ expand δ H F G ≫
    convolutionMap S (swapDay T H F) (swapDay T H G)

theorem expandLeft_generator (a b d : C) (x : F.obj a) (y : G.obj b) (z : H.obj d) :
    (expandLeft δ F G H).app _
      (generator T (convolution S F G) H (combine S a b) d (generator S F G a b x y) z) =
    (leftResult S T F G H).map (leftArrow δ a b d)
      (generator S (convolution T F H) (convolution T G H) (combine T a d) (combine T b d)
        (generator T F H a d x z) (generator T G H b d y z)) := by
  unfold expandLeft
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [swapDay_generator, NatTrans.naturality_apply, expand_generator, NatTrans.naturality_apply]
  unfold diagonal
  erw [NatTrans.naturality_apply, convolutionMap_generator, swapDay_generator, swapDay_generator]
  unfold leftArrow
  rw [act_twice, act_twice]
  erw [generator_map]

def contractLeft : Opposite.op (leftResult S T F G H) ⟶ Opposite.op (convolution T (convolution S F G) H) :=
  (expandLeft δ F G H).op

variable {F G H} {F' G' H' : C ⥤ Type u} (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H')

theorem expandLeft_natural :
    convolutionMap T (convolutionMap S f g) h ≫ expandLeft δ F' G' H' =
      expandLeft δ F G H ≫ convolutionMap S (convolutionMap T f h) (convolutionMap T g h) := by
  unfold expandLeft
  rw [← Category.assoc, swapDay_natural, Category.assoc, ← Category.assoc (convolutionMap T h _), expand_natural]
  simp only [Category.assoc]
  erw [convolutionMap_comp S (convolutionMap T h f) (convolutionMap T h g) (swapDay T H' F') (swapDay T H' G'),
    convolutionMap_comp S (swapDay T H F) (swapDay T H G) (convolutionMap T f h) (convolutionMap T g h),
    swapDay_natural T h f, swapDay_natural T h g]

theorem contractLeft_natural :
    (convolutionMap S (convolutionMap T f h) (convolutionMap T g h)).op ≫ contractLeft δ F G H =
      contractLeft δ F' G' H' ≫ (convolutionMap T (convolutionMap S f g) h).op :=
  Quiver.Hom.unop_inj (expandLeft_natural δ f g h).symm

end ContextualComposition.FiniteCoefficientFamilies.Expansion
