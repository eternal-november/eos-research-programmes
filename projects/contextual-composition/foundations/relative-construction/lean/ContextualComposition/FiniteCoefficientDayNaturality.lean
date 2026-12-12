module
public import ContextualComposition.FiniteCoefficientDayTripleGenerators
public import ContextualComposition.FiniteCoefficientDayMap

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} (δ : Distributor S T)

variable {F F' G G' H H' : C ⥤ Type u} (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H')

theorem diagonal_natural (a b d : C) (x : F.obj a) (y : G.obj b) (z : H.obj d) :
    (convolutionMap S (convolutionMap T f g) (convolutionMap T f h)).app (combine T a (combine S b d))
      (diagonal δ F G H a b d x y z) =
    diagonal δ F' G' H' a b d (f.app a x) (g.app b y) (h.app d z) := by
  unfold diagonal
  rw [NatTrans.naturality_apply]
  erw [convolutionMap_generator, convolutionMap_generator, convolutionMap_generator]

/-- Naturality in three arbitrary coefficient transformations, including the one duplicated in the two branches. -/
theorem expand_natural :
    convolutionMap T f (convolutionMap S g h) ≫ expand δ F' G' H' =
      expand δ F G H ≫ convolutionMap S (convolutionMap T f g) (convolutionMap T f h) := by
  apply triple_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H)
  intro a b d x y z
  let u := generator T F (convolution S G H) a _ x (generator S G H b d y z)
  let r := combine T a (combine S b d)
  change (expand δ F' G' H').app r ((convolutionMap T f (convolutionMap S g h)).app r u) =
    (convolutionMap S (convolutionMap T f g) (convolutionMap T f h)).app r ((expand δ F G H).app r u)
  unfold r u
  erw [convolutionMap_generator, convolutionMap_generator, expand_generator, expand_generator]
  exact (diagonal_natural δ f g h a b d x y z).symm

theorem contraction_natural :
    (convolutionMap S (convolutionMap T f g) (convolutionMap T f h)).op ≫ contraction δ F G H =
      contraction δ F' G' H' ≫ (convolutionMap T f (convolutionMap S g h)).op :=
  Quiver.Hom.unop_inj (expand_natural δ f g h).symm

end ContextualComposition.FiniteCoefficientFamilies.Expansion
