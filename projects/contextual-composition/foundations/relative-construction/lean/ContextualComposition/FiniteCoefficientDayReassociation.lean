module
public import ContextualComposition.FiniteCoefficientDayFourGenerators
public import ContextualComposition.FiniteCoefficientDayNaturality

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} (δ : Distributor S T)

/-- Both routes have the same tagged source before applying the base comparison. -/
def fromLeft (a b c d : C) :
    combine S (combine T a b) (combine S (combine T a c) (combine T a d)) ⟶
      combine T a (combine S (combine S b c) d) :=
  rebracket S (combine T a b) (combine T a c) (combine T a d) ≫
    pairMap S (δ.arrow a b c) (𝟙 (combine T a d)) ≫ δ.arrow a (combine S b c) d

def fromRight (a b c d : C) :
    combine S (combine T a b) (combine S (combine T a c) (combine T a d)) ⟶
      combine T a (combine S (combine S b c) d) :=
  pairMap S (𝟙 (combine T a b)) (δ.arrow a c d) ≫
    δ.arrow a b (combine S c d) ≫ pairMap T (𝟙 a) (rebracket S b c d)

variable (F G H K : C ⥤ Type u)
abbrev nestedSource (S T : MonoidalCategory C) (F G H K : C ⥤ Type u) :=
  convolution T F (convolution S (convolution S G H) K)
abbrev nestedTarget (S T : MonoidalCategory C) (F G H K : C ⥤ Type u) :=
  convolution S (convolution T F G) (result S T F H K)

def firstExpansion : nestedSource S T F G H K ⟶ nestedTarget S T F G H K :=
  expand δ F (convolution S G H) K ≫
    convolutionMap S (expand δ F G H) (𝟙 (convolution T F K)) ≫
    associateDay S (convolution T F G) (convolution T F H) (convolution T F K)

def secondExpansion : nestedSource S T F G H K ⟶ nestedTarget S T F G H K :=
  convolutionMap T (𝟙 F) (associateDay S G H K) ≫ expand δ F G (convolution S H K) ≫
    convolutionMap S (𝟙 (convolution T F G)) (expand δ F H K)

variable (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d)

def fourSource (S T : MonoidalCategory C) :
    (nestedSource S T F G H K).obj (combine T a (combine S (combine S b c) d)) :=
  generator T F (convolution S (convolution S G H) K) a _ x
    (generator S (convolution S G H) K _ d (generator S G H b c y z) w)

def fourTarget (S T : MonoidalCategory C) :
    (nestedTarget S T F G H K).obj (combine S (combine T a b) (combine S (combine T a c) (combine T a d))) :=
  generator S (convolution T F G) (result S T F H K) _ _ (generator T F G a b x y)
    (generator S (convolution T F H) (convolution T F K) _ _ (generator T F H a c x z) (generator T F K a d x w))

private theorem reassociateAt (S : MonoidalCategory C) (U V W : C ⥤ Type u)
    (i j k l : C) (p : U.obj i) (q : V.obj j) (r : W.obj k) (f : combine S i j ⟶ l) :
    (associateDay S U V W).app (combine S l k)
      (generator S (convolution S U V) W l k ((convolution S U V).map f (generator S U V i j p q)) r) =
    (convolution S U (convolution S V W)).map (pairMap S f (𝟙 k))
      ((convolution S U (convolution S V W)).map (rebracket S i j k)
        (generator S U (convolution S V W) i _ p (generator S V W j k q r))) := by
  have e := generator_map S (convolution S U V) W f (𝟙 k) (generator S U V i j p q) r
  rw [W.map_id] at e
  have t := (associateDay S U V W).naturality_apply (pairMap S f (𝟙 k))
    (generator S (convolution S U V) W (combine S i j) k (generator S U V i j p q) r)
  rw [e, associateDay_generator] at t
  exact t

theorem firstExpansion_generator :
    (firstExpansion δ F G H K).app _ (fourSource F G H K a b c d x y z w S T) =
      (nestedTarget S T F G H K).map (fromLeft δ a b c d) (fourTarget F G H K a b c d x y z w S T) := by
  unfold firstExpansion fourSource
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [expand_generator]
  unfold diagonal
  erw [NatTrans.naturality_apply, NatTrans.naturality_apply, convolutionMap_generator, expand_generator]
  unfold diagonal fromLeft fourTarget
  rw [NatTrans.id_app]
  rw [act_twice, act_twice]
  exact congrArg (fun p => (nestedTarget S T F G H K).map (δ.arrow a (combine S b c) d) p)
    (reassociateAt S (convolution T F G) (convolution T F H) (convolution T F K)
      (combine T a b) (combine T a c) (combine T a d) (combine T a (combine S b c))
      (generator T F G a b x y) (generator T F H a c x z) (generator T F K a d x w) (δ.arrow a b c))

end ContextualComposition.FiniteCoefficientFamilies.Expansion
