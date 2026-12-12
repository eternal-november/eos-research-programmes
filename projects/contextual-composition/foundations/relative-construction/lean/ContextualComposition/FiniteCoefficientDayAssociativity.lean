module
public import ContextualComposition.FiniteCoefficientDayReassociation

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} (δ : Distributor S T)
variable (F G H K : C ⥤ Type u)
variable (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d)

private theorem input_associator (S T : MonoidalCategory C) :
    (convolutionMap T (𝟙 F) (associateDay S G H K)).app _ (fourSource F G H K a b c d x y z w S T) =
      (convolution T F (convolution S G (convolution S H K))).map (pairMap T (𝟙 a) (rebracket S b c d))
        (generator T F (convolution S G (convolution S H K)) a _ x
          (generator S G (convolution S H K) b _ y (generator S H K c d z w))) := by
  unfold fourSource
  rw [convolutionMap_generator, associateDay_generator, generator_map, F.map_id]
  rfl

private theorem second_leg (S : MonoidalCategory C) (U V : C ⥤ Type u)
    (i j l : C) (v : U.obj i) (t : V.obj j) (g : j ⟶ l) :
    generator S U V i l v (V.map g t) =
      (convolution S U V).map (pairMap S (𝟙 i) g) (generator S U V i j v t) := by
  rw [generator_map, U.map_id]
  rfl

private theorem second_step_inner :
    generator S (convolution T F G) (result S T F H K) (combine T a b) (combine T a (combine S c d))
      (generator T F G a b x y)
      ((expand δ F H K).app _ (generator T F (convolution S H K) a _ x (generator S H K c d z w))) =
    (nestedTarget S T F G H K).map (pairMap S (𝟙 (combine T a b)) (δ.arrow a c d))
      (fourTarget F G H K a b c d x y z w S T) := by
  have h := congrArg (generator S (convolution T F G) (result S T F H K)
    (combine T a b) (combine T a (combine S c d)) (generator T F G a b x y)) (expand_generator δ F H K a c d x z w)
  exact h.trans (second_leg S (convolution T F G) (result S T F H K) (combine T a b)
    (combine S (combine T a c) (combine T a d)) (combine T a (combine S c d))
    (generator T F G a b x y)
    (generator S (convolution T F H) (convolution T F K) _ _ (generator T F H a c x z)
      (generator T F K a d x w)) (δ.arrow a c d))

private theorem right_step :
    (expand δ F G (convolution S H K) ≫ convolutionMap S (𝟙 (convolution T F G)) (expand δ F H K)).app _
      (generator T F (convolution S G (convolution S H K)) a _ x
        (generator S G (convolution S H K) b _ y (generator S H K c d z w))) =
    (nestedTarget S T F G H K).map (δ.arrow a b (combine S c d))
      ((nestedTarget S T F G H K).map (pairMap S (𝟙 (combine T a b)) (δ.arrow a c d))
        (fourTarget F G H K a b c d x y z w S T)) := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, expand_generator]
  unfold diagonal
  erw [NatTrans.naturality_apply, convolutionMap_generator]
  exact congrArg (fun t => (nestedTarget S T F G H K).map (δ.arrow a b (combine S c d)) t)
    (second_step_inner δ F G H K a b c d x y z w)

theorem secondExpansion_generator :
    (secondExpansion δ F G H K).app _ (fourSource F G H K a b c d x y z w S T) =
      (nestedTarget S T F G H K).map (fromRight δ a b c d) (fourTarget F G H K a b c d x y z w S T) := by
  let h := expand δ F G (convolution S H K) ≫ convolutionMap S (𝟙 (convolution T F G)) (expand δ F H K)
  let p := pairMap T (𝟙 a) (rebracket S b c d)
  let q := generator T F (convolution S G (convolution S H K)) a _ x
    (generator S G (convolution S H K) b _ y (generator S H K c d z w))
  let t := combine T a (combine S (combine S b c) d)
  have e := congrArg (fun u => h.app t u) (input_associator F G H K a b c d x y z w S T)
  refine e.trans ((h.naturality_apply p q).trans ?_)
  unfold fromRight
  rw [act_twice, act_twice]
  exact congrArg (fun v => (nestedTarget S T F G H K).map p v)
    (right_step δ F G H K a b c d x y z w)

/-- One supplied associativity equation for base contraction gives the entire Day diagram. -/
theorem expansion_associativity (h : ∀ a b c d, fromLeft δ a b c d = fromRight δ a b c d) :
    firstExpansion δ F G H K = secondExpansion δ F G H K := by
  apply four_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H) (K:=K)
  intro i j k l p q r s
  exact (firstExpansion_generator δ F G H K i j k l p q r s).trans
    ((congrArg (fun f => (nestedTarget S T F G H K).map f (fourTarget F G H K i j k l p q r s S T)) (h i j k l)).trans
      (secondExpansion_generator δ F G H K i j k l p q r s).symm)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
