module
public import ContextualComposition.FiniteCoefficientDayUnitGenerators

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} {U G : C ⥤ Type u}

theorem leftDay_leg (S : MonoidalCategory C) (G : C ⥤ Type u)
    {a b : C} (u : unitObj S ⟶ a) (y : G.obj b) :
    (leftDay S G).app _ (generator S (zeroDay S) G a b ((zeroDay S).map u (zeroPoint S)) y) =
      G.map (leftBaseInv S b ≫ pairMap S u (𝟙 b)) y := by
  have e := generator_map S (zeroDay S) G u (𝟙 b) (zeroPoint S) y
  rw [G.map_id] at e
  rw [act_twice, ← leftDay_generator]
  exact (congrArg ((leftDay S G).app _) e.symm).trans ((leftDay S G).naturality_apply (pairMap S u (𝟙 b)) _)

theorem rightDay_leg (S : MonoidalCategory C) (G : C ⥤ Type u)
    {a b : C} (u : unitObj S ⟶ b) (y : G.obj a) :
    (rightDay S G).app _ (generator S G (zeroDay S) a b y ((zeroDay S).map u (zeroPoint S))) =
      G.map (rightBaseInv S a ≫ pairMap S (𝟙 a) u) y := by
  have e := generator_map S G (zeroDay S) (𝟙 a) u y (zeroPoint S)
  rw [G.map_id] at e
  rw [act_twice, ← rightDay_generator]
  exact (congrArg ((rightDay S G).app _) e.symm).trans ((rightDay S G).naturality_apply (pairMap S (𝟙 a) u) _)

theorem leftDay_action (p : U ⟶ zeroDay S) {a b c : C}
    (x : U.obj a) (y : G.obj b) (u : unitObj S ⟶ a)
    (e : p.app a x = (zeroDay S).map u (zeroPoint S)) (v : combine S a b ⟶ c) :
    (convolutionMap S p (𝟙 G) ≫ leftDay S G).app c
      ((convolution S U G).map v (generator S U G a b x y)) =
    G.map (leftBaseInv S b ≫ pairMap S u (𝟙 b) ≫ v) y := by
  rw [NatTrans.naturality_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, convolutionMap_generator, e]
  change G.map v ((leftDay S G).app _ (generator S (zeroDay S) G a b ((zeroDay S).map u (zeroPoint S)) y)) = _
  rw [leftDay_leg, ← act_twice, Category.assoc]

theorem rightDay_action (p : U ⟶ zeroDay S) {a b c : C}
    (x : U.obj b) (y : G.obj a) (u : unitObj S ⟶ b)
    (e : p.app b x = (zeroDay S).map u (zeroPoint S)) (v : combine S a b ⟶ c) :
    (convolutionMap S (𝟙 G) p ≫ rightDay S G).app c
      ((convolution S G U).map v (generator S G U a b y x)) =
    G.map (rightBaseInv S a ≫ pairMap S (𝟙 a) u ≫ v) y := by
  rw [NatTrans.naturality_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, convolutionMap_generator, e]
  change G.map v ((rightDay S G).app _ (generator S G (zeroDay S) a b y ((zeroDay S).map u (zeroPoint S)))) = _
  rw [rightDay_leg, ← act_twice, Category.assoc]

end ContextualComposition.FiniteCoefficientFamilies.Expansion
