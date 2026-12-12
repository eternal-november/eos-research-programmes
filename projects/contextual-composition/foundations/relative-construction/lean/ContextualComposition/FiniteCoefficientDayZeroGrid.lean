module
public import ContextualComposition.FiniteCoefficientDayGrid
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
variable {S T : MonoidalCategory C}
variable {F G R : C ⥤ Type u}

/-- It suffices to test the zero point in the first factor and the two generic entries in the second. -/
theorem zero_binary_ext {l r : convolution T (zeroDay S) (convolution S F G) ⟶ R}
    (e : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      l.app _ (generator T (zeroDay S) (convolution S F G) (unitObj S) _
        (zeroPoint S) (generator S F G a b x y)) =
      r.app _ (generator T (zeroDay S) (convolution S F G) (unitObj S) _
        (zeroPoint S) (generator S F G a b x y))) : l = r := by
  have h : partialGenerator (T:=T) (F:=zeroDay S) (G:=convolution S F G) l (unitObj S) (zeroPoint S) =
      partialGenerator (T:=T) (F:=zeroDay S) (G:=convolution S F G) r (unitObj S) (zeroPoint S) :=
    generator_ext S (fun a b x y => e a b x y)
  apply generator_ext T
  intro i j z w
  have p := generator_map T (zeroDay S) (convolution S F G) (zeroIndex S z) (𝟙 j) (zeroPoint S) w
  rw [zeroPoint_generates, CategoryTheory.Functor.map_id] at p
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h j) w
  erw [← p, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (R.map (pairMap T (zeroIndex S z) (𝟙 j))) q

/-- It suffices to test the two generic entries in the first factor and the zero point in the second. -/
theorem binary_zero_ext {l r : convolution T (convolution S F G) (zeroDay S) ⟶ R}
    (e : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      l.app _ (generator T (convolution S F G) (zeroDay S) _ (unitObj S)
        (generator S F G a b x y) (zeroPoint S)) =
      r.app _ (generator T (convolution S F G) (zeroDay S) _ (unitObj S)
        (generator S F G a b x y) (zeroPoint S))) : l = r := by
  have h : partialLast (S:=T) (G:=convolution S F G) (K:=zeroDay S) l (unitObj S) (zeroPoint S) =
      partialLast (S:=T) (G:=convolution S F G) (K:=zeroDay S) r (unitObj S) (zeroPoint S) :=
    generator_ext S (fun a b x y => e a b x y)
  apply generator_ext T
  intro i j w z
  have p := generator_map T (convolution S F G) (zeroDay S) (𝟙 i) (zeroIndex S z) w (zeroPoint S)
  rw [zeroPoint_generates, CategoryTheory.Functor.map_id] at p
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h i) w
  erw [← p, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (R.map (pairMap T (𝟙 i) (zeroIndex S z))) q

theorem onLeftZero (l : LeftZero S T) (F : C ⥤ Type u) (a : C) (x : F.obj a) :
    OnGenerator (l.arrow a) (expandLeftZero l F)
      (generator T (zeroDay S) F (unitObj S) a (zeroPoint S) x) (zeroPoint S) :=
  expandLeftZero_point l F a x

theorem onRightZero (r : RightZero S T) (F : C ⥤ Type u) (a : C) (x : F.obj a) :
    OnGenerator (r.arrow a) (expandRightZero r F)
      (generator T F (zeroDay S) a (unitObj S) x (zeroPoint S)) (zeroPoint S) :=
  expandRightZero_point r F a x

theorem onZeroUnit (S : MonoidalCategory C) :
    OnGenerator (leftBaseInv S (unitObj S)) (leftDay S (zeroDay S))
      (generator S (zeroDay S) (zeroDay S) (unitObj S) (unitObj S) (zeroPoint S) (zeroPoint S))
      (zeroPoint S) :=
  leftDay_generator S (zeroDay S) (unitObj S) (zeroPoint S)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
