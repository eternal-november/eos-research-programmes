module
public import ContextualComposition.FiniteCoefficientDayZeroExchange

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory RepresentableDay
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} (δ : Distributor S T)

/-- At two represented inputs the zero point recovers the left zero arrow and the entire binary path. -/
theorem expand_zero_binary_iff (l : LeftZero S T) :
    (∀ F G : C ⥤ Type u, expandLeftZero l (convolution S F G) =
      expand δ (zeroDay S) F G ≫
        convolutionMap S (expandLeftZero l F) (expandLeftZero l G) ≫ leftDay S (zeroDay S)) ↔
    ZeroBinaryLaw δ l := by
  refine ⟨?_, fun h F G => expand_zero_binary δ l F G h⟩
  intro h a b
  have e := onLeftZero l (convolution S (represented a) (represented b)) (combine S a b)
    (generator S (represented a) (represented b) a b (𝟙 a) (𝟙 b))
  have p := OnGenerator.pair S (onLeftZero l (represented a) a (𝟙 a)) (onLeftZero l (represented b) b (𝟙 b))
  have q := (onSecond δ (zeroDay S) (represented a) (represented b)
    (unitObj S) a b (zeroPoint S) (𝟙 a) (𝟙 b)).comp (p.comp (onZeroUnit S))
  rw [h (represented a) (represented b)] at e
  have k := Eq.trans (Eq.symm e) q
  rw [← Category.assoc]
  exact (zeroIndex_leg S _).symm.trans ((congrArg (zeroIndex S) k).trans (zeroIndex_leg S _))

variable [BraidedCategory C]

/-- With zero in the second input, reflection detects the base law for the induced first-slot distributor. -/
theorem expand_binary_zero_iff (r : RightZero S T) :
    (∀ F G : C ⥤ Type u, expandRightZero r (convolution S F G) =
      expandLeft δ F G (zeroDay S) ≫
        convolutionMap S (expandRightZero r F) (expandRightZero r G) ≫ leftDay S (zeroDay S)) ↔
    BinaryZeroLaw δ r := by
  refine ⟨?_, fun h F G => expand_binary_zero δ r F G h⟩
  intro h a b
  have e := onRightZero r (convolution S (represented a) (represented b)) (combine S a b)
    (generator S (represented a) (represented b) a b (𝟙 a) (𝟙 b))
  have p := OnGenerator.pair S (onRightZero r (represented a) a (𝟙 a)) (onRightZero r (represented b) b (𝟙 b))
  have q := (onFirst δ (represented a) (represented b) (zeroDay S)
    a b (unitObj S) (𝟙 a) (𝟙 b) (zeroPoint S)).comp (p.comp (onZeroUnit S))
  rw [h (represented a) (represented b)] at e
  have k := Eq.trans (Eq.symm e) q
  rw [← Category.assoc]
  exact (zeroIndex_leg S _).symm.trans ((congrArg (zeroIndex S) k).trans (zeroIndex_leg S _))

end ContextualComposition.FiniteCoefficientFamilies.Expansion
