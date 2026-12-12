module
public import ContextualComposition.FiniteCoefficientDayZeroGrid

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
variable (δ : Distributor S T) (l : LeftZero S T) (r : RightZero S T) (F G : C ⥤ Type u)

/-- In the base, the left zero arrow at a binary sum agrees with the route through both left zero arrows. -/
def ZeroBinaryLaw : Prop := ∀ a b : C,
  l.arrow (combine S a b) =
    leftBaseInv S (unitObj S) ≫ pairMap S (l.arrow a) (l.arrow b) ≫ δ.arrow (unitObj S) a b

/-- With zero in the first input, one can discard the sum immediately or expand it and discard both terms. -/
theorem expand_zero_binary (h : ZeroBinaryLaw δ l) :
    expandLeftZero l (convolution S F G) =
      expand δ (zeroDay S) F G ≫
        convolutionMap S (expandLeftZero l F) (expandLeftZero l G) ≫ leftDay S (zeroDay S) := by
  apply zero_binary_ext (S:=S) (T:=T) (F:=F) (G:=G) (R:=zeroDay S)
  intro a b x y
  have e := onLeftZero l (convolution S F G) (combine S a b) (generator S F G a b x y)
  have p := OnGenerator.pair S (onLeftZero l F a x) (onLeftZero l G b y)
  have q := (onSecond δ (zeroDay S) F G (unitObj S) a b (zeroPoint S) x y).comp (p.comp (onZeroUnit S))
  rw [h a b, ← Category.assoc] at e
  exact Eq.trans e (Eq.symm q)

/-- The corresponding opposite paths start at the additive unit and finish at the product with a binary sum. -/
theorem contract_zero_binary (h : ZeroBinaryLaw δ l) :
    contractLeftZero l (convolution S F G) =
      (leftDay S (zeroDay S)).op ≫
        (convolutionMap S (expandLeftZero l F) (expandLeftZero l G)).op ≫
          contraction δ (zeroDay S) F G := by
  rw [← Category.assoc]
  exact Quiver.Hom.unop_inj (expand_zero_binary δ l F G h)

variable [BraidedCategory C]

/-- In the base, the right zero arrow at a binary sum agrees with the route through the induced first-slot distributor. -/
def BinaryZeroLaw : Prop := ∀ a b : C,
  r.arrow (combine S a b) =
    leftBaseInv S (unitObj S) ≫ pairMap S (r.arrow a) (r.arrow b) ≫ leftArrow δ a b (unitObj S)

/-- With zero in the second input, the two orders agree for the expansion induced by the multiplicative braiding. -/
theorem expand_binary_zero (h : BinaryZeroLaw δ r) :
    expandRightZero r (convolution S F G) =
      expandLeft δ F G (zeroDay S) ≫
        convolutionMap S (expandRightZero r F) (expandRightZero r G) ≫ leftDay S (zeroDay S) := by
  apply binary_zero_ext (S:=S) (T:=T) (F:=F) (G:=G) (R:=zeroDay S)
  intro a b x y
  have e := onRightZero r (convolution S F G) (combine S a b) (generator S F G a b x y)
  have p := OnGenerator.pair S (onRightZero r F a x) (onRightZero r G b y)
  have q := (onFirst δ F G (zeroDay S) a b (unitObj S) x y (zeroPoint S)).comp (p.comp (onZeroUnit S))
  rw [h a b, ← Category.assoc] at e
  exact Eq.trans e (Eq.symm q)

theorem contract_binary_zero (h : BinaryZeroLaw δ r) :
    contractRightZero r (convolution S F G) =
      (leftDay S (zeroDay S)).op ≫
        (convolutionMap S (expandRightZero r F) (expandRightZero r G)).op ≫
          contractLeft δ F G (zeroDay S) := by
  rw [← Category.assoc]
  exact Quiver.Hom.unop_inj (expand_binary_zero δ r F G h)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
