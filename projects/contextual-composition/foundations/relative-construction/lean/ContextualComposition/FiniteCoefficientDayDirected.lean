module
public import ContextualComposition.DirectedNativeAccumulation
public import ContextualComposition.FiniteCoefficientDayFubini

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
open DependentFubiniTree
variable {T : MonoidalCategory C} (tSymm : @SymmetricCategory C _ T) {S : MonoidalCategory C} [sSymm : @SymmetricCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite
/-- The multiplication on the opposite category is the actual Day operation of the specified tensor. -/
def daySemantics (C : Type u) [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C] :
    TensorSemantics (C ⥤ Type u)ᵒᵖ := ⟨inferInstance, symmetricOpposite C⟩

variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)
variable (h : AccumulationLaws tSymm δ r l) (a : AssociatorLaws δ r l)

/-- All local inputs for the directed tree and mixed associativity comparisons are obtained from base equations. -/
def directedCoefficients :
    DirectedNativeCoefficients (@daySemantics C _ T tSymm) where
  right := dayGather δ l
  left := dayLeftGather δ r
  grid := dayGridBinary tSymm.toBraidedCategory δ r l h.exchange h.binaryZero h.zeroBinary h.zeroOverlap
  outer := dayOuterNat δ l
  inner := dayLeftNat δ r
  fixedLeft := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  fixedRight := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
  agreeLeft := leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid
  agreeRight := rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap
  unitor := dayUnitCompat δ l h.multiplyZero h.multiplySum
  unitor_eq _ := rfl
  linear := dayPrimitiveLinearity δ r l h.zeroSwap a.first a.middle a.last a.firstZero a.middleZero a.lastZero

/-- The directed tree calculus uses exactly the same native accumulation functor as the Day construction. -/
theorem directed_accumulation :
    (directedCoefficients tSymm δ r l h a).accumulation (@daySemantics C _ T tSymm) =
      dayAccumulation tSymm δ r l h := rfl

end ContextualComposition.FiniteCoefficientFamilies.Expansion
