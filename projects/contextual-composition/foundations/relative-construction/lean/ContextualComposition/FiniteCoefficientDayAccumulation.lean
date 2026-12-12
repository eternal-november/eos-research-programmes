module
public import ContextualComposition.NativeDependentPairFunctoriality
public import ContextualComposition.FiniteCoefficientDayFactors
public import ContextualComposition.FiniteCoefficientDayGridBinary
public import ContextualComposition.FiniteCoefficientDayUnitCompat

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open NativeFinitePush.DependentFibre.RigGridNativeAdapter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {T : MonoidalCategory C} (tSymm : @SymmetricCategory C _ T) {S : MonoidalCategory C} [sSymm : @SymmetricCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite
variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)

/-- Local equations on the two base tensors used to construct native dependent accumulation in the envelope. -/
structure AccumulationLaws : Prop where
  leftUnit : LeftUnitLaw δ r
  rightUnit : RightUnitLaw δ r
  reassociation : ∀ a b c d, fromLeft δ a b c d = fromRight δ a b c d
  braid : BraidLaw δ
  zeroSwap : ZeroSwapLaw r l
  exchange : ∀ a b c d, columns tSymm.toBraidedCategory δ a b c d = rows tSymm.toBraidedCategory δ a b c d
  binaryZero : BinaryZeroLaw δ r
  zeroBinary : ZeroBinaryLaw δ l
  zeroOverlap : r.arrow (unitObj S) = l.arrow (unitObj S)
  multiplyZero : l.arrow (unitObj T) = rightBaseInv T (unitObj S)
  multiplySum : ∀ a b, pairMap S (rightBaseInv T a) (rightBaseInv T b) ≫
    leftArrow δ a b (unitObj T) = rightBaseInv T (combine S a b)

variable (h : AccumulationLaws tSymm δ r l)

/-- Accumulate a native parent and its actual family of conditional children. -/
def dayAccumulation : NativeDependentPair (op (zeroDay T)) ⥤
    Aug (standardPush (C:=(C ⥤ Type u)ᵒᵖ)) (op (zeroDay T)) := by
  letI := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  letI := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
  exact nativeAccumulationFunctor (dayGather δ l) (dayLeftGather δ r)
    (dayUnitCompat δ l h.multiplyZero h.multiplySum)
    (dayGridBinary tSymm.toBraidedCategory δ r l h.exchange h.binaryZero h.zeroBinary h.zeroOverlap)
    (dayOuterNat δ l) (dayLeftNat δ r)
    (leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid)
    (rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap)

variable (A : NativeDependentPair (op (zeroDay T)))

def dayBranches : Fin ((dayAccumulation tSymm δ r l h).obj A).base.n ≃ A.Branch :=
  A.readBranch (dayGather δ l) (dayLeftGather δ r) (dayUnitCompat δ l h.multiplyZero h.multiplySum)

theorem dayBranch_coefficient (i : Fin ((dayAccumulation tSymm δ r l h).obj A).base.n) :
    let z := dayBranches tSymm δ r l h A i
    ((dayAccumulation tSymm δ r l h).obj A).base.val i =
      op (convolution T (A.parent.base.val z.1).unop ((A.child z.1).base.val z.2).unop) :=
  A.read_coef (dayGather δ l) (dayLeftGather δ r) (dayUnitCompat δ l h.multiplyZero h.multiplySum) i

theorem dayBranch_address {B : NativeDependentPair (op (zeroDay T))} (p : A ⟶ B)
    (i : Fin ((dayAccumulation tSymm δ r l h).obj A).base.n) :
    dayBranches tSymm δ r l h B (((dayAccumulation tSymm δ r l h).map p).native.addr i) =
      p.branchMap (dayBranches tSymm δ r l h A i) := by
  let := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  exact NativeDependentPairHom.read_addr (dayGather δ l) (dayLeftGather δ r)
    (dayUnitCompat δ l h.multiplyZero h.multiplySum)
    (dayGridBinary tSymm.toBraidedCategory δ r l h.exchange h.binaryZero h.zeroBinary h.zeroOverlap)
    (dayLeftNat δ r) (leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid) p i

end ContextualComposition.FiniteCoefficientFamilies.Expansion
