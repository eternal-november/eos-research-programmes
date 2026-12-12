module
public import ContextualComposition.FiniteCoefficientDayFubiniData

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
variable {T : MonoidalCategory C} (tSymm : @SymmetricCategory C _ T) {S : MonoidalCategory C} [sSymm : @SymmetricCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite
variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)
variable (h : AccumulationLaws tSymm δ r l) (a : AssociatorLaws δ r l)
local notation "R" => dayGather δ l
local notation "L" => dayLeftGather δ r
local notation "U" => op (zeroDay T)
local notation "J" => dayUnitCompat δ l (AccumulationLaws.multiplyZero h) (AccumulationLaws.multiplySum h)
local notation "N" => dayGridBinary (@SymmetricCategory.toBraidedCategory C _ T tSymm) δ r l (AccumulationLaws.exchange h) (AccumulationLaws.binaryZero h) (AccumulationLaws.zeroBinary h) (AccumulationLaws.zeroOverlap h)

/-- Natural augmented Fubini comparison for any ordered finite family of dependent inputs, including arity zero. -/
def dayOrderedFubini (n : ℕ) (D : Fin n → OrderedDependentAugData U) :
    NativeAugmentedIso
      (independentAugFold R L ((J).ρ U) n (fun i => (D i).accumulate R L J))
      ((dependentInputFold R L J n D).accumulate R L J) := by
  letI := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  letI := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
  letI := dayUnit_isIso δ l h.multiplyZero h.multiplySum
  have m := dayMedial δ r l h.zeroSwap a
  exact orderedFubini R L N (dayOuterNat δ l) (dayLeftNat δ r)
    (leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid)
    (rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap)
    J (@dayMiddle C _ T tSymm) (@dayMiddleInv C _ T tSymm)
    m.1 m.2 (dayUnit_middle δ l h.multiplyZero h.multiplySum) n D

theorem dayOrderedFubini_natural (n : ℕ) {D E : Fin n → OrderedDependentAugData U}
    (p : ∀ i, OrderedDependentAugArrow (D i) (E i)) :
    letI := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
    letI := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
    let hl := leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid
    let hr := rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap
    (independentAugFoldMap R L ((J).ρ U) N (dayOuterNat δ l) (dayLeftNat δ r) hl hr n
      (fun i => (p i).accumulate R L J N (dayLeftNat δ r) hl)).comp
      (dayOrderedFubini tSymm δ r l h a n E).hom =
    (dayOrderedFubini tSymm δ r l h a n D).hom.comp
      ((dependentInputFoldMap R L N (dayOuterNat δ l) (dayLeftNat δ r) hl hr J n p).accumulate R L J N (dayLeftNat δ r) hl) := by
  let := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  let := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
  have := dayUnit_isIso δ l h.multiplyZero h.multiplySum
  have m := dayMedial δ r l h.zeroSwap a
  exact orderedFubini_natural R L N (dayOuterNat δ l) (dayLeftNat δ r)
    (leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid)
    (rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap)
    J (@dayMiddle C _ T tSymm) (@dayMiddleInv C _ T tSymm)
    m.1 m.2 (dayUnit_middle δ l h.multiplyZero h.multiplySum) n p

/-- Reading any output coordinate gives the very same parent and child as reading the corresponding separate input. -/
theorem dayOrderedFubini_read (n : ℕ) (D : Fin n → OrderedDependentAugData U)
    (i : Fin (independentAugFold R L ((J).ρ U) n (fun k => (D k).accumulate R L J)).base.n) :
    dependentInputFoldRead R L J n D
      ((dependentInputFold R L J n D).read R L J ((dayOrderedFubini tSymm δ r l h a n D).hom.native.addr i)) =
    fun k => (D k).read R L J
      (independentAugFoldRead R L ((J).ρ U) n (fun t => (D t).accumulate R L J) i k) := by
  let := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  let := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
  have := dayUnit_isIso δ l h.multiplyZero h.multiplySum
  have m := dayMedial δ r l h.zeroSwap a
  exact orderedFubini_read R L N (dayOuterNat δ l) (dayLeftNat δ r)
    (leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid)
    (rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap)
    J (@dayMiddle C _ T tSymm) (@dayMiddleInv C _ T tSymm)
    m.1 m.2 (dayUnit_middle δ l h.multiplyZero h.multiplySum) n D i

end ContextualComposition.FiniteCoefficientFamilies.Expansion
