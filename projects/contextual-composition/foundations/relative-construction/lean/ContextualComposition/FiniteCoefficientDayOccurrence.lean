module
public import Mathlib.CategoryTheory.Pi.Basic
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
variable {T : MonoidalCategory C} (tSymm : @SymmetricCategory C _ T) {S : MonoidalCategory C} [sSymm : @SymmetricCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite
variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)
variable (h : AccumulationLaws tSymm δ r l) (a : AssociatorLaws δ r l)
local notation "R" => dayGather δ l
local notation "L" => dayLeftGather δ r
local notation "U" => op (zeroDay T)
local notation "J" => dayUnitCompat δ l (AccumulationLaws.multiplyZero h) (AccumulationLaws.multiplySum h)
local notation "N" => dayGridBinary (@SymmetricCategory.toBraidedCategory C _ T tSymm) δ r l (AccumulationLaws.exchange h) (AccumulationLaws.binaryZero h) (AccumulationLaws.zeroBinary h) (AccumulationLaws.zeroOverlap h)


/-- The actual occurrence tensor is a functor on all families of augmented arrows of the fixed arity. -/
def dayOccurrence (n : ℕ) :
    (Fin n → Aug (standardPush (C:=(C ⥤ Type u)ᵒᵖ)) U) ⥤ Aug (standardPush (C:=(C ⥤ Type u)ᵒᵖ)) U := by
  letI := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  letI := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
  let hl := leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid
  let hr := rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap
  exact {
    obj := independentAugFold R L ((J).ρ U) n
    map := independentAugFoldMap R L ((J).ρ U) N (dayOuterNat δ l) (dayLeftNat δ r) hl hr n
    map_id := independentAugFoldMap_ident R L ((J).ρ U) N (dayOuterNat δ l) (dayLeftNat δ r) hl hr n
    map_comp := independentAugFoldMap_comp R L ((J).ρ U) N (dayOuterNat δ l) (dayLeftNat δ r) hl hr n }

/-- Accumulate each parent–child family before taking the occurrence tensor. -/
def separateAccumulations (n : ℕ) :
    (Fin n → NativeDependentPair U) ⥤ Aug (standardPush (C:=(C ⥤ Type u)ᵒᵖ)) U where
  obj D := (dayOccurrence tSymm δ r l h n).obj (fun i => (dayAccumulation tSymm δ r l h).obj (D i))
  map p := (dayOccurrence tSymm δ r l h n).map (fun i => (dayAccumulation tSymm δ r l h).map (p i))
  map_id D := by
    let P := dayAccumulation tSymm δ r l h
    let O := dayOccurrence tSymm δ r l h n
    have e : (fun i => P.map (𝟙 (D i))) = 𝟙 (fun i => P.obj (D i)) := funext (fun i => P.map_id (D i))
    exact (congrArg (fun f => O.map f) e).trans (O.map_id _)
  map_comp {A B D} f g := by
    let P := dayAccumulation tSymm δ r l h
    let O := dayOccurrence tSymm δ r l h n
    have e : (fun i => P.map (f i ≫ g i)) =
        (show (fun i => P.obj (A i)) ⟶ (fun i => P.obj (B i)) from fun i => P.map (f i)) ≫
        (show (fun i => P.obj (B i)) ⟶ (fun i => P.obj (D i)) from fun i => P.map (g i)) :=
      funext (fun i => P.map_comp (f i) (g i))
    exact (congrArg (fun q => O.map q) e).trans (O.map_comp _ _)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
