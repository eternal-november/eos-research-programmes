module
public import ContextualComposition.FiniteCoefficientDayLinearity
public import ContextualComposition.FiniteCoefficientDayAccumulation
public import ContextualComposition.NativeOrderedFubini

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open NativeFinitePush.DependentFibre.RigGridNativeAdapter ContextualComposition.RigGrid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite

variable {S T : MonoidalCategory C} [SymmetricCategory C]
variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)

/-- Compatibility of multiplication's associator at one binary sum or one zero in each position. -/
structure AssociatorLaws : Prop where
  first : FirstSumLaw δ
  middle : MiddleSumLaw δ
  last : LastSumLaw δ
  firstZero : FirstZeroAssocLaw l
  middleZero : MiddleZeroAssocLaw l r
  lastZero : LastZeroAssocLaw r

abbrev dayMiddle (C : Type u) [SmallCategory C] [M : MonoidalCategory C] [SymmetricCategory C] :
    Middle (dayBi M) (op (zeroDay M)) := additiveMiddle (Additive.ofBraided (C:=(C ⥤ Type u)ᵒᵖ))

abbrev dayMiddleInv (C : Type u) [SmallCategory C] [M : MonoidalCategory C] [SymmetricCategory C] :
    MiddleInv (dayMiddle C) := additiveMiddleInv (Additive.ofBraided (C:=(C ⥤ Type u)ᵒᵖ))

theorem dayMedial (hs : ZeroSwapLaw r l) (h : AssociatorLaws δ r l) :
    MedialLinear (dayMiddle C) (dayGather δ l) (dayLeftGather δ r) ∧
    MedialInner (dayMiddle C) (dayGather δ l) (dayLeftGather δ r) := by
  have p := dayPrimitiveLinearity δ r l hs h.first h.middle h.last h.firstZero h.middleZero h.lastZero
  exact braided_middle_linear (dayGather δ l) (dayLeftGather δ r) ⟨p.ar,p.am,p.al,p.sr,p.sl⟩
    (dayOuterNat δ l) (dayLeftNat δ r)

variable (h0 : l.arrow (unitObj T) = rightBaseInv T (unitObj S))
variable (h2 : ∀ a b : C, pairMap S (rightBaseInv T a) (rightBaseInv T b) ≫ leftArrow δ a b (unitObj T) =
  rightBaseInv T (combine S a b))

theorem dayUnit_middle :
    let I := op (zeroDay T)
    (dayMiddle C).cell I I I I ≫ unitCollapse (dayGather δ l) (dayUnitCompat δ l h0 h2) =
      unitCollapse (dayGather δ l) (dayUnitCompat δ l h0 h2) :=
  standard_unit_middle (dayGather δ l) (dayUnitCompat δ l h0 h2) rfl

theorem dayUnit_isIso : IsIso ((dayUnitCompat δ l h0 h2).ρ (op (zeroDay T))) :=
  inferInstanceAs (IsIso (ρ_ (𝟙_ (C ⥤ Type u)ᵒᵖ)).hom)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
