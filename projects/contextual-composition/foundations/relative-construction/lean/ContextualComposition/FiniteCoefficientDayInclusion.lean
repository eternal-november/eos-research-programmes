module
public import ContextualComposition.FiniteCoefficientDayCoherence
public import ContextualComposition.FiniteCoefficientAugmentedTransport

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory MonoidalCategory RepresentableDay Opposite
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {C : Type u} [SmallCategory C] (M : MonoidalCategory C) [additive : MonoidalCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.laws SmallDay.braided SmallDay.symmetric dayBraided
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))

open NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter

/-- The augmentation receives the unit of a separately specified monoidal structure. -/
def sourceUnit (C : Type u) [SmallCategory C] [MonoidalCategory C] : C := 𝟙_ C

def targetUnit (C : Type u) [SmallCategory C] [MonoidalCategory C] : (C ⥤ Type u)ᵒᵖ :=
  op (SmallDay.unit C)

/-- The unit comparison goes from the representable to the chosen Day unit in the opposite category. -/
def receivingIso (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    (coyoneda (C:=C)).rightOp.obj (sourceUnit C) ≅ targetUnit C :=
  (dayUnitIso C).symm

variable [SymmetricCategory C]

/-- The opposite uses the Day symmetry of the additive structure. -/
scoped instance oppositeDaySymmetry : SymmetricCategory (C ⥤ Type u)ᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)


/-- Addition is the ambient symmetric monoidal structure. M selects the multiplicative unit independently. -/
def dayInclusion : Aug (standardPush (C:=C)) (@sourceUnit C _ M) ⥤
    Aug (standardPush (C:=(C ⥤ Type u)ᵒᵖ)) (@targetUnit C _ M) :=
  transportFunctor 𝓨 (@receivingIso C _ M)

def dayInclusionFullyFaithful : (dayInclusion M).FullyFaithful :=
  transportFullyFaithful 𝓨 (@receivingIso C _ M)

theorem dayInclusion_carrier :
    dayInclusion M ⋙ nativeCarrier (@targetUnit C _ M) = nativeCarrier (@sourceUnit C _ M) := rfl

theorem dayInclusion_cell {A B : Aug (standardPush (C:=C)) (@sourceUnit C _ M)} (p : A ⟶ B) (j : Fin B.base.n) :
    ((dayInclusion M).map p).native.cell j =
      wordComparison 𝓨 A.base.val (fibreList p.native.addr j) ≫ (𝓨).map (p.native.cell j) := rfl

theorem dayInclusion_augmentation (A : Aug (standardPush (C:=C)) (@sourceUnit C _ M)) (j : Fin 1) :
    ((dayInclusion M).obj A).ε.cell j =
      (wordComparison 𝓨 A.base.val (fibreList A.ε.addr j) ≫ (𝓨).map (A.ε.cell j)) ≫ (@receivingIso C _ M).hom := rfl

end ContextualComposition.FiniteCoefficientFamilies
