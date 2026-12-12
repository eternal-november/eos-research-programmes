module
public import ContextualComposition.FiniteCoefficientDisplayModel
public import ContextualComposition.FiniteCoefficientComma
public import ContextualComposition.FiniteCoefficientDayInclusion

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w t
variable {C : Type u} [SmallCategory C] (M : MonoidalCategory C) [S : MonoidalCategory C] [SymmetricCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric
variable (P : NativeProjectionClass.{w}) (A : Type w)
local notation "old" => nativeCarrier (@sourceUnit C _ M)
local notation "newC" => nativeCarrier (@targetUnit C _ M)

/-- Pointwise co-Yoneda on the full category of contexts satisfying the chosen projection class. -/
def dayDisplays : Display P A old ⥤ Display P A newC :=
  displayInclusion P A (dayInclusion M) newC

def dayDisplaysFullyFaithful : (dayDisplays M P A).FullyFaithful :=
  displayFullyFaithful P A (dayInclusion M) newC (dayInclusionFullyFaithful M)

theorem dayDisplays_extension :
    dayDisplays M P A ⋙ displayExtension P A newC = displayExtension P A old := rfl

theorem dayDisplays_pull {B : Type w} (f : A → B) :
    pullDisplay P old f ⋙ dayDisplays M P A = dayDisplays M P B ⋙ pullDisplay P newC f := rfl

variable {L : Type v} [Category.{t} L] (d : L ⥤ Type w)

/-- The right-hand content extension d is arbitrary and stays fixed. -/
def dayComma : Comma (displayExtension P A old) d ⥤ Comma (displayExtension P A newC) d :=
  commaInclusion (dayDisplays M P A) (displayExtension P A newC) d

def dayCommaFullyFaithful : (dayComma M P A d).FullyFaithful :=
  commaInclusionFullyFaithful (dayDisplays M P A) (displayExtension P A newC) d (dayDisplaysFullyFaithful M P A)

theorem dayComma_body (X : Comma (displayExtension P A old) d) :
    ((dayComma M P A d).obj X).hom = X.hom := rfl

theorem dayComma_content {X Y : Comma (displayExtension P A old) d} (f : X ⟶ Y) :
    ((dayComma M P A d).map f).right = f.right := rfl

theorem dayComma_context {X Y : Comma (displayExtension P A old) d} (f : X ⟶ Y) (a : A) :
    ((dayComma M P A d).map f).left.hom a = (dayInclusion M).map (f.left.hom a) := rfl

end ContextualComposition.FiniteCoefficientFamilies
