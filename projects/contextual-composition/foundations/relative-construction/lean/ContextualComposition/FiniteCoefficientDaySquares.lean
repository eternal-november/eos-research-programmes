module
public import ContextualComposition.FiniteCoefficientDayComma
public import ContextualComposition.EndpointPreLeft

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w t
variable {C : Type u} [SmallCategory C] (M : MonoidalCategory C) [S : MonoidalCategory C] [SymmetricCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric
variable (P : NativeProjectionClass.{w}) {A B : Type w}
local notation "old" => nativeCarrier (@sourceUnit C _ M)
local notation "newC" => nativeCarrier (@targetUnit C _ M)


open OneSidedCommaRecovery
variable {L L' : Type v} [Category.{t} L] [Category.{t} L']
variable (d : L ⥤ Type w) (d' : L' ⥤ Type w) (u : A → B) (push : L ⥤ L')
/-- The same reindexing function and content leg give an equivalence of the actual changing-endpoint square types. -/
def dayEndpointSquares (X : Comma (displayExtension P A old) d) (Y : Comma (displayExtension P B old) d')
    (vExt : d.obj X.right ⟶ d'.obj (push.obj X.right)) :
    EndpointSquare (displayExtension P A old) d (displayExtension P B old) d'
      (pullDisplay P old u) push X Y (changeBaseExtension P old u Y.left) vExt ≃
    EndpointSquare (displayExtension P A newC) d (displayExtension P B newC) d'
      (pullDisplay P newC u) push ((dayComma M P A d).obj X) ((dayComma M P B d').obj Y)
      (changeBaseExtension P newC u ((dayDisplays M P B).obj Y.left)) vExt :=
  endpointPreLeftOfLeg (dayDisplays M P A) (dayDisplays M P B) (dayDisplaysFullyFaithful M P A)
    (displayExtension P A newC) d (displayExtension P B newC) d' (pullDisplay P old u)
    (pullDisplay P newC u) push X Y (Iso.refl _) (changeBaseExtension P old u Y.left) vExt
    (changeBaseExtension P newC u ((dayDisplays M P B).obj Y.left)) rfl

theorem dayEndpointSquares_context (X : Comma (displayExtension P A old) d) (Y : Comma (displayExtension P B old) d')
    (vExt : d.obj X.right ⟶ d'.obj (push.obj X.right))
    (s : EndpointSquare (displayExtension P A old) d (displayExtension P B old) d'
      (pullDisplay P old u) push X Y (changeBaseExtension P old u Y.left) vExt) :
    (dayEndpointSquares M P d d' u push X Y vExt s).left = (dayDisplays M P A).map s.left :=
  Category.comp_id _

theorem dayEndpointSquares_content (X : Comma (displayExtension P A old) d) (Y : Comma (displayExtension P B old) d')
    (vExt : d.obj X.right ⟶ d'.obj (push.obj X.right))
    (s : EndpointSquare (displayExtension P A old) d (displayExtension P B old) d'
      (pullDisplay P old u) push X Y (changeBaseExtension P old u Y.left) vExt) :
    (dayEndpointSquares M P d d' u push X Y vExt s).right = s.right := rfl

theorem dayEndpointSquares_cell (X : Comma (displayExtension P A old) d) (Y : Comma (displayExtension P B old) d')
    (vExt : d.obj X.right ⟶ d'.obj (push.obj X.right))
    (s : EndpointSquare (displayExtension P A old) d (displayExtension P B old) d'
      (pullDisplay P old u) push X Y (changeBaseExtension P old u Y.left) vExt) (a : A) :
    (dayEndpointSquares M P d d' u push X Y vExt s).left.hom a = (dayInclusion M).map (s.left.hom a) := by
  rw [dayEndpointSquares_context]
  rfl

end ContextualComposition.FiniteCoefficientFamilies
