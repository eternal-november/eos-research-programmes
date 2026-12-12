module
public import ContextualComposition.DirectedNativeCoefficients

@[expose] public section
namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open DependentFubiniTree CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (M : TensorSemantics C) (K : CoherentNativeRig M)

/-- Forget invertibility of the original rig distributors without changing the chosen gather maps. -/
def CoherentNativeRig.directed : DirectedNativeCoefficients M where
  right := K.rightGather M
  left := K.leftGathering M
  grid := K.gridBinary M
  outer := K.right_natural M
  inner := K.left_natural M
  fixedLeft := K.leftLax M
  fixedRight := K.rightLax M
  agreeLeft := K.leftSame M
  agreeRight := K.rightSame M
  unitor := K.unit M
  unitor_eq _ := rfl
  linear := K.primitive M

theorem CoherentNativeRig.directed_right : (K.directed M).rightGather M = K.rightGather M := rfl

theorem CoherentNativeRig.directed_left : (K.directed M).leftGathering M = K.leftGathering M := rfl

end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
