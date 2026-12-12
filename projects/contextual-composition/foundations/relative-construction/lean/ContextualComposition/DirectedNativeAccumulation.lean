module
public import ContextualComposition.DirectedNativeFromRig

@[expose] public section
noncomputable section
namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open DependentFubiniTree CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [cat : Category.{v} C] [add : MonoidalCategory C] [sa : SymmetricCategory C]
variable (M : TensorSemantics C)
set_option quotPrecheck false in
local notation "Iₘ" => @MonoidalCategoryStruct.tensorUnit C cat M.tensor.toMonoidalCategoryStruct

/-- The native dependent functor consumes the local grid, unitor and factor hypotheses. -/
def DirectedNativeCoefficients.accumulation (K : DirectedNativeCoefficients M) :
    NativeDependentPair Iₘ ⥤ Aug (standardPush (C:=C)) Iₘ := by
  letI := K.leftLax M
  letI := K.rightLax M
  exact nativeAccumulationFunctor (K.rightGather M) (K.leftGathering M) (K.unit M) (K.gridBinary M)
    (K.right_natural M) (K.left_natural M) (K.leftSame M) (K.rightSame M)

theorem CoherentNativeRig.directed_accumulation (K : CoherentNativeRig M) :
    (K.directed M).accumulation M = K.accumulation M := rfl

end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
