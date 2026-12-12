module
public import ContextualComposition.FiniteCoefficientSliceEquivalence
public import ContextualComposition.NativeCoproductPush

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "ℙ" => standardPush (C:=C)

open NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
variable (c : CocartesianTensor C)

/-- The original unit and regrouping of the ordered fibre push give the requisite component equations. -/
def coproductComponents : Components C where
  cells A B f := cellEquiv c f A.val B.val
  single A i := components_ident c A i
  split p q i := components_comp c p q i

/-- Identify genuine augmented families with finite families of slice objects over the same coefficient I. -/
def augmentationEquivalence (I : C) : Aug ℙ I ≌ Fam (Over I) := by
  have := comparisonIsEquivalence (coproductComponents c) I
  exact (comparison (coproductComponents c) I).asEquivalence

theorem augmentationCarrier (I : C) :
    (augmentationEquivalence c I).functor ⋙ carrier (Over I) = nativeCarrier I := rfl

include c in
theorem augmentedHasFiniteLimits [HasFiniteLimits C] (I : C) : HasFiniteLimits (Aug ℙ I) :=
  nativeFiniteLimits (coproductComponents c) I

include c in
theorem rawPreservesFiniteLimits [HasFiniteLimits C] (I : C) : PreservesFiniteLimits (nativeCarrier I) :=
  nativeCarrierPreserves (coproductComponents c) I

end ContextualComposition.FiniteCoefficientFamilies
