module
public import ContextualComposition.FiniteCoefficientEmbedding
public import ContextualComposition.FiniteCoefficientCoproductLimits
public import ContextualComposition.CocartesianDayEnvelope
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Types.Colimits

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor NativeFinitePush
open NativeFinitePush.DependentFibre.RigGridNativeAdapter CoproductPush
open CocartesianBaseDay
open MonoidalCategory
open scoped MonoidalCategory
universe u v w
variable {C : Type u} [Category.{v} C]

/-- Use the opposite of the existing pointwise symmetry, with its original braiding. -/
scoped instance envelopeSymmetry : SymmetricCategory (C ⥤ Type w)ᵒᵖ where
  symmetry F G := Quiver.Hom.unop_inj (SymmetricCategory.symmetry F.unop G.unop)

/-- The pointwise opposite presentation admits limits at every augmentation coefficient. -/
theorem envelopeLimits (I : (C ⥤ Type w)ᵒᵖ) : HasFiniteLimits (Aug (standardPush (C:=(C ⥤ Type w)ᵒᵖ)) I) :=
  augmentedHasFiniteLimits envelopeCoproduct I

theorem envelopeCarrierPreserves (I : (C ⥤ Type w)ᵒᵖ) : PreservesFiniteLimits (nativeCarrier I) :=
  rawPreservesFiniteLimits envelopeCoproduct I

variable [MonoidalCategory C] (c : CocartesianTensor C)

/-- The binary Kan extension on this base computes precisely the tensor used by the native push. -/
theorem dayTensor (F G : (C ⥤ Type w)ᵒᵖ) :
    Opposite.op (CocartesianBaseDay.binary c F.unop G.unop).convolution = F ⊗ G := rfl

/-- The unit before taking opposites is the terminal pointwise functor. -/
@[instance_reducible] def dayUnit : DayConvolutionUnit ((𝟙_ (C ⥤ Type w)ᵒᵖ).unop) := CocartesianBaseDay.nullary c

variable [SymmetricCategory C]

/-- Apply co-Yoneda to every summand and reconstruct the actual fibre map in the opposite envelope. -/
def representedInclusion (I : C) : Aug (standardPush (C:=C)) I ⥤
    Aug (standardPush (C:=(C ⥤ Type v)ᵒᵖ)) ((coyoneda (C:=C)).rightOp.obj I) :=
  imageFunctor (coproductComponents c) (coproductComponents envelopeCoproduct) (coyoneda (C:=C)).rightOp I

def inclusionFullyFaithful (I : C) : (representedInclusion c I).FullyFaithful :=
  representedFullyFaithful (coproductComponents c) (coproductComponents envelopeCoproduct) I

theorem inclusionCarrier (I : C) :
    representedInclusion c I ⋙ nativeCarrier ((coyoneda (C:=C)).rightOp.obj I) = nativeCarrier I := rfl

end ContextualComposition.FiniteCoefficientFamilies
