module
public import ContextualComposition.FiniteCoefficientRepresentedFibre
public import ContextualComposition.FiniteCoefficientDayLimits

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open CoproductPush CocartesianBaseDay
set_option backward.isDefEq.respectTransparency false

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (c : CocartesianTensor C) {I : C}
local notation "ℙ" => standardPush (C:=C)
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))

/-- On each target address the lifted native map uses the represented whole-fibre isomorphism followed by the image of the given coefficient arrow. -/
theorem representedInclusion_cell {A B : Aug ℙ I} (p : A ⟶ B) (j : Fin B.base.n) :
    ((representedInclusion c I).map p).native.cell j =
      (representedFibreIso c p.native.addr A.base.val j envelopeCoproduct).hom ≫ (𝓨).map (p.native.cell j) :=
  imageArrow_cell c envelopeCoproduct 𝓨 p.native j

/-- The same invertible comparison transports the actual global augmentation. -/
theorem representedInclusion_augmentation (A : Aug ℙ I) (j : Fin 1) :
    ((representedInclusion c I).obj A).ε.cell j =
      (representedFibreIso c A.ε.addr A.base.val j envelopeCoproduct).hom ≫ (𝓨).map (A.ε.cell j) :=
  imageArrow_cell c envelopeCoproduct 𝓨 A.ε j

end ContextualComposition.FiniteCoefficientFamilies
