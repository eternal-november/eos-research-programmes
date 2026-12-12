module
public import ContextualComposition.RepresentableDayMap

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory Functor MonoidalCategory RepresentableDay Opposite
open scoped MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C]
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))

/-- The identity of the representing object detects equality into co-Yoneda in the opposite envelope. -/
theorem detectedAtIdentity {P : (C ⥤ Type v)ᵒᵖ} {A : C} {f g : P ⟶ (𝓨).obj A}
    (h : f.unop.app A (𝟙 A) = g.unop.app A (𝟙 A)) : f = g :=
  Quiver.Hom.unop_inj (coyonedaEquiv.injective h)

variable [MonoidalCategory C]

theorem binaryAtIdentity (A B : C) (D : DayConvolution (represented A) (represented B)) :
    (oppositeBinaryIso A B D).hom.unop.app (A ⊗ B) (𝟙 _) = D.unit.app (A,B) (𝟙 A, 𝟙 B) := by
  change (binaryIso A B D).inv.app (A ⊗ B) (𝟙 _) = _
  rw [binaryIso_inv, D.convolution.map_id]
  rfl

theorem unitAtIdentity (U : C ⥤ Type v) [D : DayConvolutionUnit U] :
    (oppositeNullaryIso U).hom.unop.app (𝟙_ C) (𝟙 _) = D.can PUnit.unit := by
  change (nullaryIso U).inv.app (𝟙_ C) (𝟙 _) = _
  rw [nullaryIso_inv, U.map_id]
  rfl

end ContextualComposition.FiniteCoefficientFamilies
