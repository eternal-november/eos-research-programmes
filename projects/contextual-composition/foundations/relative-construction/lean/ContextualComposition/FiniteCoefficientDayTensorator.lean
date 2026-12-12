module
public import ContextualComposition.FiniteCoefficientDayPairs

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory MonoidalCategory RepresentableDay Opposite
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {C : Type u} [SmallCategory C] [MonoidalCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.laws
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))

/-- The tensorator uses the inverse Kan comparison before taking opposites. -/
def dayTensorator (A B : C) : (𝓨).obj A ⊗ (𝓨).obj B ≅ (𝓨).obj (A ⊗ B) :=
  oppositeBinaryIso A B (SmallDay.binary (represented A) (represented B))

def dayUnitIso (C : Type u) [SmallCategory C] [MonoidalCategory C] : 𝟙_ (C ⥤ Type u)ᵒᵖ ≅
    (coyoneda (C:=C)).rightOp.obj (𝟙_ C) := oppositeNullaryIso (SmallDay.unit C)

theorem dayTensorator_naturality {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ((𝓨).map f ⊗ₘ (𝓨).map g) ≫ (dayTensorator A' B').hom =
    (dayTensorator A B).hom ≫ (𝓨).map (f ⊗ₘ g) :=
  oppositeBinaryIso_naturality f g

theorem dayTensorator_gen (A B : C) :
    (dayTensorator A B).hom.unop.app (A ⊗ B) (𝟙 _) =
      dayPair (represented A) (represented B) A B (𝟙 A) (𝟙 B) :=
  binaryAtIdentity A B (SmallDay.binary (represented A) (represented B))

theorem dayUnit_gen (C : Type u) [SmallCategory C] [MonoidalCategory C] :
    (dayUnitIso C).hom.unop.app (𝟙_ C) (𝟙 _) = dayPoint C :=
  unitAtIdentity (SmallDay.unit C)

/-- Evaluate a comparison after the tensorator by transporting the identity pair. -/
theorem tensorator_leg {P : (C ⥤ Type u)ᵒᵖ} (A B : C)
    (p : P ⟶ (𝓨).obj A ⊗ (𝓨).obj B) {Z : C} (h : A ⊗ B ⟶ Z) :
    (p ≫ (dayTensorator A B).hom).unop.app Z h =
      P.unop.map h (p.unop.app (A ⊗ B) (dayPair (represented A) (represented B) A B (𝟙 A) (𝟙 B))) := by
  rw [← dayTensorator_gen A B]
  have e := (p ≫ (dayTensorator A B).hom).unop.naturality_apply h (𝟙 (A ⊗ B))
  change (p ≫ (dayTensorator A B).hom).unop.app Z (𝟙 _ ≫ h) = _ at e
  rw [Category.id_comp] at e
  exact e

end ContextualComposition.FiniteCoefficientFamilies
