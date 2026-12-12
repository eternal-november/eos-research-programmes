module
public import ContextualComposition.FiniteCoefficientDayTensorator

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


/-- Test the left unit by precomposing with the inverse of the target unitor and evaluating at the representing identity. -/
theorem dayTensorator_left (A : C) :
    (λ_ ((𝓨).obj A)).hom = (dayUnitIso C).hom ▷ (𝓨).obj A ≫ (dayTensorator (𝟙_ C) A).hom ≫ (𝓨).map (λ_ A).hom := by
  apply (cancel_epi (λ_ ((𝓨).obj A)).inv).1
  rw [Iso.inv_hom_id]
  apply detectedAtIdentity
  let p := (λ_ ((𝓨).obj A)).inv ≫ (dayUnitIso C).hom ▷ (𝓨).obj A
  change 𝟙 A = (p ≫ (dayTensorator (𝟙_ C) A).hom).unop.app A ((λ_ A).hom ≫ 𝟙 A)
  rw [Category.comp_id, tensorator_leg]
  change 𝟙 A = (represented A).map (λ_ A).hom
    ((λ_ (represented A)).hom.app _ ((((dayUnitIso C).hom.unop ⊗ₘ 𝟙 (represented A))).app _
      (dayPair (represented (𝟙_ C)) (represented A) _ _ (𝟙 _) (𝟙 _))))
  erw [dayPair_map, dayUnit_gen]
  change 𝟙 A = (represented A).map (λ_ A).hom ((λ_ (represented A)).hom.app _
    (dayPair (𝟙_ _) (represented A) _ _ (dayPoint C) (𝟙 A)))
  erw [dayPair_left]
  change 𝟙 A = (𝟙 A ≫ (λ_ A).inv) ≫ (λ_ A).hom
  simp

theorem dayTensorator_right (A : C) :
    (ρ_ ((𝓨).obj A)).hom = (𝓨).obj A ◁ (dayUnitIso C).hom ≫ (dayTensorator A (𝟙_ C)).hom ≫ (𝓨).map (ρ_ A).hom := by
  apply (cancel_epi (ρ_ ((𝓨).obj A)).inv).1
  rw [Iso.inv_hom_id]
  apply detectedAtIdentity
  let p := (ρ_ ((𝓨).obj A)).inv ≫ (𝓨).obj A ◁ (dayUnitIso C).hom
  change 𝟙 A = (p ≫ (dayTensorator A (𝟙_ C)).hom).unop.app A ((ρ_ A).hom ≫ 𝟙 A)
  rw [Category.comp_id, tensorator_leg]
  change 𝟙 A = (represented A).map (ρ_ A).hom
    ((ρ_ (represented A)).hom.app _ ((𝟙 (represented A) ⊗ₘ (dayUnitIso C).hom.unop).app _
      (dayPair (represented A) (represented (𝟙_ C)) _ _ (𝟙 _) (𝟙 _))))
  erw [dayPair_map, dayUnit_gen]
  change 𝟙 A = (represented A).map (ρ_ A).hom ((ρ_ (represented A)).hom.app _
    (dayPair (represented A) (𝟙_ _) _ _ (𝟙 A) (dayPoint C)))
  erw [dayPair_right]
  change 𝟙 A = (𝟙 A ≫ (ρ_ A).inv) ≫ (ρ_ A).hom
  simp

end ContextualComposition.FiniteCoefficientFamilies
