module
public import ContextualComposition.FiniteCoefficientAdditiveYoneda
public import ContextualComposition.RepresentableDayMap

@[expose] public section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory MonoidalCategory RepresentableDay
open NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : CocartesianTensor C)

/-- At the pointwise additive Day choice the inverse Kan comparison restricts each arrow along both native coprojections. -/
theorem additiveDayRestrict (A B : C) {X : C} (h : A ⊗ B ⟶ X) :
    (binaryIso A B (CocartesianBaseDay.binary c (represented A) (represented B))).inv.app X h =
      (inl c.initial A B ≫ h, inr c.initial A B ≫ h) := by
  rw [binaryIso_inv]
  change ((𝟙 A ≫ inl c.initial A B) ≫ h, (𝟙 B ≫ inr c.initial A B) ≫ h) = _
  rw [Category.id_comp, Category.id_comp]

/-- The forward Kan comparison at that choice is exactly the original copair. -/
theorem additiveDayCopair {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    (binaryIso A B (CocartesianBaseDay.binary c (represented A) (represented B))).hom.app X (f,g) =
      copair c f g := by
  let e := binaryIso A B (CocartesianBaseDay.binary c (represented A) (represented B))
  have eq : e.hom.app X (e.inv.app X (copair c f g)) = copair c f g :=
    ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app e.inv_hom_id X) (copair c f g)
  unfold e at eq
  rwa [additiveDayRestrict, inl_copair, inr_copair] at eq

/-- The two constructions of the represented additive comparison agree as isomorphisms in the envelope. -/
theorem oppositeBinaryIso_eq_sumIso (A B : C) :
    oppositeBinaryIso A B (CocartesianBaseDay.binary c (represented A) (represented B)) = sumIso c A B := by
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro h
  exact additiveDayRestrict c A B h

/-- The inverse nullary Kan comparison sends every arrow out of the additive unit to the singleton. -/
theorem additiveDaySingleton {X : C} (h : 𝟙_ C ⟶ X) :
    letI := CocartesianBaseDay.nullary (V := Type v) c
    (nullaryIso (𝟙_ (C ⥤ Type v))).inv.app X h = PUnit.unit := by
  let := CocartesianBaseDay.nullary (V := Type v) c
  rw [nullaryIso_inv]
  rfl

/-- The forward nullary Kan comparison produces the native initial arrow. -/
theorem additiveDayInitial (X : C) :
    letI := CocartesianBaseDay.nullary (V := Type v) c
    (nullaryIso (𝟙_ (C ⥤ Type v))).hom.app X PUnit.unit = c.initial.to X := by
  let := CocartesianBaseDay.nullary (V := Type v) c
  exact nullaryIso_leg (𝟙_ (C ⥤ Type v)) (c.initial.to X)

/-- Taking opposites gives the same unit isomorphism as the explicit co-Yoneda construction. -/
theorem oppositeNullaryIso_eq_zeroIso :
    letI := CocartesianBaseDay.nullary (V := Type v) c
    oppositeNullaryIso (𝟙_ (C ⥤ Type v)) = zeroIso c := by
  let := CocartesianBaseDay.nullary (V := Type v) c
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro h
  exact additiveDaySingleton c h

end ContextualComposition.FiniteCoefficientFamilies
