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



private theorem move_right (A B D : C) :
    ((dayTensorator A B).hom.unop ⊗ₘ 𝟙 (represented D)).app ((A ⊗ B) ⊗ D)
      (dayPair (represented (A ⊗ B)) (represented D) (A ⊗ B) D (𝟙 _) (𝟙 _)) =
      dayPair (represented A ⊗ represented B) (represented D) (A ⊗ B) D
        (dayPair (represented A) (represented B) A B (𝟙 _) (𝟙 _)) (𝟙 _) := by
  erw [dayPair_map, dayTensorator_gen]
  rfl

private theorem move_left (A B D : C) :
    (𝟙 (represented A) ⊗ₘ (dayTensorator B D).hom.unop).app (A ⊗ B ⊗ D)
      (dayPair (represented A) (represented (B ⊗ D)) A (B ⊗ D) (𝟙 _) (𝟙 _)) =
      dayPair (represented A) (represented B ⊗ represented D) A (B ⊗ D) (𝟙 _)
        (dayPair (represented B) (represented D) B D (𝟙 _) (𝟙 _)) := by
  erw [dayPair_map, dayTensorator_gen]
  rfl

private theorem move_assoc (F G H : C ⥤ Type u) (A B D : C) (x : F.obj A) (y : G.obj B) (z : H.obj D) :
    (F ⊗ G ⊗ H).map (α_ A B D).hom
      ((α_ F G H).hom.app ((A ⊗ B) ⊗ D) (dayPair (F ⊗ G) H (A ⊗ B) D (dayPair F G A B x y) z)) =
      dayPair F (G ⊗ H) A (B ⊗ D) x (dayPair G H B D y z) := by
  rw [dayPair_assoc]
  exact ConcreteCategory.congr_hom ((F ⊗ G ⊗ H).mapIso (α_ A B D)).inv_hom_id _


private theorem tensorator_mapped {P : (C ⥤ Type u)ᵒᵖ} (A B : C)
    (p : P ⟶ (𝓨).obj A ⊗ (𝓨).obj B) {Z : C} (h : A ⊗ B ⟶ Z) :
    (p ≫ (dayTensorator A B).hom ≫ (𝓨).map h).unop.app Z (𝟙 Z) =
      P.unop.map h (p.unop.app (A ⊗ B) (dayPair (represented A) (represented B) A B (𝟙 A) (𝟙 B))) := by
  rw [← Category.assoc]
  change (p ≫ (dayTensorator A B).hom).unop.app Z (h ≫ 𝟙 _) = _
  rw [Category.comp_id]
  exact tensorator_leg A B p h

private theorem tensorator_direct {P : (C ⥤ Type u)ᵒᵖ} (A B : C)
    (p : P ⟶ (𝓨).obj A ⊗ (𝓨).obj B) :
    (p ≫ (dayTensorator A B).hom).unop.app (A ⊗ B) (𝟙 _) =
      p.unop.app (A ⊗ B) (dayPair (represented A) (represented B) A B (𝟙 A) (𝟙 B)) :=
  congrArg (fun t => p.unop.app (A ⊗ B) t) (dayTensorator_gen A B)

private theorem assoc_eval (A B D : C) :
    let p := (α_ ((𝓨).obj A) ((𝓨).obj B) ((𝓨).obj D)).inv ≫ (dayTensorator A B).hom ▷ (𝓨).obj D
    let q := (𝓨).obj A ◁ (dayTensorator B D).hom
    (p ≫ (dayTensorator (A ⊗ B) D).hom ≫ (𝓨).map (α_ A B D).hom).unop.app (A ⊗ B ⊗ D) (𝟙 _) =
    (q ≫ (dayTensorator A (B ⊗ D)).hom).unop.app (A ⊗ B ⊗ D) (𝟙 _) := by
  intro p q
  refine (tensorator_mapped (A ⊗ B) D p (α_ A B D).hom).trans ?_
  refine Eq.trans ?_ (tensorator_direct A (B ⊗ D) q).symm
  let e := (represented A ⊗ represented B ⊗ represented D).map (α_ A B D).hom
  let a := (α_ (represented A) (represented B) (represented D)).hom.app ((A ⊗ B) ⊗ D)
  have hl := congrArg (fun x => e (a x)) (move_right A B D)
  exact hl.trans ((move_assoc (represented A) (represented B) (represented D) A B D (𝟙 _) (𝟙 _) (𝟙 _)).trans (move_left A B D).symm)

theorem dayTensorator_assoc (A B D : C) :
    (dayTensorator A B).hom ▷ (𝓨).obj D ≫ (dayTensorator (A ⊗ B) D).hom ≫ (𝓨).map (α_ A B D).hom =
      (α_ ((𝓨).obj A) ((𝓨).obj B) ((𝓨).obj D)).hom ≫ (𝓨).obj A ◁ (dayTensorator B D).hom ≫ (dayTensorator A (B ⊗ D)).hom := by
  apply (cancel_epi (α_ ((𝓨).obj A) ((𝓨).obj B) ((𝓨).obj D)).inv).1
  rw [Iso.inv_hom_id_assoc]
  apply detectedAtIdentity
  rw [← Category.assoc]
  exact assoc_eval A B D

end ContextualComposition.FiniteCoefficientFamilies
