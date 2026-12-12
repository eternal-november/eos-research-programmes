module
public import ContextualComposition.FiniteCoefficientImage

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "ℙ" => standardPush (C:=C)

universe w t
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]
local notation "ℚ₀" => standardPush (C:=D)
variable (k : Components C) (l : Components D) (F : C ⥤ D)

variable [F.Full] [F.Faithful]

/-- Pull each genuine coefficient map back by fullness, then recover the original whole fibre. -/
def liftArrow {A B : Family C} (p : Hom ℚ₀ (imageBase F A) (imageBase F B)) : Hom ℙ A B :=
  assemble k p.addr (fun i => F.preimage (summand l p i))

theorem lift_image {A B : Family C} (p : Hom ℙ A B) :
    liftArrow k l F (imageArrow k l F p) = p := by
  refine Eq.trans ?_ (assemble_summand k p)
  refine congrArg (assemble k (X:=A) (Y:=B) p.addr) ?_
  funext i
  exact (congrArg (F.preimage (X:=A.val i) (Y:=B.val (p.addr i))) (imageSummand k l F p i)).trans (Functor.preimage_map _)

omit [F.Faithful] in
theorem image_lift {A B : Family C} (p : Hom ℚ₀ (imageBase F A) (imageBase F B)) :
    imageArrow k l F (liftArrow k l F p) = p := by
  refine Eq.trans ?_ (assemble_summand l p)
  refine congrArg (assemble l (X:=imageBase F A) (Y:=imageBase F B) p.addr) ?_
  funext i
  exact (congrArg F.map (summand_assemble k (X:=A) (Y:=B) p.addr (fun j => F.preimage (summand l p j)) i)).trans (F.map_preimage _)

theorem image_injective {A B : Family C} : Function.Injective (imageArrow k l F (A:=A) (B:=B)) :=
  Function.LeftInverse.injective (lift_image k l F)

def liftAugHom {I : C} {A B : Aug ℙ I} (p : AugHom ℚ₀ (imageAug k l F A) (imageAug k l F B)) : AugHom ℙ A B where
  native := liftArrow k l F p.native
  preserves := by
    apply image_injective k l F
    rw [imageComp, image_lift]
    exact p.preserves

def imageFullyFaithful (I : C) : (imageFunctor k l F I).FullyFaithful where
  preimage := liftAugHom k l F
  map_preimage p := AugHom.ext (image_lift k l F p.native)
  preimage_map p := AugHom.ext (lift_image k l F p.native)

section
variable [MonoidalCategory (C ⥤ Type v)ᵒᵖ] [SymmetricCategory (C ⥤ Type v)ᵒᵖ] (r : Components (C ⥤ Type v)ᵒᵖ)

/-- The co-Yoneda inclusion for coproduct addition acts on complete augmented arrows. -/
def representedFullyFaithful (I : C) : (imageFunctor k r (coyoneda (C:=C)).rightOp I).FullyFaithful :=
  imageFullyFaithful k r _ I
end

end ContextualComposition.FiniteCoefficientFamilies
