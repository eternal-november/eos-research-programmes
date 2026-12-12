module
public import ContextualComposition.FiniteCoefficientDayLimits

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NativeFinitePush
open NativeFinitePush.DependentFibre.RigGridNativeAdapter CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : CocartesianTensor C)
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))

/-- A natural transformation out of the represented sum is determined by both injections. -/
def sumIso (A B : C) : (𝓨).obj A ⊗ (𝓨).obj B ≅ (𝓨).obj (A ⊗ B) where
  hom := Quiver.Hom.op (show coyoneda.obj (Opposite.op (A ⊗ B)) ⟶ coyoneda.obj (Opposite.op A) ⊗ coyoneda.obj (Opposite.op B) from
    { app := fun _ => TypeCat.ofHom fun h => (inl c.initial A B ≫ h, inr c.initial A B ≫ h)
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro h
        exact Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm })
  inv := Quiver.Hom.op (show coyoneda.obj (Opposite.op A) ⊗ coyoneda.obj (Opposite.op B) ⟶ coyoneda.obj (Opposite.op (A ⊗ B)) from
    { app := fun _ => TypeCat.ofHom fun h => copair c h.1 h.2
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro p
        exact (copair_post c p.1 p.2 f).symm })
  hom_inv_id := by
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro p
    exact Prod.ext (inl_copair c p.1 p.2) (inr_copair c p.1 p.2)
  inv_hom_id := by
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro h
    exact CoproductPush.hom_ext c (inl_copair c _ _) (inr_copair c _ _)

/-- The represented initial object is the constant singleton before taking opposites. -/
def zeroIso : 𝟙_ (C ⥤ Type v)ᵒᵖ ≅ (𝓨).obj (𝟙_ C) where
  hom := Quiver.Hom.op (show coyoneda.obj (Opposite.op (𝟙_ C)) ⟶ 𝟙_ (C ⥤ Type v) from
    { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
      naturality := by intros; rfl })
  inv := Quiver.Hom.op (show 𝟙_ (C ⥤ Type v) ⟶ coyoneda.obj (Opposite.op (𝟙_ C)) from
    { app := fun X => TypeCat.ofHom fun _ => c.initial.to X
      naturality := by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro x
        exact c.initial.hom_ext _ _ })
  hom_inv_id := by rfl
  inv_hom_id := by
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro h
    exact c.initial.hom_ext _ _

end ContextualComposition.FiniteCoefficientFamilies
