module
public import ContextualComposition.FiniteCoefficientAdditiveYoneda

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

/-- Both unitalities and the associator reduce to the structural maps of the original coproduct tensor. -/
def additiveCore : (𝓨).CoreMonoidal :=
  Functor.CoreMonoidal.mk' (zeroIso c) (sumIso c)
    (by
      intro A B f X
      apply Quiver.Hom.unop_inj
      apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro p
      change copair c (f ≫ p.1) p.2 = (f ▷ X) ≫ copair c p.1 p.2
      rw [← tensorHom_id, tensor_copair, Category.id_comp])
    (by
      intro A B X f
      apply Quiver.Hom.unop_inj
      apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro p
      change copair c p.1 (f ≫ p.2) = (X ◁ f) ≫ copair c p.1 p.2
      rw [← id_tensorHom, tensor_copair, Category.id_comp])
    (by
      intro A B D
      apply Quiver.Hom.unop_inj
      apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro p
      exact (unassoc_copair c p.1 p.2.1 p.2.2).symm)
    (by
      intro A
      apply Quiver.Hom.unop_inj
      apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro f
      exact (leftUnit_copair c f.2).symm)
    (by
      intro A
      apply Quiver.Hom.unop_inj
      apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro f
      exact (rightUnit_copair c f.1).symm)

@[instance_reducible] def additiveMonoidal : (𝓨).Monoidal := (additiveCore c).toMonoidal

theorem swap_sum [BraidedCategory C] (A B : C) :
    (sumIso c A B).inv ≫ (β_ ((𝓨).obj A) ((𝓨).obj B)).hom =
      (𝓨).map (β_ A B).hom ≫ (sumIso c B A).inv := by
  apply Quiver.Hom.unop_inj
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  exact (swap_copair c p.2 p.1).symm

@[instance_reducible] def additiveBraided [BraidedCategory C] : (𝓨).Braided where
  toMonoidal := additiveMonoidal c
  braided A B := by
    change (sumIso c A B).hom ≫ (𝓨).map (β_ A B).hom =
      (β_ ((𝓨).obj A) ((𝓨).obj B)).hom ≫ (sumIso c B A).hom
    apply (cancel_epi (sumIso c A B).inv).1
    rw [Iso.inv_hom_id_assoc, ← Category.assoc, swap_sum, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ContextualComposition.FiniteCoefficientFamilies
