module
public import ContextualComposition.CocartesianBaseDay
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

@[expose] public section
namespace ContextualComposition.CocartesianBaseDay
open CategoryTheory Limits Functor MonoidalCategory Opposite
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe v u w t
section Opposite
variable {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]

/-- An isomorphism to the native Cartesian tensor exhibits its opposite as the coproduct with the two projected legs. -/
def oppositeCoproductOfIso {A B P : E} (e : P ≅ A ⊗ B) :
    IsColimit (BinaryCofan.mk (e.hom ≫ CartesianMonoidalCategory.fst A B).op (e.hom ≫ CartesianMonoidalCategory.snd A B).op) :=
  BinaryCofan.IsColimit.mk _ (fun f g => (CartesianMonoidalCategory.lift f.unop g.unop ≫ e.inv).op)
    (fun f g => Quiver.Hom.unop_inj (by change (_ ≫ e.inv) ≫ e.hom ≫ CartesianMonoidalCategory.fst A B = _; simp))
    (fun f g => Quiver.Hom.unop_inj (by change (_ ≫ e.inv) ≫ e.hom ≫ CartesianMonoidalCategory.snd A B = _; simp))
    (by
      intro T f g m hl hr
      apply Quiver.Hom.unop_inj
      change m.unop = CartesianMonoidalCategory.lift f.unop g.unop ≫ e.inv
      apply (cancel_mono e.hom).1
      rw [Category.assoc,e.inv_hom_id,Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc,CartesianMonoidalCategory.lift_fst]
        exact congrArg Quiver.Hom.unop hl
      · rw [Category.assoc,CartesianMonoidalCategory.lift_snd]
        exact congrArg Quiver.Hom.unop hr)

/-- In the opposite monoidal category the unit is initial and the native tensor coprojections are the opposite Cartesian projections. -/
def oppositeCoproduct : CocartesianTensor Eᵒᵖ where
  initial := CartesianMonoidalCategory.isTerminalTensorUnit.op
  binary A B := by
    let z : IsInitial (𝟙_ Eᵒᵖ) := CartesianMonoidalCategory.isTerminalTensorUnit.op
    have hl : inl z A B = (CartesianMonoidalCategory.fst A.unop B.unop).op := by
      apply Quiver.Hom.unop_inj
      rw [CartesianMonoidalCategory.fst_def]
      change A.unop ◁ (z.to B).unop ≫ (ρ_ A.unop).hom = A.unop ◁ _ ≫ (ρ_ A.unop).hom
      rw [CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext (z.to B).unop (CartesianMonoidalCategory.isTerminalTensorUnit.from B.unop)]
    have hr : inr z A B = (CartesianMonoidalCategory.snd A.unop B.unop).op := by
      apply Quiver.Hom.unop_inj
      rw [CartesianMonoidalCategory.snd_def]
      change (z.to A).unop ▷ B.unop ≫ (λ_ B.unop).hom = _ ▷ B.unop ≫ (λ_ B.unop).hom
      rw [CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext (z.to A).unop (CartesianMonoidalCategory.isTerminalTensorUnit.from A.unop)]
    change IsColimit (BinaryCofan.mk (inl z A B) (inr z A B))
    rw [hl,hr]
    simpa using oppositeCoproductOfIso (A := A.unop) (B := B.unop) (Iso.refl _)
end Opposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : CocartesianTensor C)
/-- Every covariant, set-valued binary Day choice gives a coproduct in the opposite envelope. Its legs are the projected Kan isomorphism. -/
noncomputable def binaryDayCoproduct (F G : C ⥤ Type w) (D : DayConvolution F G) :
    IsColimit (BinaryCofan.mk ((binaryIso c F G D).hom ≫ CartesianMonoidalCategory.fst F G).op
      ((binaryIso c F G D).hom ≫ CartesianMonoidalCategory.snd F G).op) := oppositeCoproductOfIso (binaryIso c F G D)

/-- Every covariant, set-valued nullary Day choice gives an initial object in the opposite envelope. -/
noncomputable def nullaryDayInitial (U : C ⥤ Type w) [DayConvolutionUnit U] : IsInitial (op U) :=
  (CartesianMonoidalCategory.isTerminalTensorUnit.ofIso (nullaryIso c U).symm).op

/-- With the pointwise tensor and unit that realize the Day extensions, the opposite envelope has native cocartesian tensor. -/
def envelopeCoproduct : CocartesianTensor (C ⥤ Type w)ᵒᵖ := oppositeCoproduct

end ContextualComposition.CocartesianBaseDay
