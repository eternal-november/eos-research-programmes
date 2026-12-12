module
public import ContextualComposition.RelativeTensorExposedAbsorption

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

universe v u vX uX vM uM vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})
variable {i j d : B} (f : i ⟶ j) (x : X.obj ⟨i⟩) (y : Y.obj ⟨op d⟩)

/-- Naturality of an inner slide with respect to a middle-column morphism, while the final payload remains fixed. -/
theorem frameInner_natural {q r : (column P d).obj ⟨op j⟩} (g : q ⟶ r) :
    (frameRow X P Y x d y).map ((backward (column P d) f).map g) ≫
        (Reverse.keep X P Y y).map (balancing X (column P d) f x r).hom =
      (Reverse.keep X P Y y).map (balancing X (column P d) f x q).hom ≫
        (frameRow X P Y ((forward X f).obj x) d y).map g := by
  let K := Reverse.keep X P Y y
  let h := (restrict (𝟭 (Tensor X (column P d)))).natural f (𝟙 x) g
  change (insertion X (column P d) i).map (productMap (𝟙 x) ((backward (column P d) f).map g)) ≫ _ =
    _ ≫ (insertion X (column P d) j).map (productMap ((forward X f).map (𝟙 x)) g) at h
  rw [Functor.map_id] at h
  have e := congrArg K.map h
  simp only [Functor.map_comp] at e
  exact e

/-- A contact equation entirely inside the middle column gives the square between two adjusted inner slides. -/
theorem frameInner_contact {q q' : (column P d).obj ⟨op i⟩} {r r' : (column P d).obj ⟨op j⟩}
    (c : q ⟶ q') (c' : r ⟶ r') (a : q ⟶ (backward (column P d) f).obj r) (b : q' ⟶ (backward (column P d) f).obj r')
    (h : a ≫ (backward (column P d) f).map c' = c ≫ b) :
    ((frameRow X P Y x d y).map a ≫ (Reverse.keep X P Y y).map (balancing X (column P d) f x r).hom) ≫
        (frameRow X P Y ((forward X f).obj x) d y).map c' =
      (frameRow X P Y x d y).map c ≫ (frameRow X P Y x d y).map b ≫ (Reverse.keep X P Y y).map (balancing X (column P d) f x r').hom := by
  rw [Category.assoc,← frameInner_natural,← Category.assoc,← Functor.map_comp,h,Functor.map_comp,Category.assoc]

end ContextualComposition.RelativeTensor.Iterated
