module
public import ContextualComposition.RelativeTensorRightAbsorptionFrame
public import ContextualComposition.RelativeTensorExposedLeftPairBalance

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u vX uX vM uM vN uN vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vN,uN}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})
variable {i j d : B} (f : i ⟶ j) (x : X.obj ⟨i⟩)
variable {p : (row M i).obj ⟨i⟩} {q : (row M j).obj ⟨j⟩}
variable (t : (forward (row M i) f).obj p ⟶ (backward (column M j) f).obj q) (n : (column N d).obj ⟨op j⟩) (y : Y.obj ⟨op d⟩)

/-- Adjust the first paired label in its new output fibre, then slide it to the new junction. -/
abbrev firstPairedSlide :=
  (insertion X (column M j) i).map (productMap (𝟙 x) t) ≫ (balancing X (column M j) f x q).hom

private theorem leftNative_fixed :
    (exposeMiddle X M N Y).functor.map ((insertR (leftInner X M) N Y j).map
      (productMap ((insertion X (column M j) i).map (productMap (𝟙 x) t)) (𝟙 ((insertM N Y j d).obj (n,y))))) =
    (frameRow X (middleComposite M N) Y x d y).map ((insertM M (column N d) i j).map (productMap t (𝟙 n))) := by
  have h := exposeMiddle_pairNative X M N Y (𝟙 x) t (𝟙 n) (𝟙 y)
  have e : productMap (𝟙 n) (𝟙 y) = 𝟙 (n,y) := rfl
  rw [e,Functor.map_id] at h
  exact h

private theorem splitLeft {A C D : Type*} [Category* A] [Category* C] [Category* D]
    (I : A × C ⥤ D) (z : C) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    I.map (productMap (f ≫ g) (𝟙 z)) = I.map (productMap f (𝟙 z)) ≫ I.map (productMap g (𝟙 z)) := by
  rw [← Functor.map_comp]
  exact congrArg I.map (Prod.ext rfl (Category.id_comp _).symm)

/-- Exposing an opposed junction balance with a left-pair adjustment produces the middle slide followed by the inner exposed balance. The adjustment itself can be noninvertible. -/
theorem exposeMiddle_rightAdjustedBalance :
    (exposeMiddle X M N Y).functor.map
      (adjustedBalance (F' := leftInner X M) (G' := rightInner N Y) f
        (p := (insertion X (column M i) i).obj (x,p)) (q := (insertM N Y j d).obj (n,y))
        (firstPairedSlide X M f x t) (𝟙 _)) =
      (frameRow X (middleComposite M N) Y x d y).map (rightPayloadSlide M (column N d) f t n) ≫
        framedInnerBalance X (middleComposite M N) Y f x ((insertM M (column N d) j j).obj (q,n)) y := by
  let Z := (insertM N Y j d).obj (n,y)
  let J := insertR (leftInner X M) N Y j
  let O := (exposeMiddle X M N Y).functor
  let K := frameRow X (middleComposite M N) Y x d y
  let l := (balancing (row M i) (column N d) f p n).hom
  let h := (insertM M (column N d) i j).map (productMap t (𝟙 n))
  let nf := (insertion X (column M j) i).map (productMap (𝟙 x) t)
  let b := (balancing X (column M j) f x q).hom
  let mid := (balancing (leftInner X M) (rightInner N Y) f ((insertion X (column M i) i).obj (x,p)) Z).hom
  have e₀ := exposeMiddle_pairBalance X M N Y f x p n y
  have e₁ := leftNative_fixed X M N Y f x t n y
  have e₂ := exposeMiddle_leftBalance X M N Y f x q n y
  have ni := (insertR (leftInner X M) N Y i).map_id (((insertion X (column M i) i).obj (x,p)),(backward (rightInner N Y) f).obj Z)
  change O.map ((insertR (leftInner X M) N Y i).map (𝟙 _) ≫ mid ≫ J.map (productMap (nf ≫ b) (𝟙 Z))) = K.map (l ≫ h) ≫ _
  rw [ni,Category.id_comp,splitLeft J Z nf b,Functor.map_comp,Functor.map_comp,Functor.map_comp]
  change O.map mid ≫ O.map (J.map (productMap nf (𝟙 Z))) ≫ O.map (J.map (productMap b (𝟙 Z))) = (K.map l ≫ K.map h) ≫ _
  rw [Category.assoc]
  exact congrArg₂ (fun l r => l ≫ r) e₀ (congrArg₂ (fun l r => l ≫ r) e₁ e₂)

end ContextualComposition.RelativeTensor.Iterated
