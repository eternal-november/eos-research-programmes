module
public import ContextualComposition.RelativeTensorMixedMultiplication

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

universe v u vX uX vP uP vQ uQ vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vP,uP}))
variable (Q : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vQ,uQ}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})

/-- The balance at the common junction of two native pairs becomes the balance of the exposed middle modules, with both endpoint payloads fixed. -/
theorem exposeMiddle_pairBalance {a k l d : B} (u' : k ⟶ l)
    (x : X.obj ⟨a⟩) (p : (column P k).obj ⟨op a⟩) (q : (column Q d).obj ⟨op l⟩) (y : Y.obj ⟨op d⟩) :
    (exposeMiddle X P Q Y).functor.map (balancing (leftInner X P) (rightInner Q Y) u'
      ((insertion X (column P k) a).obj (x,p)) ((insertM Q Y l d).obj (q,y))).hom =
    (Reverse.insertL X (middleComposite P Q) Y d).map
      (productMap ((insertion X (column (middleComposite P Q) d) a).map
        (productMap (𝟙 x) (balancing (row P a) (column Q d) u' p q).hom)) (𝟙 y)) := by
  change (mapFirst (G := Y) (outerAssociator X P Q)).map ((Reverse.unassociate (leftInner X P) Q Y).map
    (balancing (leftInner X P) (rightInner Q Y) u' ((insertion X (column P k) a).obj (x,p)) ((insertM Q Y l d).obj (q,y))).hom) = _
  rw [Reverse.unassociate_outer_balance]
  change (mapFirst (G := Y) (outerAssociator X P Q)).map ((Reverse.insertL (leftInner X P) Q Y d).map
    (productMap (balancing (leftInner X P) (column Q d) u' ((insertion X (column P k) a).obj (x,p)) q).hom (𝟙 y))) = _
  rw [First.on_native]
  change (Reverse.insertL X (middleComposite P Q) Y d).map (productMap ((associate X P (column Q d)).map
    (balancing (leftInner X P) (column Q d) u' ((insertion X (column P k) a).obj (x,p)) q).hom) (𝟙 y)) = _
  rw [associate_outer_balance]
  rfl

end ContextualComposition.RelativeTensor.Iterated
