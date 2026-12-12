module
public import ContextualComposition.RelativeTensorFourBalanceB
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

/-- The balance at the first junction, with its last payload held fixed. -/
abbrev framedInnerBalance {i j d : B} (f : i ⟶ j) (x : X.obj ⟨i⟩) (z : (column P d).obj ⟨op j⟩) (y : Y.obj ⟨op d⟩) :=
  (Reverse.keep X P Y y).map (balancing X (column P d) f x z).hom

/-- Exposing opposed pairs carries a balance in the left native pair to the first-junction balance of the exposed presentation. -/
theorem exposeMiddle_leftBalance {a b c d : B} (f : a ⟶ b) (x : X.obj ⟨a⟩)
    (p : (column P c).obj ⟨op b⟩) (q : (column Q d).obj ⟨op c⟩) (y : Y.obj ⟨op d⟩) :
    (exposeMiddle X P Q Y).functor.map ((insertR (leftInner X P) Q Y c).map
      (productMap (balancing X (column P c) f x p).hom (𝟙 ((insertM Q Y c d).obj (q,y))))) =
      framedInnerBalance X (middleComposite P Q) Y f x ((insertM P (column Q d) b c).obj (p,q)) y := by
  let h := (balancing X (column P c) f x p).hom
  change (mapFirst (G := Y) (outerAssociator X P Q)).map ((Reverse.unassociate (leftInner X P) Q Y).map
    ((insertR (leftInner X P) Q Y c).map (productMap h (𝟙 ((insertM Q Y c d).obj (q,y)))))) = _
  rw [unassociate_native,Reverse.outer_leaf]
  change (mapFirst (G := Y) (outerAssociator X P Q)).map ((Reverse.insertL (leftInner X P) Q Y d).map
    (productMap ((insertion (leftInner X P) (column Q d) c).map (productMap h (𝟙 q))) (𝟙 y))) = _
  rw [First.on_native]
  change (Reverse.insertL X (middleComposite P Q) Y d).map (productMap
    ((associate X P (column Q d)).map ((Reverse.insertL X P (column Q d) c).map (productMap h (𝟙 q)))) (𝟙 y)) = _
  rw [associate_inner_slide X P (column Q d) f x p q]
  rfl

section Crossing
variable {U V : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vP,uP})} (s : U ⟶ V)

/-- The correction before the crossed inner balance is the forward component of strong naturality in the input endpoint. -/
abbrev crossedInnerBalance {a b d : B} (f : a ⟶ b) (x : X.obj ⟨a⟩) (z : (column U d).obj ⟨op b⟩) (y : Y.obj ⟨op d⟩) :=
  (Reverse.keep X V Y y).map
    ((insertion X (column V d) a).map (productMap (𝟙 x) (Second.port (s.app ⟨d⟩) f z).hom) ≫
      (balancing X (column V d) f x ((Second.part (s.app ⟨d⟩) b).obj z)).hom)

theorem crossingPayload_innerBalance {a b d : B} (f : a ⟶ b) (x : X.obj ⟨a⟩) (z : (column U d).obj ⟨op b⟩) (y : Y.obj ⟨op d⟩) :
    (mapFirst (G := Y) (crossingPayload X s)).map (framedInnerBalance X U Y f x z y) =
      crossedInnerBalance X Y s f x z y := by
  change (mapFirst (G := Y) (crossingPayload X s)).map ((Reverse.insertL X U Y d).map
    (productMap (balancing X (column U d) f x z).hom (𝟙 y))) = _
  rw [First.on_native]
  exact congrArg (fun h => (Reverse.insertL X V Y d).map (productMap h (𝟙 y))) (Second.on_balance (F := X) (s.app ⟨d⟩) f x z)

end Crossing
end ContextualComposition.RelativeTensor.Iterated
