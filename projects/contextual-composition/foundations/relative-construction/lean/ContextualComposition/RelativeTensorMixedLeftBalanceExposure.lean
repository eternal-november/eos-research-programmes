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

private theorem associatorPort {k l : B} (v' : k ⟶ l) (z : (leftBrackets X P Q).obj ⟨k⟩) :
    (First.port (outerAssociator X P Q) v' z).hom = 𝟙 _ := by
  change (eqToHom (last_naturality X P (Q.map v'.toLoc)).symm).app z = _
  rw [eqToHom_app]
  rfl

/-- Exposing the middle pair sends a balance in the right member of the opposed pair to the outermost balance of the exposed bracketing. -/
theorem exposeMiddle_rightBalance {a k l : B} (v' : k ⟶ l) (w : Tensor X (column P a))
    (x : (row Q a).obj ⟨k⟩) (y : Y.obj ⟨op l⟩) :
    (exposeMiddle X P Q Y).functor.map ((insertR (leftInner X P) Q Y a).map
      (productMap (𝟙 w) (balancing (row Q a) Y v' x y).hom)) =
    (balancing (leftInner X (middleComposite P Q)) Y v'
      ((associate X P (column Q k)).obj ((insertion (leftInner X P) (column Q k) a).obj (w,x))) y).hom := by
  change (mapFirst (G := Y) (outerAssociator X P Q)).map ((Reverse.unassociate (leftInner X P) Q Y).map
    ((insertR (leftInner X P) Q Y a).map (productMap (𝟙 w) (balancing (row Q a) Y v' x y).hom))) = _
  rw [unassociate_native,reverse_only_inner,Reverse.inner_balance,First.on_balance,associatorPort]
  change _ ≫ (Reverse.insertL X (middleComposite P Q) Y l).map (𝟙 _) = _
  rw [Functor.map_id,Category.comp_id]
  rfl

section Change
variable {U V : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vP,uP})} (s : U ⟶ V)

theorem crossingPayload_inversePort {k l : B} (v' : k ⟶ l) (z : Tensor X (column U k)) :
    (First.port (crossingPayload X s) v' z).hom =
      (insertion X (column V l) z.as.mid).map
        (productMap (𝟙 z.as.first) (((s.naturality v'.toLoc).inv.as.app ⟨op z.as.mid⟩).toNatTrans.app z.as.second)) := by
  change ((Second.compositeIso X (s.app ⟨k⟩) (V.map v'.toLoc)).inv.toNatTrans.app z ≫
    (Second.mapCell (F := X) (s.naturality v'.toLoc).inv.as).app z) ≫
    (Second.compositeIso X (U.map v'.toLoc) (s.app ⟨l⟩)).hom.toNatTrans.app z = _
  rw [Second.composite_inv_app,Second.composite_hom_app,Category.id_comp]
  exact Category.comp_id _

/-- The supplied strong map contributes its inverse naturality component after the target balance. No inverse of the map itself is used. -/
theorem crossingPayload_outerBalance {k l : B} (v' : k ⟶ l) (z : Tensor X (column U k)) (y : Y.obj ⟨op l⟩) :
    (mapFirst (G := Y) (crossingPayload X s)).map (balancing (leftInner X U) Y v' z y).hom =
      (balancing (leftInner X V) Y v' ((mapSecond (F := X) (s.app ⟨k⟩)).obj z) y).hom ≫
      (Reverse.insertL X V Y l).map (productMap ((insertion X (column V l) z.as.mid).map
        (productMap (𝟙 z.as.first) (((s.naturality v'.toLoc).inv.as.app ⟨op z.as.mid⟩).toNatTrans.app z.as.second))) (𝟙 y)) := by
  rw [First.on_balance,crossingPayload_inversePort]
  rfl
end Change
end ContextualComposition.RelativeTensor.Iterated
