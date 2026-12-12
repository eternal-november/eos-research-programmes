module
public import ContextualComposition.RelativeTensorFirstModuleSquare
public import ContextualComposition.RelativeTensorMixedBundlingInterfaces
import all ContextualComposition.RelativeTensorOuterAssociator

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 300000
universe vB uB vC uC vD uD vP uP vN uN
variable {B : Type uB} {C : Type uC} {D : Type uD}
variable [Category.{vB} B] [Category.{vC} C] [Category.{vD} D]
variable {P Q : LocallyDiscrete C ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vP,uP})} (s : P ⟶ Q)
variable (N : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vN,uN}))

private theorem mapFirst_cell {A A' : LocallyDiscrete C ⥤ᵖ Cat.{vP,uP}}
    {G G' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vN,uN}} (r : A ⟶ A') {f g : G ⟶ G'} (η : f ⟶ g) (z : Tensor A G) :
    (mapFirst (G := G') r).map ((Second.mapCell (F := A) η.as).app z) =
      (Second.mapCell (F := A') η.as).app ((mapFirst (G := G) r).obj z) := by
  rw [Second.cell_app,First.on_native,Functor.map_id]
  rfl

/-- Whisker a strong map of weak curried modules by a fixed module on the right. -/
def mapLeftModule : middleComposite P N ⟶ middleComposite Q N :=
  strongCurriedFromEndpointLaws (F := middleComposite P N) (G := middleComposite Q N)
    (tensorLeftColumn s N) (fun f => tensorLeftSquare s N f)
    (by
      intro d a z
      change ((tensorLeftSquare s N (𝟙 d)).hom.as.app a).toNatTrans.app z ≫
        (((middleComposite Q N).mapId d).hom.as.app a).toNatTrans.app ((mapFirst (G := N.obj d) (rowMap s a.as.unop)).obj z) = _
      rw [tensorLeftSquare_app, Category.id_comp, middleId, middleId]
      exact (mapFirst_cell (rowMap s a.as.unop) (N.mapId d).hom z).symm)
    (by
      intro d e k f g a z
      change ((tensorLeftSquare s N (f ≫ g)).hom.as.app a).toNatTrans.app z ≫
          (((middleComposite Q N).mapComp f g).hom.as.app a).toNatTrans.app ((mapFirst (G := N.obj d) (rowMap s a.as.unop)).obj z) =
        (mapFirst (G := N.obj k) (rowMap s a.as.unop)).map ((((middleComposite P N).mapComp f g).hom.as.app a).toNatTrans.app z) ≫
          ((tensorLeftSquare s N g).hom.as.app a).toNatTrans.app _ ≫
          ((mapSecond (F := row Q a.as.unop) (N.map g))).map (((tensorLeftSquare s N f).hom.as.app a).toNatTrans.app z)
      simp only [tensorLeftSquare_app, Category.id_comp]
      rw [middleComp, middleComp]
      exact (mapFirst_cell (rowMap s a.as.unop) (N.mapComp f g).hom z).symm)

theorem mapLeftModule_component (a : B) (d : D) :
    (((mapLeftModule s N).app ⟨d⟩).app ⟨op a⟩).toFunctor = mapFirst (G := column N d) (rowMap s a) := rfl

end ContextualComposition.RelativeTensor.Iterated
