module
public import ContextualComposition.RelativeTensorExposeMiddleOutput

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 112000

section
universe v u vY uY
variable {B : Type u} [Category.{v} B]
variable {Y Z : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v vY uY,max u v uY}} (t : Y ⟶ Z) (a : B)

private theorem norm (z : Y.obj ⟨op a⟩) :
    (pureLeftSection_evaluation a Y).hom.app z = (Y.mapId ⟨op a⟩).hom.toNatTrans.app z := by
  change (eqToHom (congrArg (· ⋙ LeftUnit.evaluation a Y) (pureLeftSection_row a Y))).app z ≫
    (Y.mapId ⟨op a⟩).hom.toNatTrans.app z = _
  rw [eqToHom_app]
  exact Category.id_comp _

/-- The section normalization by the inverse action unitor commutes with the actual output comparison of evaluation. -/
theorem pureLeftSection_evaluation_output (z : Y.obj ⟨op a⟩) :
    (pureLeftSection_evaluation a Z).inv.app ((Second.part t a).obj z) ≫
      (evaluateLeftChange.{v,u,vY,uY} t a).hom.app ((pureLeftSection a Y).obj z) =
    (Second.part t a).map ((pureLeftSection_evaluation a Y).inv.app z) := by
  let e := (pureLeftSection_evaluation a Z).app ((Second.part t a).obj z)
  let p := Second.port t (𝟙 a) z
  let f := (Second.part t a).mapIso ((pureLeftSection_evaluation a Y).app z)
  have h : (p ≪≫ e).hom = f.hom := by
    change p.hom ≫ (pureLeftSection_evaluation a Z).hom.app _ =
      (Second.part t a).map ((pureLeftSection_evaluation a Y).hom.app z)
    rw [norm.{v,u,vY,uY} a (Y := Z), norm.{v,u,vY,uY} a (Y := Y)]
    exact Second.port_unit t z
  have inverse := congrArg Iso.inv (Iso.ext h : p ≪≫ e = f)
  exact inverse
end

section
universe v u
variable {B : Type u} [Category.{max u v} B]
variable {P Q R : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})}
    (j : P ⟶ Q) (r : middleComposite Q R ⟶ R) (a : B)
    {d k : B} (g : d ⟶ k) (z : Tensor (row P a) (column R d))

/-- The final endpoint cell of a contraction after a change of first factor is the contraction cell at the updated pair. -/
theorem applyLeft_output :
    (((mapLeftModule j R ≫ r).naturality g.toLoc).hom.as.app ⟨op a⟩).toNatTrans.app z =
      ((r.naturality g.toLoc).hom.as.app ⟨op a⟩).toNatTrans.app ((mapFirst (G := column R d) (rowMap j a)).obj z) := by
  change 𝟙 _ ≫ ((r.app ⟨k⟩).app ⟨op a⟩).toFunctor.map (((tensorLeftSquare j R g.toLoc).hom.as.app ⟨op a⟩).toNatTrans.app z) ≫
    𝟙 _ ≫ ((r.naturality g.toLoc).hom.as.app ⟨op a⟩).toNatTrans.app ((mapFirst (G := column R d) (rowMap j a)).obj z) ≫ 𝟙 _ = _
  rw [tensorLeftSquare_app,Functor.map_id]
  simp only [Category.id_comp,Category.comp_id]
end

end ContextualComposition.RelativeTensor.Iterated
