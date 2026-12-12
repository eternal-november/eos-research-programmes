module
public import ContextualComposition.RelativeTensorRightEvaluationColumn
import all ContextualComposition.RelativeTensorOuterAssociator

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 550000
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (H : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))

private theorem rowCompApp (a : LocallyDiscrete Bᵒᵖ) {i d k : LocallyDiscrete B} (p : i ⟶ d) (f : d ⟶ k)
    (x : (H.obj i).obj a) :
    ((row H a.as.unop).mapComp p f).hom.toNatTrans.app x =
      ((H.mapComp p f).hom.as.app a).toNatTrans.app x := by
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

/-- Output naturality of the actual column evaluation, including the mixed square
at each arbitrary input arrow. -/
def rightEvaluationOutput {d k : LocallyDiscrete B} (f : d ⟶ k) :
    (middleComposite H (unitModule B)).map f ≫ evaluateRightColumn H k.as ≅ evaluateRightColumn H d.as ≫ H.map f :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk (RightUnit.indexedBase (row H a.as.unop) f.as)) (by
    intro a b g
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext z
    obtain ⟨⟨i,x,⟨p⟩⟩⟩ := z
    let z := (insertion (row H a.as.unop) (RightUnit.represented d.as) i).obj (x,Discrete.mk p)
    have it : (((middleComposite H (unitModule B)).map f).naturality g).hom.toNatTrans.app z = 𝟙 _ :=
      Parametric.interchange_app (Middle.change H g) ((unitModule B).map f) z
    change (RightUnit.indexedBase (row H b.as.unop) f.as).hom.app _ ≫
      (𝟙 _ ≫ ((H.map f).app b).toFunctor.map (((evaluateRightColumn H d.as).naturality g).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
        ((H.map f).naturality g).hom.toNatTrans.app _ ≫ 𝟙 _) =
      (𝟙 _ ≫ (RightUnit.evaluation k.as (row H b.as.unop)).map ((((middleComposite H (unitModule B)).map f).naturality g).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
        ((evaluateRightColumn H k.as).naturality g).hom.toNatTrans.app _ ≫ 𝟙 _) ≫
      ((H.obj k).map g).toFunctor.map ((RightUnit.indexedBase (row H a.as.unop) f.as).hom.app z)
    rw [it,Functor.map_id]
    simp only [Category.id_comp,Category.comp_id,evaluateRightColumn_port,RightUnit.indexedBase_app]
    have h := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans ((H.mapComp p.toLoc f).hom.as.naturality g)) x
    change _ ≫ (𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _) = _ at h
    simp only [Category.id_comp,Category.comp_id,Cat.Hom₂.comp_app,Cat.whiskerLeft_app,Cat.whiskerRight_app] at h
    erw [← rowCompApp H b p.toLoc f (((H.obj ⟨i⟩).map g).toFunctor.obj x),
      ← rowCompApp H a p.toLoc f x] at h
    exact h)

theorem rightEvaluationOutput_app {d k : LocallyDiscrete B} (f : d ⟶ k) (a : LocallyDiscrete Bᵒᵖ)
    (z : Tensor (row H a.as.unop) (RightUnit.represented d.as)) :
    ((rightEvaluationOutput H f).hom.as.app a).toNatTrans.app z =
      ((H.mapComp z.as.second.as.toLoc f).hom.as.app a).toNatTrans.app z.as.first := by
  change (RightUnit.indexedBase (row H a.as.unop) f.as).hom.app z = _
  rw [RightUnit.indexedBase_app]
  exact rowCompApp H a z.as.second.as.toLoc f z.as.first

end ContextualComposition.RelativeTensor.Iterated
