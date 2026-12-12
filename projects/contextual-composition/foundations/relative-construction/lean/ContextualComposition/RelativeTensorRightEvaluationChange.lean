module
public import ContextualComposition.RelativeTensorIndexedRightUnitor
public import ContextualComposition.RelativeTensorMixedBundlingInterfaces

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u vX uX
variable {B : Type u} [Category.{v} B]
variable {X Y : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX}} (s : X ⟶ Y) (d : B)

/-- Moving right evaluation across a change of covariant factor acts by that strong
transformation's inverse naturality component at the actual pure output label. -/
def evaluateRightChange :
    mapFirst (G := RightUnit.represented d) s ⋙ RightUnit.evaluation d Y ≅
      RightUnit.evaluation d X ⋙ First.part s d :=
  isoOfGenerators (fun z => First.port s z.as.second.as z.as.first)
    (by
      intro i x x' p q g k
      obtain ⟨p⟩ := p
      obtain ⟨q⟩ := q
      obtain rfl : p = q := Discrete.eq_of_hom k
      obtain rfl : k = 𝟙 (Discrete.mk p) := Discrete.hom_eq
      rw [Functor.comp_map,Functor.comp_map,First.on_native,RightUnit.eval_native,RightUnit.eval_native]
      simp only [eqToHom_refl, Category.comp_id]
      exact (s.naturality p.toLoc).inv.toNatTrans.naturality g)
    (by
      intro i j f x p
      obtain ⟨p⟩ := p
      rw [Functor.comp_map,Functor.comp_map,First.on_balance,Functor.map_comp,RightUnit.eval_native,RightUnit.eval_balance,RightUnit.eval_balance]
      simp only [eqToHom_refl, Category.comp_id]
      let a := (Cat.Hom.toNatIso (Y.mapComp f.toLoc p.toLoc)).app ((First.part s i).obj x)
      let b := (Cat.Hom.toNatIso (X.mapComp f.toLoc p.toLoc)).app x
      let z := First.port s (f ≫ p) x
      let r := (forward Y p).mapIso (First.port s f x)
      let q := First.port s p ((forward X f).obj x)
      change (a.hom ≫ r.hom) ≫ q.hom = z.hom ≫ (First.part s d).map b.hom
      have h := First.port_comp s f p x
      change a.inv ≫ z.hom = r.hom ≫ q.hom ≫ ((First.part s d).mapIso b).inv at h
      apply (cancel_mono ((First.part s d).mapIso b).inv).mp
      rw [Category.assoc,Category.assoc,Category.assoc,← h,Iso.hom_inv_id_assoc]
      simp)

theorem evaluateRightChange_app (z : Tensor X (RightUnit.represented d)) :
    (evaluateRightChange s d).hom.app z = (First.port s z.as.second.as z.as.first).hom := rfl

end ContextualComposition.RelativeTensor.Iterated
