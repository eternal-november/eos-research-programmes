module
public import ContextualComposition.RelativeTensorRightEvaluationChange
public import ContextualComposition.RelativeTensorMixedPureRightAction

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 400000
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (H : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))

private theorem normalId {K : Type*} [Category* K] {P Q : LocallyDiscrete K ⥤ᵖ Cat} (t : P ⟶ Q) (a : LocallyDiscrete K) (x : P.obj a) :
    (t.naturality (𝟙 a)).hom.toNatTrans.app x ≫ (Q.mapId a).hom.toNatTrans.app ((t.app a).toFunctor.obj x) =
      (t.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app x) := by
  have h := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (t.naturality_id a)) x
  change (t.naturality (𝟙 a)).hom.toNatTrans.app x ≫ (Q.mapId a).hom.toNatTrans.app ((t.app a).toFunctor.obj x) = (t.app a).toFunctor.map ((P.mapId a).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

private theorem normalComp {K : Type*} [Category* K] {P Q : LocallyDiscrete K ⥤ᵖ Cat} (t : P ⟶ Q)
    {a b c : LocallyDiscrete K} (f : a ⟶ b) (g : b ⟶ c) (x : P.obj a) :
    (t.naturality (f ≫ g)).hom.toNatTrans.app x ≫ (Q.mapComp f g).hom.toNatTrans.app ((t.app a).toFunctor.obj x) =
      (t.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app x) ≫ (t.naturality g).hom.toNatTrans.app ((P.map f).toFunctor.obj x) ≫
      (Q.map g).toFunctor.map ((t.naturality f).hom.toNatTrans.app x) := by
  have h := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (t.naturality_comp f g)) x
  change (t.naturality (f ≫ g)).hom.toNatTrans.app x ≫ (Q.mapComp f g).hom.toNatTrans.app ((t.app a).toFunctor.obj x) = (t.app c).toFunctor.map ((P.mapComp f g).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ (t.naturality g).hom.toNatTrans.app ((P.map f).toFunctor.obj x) ≫ 𝟙 _ ≫ (Q.map g).toFunctor.map ((t.naturality f).hom.toNatTrans.app x) ≫ 𝟙 _ at h
  simpa only [Category.id_comp,Category.comp_id] using h

/-- At fixed output, right evaluation is a strong transformation on the actual input
column. Its input port is the original mixed naturality of the labelled H transition. -/
def evaluateRightColumn (d : B) : (middleComposite H (unitModule B)).obj ⟨d⟩ ⟶ H.obj ⟨d⟩ :=
  strongCatFromEndpointLaws (F := (middleComposite H (unitModule B)).obj ⟨d⟩) (G := H.obj ⟨d⟩)
    (fun a => RightUnit.evaluation d (row H a.as.unop))
    (fun f => evaluateRightChange (Middle.change H f) d)
    (by
      intro a z
      obtain ⟨⟨i,x,⟨p⟩⟩⟩ := z
      let z := (insertion (row H a.as.unop) (RightUnit.represented d) i).obj (x,Discrete.mk p)
      change _ = (RightUnit.evaluation d (row H a.as.unop)).map (((rightInner H (RightUnit.represented d)).mapId a).hom.toNatTrans.app z)
      have eq := right_unit H (RightUnit.represented d) i x (Discrete.mk p)
      rw [eq, RightUnit.eval_native]
      simp only [eqToHom_refl,Category.comp_id]
      exact normalId (H.map p.toLoc) a x)
    (by
      intro a b c f g z
      obtain ⟨⟨i,x,⟨p⟩⟩⟩ := z
      let z := (insertion (row H a.as.unop) (RightUnit.represented d) i).obj (x,Discrete.mk p)
      change _ = (RightUnit.evaluation d (row H c.as.unop)).map (((rightInner H (RightUnit.represented d)).mapComp f g).hom.toNatTrans.app z) ≫ _ ≫ _
      have eq := right_comp H (RightUnit.represented d) g.as.unop f.as.unop i x (Discrete.mk p)
      erw [eq, RightUnit.eval_native]
      simp only [eqToHom_refl,Category.comp_id]
      exact normalComp (H.map p.toLoc) f g x)

theorem evaluateRightColumn_app (a d : B) : ((evaluateRightColumn H d).app ⟨op a⟩).toFunctor =
    RightUnit.evaluation d (row H a) := rfl

theorem evaluateRightColumn_port (d : B) {a b : LocallyDiscrete Bᵒᵖ} (f : a ⟶ b) (z : Tensor (row H a.as.unop) (RightUnit.represented d)) :
    ((evaluateRightColumn H d).naturality f).hom.toNatTrans.app z = ((H.map z.as.second.as.toLoc).naturality f).hom.toNatTrans.app z.as.first := rfl

end ContextualComposition.RelativeTensor.Iterated
