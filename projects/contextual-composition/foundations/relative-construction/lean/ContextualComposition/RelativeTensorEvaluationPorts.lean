module
public import ContextualComposition.RelativeTensorLeftEvaluationChange
public import ContextualComposition.RelativeTensorMapLeftModule
import all ContextualComposition.RelativeTensorOuterAssociator

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u vD uD vY uY
variable {B : Type u} [Category.{v} B]

section Change
variable {Y Z W : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY}}
variable {a b : B} (p : a ⟶ b) (y : Y.obj ⟨op b⟩)

theorem evaluationPort_modification {s t : Y ⟶ Z} (h : s ⟶ t) :
    (Second.port s p y).inv ≫ (h.as.app ⟨op a⟩).toNatTrans.app ((backward Y p).obj y) =
    (backward Z p).map ((h.as.app ⟨op b⟩).toNatTrans.app y) ≫ (Second.port t p y).inv := by
  apply (cancel_epi (Second.port s p y).hom).mp
  apply (cancel_mono (Second.port t p y).hom).mp
  rw [Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (h.as.naturality p.op.toLoc)) y

theorem evaluationPort_composite (s : Y ⟶ Z) (t : Z ⟶ W) :
    (Second.port (s ≫ t) p y).inv = (Second.port t p ((Second.part s b).obj y)).inv ≫
      (Second.part t a).map (Second.port s p y).inv := by
  have h : Second.port (s ≫ t) p y =
      (Second.part t a).mapIso (Second.port s p y) ≪≫ Second.port t p ((Second.part s b).obj y) :=
    Iso.ext (Second.port_composite s t p y)
  exact congrArg Iso.inv h

theorem evaluationPort_joint (s : Y ⟶ Z) {c : B} (f : b ⟶ c) (z : Y.obj ⟨op c⟩) :
    (Second.port s (p ≫ f) z).inv ≫
      (Second.part s a).map ((Y.mapComp f.op.toLoc p.op.toLoc).hom.toNatTrans.app z) ≫
      (Second.port s p ((backward Y f).obj z)).hom =
    (Z.mapComp f.op.toLoc p.op.toLoc).hom.toNatTrans.app ((Second.part s c).obj z) ≫
      (backward Z p).map (Second.port s f z).inv := by
  apply (cancel_epi (Second.port s (p ≫ f) z).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, Second.port_comp]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
  erw [Category.comp_id]
end Change

section Column
variable {Y Z : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v vY uY,max u v uY}} (s : Y ⟶ Z)

set_option maxHeartbeats 550000 in
/-- Output naturality for the actual indexed unitor, as an invertible modification across all input arrows. -/
def evaluationOutput :
    lastMap (unitModule B) s ≫ leftUnitor.{v,u,vY,uY} Z ≅ leftUnitor.{v,u,vY,uY} Y ≫ s :=
  Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk (evaluateLeftChange.{v,u,vY,uY} s a.as.unop)) (by
    intro a b f
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext z
    obtain ⟨⟨i,⟨p⟩,y⟩⟩ := z
    let u := f.as.unop
    let z := (insertM (unitModule B) Y a.as.unop i).obj (Discrete.mk p,y)
    let z' := (insertM (unitModule B) Z a.as.unop i).obj (Discrete.mk p,(Second.part s i).obj y)
    change (Second.port s (u ≫ p) y).inv ≫
        (𝟙 _ ≫ (Second.part s b.as.unop).map (Second.port (leftUnitor.{v,u,vY,uY} Y) u z).hom ≫ 𝟙 _ ≫
        (Second.port s u ((backward Y p).obj y)).hom ≫ 𝟙 _) =
      (𝟙 _ ≫ (pureLeftEvaluation b.as.unop Z).map (Second.port (lastMap (unitModule B) s) u z).hom ≫ 𝟙 _ ≫
        (Second.port (leftUnitor.{v,u,vY,uY} Z) u z').hom ≫ 𝟙 _) ≫ (backward Z u).map (Second.port s p y).inv
    have h : (Second.port (lastMap (unitModule B) s) u z).hom = 𝟙 _ :=
      Parametric.interchange_app (Middle.change (unitModule B) u.op.toLoc) s z
    rw [h,Functor.map_id]
    dsimp only [z,z']
    simp only [Category.id_comp,Category.comp_id]
    erw [leftUnitor_port.{v,u,vY,uY} Y u p y, leftUnitor_port.{v,u,vY,uY} Z u p ((Second.part s i).obj y)]
    exact evaluationPort_joint u s p y)
end Column
end ContextualComposition.RelativeTensor.Iterated
