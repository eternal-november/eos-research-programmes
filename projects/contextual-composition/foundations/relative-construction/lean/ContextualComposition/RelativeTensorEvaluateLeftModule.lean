module
public import ContextualComposition.RelativeTensorEvaluationPorts
import all ContextualComposition.RelativeTensorOuterAssociator

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u vD uD vY uY
variable {B : Type u} [Category.{v} B] {D : Type uD} [Category.{vD} D]

section
variable {Y Z W : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v vY uY,max u v uY}}
variable {a b : B} (p : a ⟶ b) (y : Y.obj ⟨op b⟩)

private theorem identityCorrection {s : Y ⟶ Y} (h : s ⟶ 𝟙 Y) :
    (Second.port s p y).inv ≫ (h.as.app ⟨op a⟩).toNatTrans.app ((backward Y p).obj y) =
      (backward Y p).map ((h.as.app ⟨op b⟩).toNatTrans.app y) := by
  have e : Second.port (𝟙 Y) p y = Iso.refl _ := Iso.ext (Second.port_identity p y)
  rw [evaluationPort_modification, e, Iso.refl_inv]
  exact Category.comp_id _

private theorem compositionCorrection {r : Y ⟶ W} (s : Y ⟶ Z) (t : Z ⟶ W) (h : r ⟶ s ≫ t) :
    (Second.port r p y).inv ≫ (h.as.app ⟨op a⟩).toNatTrans.app ((backward Y p).obj y) =
    (backward W p).map ((h.as.app ⟨op b⟩).toNatTrans.app y) ≫
      (Second.port t p ((Second.part s b).obj y)).inv ≫ (Second.part t a).map (Second.port s p y).inv := by
  rw [evaluationPort_modification, evaluationPort_composite]
end

variable (H : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v vY uY,max u v uY}))

private theorem evaluation_structure {Y Z : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v vY uY,max u v uY}} {s t : Y ⟶ Z}
    (h : s ⟶ t) (a : B) (z : Tensor (row (unitModule B) a) Y) :
    (pureLeftEvaluation a Z).map ((Second.mapCell (F := row (unitModule B) a) h.as).app z) =
    (backward Z z.as.first.as).map ((h.as.app ⟨op z.as.mid⟩).toNatTrans.app z.as.second) := by
  rw [Second.cell_app]
  exact leftUnitor_native.{v,u,vY,uY} Z z.as.first.as ((h.as.app ⟨op z.as.mid⟩).toNatTrans.app z.as.second)

/-- Evaluate the represented input label as a strong map of curried modules, natural in both endpoints. -/
def evaluateLeftModule : middleComposite (unitModule B) H ⟶ H :=
  strongCurriedFromEndpointLaws (F := middleComposite (unitModule B) H) (G := H)
    (fun d => leftUnitor.{v,u,vY,uY} (H.obj d)) (fun f => evaluationOutput.{v,u,vY,uY} (H.map f))
    (by
      intro d a z
      change (Second.port (H.map (𝟙 d)) z.as.first.as z.as.second).inv ≫
        ((H.mapId d).hom.as.app a).toNatTrans.app ((backward (H.obj d) z.as.first.as).obj z.as.second) =
        (pureLeftEvaluation a.as.unop (H.obj d)).map (((middleComposite (unitModule B) H).mapId d).hom.as.app a |>.toNatTrans.app z)
      rw [middleId, evaluation_structure.{v,u,vY,uY}]
      exact identityCorrection.{v,u,vY,uY} z.as.first.as z.as.second (H.mapId d).hom)
    (by
      intro d e k f g a z
      change (Second.port (H.map (f ≫ g)) z.as.first.as z.as.second).inv ≫
          ((H.mapComp f g).hom.as.app a).toNatTrans.app ((backward (H.obj d) z.as.first.as).obj z.as.second) =
        (pureLeftEvaluation a.as.unop (H.obj k)).map ((((middleComposite (unitModule B) H).mapComp f g).hom.as.app a).toNatTrans.app z) ≫
          (Second.port (H.map g) z.as.first.as ((Second.part (H.map f) z.as.mid).obj z.as.second)).inv ≫
          (Second.part (H.map g) a.as.unop).map (Second.port (H.map f) z.as.first.as z.as.second).inv
      rw [middleComp, evaluation_structure.{v,u,vY,uY}]
      exact compositionCorrection.{v,u,vY,uY} z.as.first.as z.as.second (H.map f) (H.map g) (H.mapComp f g).hom)

theorem evaluateLeftModule_component (a : B) (d : D) :
    (((evaluateLeftModule.{v,u,vD,uD,vY,uY} H).app ⟨d⟩).app ⟨op a⟩).toFunctor =
      pureLeftEvaluation a (column H d) := rfl

end ContextualComposition.RelativeTensor.Iterated
