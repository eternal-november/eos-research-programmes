module
public import ContextualComposition.RelativeTensorRightEvaluationOutput
public import ContextualComposition.RelativeTensorMiddleRow

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 550000
universe v u
variable {B : Type u} [Category.{max u v} B]
abbrev RightEvaluationModuleType (B : Type u) [Category.{max u v} B] := LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})

private theorem rowUnitCell (K : RightEvaluationModuleType.{v,u} B) (a : LocallyDiscrete Bᵒᵖ) (d : LocallyDiscrete B) (x : (K.obj d).obj a) :
    ((row K a.as.unop).mapId d).hom.toNatTrans.app x = ((K.mapId d).hom.as.app a).toNatTrans.app x := by
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

private theorem rowCompCell (K : RightEvaluationModuleType.{v,u} B) (a : LocallyDiscrete Bᵒᵖ) {d k l : LocallyDiscrete B} (f : d ⟶ k) (g : k ⟶ l) (x : (K.obj d).obj a) :
    ((row K a.as.unop).mapComp f g).hom.toNatTrans.app x = ((K.mapComp f g).hom.as.app a).toNatTrans.app x := by
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

variable (H : RightEvaluationModuleType.{v,u} B)

/-- The actual indexed right evaluation is strong on both endpoints of the original curried module. -/
def evaluateRightModule : middleComposite H (unitModule B) ⟶ H :=
  strongCurriedFromEndpointLaws (F := middleComposite H (unitModule B)) (G := H)
    (fun d => evaluateRightColumn H d.as) (fun f => rightEvaluationOutput H f)
    (by
      intro d a z
      have h := RightUnit.base_unit (row H a.as.unop) d.as z
      rw [← middleRow_unit H (unitModule B) a.as.unop d, rowUnitCell, rowUnitCell] at h
      exact h)
    (by
      intro d e k f g a z
      have h := RightUnit.base_comp (row H a.as.unop) f.as g.as z
      rw [← middleRow_comp H (unitModule B) a.as.unop f.as.toLoc g.as.toLoc, rowCompCell, rowCompCell] at h
      exact h)

theorem evaluateRightModule_component (a d : B) :
    (((evaluateRightModule H).app ⟨d⟩).app ⟨op a⟩).toFunctor = RightUnit.evaluation d (row H a) := rfl

end ContextualComposition.RelativeTensor.Iterated
