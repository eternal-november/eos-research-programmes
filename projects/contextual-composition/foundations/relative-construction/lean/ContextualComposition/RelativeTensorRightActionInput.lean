module
public import ContextualComposition.RelativeTensorRightModification

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 90000

/-- Reuse elaborated terms without repeating the conversion of the tensor endpoints. The kernel checks the application. -/
local elab "useInput " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

section
universe v u vX uX
variable {B : Type u} [Category.{v} B] {X Y : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX}}

/-- The section normalization commutes with a change of covariant action, using the original weak unit. -/
theorem rightSectionEvaluation_input (t : X ⟶ Y) (d : B) (x : X.obj ⟨d⟩) :
    (RightUnit.sectionEvaluation d Y).inv.app ((First.part t d).obj x) ≫
        (evaluateRightChange t d).hom.app ((RightUnit.sectionFunctor d X).obj x) =
      (First.part t d).map ((RightUnit.sectionEvaluation d X).inv.app x) :=
  First.port_unit t x
end

section
universe v u
variable {B : Type u} [Category.{max u v} B]
variable {P Q R : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})}
    (j : P ⟶ Q) (r : middleComposite R Q ⟶ R)
    {a b : B} (f : a ⟶ b) (d : B) (z : Tensor (row R b) (column P d))

private theorem applyRight_input :
    (((middleMapSecond R j ≫ r).app ⟨d⟩).naturality f.op.toLoc).hom.toNatTrans.app z =
      ((r.app ⟨d⟩).naturality f.op.toLoc).hom.toNatTrans.app ((mapSecond (F := row R b) (j.app ⟨d⟩)).obj z) := by
  change 𝟙 _ ≫ ((r.app ⟨d⟩).app ⟨op a⟩).toFunctor.map
    ((Parametric.interchange (Middle.change R f.op.toLoc) (j.app ⟨d⟩)).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
    ((r.app ⟨d⟩).naturality f.op.toLoc).hom.toNatTrans.app ((mapSecond (F := row R b) (j.app ⟨d⟩)).obj z) ≫ 𝟙 _ = _
  rw [Parametric.interchange_app, Functor.map_id]
  simp only [Category.id_comp, Category.comp_id]
end

section
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (R : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (j : unitModule B ⟶ R) (r : middleComposite R R ⟶ R) {a b : B} (f : a ⟶ b) (d : B)
variable (J : Discrete (d ⟶ d) ⥤ (column R d).obj ⟨op d⟩)
variable (hj : HEq (((j.app ⟨d⟩).app ⟨op d⟩).toFunctor) J)

/-- Compare the input port of an action at a pure right identity with the port of multiplication at its chosen unit value. -/
def RightActionSectionCell (A : middleComposite R (unitModule B) ⟶ R) (z : (row R b).obj ⟨d⟩) : Prop :=
  OuterRow.pack (((A.app ⟨d⟩).naturality f.op.toLoc).hom.toNatTrans.app ((RightUnit.sectionFunctor d (row R b)).obj z)) =
    OuterRow.pack (((r.app ⟨d⟩).naturality f.op.toLoc).hom.toNatTrans.app
      ((insertion (row R b) (column R d) d).obj (z, J.obj (Discrete.mk (𝟙 d)))))

include hj in
/-- For a strong unit and multiplication, the first endpoint change on a right identity label acts by the multiplication's input cell. -/
theorem applyRightSection_input (z : (row R b).obj ⟨d⟩) :
    RightActionSectionCell.{v,u} R r f d J (middleMapSecond R j ≫ r) z := by
  have h : (((j.app ⟨d⟩).app ⟨op d⟩).toFunctor) = J := eq_of_heq hj
  subst J
  have step := applyRight_input.{v,u} (P := unitModule B) (Q := R) (R := R) j r f d ((RightUnit.sectionFunctor d (row R b)).obj z)
  have hs := congrArg (OuterRow.pack (E := (column R d).obj ⟨op a⟩)) step
  useInput hs
end

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a b k d : B} (f : a ⟶ b)
local notation "H" => middleComposite M N

open OuterRow (pack)

/-- At an identity label the input action of the actual mixed right strong transformation gives precisely the original multiplication cell. -/
theorem mixedPureRightStrong_inputCell (z : Tensor (row M b) (column N d)) :
    RightActionSectionCell.{v,u} H (mixedMultiplication.{max u v,u,max u v,max u v,max u v,max u v} M N s m n) f d
      (mixedUnitAt M N jM jN d d) (mixedPureRightStrong.{v,u} M N jM jN s m n) z := by
  let J := mixedUnit.{v,u} M N jM jN
  let μ := mixedMultiplication.{max u v,u,max u v,max u v,max u v,max u v} M N s m n
  let j := mixedUnitAt M N jM jN d d
  have h := mixedUnit_app.{v,u} M N jM jN d d
  have step := @applyRightSection_input.{v,u} B _ H
  useInput step J μ a b f d j h z

end ContextualComposition.RelativeTensor.Iterated
