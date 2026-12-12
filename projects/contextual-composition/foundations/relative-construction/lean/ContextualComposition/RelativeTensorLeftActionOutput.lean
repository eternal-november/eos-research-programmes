module
public import ContextualComposition.RelativeTensorLeftSectionEvaluationOutput

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 55000

/-- Reuse elaborated terms without repeating the conversion of the tensor endpoints. The kernel checks the application. -/
local elab "useOutput " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

open OuterRow (pack)

section
universe v u
variable {B : Type u} [Category.{max u v} B]
variable {P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})}


/-- The output square of an action on the first factor evaluated at the pure identity. The chosen J gives the native unit functor on the diagonal. -/
def LeftActionSectionCell (A : middleComposite (unitModule B) P ⟶ P) (μ : middleComposite P P ⟶ P)
    (a : B) {d k : B} (g : d ⟶ k) (z : (column P d).obj ⟨op a⟩)
    (J : Discrete (a ⟶ a) ⥤ (column P a).obj ⟨op a⟩) : Prop :=
  pack (((A.naturality g.toLoc).hom.as.app ⟨op a⟩).toNatTrans.app ((pureLeftSection a (column P d)).obj z)) =
    pack (((μ.naturality g.toLoc).hom.as.app ⟨op a⟩).toNatTrans.app
      ((insertion (row P a) (column P d) a).obj (J.obj (Discrete.mk (𝟙 a)), z)))

theorem applyLeft_sectionCell (j : unitModule B ⟶ P) (μ : middleComposite P P ⟶ P) (a : B)
    {d k : B} (g : d ⟶ k) (z : (column P d).obj ⟨op a⟩)
    (J : Discrete (a ⟶ a) ⥤ (column P a).obj ⟨op a⟩)
    (h : HEq (((j.app ⟨a⟩).app ⟨op a⟩).toFunctor) J) :
    LeftActionSectionCell.{v,u} (P := P) (mapLeftModule j P ≫ μ) μ a g z J := by
  have e : (((j.app ⟨a⟩).app ⟨op a⟩).toFunctor) = J := eq_of_heq h
  subst J
  have q := applyLeft_output.{v,u} j μ a g ((pureLeftSection a (column P d)).obj z)
  have hq := congrArg (pack (E := (column P k).obj ⟨op a⟩)) q
  useOutput hq
end

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a i d k : B} (g : d ⟶ k)
local notation "H" => middleComposite M N

/-- The actual mixed left action has the original strong multiplication cell at the inserted identity pair. -/
theorem mixedLeftAction_outputCell (z : Tensor (row M a) (column N d)) :
    LeftActionSectionCell.{v,u} (P := H) (mixedLeftAction.{v,u} M N jM jN s m n)
      (mixedMultiplication.{max u v,u,max u v,max u v,max u v,max u v} M N s m n) a g z (mixedUnitAt M N jM jN a a) := by
  let J := mixedUnit.{v,u} M N jM jN
  let μ := mixedMultiplication.{max u v,u,max u v,max u v,max u v,max u v} M N s m n
  let J₀ := mixedUnitAt M N jM jN a a
  have h := mixedUnit_app.{v,u} M N jM jN a a
  have step := @applyLeft_sectionCell.{v,u} B _ H
  useOutput step J μ a d k g z J₀ h

end ContextualComposition.RelativeTensor.Iterated
