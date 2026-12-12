module
public import ContextualComposition.RelativeTensorMapLeftModule
public import ContextualComposition.RelativeTensorMixedPureLeft
public import ContextualComposition.RelativeTensorMixedStrongMultiplication

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
/-- Reuse a fully elaborated proof without re-elaborating its dependent endpoints. The kernel checks the complete term. -/
local elab "useComponent " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
local notation "H" => middleComposite M N

/-- Apply the mixed unit to the first factor and multiply, as a strong map in both outer endpoints. -/
noncomputable def mixedLeftAction : middleComposite (unitModule B) H ⟶ H :=
  mapLeftModule (mixedUnit.{v,u} M N jM jN) H ≫
    mixedMultiplication.{max u v,u,max u v,max u v,max u v,max u v} M N s m n

/-- The component of the global strong action is the original action on arbitrary pure labels. -/
theorem mixedLeftAction_component (a d : B) :
    (((mixedLeftAction.{v,u} M N jM jN s m n).app ⟨d⟩).app ⟨op a⟩).toFunctor =
      mixedPureLeftAction.{v,u} M N jM jN s m n a d := by
  let J := mapFirst (G := column H d) (rowMap (mixedUnit.{v,u} M N jM jN) a)
  have h := mixedMultiplication_app.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d
  have c := congrArg (J ⋙ ·) h
  useComponent c

variable {a d : B}
variable (contact : ∀ i, leftContactDomain.{v,u} M N jN s a i ≅ leftContactCodomain.{v,u} M N jN a i)
variable (leftM : ∀ i, leftNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
variable (leftN : ∀ i, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)
variable (laws : LeftAbsorptionLaws.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN)

/-- At each fibre the original strong action compares with the actual indexed left unitor. -/
noncomputable def mixedLeftActionIso :
    (((mixedLeftAction.{v,u} M N jM jN s m n).app ⟨d⟩).app ⟨op a⟩).toFunctor ≅
      Second.part (leftUnitor.{max u v,u,max u v,max u v} (column H d)) a :=
  eqToIso (mixedLeftAction_component.{v,u} M N jM jN s m n a d) ≪≫
    mixedPureLeftIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws

end ContextualComposition.RelativeTensor.Iterated
