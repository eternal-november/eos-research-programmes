module
public import ContextualComposition.RelativeTensorExposeMiddleOutput
public import ContextualComposition.RelativeTensorRightInputRoute
import all ContextualComposition.RelativeTensorRightInputRoute
import all ContextualComposition.RelativeTensorMixedEndpointCompatibility
import all ContextualComposition.RelativeTensorMixedLeftUnitExposure

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 36000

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

section
universe v u vM uM vN uN vX uX vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vN,uN}))
variable {Y Y' : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY}} (t : Y ⟶ Y')

private theorem exposeOutput_transport : ∃ q : _, exposeMiddleOutput X M N t = eqToIso q :=
  isoIsTransport _ (fun _ => rfl) (exposeMiddleOutput_app X M N t)
end
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a i d k : B} (g : d ⟶ k)
local notation "H" => middleComposite M N


/-- After exposing the crossing, output reindexing acts by the actual inverse mate and contraction square. -/
noncomputable def leftOutputTail (a : B) :
    mapSecond (F := leftInner (row M a) H) (N.map g.toLoc) ⋙ mixedLeftContractionTail.{v,u} M N m n a k ≅
      mixedLeftContractionTail.{v,u} M N m n a d ⋙ mapSecond (F := row M a) (N.map g.toLoc) :=
  pasteInputSquare (reverseInputSquare (exposeMiddle (row M a) M N (column N d))
    (exposeMiddle (row M a) M N (column N k)) (exposeMiddleOutput (row M a) M N (N.map g.toLoc)))
    (mixedContractionOutput.{max u v,u,max u v,max u v,max u v,max u v} M N m n a g)

/-- The output cell at the actual identity insertion has the same typed arrow as the decoding and contraction square at its crossed contact. -/
theorem mixedLeftIdentity_outputRoute (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩) :
    SameInputPort (mixedMultiplicationOutput.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a g)
      (leftOutputTail.{v,u} M N m n g a)
      ((mixedLeftIdentityInsertion.{v,u} M N jM jN a d).obj (nativeRetained.{v,u} M N (a := a) (k := i) (d := d) x y))
      ((frameRow (row M a) H (column N d) (nativeUnitValue jM (𝟙 a)) i y).obj
        (beforeContact.{v,u} M N jN s (a := a) (i := i) x)) := by
  let z := nativeRetained.{v,u} M N (a := a) (k := i) (d := d) x y
  let q := (mixedLeftIdentityInsertion.{v,u} M N jM jN a d).obj z
  let y₀ := (frameRow (row M a) H (column N d) (nativeUnitValue jM (𝟙 a)) i y).obj
    (beforeContact.{v,u} M N jN s (a := a) (i := i) x)
  let t := N.map g.toLoc
  let r₀ := identifyFirst_last (lastMap M t) (middleRow M N a)
  let σ := exposeMiddleOutput (row M a) N M t
  let τ := (factor_order (liftCrossing (row M a) M N s) t).symm
  let θ := reverseInputSquare (exposeMiddle (row M a) M N (column N d))
    (exposeMiddle (row M a) M N (column N k)) (exposeMiddleOutput (row M a) M N t)
  let η := mixedContractionOutput.{max u v,u,max u v,max u v,max u v,max u v} M N m n a g
  have hs := exposeOutput_transport (row M a) N M t
  let X := mapFirst (G := column N d) (liftCrossing (row M a) M N s)
  let P := (exposeMiddle (row M a) N M (column N d)).functor
  have loc := Functor.congr_obj (normalizeLeftUnit.{v,u} M N jM jN a d) z
  have hy := congrArg (fun p => X.obj (P.obj p)) loc
  have step := compareRoute r₀ σ τ θ η
  useOutput step q y₀ hs hy

end ContextualComposition.RelativeTensor.Iterated
