module
public import ContextualComposition.RelativeTensorMixedRightBalanceExposure
public import ContextualComposition.RelativeTensorMixedLeftContractedBalance
import all ContextualComposition.RelativeTensorMixedLeftContractedBalance

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open OuterRow (TypedArrow pack)
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- Apply a previously elaborated equality of endpoint-bearing arrows without a second conversion. -/
local elab "finishRightArrow " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let some decl := (← Lean.getLCtx).findFromUserName? h.getId | throwError "unknown local proof {h}"
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign decl.toExpr
  Lean.Elab.Tactic.replaceMainGoal []

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a i j d : B} (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)

/-- After crossing, the right-unit calculation uses the same inverse rebracketing and two multiplications as the mixed composite. -/
noncomputable abbrev mixedRightContractionTail (a d : B) := mixedLeftContractionTail.{v,u} M N m n a d

/-- Apply the inverse change of bracketing and both native contractions to the crossed first-junction balance. -/
noncomputable def mixedRightDecodedBalance : TypedArrow (Tensor (row M a) (column N d)) :=
  pack ((mixedRightContractionTail.{v,u} M N m n a d).map
    (mixedRightCrossedBalance.{v,u} M N jM jN s (a:=a) (i:=i) (j:=j) (d:=d) f x y).arrow)

private theorem actualRightRoute (a d : B) :
    mixedRightIdentityComposite.{v,u} M N jM jN s m n a d =
      (mixedRightExposition.{v,u} M N jM jN a d ⋙ mapFirst (G := column N d) (liftCrossing (row M a) M N s)) ⋙
        mixedRightContractionTail.{v,u} M N m n a d := by
  unfold mixedRightIdentityComposite mixedMultiplicationAt crossMiddle mixedRightExposition mixedRightContractionTail mixedLeftContractionTail
  exact routeEq (mixedRightIdentityInsertion.{v,u} M N jM jN a d)
    (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor
    (exposeMiddle (row M a) N M (column N d)).functor (mapFirst (G := column N d) (liftCrossing (row M a) M N s))
    (exposeMiddle (row M a) M N (column N d)).inverse
    (mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩))

/-- The actual right-unit insertion followed by the actual mixed multiplication sends every retained balancing generator to the decoded crossed arrow, including its endpoints. -/
theorem mixedRightIdentityComposite_balance :
    pack ((mixedRightIdentityComposite.{v,u} M N jM jN s m n a d).map (balancing (row M a) (column N d) f x y).hom) =
      mixedRightDecodedBalance.{v,u} M N jM jN s m n (a:=a) (i:=i) (j:=j) (d:=d) f x y := by
  let T := Tensor (row M a) (column N d)
  let U := innerLeft (row M a) M N (column N d)
  let A : T ⥤ U := mixedRightExposition.{v,u} M N jM jN a d ⋙ mapFirst (G := column N d) (liftCrossing (row M a) M N s)
  let W : U ⥤ T := mixedRightContractionTail.{v,u} M N m n a d
  let F := mixedRightIdentityComposite.{v,u} M N jM jN s m n a d
  let g := (balancing (row M a) (column N d) f x y).hom
  let p : TypedArrow T := pack g
  let q : TypedArrow U := mixedRightCrossedBalance.{v,u} M N jM jN s (a:=a) (i:=i) (j:=j) (d:=d) f x y
  have crossed := mixedRight_crossedBalance.{v,u} M N jM jN s (a:=a) (i:=i) (j:=j) (d:=d) f x y
  have first : sendTyped A p = q := by finishRightArrow crossed
  have path := actualRightRoute.{v,u} M N jM jN s m n a d
  have second := (send_comp A W p).trans (congrArg (sendTyped W) first)
  have total : sendTyped F p = sendTyped W q := (congrArg (fun J : T ⥤ T => sendTyped J p) path).trans second
  have result := (send_app F g).trans total
  finishRightArrow result

end ContextualComposition.RelativeTensor.Iterated
