module
public import ContextualComposition.RelativeTensorRightContractionSquare
public import ContextualComposition.RelativeTensorAbsorptionTransport
public import ContextualComposition.RelativeTensorMixedRightNativeNaturality
import all ContextualComposition.RelativeTensorMixedRightIdentity
import all ContextualComposition.RelativeTensorMixedRightNativeNaturality

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 240000

/-- Apply already elaborated terms without redoing conversion across multiple quotient presentations. -/
local elab "closeRightVertex " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let term (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let head ← term h
  let rest ← args.mapM term
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN head rest)
  Lean.Elab.Tactic.replaceMainGoal []

private theorem decodeRightVertex {D E T : Type*} [Category* D] [Category* E] [Category* T]
    (e : D ≌ E) (q : D ⥤ T) {z z' w : T} {p : E} {d : D}
    (before : z = q.obj (e.inverse.obj p)) (contact : p ≅ e.functor.obj d) (decode : e.functor.obj d = e.functor.obj d)
    (contract : q.obj d = w) (absorb : w ≅ z') (l : q.obj d ≅ z') (hl : eqToIso contract ≪≫ absorb = l) :
    eqToIso before ≪≫ q.mapIso (e.inverse.mapIso contact) ≪≫
      q.mapIso (e.inverse.mapIso (eqToIso decode) ≪≫ e.unitIso.symm.app d) ≪≫ eqToIso contract ≪≫ absorb =
      eqToIso before ≪≫ decodeAbsorption e q contact l := by
  subst l; subst w
  apply Iso.ext
  simp [decodeAbsorption]

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a k d : B} (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op k⟩)

/-- On the right-unit pair the transported row multiplication computes the genuine native multiplication component. -/
theorem rightFirstUnitPair_value :
    (First.part (rowMultiplication.{max u v,u,max u v,max u v} M m a) k).obj ((rightNativeUnitPair.{v,u} M jM a k).obj x) =
      (rightNativeAbsorption.{v,u} M jM m a k).obj x :=
  congrArg (fun h => h.toFunctor.obj ((rightNativeUnitPair.{v,u} M jM a k).obj x)) (rowMultiplication_at.{v,u} M m a k)

/-- The source of the original right-identity comparison has the crossed middle contact with the actual last unit fixed. -/
theorem mixedRight_absorptionSource :
    (mixedRightIdentityComposite.{v,u} M N jM jN s m n a d).obj (nativeRetained.{v,u} M N (a:=a) (k:=k) (d:=d) x y) =
      ((exposeMiddle (row M a) M N (column N d)).inverse ⋙ mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)).obj
        ((frameRow (row M a) (middleComposite M N) (column N d) x d (nativeUnitValue jN (𝟙 d))).obj
          ((rightContactDomain.{v,u} M N jM s k d).obj y)) := by
  have source := rightSourceBoundary.{v,u} M N jM jN s m n (a:=a) (k:=k) (d:=d)
  have point := Functor.congr_obj source (x,y)
  closeRightVertex point

/-- At every retained right-unit vertex, the original comparison is the decoded contact and native absorptions preceded by the actual source identification. -/
theorem mixedRightIdentityAt_absorbed
    (c : (rightContactDomain.{v,u} M N jM s k d).obj y ≅ (rightContactCodomain.{v,u} M N jM k d).obj y)
    (l : (rightNativeAbsorption.{v,u} M jM m a k).obj x ≅ x) (r : (rightNativeAbsorption.{v,u} N jN n k d).obj y ≅ y) :
    mixedRightIdentityAt.{v,u} M N jM jN s m n (a:=a) (k:=k) (d:=d) x y c l r =
      eqToIso (mixedRight_absorptionSource.{v,u} M N jM jN s m n (a:=a) (k:=k) (d:=d) x y) ≪≫
        rightAbsorbedVertex.{v,u} M N jM jN (a:=a) (d:=d) (i:=k) (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩) s x y c
          (eqToIso (rightFirstUnitPair_value.{v,u} M jM m (a:=a) (k:=k) x) ≪≫ l) r := by
  let E := exposeMiddle (row M a) M N (column N d)
  let Q := mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)
  let I := insertion (row M a) (column N d) k
  let t := (rightNativeAbsorption.{v,u} N jN n k d).obj y
  have val := rightFirstUnitPair_value.{v,u} M jM m (a:=a) (k:=k) x
  have h := congrArg (fun z => I.obj (z,t)) val
  have ht := insertedAbsorption_transport (C := (row M a).obj ⟨k⟩) (D := (column N d).obj ⟨op k⟩)
    (T := Tensor (row M a) (column N d)) I val h l r
  let cx := rightFramedContact.{v,u} M N jM jN s (a:=a) (i:=k) (d:=d) x y c
  have initial := mixedRight_absorptionSource.{v,u} M N jM jN s m n (a:=a) (k:=k) (d:=d) x y
  have decode := Functor.congr_obj (rightDecode.{v,u} M N jM jN (a:=a) (k:=k) (d:=d)).symm (x,y)
  have contract := Functor.congr_obj (rightContract.{v,u} M N jM jN m n (a:=a) (k:=k) (d:=d)) (x,y)
  let a₁ := I.mapIso (l.prod r)
  let a₂ := I.mapIso ((eqToIso val ≪≫ l).prod r)
  have paste := @decodeRightVertex (opposedPairs (row M a) M N (column N d)) (innerLeft (row M a) M N (column N d))
    (Tensor (row M a) (column N d)) _ _ _ E Q
    ((mixedRightIdentityComposite.{v,u} M N jM jN s m n a d).obj (nativeRetained.{v,u} M N (a:=a) (k:=k) (d:=d) x y))
    (nativeRetained.{v,u} M N (a:=a) (k:=k) (d:=d) x y)
    (I.obj ((rightNativeAbsorption.{v,u} M jM m a k).obj x,t))
    ((frameRow (row M a) (middleComposite M N) (column N d) x d (nativeUnitValue jN (𝟙 d))).obj ((rightContactDomain.{v,u} M N jM s k d).obj y))
    (rightAbsorptionPair.{v,u} M N jM jN (a:=a) (i:=k) (d:=d) x y)
  closeRightVertex paste initial cx decode contract a₁ a₂ ht

end ContextualComposition.RelativeTensor.Iterated
