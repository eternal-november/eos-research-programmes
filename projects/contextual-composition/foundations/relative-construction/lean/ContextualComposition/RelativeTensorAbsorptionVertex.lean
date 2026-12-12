module
public import ContextualComposition.RelativeTensorAbsorptionTransport
public import ContextualComposition.RelativeTensorMixedLeftIdentity
import all ContextualComposition.RelativeTensorMixedLeftIdentity

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 240000

/-- Apply already elaborated local terms without repeating dependent endpoint conversion. The kernel checks the resulting application. -/
local elab "useVertexProof " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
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
variable {a k d : B}
variable (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op k⟩)

private theorem decodeAtSameVertex {D E T : Type*} [Category* D] [Category* E] [Category* T]
    (e : D ≌ E) (Q : D ⥤ T) {z z' w : T} {p : E} {d : D}
    (before : z = Q.obj (e.inverse.obj p)) (contact : p ≅ e.functor.obj d) (decode : e.functor.obj d = e.functor.obj d)
    (contract : Q.obj d = w) (absorb : w ≅ z') (l : Q.obj d ≅ z') (hl : eqToIso contract ≪≫ absorb = l) :
    eqToIso before ≪≫ Q.mapIso (e.inverse.mapIso contact) ≪≫
      Q.mapIso (e.inverse.mapIso (eqToIso decode).symm ≪≫ e.unitIso.symm.app d) ≪≫
      eqToIso contract ≪≫ absorb ≪≫ eqToIso (rfl : z' = z') =
    eqToIso before ≪≫ decodeAbsorption e Q contact l := by
  rw [decodeAbsorption_transport e Q before contact decode contract absorb l hl]
  simp

/-- Identify the actual mixed left composite on a vertex before moving the crossing contact. -/
theorem mixedLeft_absorptionSource :
    (mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d).obj (nativeRetained.{v,u} M N (a := a) (k := k) (d := d) x y) =
      ((exposeMiddle (row M a) M N (column N d)).inverse ⋙
        mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)).obj
          ((frameRow (row M a) (middleComposite M N) (column N d) (nativeUnitValue jM (𝟙 a)) k y).obj
            (beforeContact.{v,u} M N jN s x)) :=
  by
    have before := nativeBefore.{v,u} M N jM jN s m n x y (nativeRetained.{v,u} M N (a := a) (k := k) (d := d) x y) rfl
    useVertexProof before

/-- On native coordinates, the original six-step comparison is the decoded comparison preceded by the actual row transport. -/
theorem mixedLeftIdentityAt_absorbed
    (c : beforeContact.{v,u} M N jN s x ≅ afterContact.{v,u} M N jN x)
    (l : ((m.app ⟨k⟩).app ⟨op a⟩).toFunctor.obj (rowInputM.{v,u} M jM (a := a) (k := k) x) ≅ x)
    (r : ((n.app ⟨d⟩).app ⟨op k⟩).toFunctor.obj (rowInputN.{v,u} N jN (k := k) (d := d) y) ≅ y) :
    mixedLeftIdentityAt.{v,u} M N jM jN s m n x y (nativeRetained.{v,u} M N (a := a) (k := k) (d := d) x y) rfl c l r =
      eqToIso (mixedLeft_absorptionSource.{v,u} M N jM jN s m n x y) ≪≫
      absorbedVertex.{v,u} M N jM jN (a := a) (d := d) (i := k) (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩) s x y c
        (eqToIso (firstUnitPair_value.{v,u} M jM m (a := a) (k := k) x) ≪≫ l) r := by
  let E := exposeMiddle (row M a) M N (column N d)
  let Q := mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)
  let I := insertion (row M a) (column N d) k
  let z := (Second.part (n.app ⟨d⟩) k).obj (secondUnitPair.{v,u} N jN (d := d) (i := k) y)
  have val := firstUnitPair_value.{v,u} M jM m (a := a) (k := k) x
  have h := congrArg (fun t => I.obj (t,z)) val
  have ht := insertedAbsorption_transport (C := (row M a).obj ⟨k⟩) (D := (column N d).obj ⟨op k⟩) (T := Tensor (row M a) (column N d)) I val h l r
  let b := framedContact.{v,u} M N jM jN s (a := a) (i := k) (d := d) x y c
  have input := nativeBefore.{v,u} M N jM jN s m n x y (nativeRetained.{v,u} M N x y) rfl
  have output := nativeDecoded.{v,u} M N jM jN x y
  have hc := leftInput_contract_target.{v,u} M N jM jN m n x y
  have reduce := @decodeAtSameVertex (opposedPairs (row M a) M N (column N d)) (innerLeft (row M a) M N (column N d)) (Tensor (row M a) (column N d)) _ _ _ E Q
    ((mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d).obj (nativeRetained M N x y))
    (nativeRetained M N x y)
    (I.obj (((m.app ⟨k⟩).app ⟨op a⟩).toFunctor.obj (rowInputM M jM x),z))
    ((fixedPayload M N jM (a := a) y).obj (((s.app ⟨k⟩).app ⟨op a⟩).toFunctor.obj (innerBefore M N jN x)))
    (opposedTarget.{v,u} M N jM jN x y)
  let absorb := I.mapIso (l.prod r)
  let contracted := I.mapIso ((eqToIso val ≪≫ l).prod r)
  useVertexProof reduce input b output hc absorb contracted ht

end ContextualComposition.RelativeTensor.Iterated
