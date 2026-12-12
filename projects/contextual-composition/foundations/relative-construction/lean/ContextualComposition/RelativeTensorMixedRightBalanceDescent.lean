module
public import ContextualComposition.RelativeTensorRightAbsorptionVertex
public import ContextualComposition.RelativeTensorMixedRightContractedBalance
public import ContextualComposition.RelativeTensorMixedLeftBalanceDescent
import all ContextualComposition.RelativeTensorMixedLeftBalanceDescent

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 175000

/-- Reuse a fully elaborated proof without re-elaborating its dependent endpoints. The kernel checks the complete term. -/
local elab "useSquareProof " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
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
variable {a d i j : B}

abbrev rightFirstAbsorptionAt (p : (row M a).obj ⟨i⟩)
    (l : (rightNativeAbsorption.{v,u} M jM m a i).obj p ≅ p) :=
  eqToIso (rightFirstUnitPair_value.{v,u} M jM m (a := a) (k := i) p) ≪≫ l

/-- For the original right-unit operation, the input contact and the one-sided absorptions give the balance square on the retained comparison. -/
theorem mixedRightIdentityAt_balance (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)
    (c : (rightContactDomain.{v,u} M N jM s i d).obj ((backward (column N d) f).obj y) ≅
      (rightContactCodomain.{v,u} M N jM i d).obj ((backward (column N d) f).obj y))
    (c' : (rightContactDomain.{v,u} M N jM s j d).obj y ≅ (rightContactCodomain.{v,u} M N jM j d).obj y)
    (l : (rightNativeAbsorption.{v,u} M jM m a i).obj x ≅ x)
    (l' : (rightNativeAbsorption.{v,u} M jM m a j).obj ((forward (row M a) f).obj x) ≅ (forward (row M a) f).obj x)
    (r : (rightNativeAbsorption.{v,u} N jN n i d).obj ((backward (column N d) f).obj y) ≅ (backward (column N d) f).obj y)
    (r' : (rightNativeAbsorption.{v,u} N jN n j d).obj y ≅ y)
    (contact : RightContactSquare.{v,u} M N jM s (d := d) f y c c')
    (left : RightFirstAbsorptionSquare.{v,u} M jM (rowMultiplication.{max u v,u,max u v,max u v} M m a) f x
      (rightFirstAbsorptionAt.{v,u} M jM m x l) (rightFirstAbsorptionAt.{v,u} M jM m ((forward (row M a) f).obj x) l'))
    (right : RightSecondAbsorptionSquare.{v,u} N jN (n.app ⟨d⟩) f y r r') :
    let x' := (forward (row M a) f).obj x
    let y' := (backward (column N d) f).obj y
    let e := mixedRightIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) x y' c l r
    let e' := mixedRightIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := j) x' y c' l' r'
    let g := (balancing (row M a) (column N d) f x y).hom
    absorptionNaturality (T := (Tensor (row M a) (column N d))) (mixedRightIdentityComposite.{v,u} M N jM jN s m n a d)
      (z := nativeRetained.{v,u} M N (a := a) (k := i) (d := d) x y')
      (w := nativeRetained.{v,u} M N (a := a) (k := j) (d := d) x' y) g e e' := by
  let x' := (forward (row M a) f).obj x
  let y' := (backward (column N d) f).obj y
  let P := rowMultiplication.{max u v,u,max u v,max u v} M m a
  let Q := n.app ⟨d⟩
  let l₀ := rightFirstAbsorptionAt.{v,u} M jM m x l
  let l₁ := rightFirstAbsorptionAt.{v,u} M jM m x' l'
  let z := (balancing (row M a) (column N d) f x y).hom
  let F := mixedRightIdentityComposite.{v,u} M N jM jN s m n a d
  let W := (exposeMiddle (row M a) M N (column N d)).inverse ⋙ mapBoth P Q
  let g := W.map (rightFramedCrossing.{v,u} M N jM jN s f x y)
  have im := mixedRightIdentityComposite_balance.{v,u} M N jM jN s m n (a := a) (d := d) (i := i) (j := j) f x y
  have eq := rightAbsorbedVertex_square.{v,u} M N jM jN (a := a) (d := d) (i := i) (j := j) P Q s f x y c c' l₀ l₁ r r' contact left right
  have p := mixedRight_absorptionSource.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) x y'
  have q := mixedRight_absorptionSource.{v,u} M N jM jN s m n (a := a) (d := d) (k := j) x' y
  let L := rightAbsorbedVertex.{v,u} M N jM jN (a := a) (d := d) (i := i) P Q s x y' c l₀ r
  let R := rightAbsorbedVertex.{v,u} M N jM jN (a := a) (d := d) (i := j) P Q s x' y c' l₁ r'
  have el := mixedRightIdentityAt_absorbed.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) x y' c l r
  have er := mixedRightIdentityAt_absorbed.{v,u} M N jM jN s m n (a := a) (k := j) (d := d) x' y c' l' r'
  let vi := nativeRetained.{v,u} M N (a := a) (d := d) (k := i) x y'
  let vj := nativeRetained.{v,u} M N (a := a) (d := d) (k := j) x' y
  let li := mixedRightIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) x y' c l r
  let rj := mixedRightIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := j) x' y c' l' r'
  have step := @restoreSquare (Tensor (row M a) (column N d)) _ F vi vj z
    (W.obj ((frameRow (row M a) (middleComposite M N) (column N d) x d (nativeUnitValue jN (𝟙 d))).obj ((rightContactDomain.{v,u} M N jM s i d).obj y')))
    (W.obj ((frameRow (row M a) (middleComposite M N) (column N d) x' d (nativeUnitValue jN (𝟙 d))).obj ((rightContactDomain.{v,u} M N jM s j d).obj y)))
  useSquareProof step g li rj p q L R el er im eq

end ContextualComposition.RelativeTensor.Iterated
