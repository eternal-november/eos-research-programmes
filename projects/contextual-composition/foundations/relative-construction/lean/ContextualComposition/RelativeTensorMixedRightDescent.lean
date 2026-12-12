module
public import ContextualComposition.RelativeTensorMixedRightBalanceDescent
public import ContextualComposition.RelativeTensorMixedRightNativeComponents
public import ContextualComposition.RelativeTensorMixedLeftDescent
import all ContextualComposition.RelativeTensorMixedLeftDescent
import all ContextualComposition.RelativeTensorMixedRightNativeComponents

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 120000
/-- Reuse a fully elaborated proof without re-elaborating its dependent endpoints. The kernel checks the complete term. -/
local elab "useFace " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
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
variable {a d : B}
variable (contact : ∀ i, rightContactDomain.{v,u} M N jM s i d ≅ rightContactCodomain.{v,u} M N jM i d)
variable (rightM : ∀ i, rightNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
variable (rightN : ∀ i, rightNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)

/-- Compatibility with the pure middle action, stated on the supplied crossing and the two one-sided comparisons. -/
structure RightAbsorptionLaws : Prop where
  crossing {i j : B} (f : i ⟶ j) (y : (column N d).obj ⟨op j⟩) :
    RightContactSquare.{v,u} M N jM s (d := d) f y ((contact i).app ((backward (column N d) f).obj y)) ((contact j).app y)
  first {i j : B} (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) :
    RightFirstAbsorptionSquare.{v,u} M jM (a := a) (rowMultiplication.{max u v,u,max u v,max u v} M m a) f x
      (rightFirstAbsorptionAt.{v,u} M jM m (a := a) (i := i) x ((rightM i).app x))
      (rightFirstAbsorptionAt.{v,u} M jM m (a := a) (i := j) ((forward (row M a) f).obj x) ((rightM j).app ((forward (row M a) f).obj x)))
  second {i j : B} (f : i ⟶ j) (y : (column N d).obj ⟨op j⟩) :
    RightSecondAbsorptionSquare.{v,u} N jN (d := d) (n.app ⟨d⟩) f y
      ((rightN i).app ((backward (column N d) f).obj y)) ((rightN j).app y)

variable (laws : RightAbsorptionLaws.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN)

include laws in
theorem mixedRightIdentityOnObjects_balance {i j : B} (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩) :
    let e := mixedRightIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
      (fun k p => (contact k).app p) (fun k p => (rightM k).app p) (fun k q => (rightN k).app q)
    let z := (insertion (row M a) (column N d) i).obj (x,(backward (column N d) f).obj y)
    let w := (insertion (row M a) (column N d) j).obj ((forward (row M a) f).obj x,y)
    let g := (balancing (row M a) (column N d) f x y).hom
    absorptionNaturality (T := Tensor (row M a) (column N d)) (mixedRightIdentityComposite.{v,u} M N jM jN s m n a d)
      (z := z) (w := w) g (e z) (e w) := by
  let x' := (forward (row M a) f).obj x
  let y' := (backward (column N d) f).obj y
  have face := @mixedRightIdentityAt_balance.{v,u} B _ M N jM jN s m n a d i j f x y
  let c := (contact i).app y'
  let c' := (contact j).app y
  let l := (rightM i).app x
  let l' := (rightM j).app x'
  let r := (rightN i).app y'
  let r' := (rightN j).app y
  have hc := laws.crossing f y
  have hm := laws.first f x
  have hn := laws.second f y
  useFace face c c' l l' r r' hc hm hn

/-- Right multiplication by the mixed unit at the identity label is naturally isomorphic to the identity on the full retained tensor. -/
noncomputable def mixedRightIdentityIso :
    mixedRightIdentityComposite.{v,u} M N jM jN s m n a d ≅ 𝟭 (Tensor (row M a) (column N d)) :=
  isoOfProductSquares (F := row M a) (G := column N d) (mixedRightIdentityComposite.{v,u} M N jM jN s m n a d)
    (mixedRightIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
      (fun k p => (contact k).app p) (fun k p => (rightM k).app p) (fun k q => (rightN k).app q))
    (fun {k} {_ _} f => mixedRightIdentityOnObjects_native.{v,u} M N jM jN s m n (a := a) (k := k) (d := d) contact rightM rightN f)
    (fun f x y => mixedRightIdentityOnObjects_balance.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws f x y)

theorem mixedRightIdentityIso_app (z : Tensor (row M a) (column N d)) :
    (mixedRightIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws).hom.app z =
      (mixedRightIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
        (fun k p => (contact k).app p) (fun k p => (rightM k).app p) (fun k q => (rightN k).app q) z).hom := rfl

/-- The quotient isomorphism recovers the original natural isomorphism on every native product. -/
theorem mixedRightIdentityIso_restrict (i : B) :
    Functor.isoWhiskerLeft (insertion (row M a) (column N d) i)
      (mixedRightIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws) =
    mixedRightIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) (contact i) (rightM i) (rightN i) := by
  let I := insertion (row M a) (column N d) i
  let F := mixedRightIdentityComposite.{v,u} M N jM jN s m n a d
  let e := mixedRightIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws
  let c := mixedRightIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
    (fun k p => (contact k).app p) (fun k p => (rightM k).app p) (fun k q => (rightN k).app q)
  let η := mixedRightIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) (contact i) (rightM i) (rightN i)
  have app := mixedRightIdentityIso_app.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws
  have matched := mixedRightIdentityOnObjects_nativeComponent.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) contact rightM rightN
  have recover := @recoverNativeProduct ((row M a).obj ⟨i⟩ × (column N d).obj ⟨op i⟩) (Tensor (row M a) (column N d)) _ _ F I
  useFace recover e c app η matched

/-- The native product comparisons determine the quotient comparison uniquely. -/
theorem mixedRightIdentityIso_unique
    (e : mixedRightIdentityComposite.{v,u} M N jM jN s m n a d ≅ 𝟭 (Tensor (row M a) (column N d)))
    (he : ∀ i, Functor.isoWhiskerLeft (insertion (row M a) (column N d) i) e =
      mixedRightIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) (contact i) (rightM i) (rightN i)) :
    e = mixedRightIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws := by
  let H := mixedRightIdentityComposite.{v,u} M N jM jN s m n a d
  let c (i : B) := mixedRightIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) (contact i) (rightM i) (rightN i)
  let r := mixedRightIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws
  have hr := mixedRightIdentityIso_restrict.{v,u} M N jM jN s m n (a := a) (d := d) contact rightM rightN laws
  have unq := uniqueFromProducts (F := row M a) (G := column N d) H
  useFace unq c e r he hr

end ContextualComposition.RelativeTensor.Iterated
