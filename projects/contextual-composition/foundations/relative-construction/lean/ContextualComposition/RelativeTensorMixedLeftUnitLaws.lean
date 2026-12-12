module
public import ContextualComposition.RelativeTensorMixedLeftBalanceDescent
public import ContextualComposition.RelativeTensorMixedLeftNativeNaturality
import all ContextualComposition.RelativeTensorMixedLeftIdentity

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
variable (contact : ∀ i, leftContactDomain.{v,u} M N jN s a i ≅ leftContactCodomain.{v,u} M N jN a i)
variable (leftM : ∀ i, leftNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
variable (leftN : ∀ i, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)

/-- Compatibility with the pure middle action, stated on the supplied crossing and the two one-sided comparisons. -/
structure LeftAbsorptionLaws : Prop where
  crossing {i j : B} (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) :
    ContactSquare.{v,u} M N jN s (a := a) f x ((contact i).app x) ((contact j).app ((forward (row M a) f).obj x))
  first {i j : B} (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) :
    FirstAbsorptionSquare.{v,u} M jM (a := a) (rowMultiplication.{max u v,u,max u v,max u v} M m a) f x
      (firstAbsorptionAt.{v,u} M jM m (a := a) (i := i) x ((leftM i).app x))
      (firstAbsorptionAt.{v,u} M jM m (a := a) (i := j) ((forward (row M a) f).obj x) ((leftM j).app ((forward (row M a) f).obj x)))
  second {i j : B} (f : i ⟶ j) (y : (column N d).obj ⟨op j⟩) :
    SecondAbsorptionSquare.{v,u} N jN (d := d) (n.app ⟨d⟩) f y
      ((leftN i).app ((backward (column N d) f).obj y)) ((leftN j).app y)

variable (laws : LeftAbsorptionLaws.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN)

include laws in
theorem mixedLeftIdentityOnObjects_balance {i j : B} (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩) :
    let e := mixedLeftIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
      (fun k p => (contact k).app p) (fun k p => (leftM k).app p) (fun k q => (leftN k).app q)
    let z := (insertion (row M a) (column N d) i).obj (x,(backward (column N d) f).obj y)
    let w := (insertion (row M a) (column N d) j).obj ((forward (row M a) f).obj x,y)
    let g := (balancing (row M a) (column N d) f x y).hom
    absorptionNaturality (T := Tensor (row M a) (column N d)) (mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d)
      (z := z) (w := w) g (e z) (e w) := by
  let x' := (forward (row M a) f).obj x
  let y' := (backward (column N d) f).obj y
  have face := @mixedLeftIdentityAt_balance.{v,u} B _ M N jM jN s m n a d i j f x y
  let c := (contact i).app x
  let c' := (contact j).app x'
  let l := (leftM i).app x
  let l' := (leftM j).app x'
  let r := (leftN i).app y'
  let r' := (leftN j).app y
  have hc := laws.crossing f x
  have hm := laws.first f x
  have hn := laws.second f y
  useFace face c c' l l' r r' hc hm hn

end ContextualComposition.RelativeTensor.Iterated
