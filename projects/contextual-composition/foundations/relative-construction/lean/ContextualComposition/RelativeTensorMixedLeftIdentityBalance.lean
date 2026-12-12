module
public import ContextualComposition.RelativeTensorMixedLeftUnitExposure

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open OuterRow (TypedArrow pack)
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 65000

/-- Use an already elaborated local proof where comparing the two presentations of the tensor endpoints again is expensive. Lean checks the resulting declaration. -/
local elab "closeWith " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let some decl := (← Lean.getLCtx).findFromUserName? h.getId | throwError "unknown local proof {h}"
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign decl.toExpr
  Lean.Elab.Tactic.replaceMainGoal []

private def mapTyped {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (p : TypedArrow C) : TypedArrow D := pack (F.map p.arrow)

section Cross
universe w₀ u₀ wX uX wP uP wY uY
variable {B₀ : Type u₀} [Category.{w₀} B₀] (X : LocallyDiscrete B₀ ⥤ᵖ Cat.{wX,uX})
variable {U V : LocallyDiscrete B₀ ⥤ᵖ (LocallyDiscrete B₀ᵒᵖ ⥤ᵖ Cat.{wP,uP})}
variable (Y : LocallyDiscrete B₀ᵒᵖ ⥤ᵖ Cat.{wY,uY}) (s : U ⟶ V) {k l : B₀} (v : k ⟶ l) (z : Tensor X (column U k)) (y : Y.obj ⟨op l⟩)

/-- The crossed balance at an exposed vertex is the target balance followed by the native inverse naturality correction. -/
def crossedBalanceArrow : TypedArrow (Left X V Y) :=
  pack ((balancing (leftInner X V) Y v ((mapSecond (F := X) (s.app ⟨k⟩)).obj z) y).hom ≫
    (Reverse.insertL X V Y l).map (productMap ((insertion X (column V l) z.as.mid).map
      (productMap (𝟙 z.as.first) (((s.naturality v.toLoc).inv.as.app ⟨op z.as.mid⟩).toNatTrans.app z.as.second))) (𝟙 y)))

private theorem afterExposure {A : Type*} [Category* A] (F : A ⥤ Left X U Y) {i j : A} (f : i ⟶ j)
    (before : pack (F.map f) = pack (balancing (leftInner X U) Y v z y).hom) :
    pack ((F ⋙ mapFirst (G := Y) (crossingPayload X s)).map f) = crossedBalanceArrow X Y s v z y := by
  let R := mapFirst (G := Y) (crossingPayload X s)
  have e := congrArg (mapTyped R) before
  have h := crossingPayload_outerBalance X Y s v z y
  exact e.trans (congrArg (pack (E := Left X V Y)) h)
end Cross

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)

variable {a k l d : B} (u' : k ⟶ l) (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op l⟩)

/-- The actual exposed left-unit vertex is used when evaluating the correction of the supplied crossing. -/
def mixedLeftCrossedBalance : TypedArrow (innerLeft (row M a) M N (column N d)) :=
  crossedBalanceArrow (row M a) (U := middleComposite N M) (V := middleComposite M N) (column N d) s
    (k := k) (l := l) u' (mixedLeftExposedObject.{v,u} M N jM jN (a := a) (k := k) x) y

/-- The balance after the actual middle crossing and before inverse rebracketing. -/
theorem mixedLeft_crossedBalance :
    pack ((mixedLeftExposition.{v,u} M N jM jN a d ⋙ mapFirst (G := column N d) (liftCrossing (row M a) M N s)).map
      (balancing (row M a) (column N d) u' x y).hom) = mixedLeftCrossedBalance.{v,u} M N jM jN s (a := a) (k := k) (l := l) (d := d) u' x y := by
  let f := (balancing (row M a) (column N d) u' x y).hom
  let A := mixedLeftExposition.{v,u} M N jM jN a d
  let z := mixedLeftExposedObject.{v,u} M N jM jN x
  have before := mixedLeft_exposedBalance.{v,u} M N jM jN u' x y
  have compute := afterExposure (row M a) (U := middleComposite N M) (V := middleComposite M N) (column N d) s (k := k) (l := l) u' z y A f before
  closeWith compute


end ContextualComposition.RelativeTensor.Iterated
