module
public import ContextualComposition.RelativeTensorMixedLeftIdentityBalance

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open OuterRow (TypedArrow pack)
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 90000

/-- Use an already elaborated local proof where comparing the two presentations of the tensor endpoints again is expensive. Lean checks the resulting declaration. -/
local elab "closeWith " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let some decl := (← Lean.getLCtx).findFromUserName? h.getId | throwError "unknown local proof {h}"
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign decl.toExpr
  Lean.Elab.Tactic.replaceMainGoal []

private def sendTyped {D E : Type*} [Category* D] [Category* E] (K : D ⥤ E) (p : TypedArrow D) : TypedArrow E := pack (K.map p.arrow)

private theorem send_app {A D : Type*} [Category* A] [Category* D] (F : A ⥤ D) {x y : A} (f : x ⟶ y) : pack (F.map f) = sendTyped F (pack f) := rfl

private theorem send_comp {A D E : Type*} [Category* A] [Category* D] [Category* E] (F : A ⥤ D) (G : D ⥤ E) (p : TypedArrow A) :
    sendTyped (F ⋙ G) p = sendTyped G (sendTyped F p) := rfl

private theorem routeEq {A B C D E K H : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* K] [Category* H]
    (i : A ⥤ B) (r : B ⥤ C) (e : C ⥤ D) (v : D ⥤ E) (d : E ⥤ K) (q : K ⥤ H)
    : i ⋙ (r ⋙ (e ⋙ v ⋙ d) ⋙ q) = (((i ⋙ r) ⋙ e) ⋙ v) ⋙ (d ⋙ q) := rfl

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)

variable {a k l d : B} (u' : k ⟶ l) (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op l⟩)

/-- After the middle crossing, the remaining functor decodes the opposed pairs and applies the two independently supplied contractions. -/
noncomputable def mixedLeftContractionTail (a d : B) :
    innerLeft (row M a) M N (column N d) ⥤ Tensor (row M a) (column N d) :=
  (exposeMiddle (row M a) M N (column N d)).inverse ⋙ mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)

/-- The crossed outer balance and its inverse-naturality correction mapped by the remaining multiplication stages. -/
noncomputable def mixedLeftDecodedBalance : TypedArrow (Tensor (row M a) (column N d)) :=
  pack ((mixedLeftContractionTail.{v,u} M N m n a d).map (mixedLeftCrossedBalance.{v,u} M N jM jN s (a := a) (k := k) (l := l) (d := d) u' x y).arrow)

private theorem actualRoute (a d : B) :
    mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d =
      (mixedLeftExposition.{v,u} M N jM jN a d ⋙ mapFirst (G := column N d) (liftCrossing (row M a) M N s)) ⋙
        mixedLeftContractionTail.{v,u} M N m n a d := by
  unfold mixedLeftIdentityComposite mixedMultiplicationAt crossMiddle mixedLeftExposition mixedLeftContractionTail
  exact routeEq
    (mixedLeftIdentityInsertion.{v,u} M N jM jN a d)
    (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor
    (exposeMiddle (row M a) N M (column N d)).functor
    (mapFirst (G := column N d) (liftCrossing (row M a) M N s))
    (exposeMiddle (row M a) M N (column N d)).inverse
    (mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩))

/-- Image of an arbitrary retained balancing generator under actual left-unit insertion followed by the actual mixed multiplication. -/
theorem mixedLeftIdentityComposite_balance :
    pack ((mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d).map (balancing (row M a) (column N d) u' x y).hom) =
      mixedLeftDecodedBalance.{v,u} M N jM jN s m n (a := a) (k := k) (l := l) (d := d) u' x y := by
  let T := Tensor (row M a) (column N d)
  let U := innerLeft (row M a) M N (column N d)
  let A : T ⥤ U := mixedLeftExposition.{v,u} M N jM jN a d ⋙ mapFirst (G := column N d) (liftCrossing (row M a) M N s)
  let W : U ⥤ T := mixedLeftContractionTail.{v,u} M N m n a d
  let F : T ⥤ T := mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d
  let f := (balancing (row M a) (column N d) u' x y).hom
  let p : TypedArrow T := pack f
  let q : TypedArrow U := mixedLeftCrossedBalance.{v,u} M N jM jN s (a := a) (k := k) (l := l) (d := d) u' x y
  have crossed := mixedLeft_crossedBalance.{v,u} M N jM jN s (a := a) (k := k) (l := l) (d := d) u' x y
  have first : sendTyped A p = q := by closeWith crossed
  have path : F = A ⋙ W := actualRoute.{v,u} M N jM jN s m n a d
  have pass : sendTyped W (sendTyped A p) = sendTyped W q := congrArg (sendTyped W) first
  have seq : sendTyped (A ⋙ W) p = sendTyped W q := (send_comp A W p).trans pass
  have total : sendTyped F p = sendTyped W q := (congrArg (fun (J : T ⥤ T) => sendTyped J p) path).trans seq
  have result := (send_app F f).trans total
  closeWith result

end ContextualComposition.RelativeTensor.Iterated
