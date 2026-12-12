module
public import ContextualComposition.RelativeTensorMixedRightIdentity
public import ContextualComposition.RelativeTensorExposedLeftPairBalance
public import ContextualComposition.RelativeTensorOuterRowArrow
import all ContextualComposition.RelativeTensorMixedRightIdentity

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open OuterRow (TypedArrow pack)
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- Reuse the checked application without expanding the dependent endpoints again. -/
local elab "keepRightArrow " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let some decl := (← Lean.getLCtx).findFromUserName? h.getId | throwError "unknown local proof {h}"
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign decl.toExpr
  Lean.Elab.Tactic.replaceMainGoal []

section Exposure
universe v u vX uX vP uP vQ uQ vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vP,uP}))
variable (Q : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vQ,uQ}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})

private theorem normalizedRightExposure {a b c d : B} (q : (column Q d).obj ⟨op c⟩) (y : Y.obj ⟨op d⟩)
    (F : Tensor X (column P c) ⥤ opposedPairs X P Q Y)
    (normalize : F = CategoryTheory.Prod.sectL (Tensor X (column P c)) ((insertM Q Y c d).obj (q,y)) ⋙ insertR (leftInner X P) Q Y c)
    (f : a ⟶ b) (x : X.obj ⟨a⟩) (p : (column P c).obj ⟨op b⟩) :
    pack ((F ⋙ (exposeMiddle X P Q Y).functor).map (balancing X (column P c) f x p).hom) =
      pack (framedInnerBalance X (middleComposite P Q) Y f x ((insertM P (column Q d) b c).obj (p,q)) y) := by
  subst F
  exact congrArg (pack (E := innerLeft X P Q Y)) (exposeMiddle_leftBalance X P Q Y f x p q y)

variable {U V : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vP,uP})}
private theorem crossRightExposure (s : U ⟶ V) {a b d : B} (f : a ⟶ b) (x : X.obj ⟨a⟩) (z : (column U d).obj ⟨op b⟩) (y : Y.obj ⟨op d⟩)
    {A : Type*} [Category* A] (J : A ⥤ Left X U Y) {e e' : A} (g : e ⟶ e')
    (h : pack (J.map g) = pack (framedInnerBalance X U Y f x z y)) :
    pack ((J ⋙ mapFirst (G := Y) (crossingPayload X s)).map g) = pack (crossedInnerBalance X Y s f x z y) := by
  let K := mapFirst (G := Y) (crossingPayload X s)
  have p := congrArg (fun arrow : TypedArrow (Left X U Y) => pack (K.map arrow.arrow)) h
  exact p.trans (congrArg (pack (E := Left X V Y)) (crossingPayload_innerBalance X Y s f x z y))
end Exposure

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable {a i j d : B}
variable (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)

/-- The given mixed unit is inserted at the right endpoint before exposing the middle pair. -/
noncomputable def mixedRightExposition (a d : B) : Tensor (row M a) (column N d) ⥤ innerLeft (row M a) N M (column N d) :=
  (mixedRightIdentityInsertion.{v,u} M N jM jN a d ⋙ (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor) ⋙
    (exposeMiddle (row M a) N M (column N d)).functor

private theorem normalizeRightUnit (a d : B) :
    mixedRightIdentityInsertion.{v,u} M N jM jN a d ⋙ (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor =
      CategoryTheory.Prod.sectL (Tensor (row M a) (column N d))
        ((insertM M (column N d) d d).obj (nativeUnitValue jM (𝟙 d),nativeUnitValue jN (𝟙 d))) ⋙
        insertR (leftInner (row M a) N) M (column N d) d :=
  (rightRowInsertion.{v,u} M N jM jN (a:=a) (d:=d)).trans
    (congrArg (fun w => CategoryTheory.Prod.sectL (Tensor (row M a) (column N d)) w ⋙ insertR (leftInner (row M a) N) M (column N d) d)
      (mixedUnitAt_obj M N jM jN (𝟙 d)))

/-- Image of a retained balance after the actual unit insertion and first change of bracketing. -/
theorem mixedRight_exposedBalance :
    pack ((mixedRightExposition.{v,u} M N jM jN a d).map (balancing (row M a) (column N d) f x y).hom) =
      pack (framedInnerBalance (row M a) (middleComposite N M) (column N d) f x
        ((rightContactBefore.{v,u} M N jM j d).obj y) (nativeUnitValue jN (𝟙 d))) := by
  let F := mixedRightIdentityInsertion.{v,u} M N jM jN a d ⋙ (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor
  have norm := normalizeRightUnit.{v,u} M N jM jN a d
  have h := normalizedRightExposure (row M a) N M (column N d) (nativeUnitValue jM (𝟙 d)) (nativeUnitValue jN (𝟙 d)) F norm f x y
  keepRightArrow h

/-- The crossed first-junction balance, including the actual input naturality correction for the crossing. -/
def mixedRightCrossedBalance : TypedArrow (innerLeft (row M a) M N (column N d)) :=
  pack (crossedInnerBalance (row M a) (column N d) s f x ((rightContactBefore.{v,u} M N jM j d).obj y) (nativeUnitValue jN (𝟙 d)))

/-- Image of a retained balance after crossing and before contraction. -/
theorem mixedRight_crossedBalance :
    pack ((mixedRightExposition.{v,u} M N jM jN a d ⋙ mapFirst (G := column N d) (liftCrossing (row M a) M N s)).map
      (balancing (row M a) (column N d) f x y).hom) = mixedRightCrossedBalance.{v,u} M N jM jN s (a:=a) (i:=i) (j:=j) (d:=d) f x y := by
  let F := mixedRightExposition.{v,u} M N jM jN a d
  let g := (balancing (row M a) (column N d) f x y).hom
  let z := (rightContactBefore.{v,u} M N jM j d).obj y
  have before := mixedRight_exposedBalance.{v,u} M N jM jN (a:=a) (i:=i) (j:=j) (d:=d) f x y
  have h := crossRightExposure (X:=row M a) (U:=middleComposite N M) (V:=middleComposite M N) (column N d)
    s f x z (nativeUnitValue jN (𝟙 d)) F g before
  keepRightArrow h

end ContextualComposition.RelativeTensor.Iterated
