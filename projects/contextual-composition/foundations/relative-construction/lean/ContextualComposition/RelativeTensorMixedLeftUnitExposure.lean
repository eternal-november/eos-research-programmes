module
public import ContextualComposition.RelativeTensorMixedLeftIdentity
public import ContextualComposition.RelativeTensorMixedLeftBalanceExposure
public import ContextualComposition.RelativeTensorOuterRowArrow

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open OuterRow (TypedArrow pack)
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- Use an already elaborated local proof where comparing the two presentations of the tensor endpoints again is expensive. Lean checks the resulting declaration. -/
local elab "closeWith " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let some decl := (← Lean.getLCtx).findFromUserName? h.getId | throwError "unknown local proof {h}"
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign decl.toExpr
  Lean.Elab.Tactic.replaceMainGoal []

section Represented
universe w₀ u₀ wX uX wP uP wQ uQ wY uY
variable {B₀ : Type u₀} [Category.{w₀} B₀]
variable (X : LocallyDiscrete B₀ ⥤ᵖ Cat.{wX,uX})
variable (P : LocallyDiscrete B₀ ⥤ᵖ (LocallyDiscrete B₀ᵒᵖ ⥤ᵖ Cat.{wP,uP}))
variable (Q : LocallyDiscrete B₀ ⥤ᵖ (LocallyDiscrete B₀ᵒᵖ ⥤ᵖ Cat.{wQ,uQ}))
variable (Y : LocallyDiscrete B₀ᵒᵖ ⥤ᵖ Cat.{wY,uY})

private theorem normalizedExposure {a k l : B₀} (w : Tensor X (column P a))
    (F : Tensor (row Q a) Y ⥤ opposedPairs X P Q Y)
    (normalize : F = CategoryTheory.Prod.sectR w (Tensor (row Q a) Y) ⋙ insertR (leftInner X P) Q Y a)
    (v : k ⟶ l) (x : (row Q a).obj ⟨k⟩) (y : Y.obj ⟨op l⟩) :
    pack ((F ⋙ (exposeMiddle X P Q Y).functor).map (balancing (row Q a) Y v x y).hom) =
      pack (balancing (leftInner X (middleComposite P Q)) Y v ((associate X P (column Q k)).obj
        ((insertion (leftInner X P) (column Q k) a).obj (w,x))) y).hom := by
  subst F
  exact congrArg (pack (E := innerLeft X P Q Y)) (exposeMiddle_rightBalance X P Q Y v w x y)

end Represented

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)

private abbrev nativeLeftUnit (a : B) :=
  (insertion (row M a) (column N a) a).obj (nativeUnitValue jM (𝟙 a),nativeUnitValue jN (𝟙 a))

/-- Expose the supplied middle crossing after inserting the actual mixed unit and identifying its composite row. -/
noncomputable def mixedLeftExposition (a d : B) :
    Tensor (row M a) (column N d) ⥤ innerLeft (row M a) N M (column N d) :=
  (mixedLeftIdentityInsertion.{v,u} M N jM jN a d ⋙ (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor) ⋙
    (exposeMiddle (row M a) N M (column N d)).functor

private theorem normalizeLeftUnit (a d : B) :
    mixedLeftIdentityInsertion.{v,u} M N jM jN a d ⋙ (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor =
      CategoryTheory.Prod.sectR (nativeLeftUnit.{v,u} M N jM jN a) (Tensor (row M a) (column N d)) ⋙
        insertion (leftInner (row M a) N) (column (middleComposite M N) d) a := by
  unfold mixedLeftIdentityInsertion
  rw [Functor.assoc,middleRow_insertion]
  exact congrArg (fun w => CategoryTheory.Prod.sectR w (Tensor (row M a) (column N d)) ⋙
    insertion (leftInner (row M a) N) (column (middleComposite M N) d) a) (mixedUnitAt_obj M N jM jN (𝟙 a))

variable {a k l d : B} (u' : k ⟶ l) (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op l⟩)

/-- The exposed first coordinate consists of the native first unit and the original second-unit/first-payload contact. -/
abbrev mixedLeftExposedObject :=
  (insertion (row M a) (column (middleComposite N M) k) a).obj (nativeUnitValue jM (𝟙 a),innerBefore M N jN x)

set_option maxHeartbeats 60000 in
/-- Image of an arbitrary retained balance before the crossing, with its two transported endpoints. -/
theorem mixedLeft_exposedBalance :
    pack ((mixedLeftExposition.{v,u} M N jM jN a d).map (balancing (row M a) (column N d) u' x y).hom) =
      pack (balancing (leftInner (row M a) (middleComposite N M)) (column N d) u'
        (mixedLeftExposedObject.{v,u} M N jM jN x) y).hom := by
  let w := nativeLeftUnit.{v,u} M N jM jN a
  let F := mixedLeftIdentityInsertion.{v,u} M N jM jN a d ⋙ (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor
  let z := (associate (row M a) N (column M k)).obj ((insertion (leftInner (row M a) N) (column M k) a).obj (w,x))
  let Z := leftInner (row M a) (middleComposite N M)
  have point : z = mixedLeftExposedObject.{v,u} M N jM jN x := rfl
  have first := normalizedExposure (row M a) N M (column N d) w F (normalizeLeftUnit.{v,u} M N jM jN a d) u' x y
  have second := congrArg (fun t => pack (balancing Z (column N d) u' t y).hom) point
  have resolved := Eq.trans first second
  closeWith resolved

end ContextualComposition.RelativeTensor.Iterated
