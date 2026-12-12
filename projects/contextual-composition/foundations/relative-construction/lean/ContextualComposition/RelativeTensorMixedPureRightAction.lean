module
public import ContextualComposition.RelativeTensorMixedPureRight
public import ContextualComposition.RelativeTensorStrongSecondModule
public import ContextualComposition.RelativeTensorMixedStrongMultiplication
public import ContextualComposition.RelativeTensorMixedRightDescent
public import ContextualComposition.RelativeTensorIndexedRightUnitor

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
local notation "H" => middleComposite M N

/-- Apply the given mixed unit on the right and then the mixed multiplication, as a strong map of the full curried modules. -/
noncomputable def mixedPureRightStrong : middleComposite H (unitModule B) ⟶ H :=
  middleMapSecond H (mixedUnit.{v,u} M N jM jN) ≫ mixedMultiplication.{max u v,u,max u v,max u v,max u v,max u v} M N s m n

local elab "useGlobalComponents " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let term (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local component {id}"
    pure decl.toExpr
  let head ← term h
  let rest ← args.mapM term
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN head rest)
  Lean.Elab.Tactic.replaceMainGoal []

private theorem compComponents {A C D : Type*} [Category* A] [Category* C] [Category* D] (f f' : A ⥤ C) (g g' : C ⥤ D)
    (hf : f = f') (hg : g = g') : f ⋙ g = f' ⋙ g' := by subst f'; subst g'; rfl

theorem mixedPureRightStrong_app (a d : B) :
    (((mixedPureRightStrong.{v,u} M N jM jN s m n).app ⟨d⟩).app ⟨op a⟩).toFunctor =
      mixedPureRightAction.{v,u} M N jM jN s m n a d := by
  let j := mixedUnit.{v,u} M N jM jN
  let μ := mixedMultiplication.{max u v,u,max u v,max u v,max u v,max u v} M N s m n
  let f := (((middleMapSecond H j).app ⟨d⟩).app ⟨op a⟩).toFunctor
  let f' := mapSecond (F := row H a) (j.app ⟨d⟩)
  let g := ((μ.app ⟨d⟩).app ⟨op a⟩).toFunctor
  let g' := mixedMultiplicationAt.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d
  have hf := middleMapSecond_app H j a d
  have hg := mixedMultiplication_app.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d
  have join := @compComponents (Tensor (row H a) (RightUnit.represented d)) (Tensor (row H a) (column H d))
    ((column H d).obj ⟨op a⟩) _ _ _
  useGlobalComponents join f f' g g' hf hg

private theorem transported {C : Type*} [Category* C] {P Q R : LocallyDiscrete C ⥤ᵖ Cat} (e : P = Q)
    (f : P ⟶ R) (i : LocallyDiscrete C) : HEq ((Eq.mp (congrArg (fun T => T ⟶ R) e) f).app i).toFunctor (f.app i).toFunctor := by subst Q; rfl

/-- The genuine indexed right unitor on a row, transported to the row of the actual middle composite. -/
def pureRightUnitorRow (K : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})) (a : B) :
    row (middleComposite K (unitModule B)) a ⟶ row K a :=
  Eq.mp (congrArg (fun T => T ⟶ row K a) (middleRow K (unitModule B) a).symm)
    (RightUnit.indexed.{max u v,u,max u v,max u v} (row K a))

theorem pureRightUnitorRow_app (K : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})) (a d : B) :
    ((pureRightUnitorRow.{v,u} K a).app ⟨d⟩).toFunctor = RightUnit.evaluation d (row K a) :=
  eq_of_heq (transported (middleRow K (unitModule B) a).symm (RightUnit.indexed.{max u v,u,max u v,max u v} (row K a)) ⟨d⟩)

variable {a d : B}
variable (contact : ∀ i, rightContactDomain.{v,u} M N jM s i d ≅ rightContactCodomain.{v,u} M N jM i d)
variable (rightM : ∀ i, rightNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
variable (rightN : ∀ i, rightNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)
variable (laws : RightAbsorptionLaws.{v,u} M N jM jN s m n (a:=a) (d:=d) contact rightM rightN)

/-- On the identity-labelled section take the established mixed right unit with its endpoint and right-unitor normalizations. -/
noncomputable def mixedPureRightComponentAtIdentity :
    RightUnit.sectionFunctor d (row H a) ⋙ (((mixedPureRightStrong.{v,u} M N jM jN s m n).app ⟨d⟩).app ⟨op a⟩).toFunctor ≅
      RightUnit.sectionFunctor d (row H a) ⋙ ((pureRightUnitorRow.{v,u} H a).app ⟨d⟩).toFunctor :=
  Functor.isoWhiskerLeft (RightUnit.sectionFunctor d (row H a)) (eqToIso (mixedPureRightStrong_app.{v,u} M N jM jN s m n a d)) ≪≫
  mixedPureRightAtIdentity.{v,u} M N jM jN s m n (mixedRightIdentityIso.{v,u} M N jM jN s m n (a:=a) (d:=d) contact rightM rightN laws) ≪≫
  Functor.isoWhiskerLeft (RightUnit.sectionFunctor d (row H a)) (eqToIso (pureRightUnitorRow_app.{v,u} H a d).symm)

/-- At fixed a,d the component of the strong mixed action is naturally isomorphic to the component of the actual indexed right unitor. -/
noncomputable def mixedPureRightComponentIso :
    (((mixedPureRightStrong.{v,u} M N jM jN s m n).app ⟨d⟩).app ⟨op a⟩).toFunctor ≅ ((pureRightUnitorRow.{v,u} H a).app ⟨d⟩).toFunctor := by
  let := pureRightSection_isEquivalence d (row H a)
  exact extendAlongSection (RightUnit.sectionFunctor d (row H a)) _ _
    (mixedPureRightComponentAtIdentity.{v,u} M N jM jN s m n (a:=a) (d:=d) contact rightM rightN laws)

theorem mixedPureRightComponentIso_section :
    Functor.isoWhiskerLeft (RightUnit.sectionFunctor d (row H a)) (mixedPureRightComponentIso.{v,u} M N jM jN s m n (a:=a) (d:=d) contact rightM rightN laws) =
      mixedPureRightComponentAtIdentity.{v,u} M N jM jN s m n (a:=a) (d:=d) contact rightM rightN laws := by
  let := pureRightSection_isEquivalence d (row H a)
  exact extendAlongSection_restrict (RightUnit.sectionFunctor d (row H a)) _ _ _

theorem mixedPureRightComponentIso_unique
    (e : (((mixedPureRightStrong.{v,u} M N jM jN s m n).app ⟨d⟩).app ⟨op a⟩).toFunctor ≅ ((pureRightUnitorRow.{v,u} H a).app ⟨d⟩).toFunctor)
    (he : Functor.isoWhiskerLeft (RightUnit.sectionFunctor d (row H a)) e =
      mixedPureRightComponentAtIdentity.{v,u} M N jM jN s m n (a:=a) (d:=d) contact rightM rightN laws) :
    e = mixedPureRightComponentIso.{v,u} M N jM jN s m n (a:=a) (d:=d) contact rightM rightN laws := by
  let := pureRightSection_isEquivalence d (row H a)
  exact extendAlongSection_unique (RightUnit.sectionFunctor d (row H a)) _ _ _ e he

end ContextualComposition.RelativeTensor.Iterated
