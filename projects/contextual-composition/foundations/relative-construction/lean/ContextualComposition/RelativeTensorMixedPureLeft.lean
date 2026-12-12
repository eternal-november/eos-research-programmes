module
public import ContextualComposition.RelativeTensorPureLeftSection
public import ContextualComposition.RelativeTensorMixedLeftDescent

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 60000
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
local notation "H" => middleComposite M N

/-- Apply the actual mixed unit at an arbitrary pure input label and then the actual mixed multiplication. -/
noncomputable def mixedPureLeftAction (a d : B) :
    Tensor (row (unitModule B) a) (column H d) ⥤ (column H d).obj ⟨op a⟩ :=
  mapFirst (G := column H d) (rowMap (mixedUnit.{v,u} M N jM jN) a) ⋙
    mixedMultiplicationAt.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d

private theorem restrictAction {P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})}
    (j : unitModule B ⟶ P) (a : B) (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})
    (J : Discrete (a ⟶ a) ⥤ (column P a).obj ⟨op a⟩)
    (h : HEq (((j.app ⟨a⟩).app ⟨op a⟩).toFunctor) J)
    (μ : Tensor (row P a) Y ⥤ Y.obj ⟨op a⟩) :
    pureLeftSection a Y ⋙ (mapFirst (G := Y) (rowMap j a) ⋙ μ) =
      (CategoryTheory.Prod.sectR (J.obj (Discrete.mk (𝟙 a))) (Y.obj ⟨op a⟩) ⋙ insertion (row P a) Y a) ⋙ μ := by
  let j₀ := (((j.app ⟨a⟩).app ⟨op a⟩).toFunctor)
  have e : j₀ = J := eq_of_heq h
  subst J
  exact congrArg (· ⋙ μ) (pureLeftSection_unit j a Y)

/-- Reuse a fully elaborated proof without re-elaborating its dependent endpoints. The kernel checks the complete term. -/
local elab "useSectionProof " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

theorem mixedPureLeftAction_section (a d : B) :
    pureLeftSection a (column H d) ⋙ mixedPureLeftAction.{v,u} M N jM jN s m n a d =
      mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d := by
  have h := restrictAction (P := H) (mixedUnit.{v,u} M N jM jN) a (column H d)
    (mixedUnitAt M N jM jN a a) (mixedUnit_app.{v,u} M N jM jN a a)
  let μ := mixedMultiplicationAt.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d
  useSectionProof h μ

variable {a d : B}
variable (contact : ∀ i, leftContactDomain.{v,u} M N jN s a i ≅ leftContactCodomain.{v,u} M N jN a i)
variable (leftM : ∀ i, leftNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
variable (leftN : ∀ i, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)
variable (laws : LeftAbsorptionLaws.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN)

/-- Normalize the identity-label comparison by the unitor of the right action. -/
noncomputable def mixedPureLeftAtIdentity :
    pureLeftSection a (column H d) ⋙ mixedPureLeftAction.{v,u} M N jM jN s m n a d ≅
      pureLeftSection a (column H d) ⋙ pureLeftEvaluation a (column H d) :=
  eqToIso (mixedPureLeftAction_section.{v,u} M N jM jN s m n a d) ≪≫
    mixedLeftIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws ≪≫
    (pureLeftSection_evaluation a (column H d)).symm

/-- The left unit law on the entire tensor of the pure hom module with the mixed module at fixed outer endpoints. -/
noncomputable def mixedPureLeftIso :
    mixedPureLeftAction.{v,u} M N jM jN s m n a d ≅ pureLeftEvaluation a (column H d) := by
  let := pureLeftSection_isEquivalence a (column H d)
  exact extendAlongSection (pureLeftSection a (column H d)) _ _
    (mixedPureLeftAtIdentity.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws)

theorem mixedPureLeftIso_section :
    Functor.isoWhiskerLeft (pureLeftSection a (column H d))
      (mixedPureLeftIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws) =
      mixedPureLeftAtIdentity.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws := by
  let := pureLeftSection_isEquivalence a (column H d)
  exact extendAlongSection_restrict (pureLeftSection a (column H d)) _ _ _

theorem mixedPureLeftIso_unique
    (e : mixedPureLeftAction.{v,u} M N jM jN s m n a d ≅ pureLeftEvaluation a (column H d))
    (h : Functor.isoWhiskerLeft (pureLeftSection a (column H d)) e =
      mixedPureLeftAtIdentity.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws) :
    e = mixedPureLeftIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws := by
  let := pureLeftSection_isEquivalence a (column H d)
  exact extendAlongSection_unique (pureLeftSection a (column H d)) _ _ _ e h

end ContextualComposition.RelativeTensor.Iterated
