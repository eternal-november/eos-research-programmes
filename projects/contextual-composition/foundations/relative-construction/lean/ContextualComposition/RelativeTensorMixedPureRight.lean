module
public import ContextualComposition.RelativeTensorMixedRightIdentity
public import ContextualComposition.RelativeTensorPureLeftSection

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

section Section
universe v u vX uX
variable {B : Type u} [Category.{v} B]

/-- The identity-labelled section is the inverse functor of the actual right representable unitor. -/
theorem pureRightSection_isEquivalence (d : B) (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX}) :
    (RightUnit.sectionFunctor d X).IsEquivalence :=
  (RightUnit.equivalence d X).isEquivalence_inverse

/-- The supplied strong unit maps the right identity label to its actual native value and preserves all arrows of the other factor. -/
theorem pureRightSection_unit {P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v,v})}
    (j : unitModule B ⟶ P) (d : B) (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX}) :
    RightUnit.sectionFunctor d X ⋙ mapSecond (F := X) (j.app ⟨d⟩) =
      CategoryTheory.Prod.sectL (X.obj ⟨d⟩) (((j.app ⟨d⟩).app ⟨op d⟩).toFunctor.obj (Discrete.mk (𝟙 d))) ⋙
        insertion X (column P d) d := by
  fapply Functor.ext
  · intro x; rfl
  · intro x y f
    simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
    have h := Second.on_native (F := X) (i := d) (j.app ⟨d⟩) f (𝟙 (Discrete.mk (𝟙 d)))
    rw [Functor.map_id] at h
    exact h
end Section

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
local notation "H" => middleComposite M N

/-- At arbitrary output-side pure labels apply the actual mixed unit to the second factor, then multiply. -/
noncomputable def mixedPureRightAction (a d : B) :
    Tensor (row H a) (RightUnit.represented d) ⥤ (column H d).obj ⟨op a⟩ :=
  mapSecond (F := row H a) ((mixedUnit.{v,u} M N jM jN).app ⟨d⟩) ⋙
    mixedMultiplicationAt.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d

private theorem restrictRightAction {P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})}
    (j : unitModule B ⟶ P) (d : B) (X : LocallyDiscrete B ⥤ᵖ Cat.{max u v,max u v})
    (J : Discrete (d ⟶ d) ⥤ (column P d).obj ⟨op d⟩) (h : HEq (((j.app ⟨d⟩).app ⟨op d⟩).toFunctor) J)
    (μ : Tensor X (column P d) ⥤ X.obj ⟨d⟩) :
    RightUnit.sectionFunctor d X ⋙ (mapSecond (F := X) (j.app ⟨d⟩) ⋙ μ) =
      (CategoryTheory.Prod.sectL (X.obj ⟨d⟩) (J.obj (Discrete.mk (𝟙 d))) ⋙ insertion X (column P d) d) ⋙ μ := by
  have e : (((j.app ⟨d⟩).app ⟨op d⟩).toFunctor) = J := eq_of_heq h
  subst J
  exact congrArg (· ⋙ μ) (pureRightSection_unit j d X)

/-- Apply already elaborated local data without repeating conversion at the nested tensor endpoints. -/
local elab "useRightSection " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let term (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let head ← term h
  let rest ← args.mapM term
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN head rest)
  Lean.Elab.Tactic.replaceMainGoal []

/-- Restriction to the identity label recovers the actual right-identity composite on both objects and arrows. -/
theorem mixedPureRightAction_section (a d : B) :
    RightUnit.sectionFunctor d (row H a) ⋙ mixedPureRightAction.{v,u} M N jM jN s m n a d =
      mixedRightIdentityComposite.{v,u} M N jM jN s m n a d :=
  by
    have h := restrictRightAction (P := H) (mixedUnit.{v,u} M N jM jN) d (row H a)
      (mixedUnitAt M N jM jN d d) (mixedUnit_app.{v,u} M N jM jN d d)
    let μ := mixedMultiplicationAt.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d
    useRightSection h μ

variable {a d : B}
variable (e : mixedRightIdentityComposite.{v,u} M N jM jN s m n a d ≅ 𝟭 (Tensor (row M a) (column N d)))

/-- Normalize the right-identity comparison by the actual section/evaluation unit of the covariant action. -/
noncomputable def mixedPureRightAtIdentity :
    RightUnit.sectionFunctor d (row H a) ⋙ mixedPureRightAction.{v,u} M N jM jN s m n a d ≅
    RightUnit.sectionFunctor d (row H a) ⋙ RightUnit.evaluation d (row H a) :=
  eqToIso (mixedPureRightAction_section.{v,u} M N jM jN s m n a d) ≪≫ e ≪≫ (RightUnit.sectionEvaluation d (row H a)).symm

/-- Extend a supplied identity-label isomorphism to the whole H ⊙ I fibre at the fixed outer endpoints. -/
noncomputable def mixedPureRightIso : mixedPureRightAction.{v,u} M N jM jN s m n a d ≅ RightUnit.evaluation d (row H a) := by
  let := pureRightSection_isEquivalence d (row H a)
  exact extendAlongSection (RightUnit.sectionFunctor d (row H a)) _ _ (mixedPureRightAtIdentity.{v,u} M N jM jN s m n e)

theorem mixedPureRightIso_section :
    Functor.isoWhiskerLeft (RightUnit.sectionFunctor d (row H a)) (mixedPureRightIso.{v,u} M N jM jN s m n e) =
      mixedPureRightAtIdentity.{v,u} M N jM jN s m n e := by
  let := pureRightSection_isEquivalence d (row H a)
  exact extendAlongSection_restrict (RightUnit.sectionFunctor d (row H a)) _ _ _

theorem mixedPureRightIso_unique
    (k : mixedPureRightAction.{v,u} M N jM jN s m n a d ≅ RightUnit.evaluation d (row H a))
    (hk : Functor.isoWhiskerLeft (RightUnit.sectionFunctor d (row H a)) k = mixedPureRightAtIdentity.{v,u} M N jM jN s m n e) :
    k = mixedPureRightIso.{v,u} M N jM jN s m n e := by
  let := pureRightSection_isEquivalence d (row H a)
  exact extendAlongSection_unique (RightUnit.sectionFunctor d (row H a)) _ _ _ k hk

end ContextualComposition.RelativeTensor.Iterated
