module
public import ContextualComposition.RelativeTensorMixedLeftNativeNaturality
import all ContextualComposition.RelativeTensorMixedLeftNativeNaturality
import all ContextualComposition.RelativeTensorMixedLeftIdentity

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option maxHeartbeats 300000

private theorem pasteNativeLeftIdentity_app_iso
    {X Y P E D C : Type*}
    [Category* X] [Category* Y] [Category* P] [Category* E] [Category* D] [Category* C]
    (U I : X × Y ⥤ C) (V : P × Y ⥤ E) (E₀ : D ≌ E) (Q : D ⥤ C)
    (G₀ G₁ : X ⥤ P) (W : X × Y ⥤ D) (L₁ : X ⥤ X) (L₂ : Y ⥤ Y)
    (source : U = (G₀.prod (𝟭 Y)) ⋙ V ⋙ E₀.inverse ⋙ Q)
    (contact : G₀ ≅ G₁)
    (decode : (G₁.prod (𝟭 Y)) ⋙ V = W ⋙ E₀.functor)
    (contract : W ⋙ Q = (L₁.prod L₂) ⋙ I)
    (left₁ : L₁ ≅ 𝟭 X) (left₂ : L₂ ≅ 𝟭 Y) (z : X × Y) :
    HEq ((pasteNativeLeftIdentity U I V E₀ Q G₀ G₁ W L₁ L₂ source contact decode contract left₁ left₂).app z) (
      eqToIso (Functor.congr_obj source z) ≪≫
      Q.mapIso (E₀.inverse.mapIso ((CategoryTheory.Prod.sectL P z.2 ⋙ V).mapIso (contact.app z.1))) ≪≫
      Q.mapIso ((E₀.inverse.mapIso (eqToIso (Functor.congr_obj decode z).symm).symm) ≪≫ E₀.unitIso.symm.app (W.obj z)) ≪≫
      eqToIso (Functor.congr_obj contract z) ≪≫
      I.mapIso ((left₁.app z.1).prod (left₂.app z.2)) ≪≫ eqToIso rfl) := by
  apply heq_of_eq
  apply Iso.ext
  change (pasteNativeLeftIdentity U I V E₀ Q G₀ G₁ W L₁ L₂ source contact decode contract left₁ left₂).hom.app z = _
  simp only [pasteNativeLeftIdentity, Trans.trans, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.mapIso_hom,
    Iso.symm_hom, eqToIso.hom, eqToHom_app, Functor.comp_map, Functor.map_comp, eqToHom_refl,
    Category.comp_id, Category.assoc]
  rfl

/-- Apply a checked categorical identity to already elaborated local arguments. -/
local elab "useComponentProof " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let term (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← term h
  let terms ← args.mapM term
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a k d : B}

/-- The native product comparison is the original retained-object comparison, using the same contact and left-absorption components. -/
theorem mixedLeftIdentityAt_nativeProduct
    (contact : leftContactDomain.{v,u} M N jN s a k ≅ leftContactCodomain.{v,u} M N jN a k)
    (left₁ : leftNativeAbsorption.{v,u} M jM m a k ≅ 𝟭 _)
    (left₂ : leftNativeAbsorption.{v,u} N jN n k d ≅ 𝟭 _)
    (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op k⟩) :
    HEq ((@Iso.app.{max u v,max u v,max u v,max u v}
  ((row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩) _ (Tensor (row M a) (column N d)) _
  (insertion (row M a) (column N d) k ⋙ mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d)
  (insertion (row M a) (column N d) k)) (@mixedLeftIdentityOnNativeProduct.{v,u} B _ M N jM jN s m n a k d contact left₁ left₂) (x,y))
      (mixedLeftIdentityAt.{v,u} M N jM jN s m n (a := a) (k := k) (d := d) x y (nativeRetained M N (a := a) (k := k) (d := d) x y) rfl
        ((@Iso.app.{max u v,max u v,max u v,max u v}
  ((row M a).obj ⟨k⟩) _ (Tensor (row M a) (column N k)) _
  (leftContactDomain.{v,u} M N jN s a k) (leftContactCodomain.{v,u} M N jN a k)) contact x) ((@Iso.app.{max u v,max u v,max u v,max u v}
  ((row M a).obj ⟨k⟩) _ ((row M a).obj ⟨k⟩) _ (leftNativeAbsorption.{v,u} M jM m a k) (𝟭 _)) left₁ x) ((@Iso.app.{max u v,max u v,max u v,max u v}
  ((column N d).obj ⟨op k⟩) _ ((column N d).obj ⟨op k⟩) _ (leftNativeAbsorption.{v,u} N jN n k d) (𝟭 _)) left₂ y)) := by
  let I := insertion (row M a) (column N d) k
  let U := I ⋙ mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d
  let P := nativeLeftPayload.{v,u} M N jM M N a k d
  let E := exposeMiddle (row M a) M N (column N d)
  let Q := mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)
  let G₀ := leftContactDomain.{v,u} M N jN s a k
  let G₁ := leftContactCodomain.{v,u} M N jN a k
  let W := nativeLeftOpposedTarget.{v,u} M N jM jN a k d
  let L₁ := leftNativeAbsorption.{v,u} M jM m a k
  let L₂ := leftNativeAbsorption.{v,u} N jN n k d
  have hS := nativeLeft_sourceBoundary.{v,u} M N jM jN s m n (a := a) (k := k) (d := d)
  have hD := (nativeLeft_decodeFunctor.{v,u} M N jM jN (a := a) (k := k) (d := d)).symm
  have hC := nativeLeft_contractBoundary.{v,u} M N jM jN m n (a := a) (k := k) (d := d)
  let z := (x,y)
  have reduce := @pasteNativeLeftIdentity_app_iso ((row M a).obj ⟨k⟩) ((column N d).obj ⟨op k⟩)
    (Tensor (row M a) (column N k)) (innerLeft (row M a) M N (column N d))
    (opposedPairs (row M a) M N (column N d)) (Tensor (row M a) (column N d)) _ _ _ _ _ _
    U I P E Q G₀ G₁ W L₁ L₂
  useComponentProof reduce hS contact hD hC left₁ left₂ z


/-- Restricting the original choice on all retained objects to a native product gives the specified product comparison there. -/
theorem mixedLeftIdentityOnObjects_nativeComponent
    (contact : ∀ i, leftContactDomain.{v,u} M N jN s a i ≅ leftContactCodomain.{v,u} M N jN a i)
    (left₁ : ∀ i, leftNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
    (left₂ : ∀ i, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)
    (z : (row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩) :
    HEq (mixedLeftIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d) (fun i x => (contact i).app x)
        (fun i x => (left₁ i).app x) (fun i y => (left₂ i).app y)
        ((insertion (row M a) (column N d) k).obj z))
      ((mixedLeftIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (k := k) (d := d)
        (contact k) (left₁ k) (left₂ k)).app z) := by
  obtain ⟨x,y⟩ := z
  have matched := @mixedLeftIdentityAt_nativeProduct.{v,u} B _ M N jM jN s m n a k d (contact k) (left₁ k) (left₂ k) x y
  have result := HEq.symm matched
  useComponentProof result

private theorem square_of_components {A C : Type*} [Category* A] [Category* C] (F : C ⥤ C) (I : A ⥤ C)
    (e : ∀ z, F.obj z ≅ z) (η : I ⋙ F ≅ I) (matched : ∀ z, HEq (e (I.obj z)) (η.app z))
    {p q : A} (f : p ⟶ q) : F.map (I.map f) ≫ (e (I.obj q)).hom = (e (I.obj p)).hom ≫ I.map f := by
  rw [eq_of_heq (matched q),eq_of_heq (matched p)]
  exact η.hom.naturality f

/-- Naturality on arbitrary native product arrows for the chosen retained-object mixed left unit. -/
theorem mixedLeftIdentityOnObjects_native
    (contact : ∀ i, leftContactDomain.{v,u} M N jN s a i ≅ leftContactCodomain.{v,u} M N jN a i)
    (left₁ : ∀ i, leftNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
    (left₂ : ∀ i, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)
    {p q : (row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩} (f : p ⟶ q) :
    let I := insertion (row M a) (column N d) k
    let e := mixedLeftIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d) (fun i x => (contact i).app x)
      (fun i x => (left₁ i).app x) (fun i y => (left₂ i).app y)
    (mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d).map (I.map f) ≫ (e (I.obj q)).hom =
      (e (I.obj p)).hom ≫ I.map f := by
  let F := mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d
  let I := insertion (row M a) (column N d) k
  let e := mixedLeftIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d) (fun i x => (contact i).app x)
    (fun i x => (left₁ i).app x) (fun i y => (left₂ i).app y)
  let η := @mixedLeftIdentityOnNativeProduct.{v,u} B _ M N jM jN s m n a k d (contact k) (left₁ k) (left₂ k)
  have matched := @mixedLeftIdentityOnObjects_nativeComponent.{v,u} B _ M N jM jN s m n a k d contact left₁ left₂
  have recover := @square_of_components ((row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩)
    (Tensor (row M a) (column N d)) _ _ F I
  useComponentProof recover e η matched p q f

end ContextualComposition.RelativeTensor.Iterated
