module
public import ContextualComposition.RelativeTensorMixedRightNativeNaturality

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
/-- Assign the checked instance at a native product without a second conversion across the nested tensor. -/
local elab "useRightComponent " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let term (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let head ← term h
  let rest ← args.mapM term
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN head rest)
  Lean.Elab.Tactic.replaceMainGoal []

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a k d : B}

/-- The chosen right-unit comparison at every retained object, with the crossing contact and absorptions supplied just at vertices. -/
@[no_expose]
noncomputable def mixedRightIdentityOnObjects
    (c : ∀ (i : B) (y : (column N d).obj ⟨op i⟩), (rightContactDomain.{v,u} M N jM s i d).obj y ≅ (rightContactCodomain.{v,u} M N jM i d).obj y)
    (l : ∀ (i : B) (x : (row M a).obj ⟨i⟩), (rightNativeAbsorption.{v,u} M jM m a i).obj x ≅ x)
    (r : ∀ (i : B) (y : (column N d).obj ⟨op i⟩), (rightNativeAbsorption.{v,u} N jN n i d).obj y ≅ y)
    (z : Tensor (row M a) (column N d)) :
    (mixedRightIdentityComposite.{v,u} M N jM jN s m n a d).obj z ≅ z := by
  obtain ⟨⟨i,x,y⟩⟩ := z
  let contact := c i y
  let first := l i x
  let second := r i y
  let atVertex := @mixedRightIdentityAt.{v,u} B _ M N jM jN s m n a i d x y
  useRightComponent atVertex contact first second

variable (contact : ∀ i, rightContactDomain.{v,u} M N jM s i d ≅ rightContactCodomain.{v,u} M N jM i d)
variable (rightM : ∀ i, rightNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
variable (rightN : ∀ i, rightNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)

/-- Evaluation on an inserted native pair gives the same isomorphism as the product comparison. -/
theorem mixedRightIdentityOnObjects_nativeComponent (z : (row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩) :
    HEq (mixedRightIdentityOnObjects.{v,u} M N jM jN s m n (a:=a) (d:=d) (fun i y => (contact i).app y)
        (fun i x => (rightM i).app x) (fun i y => (rightN i).app y) ((insertion (row M a) (column N d) k).obj z))
      ((mixedRightIdentityOnNativeProduct.{v,u} M N jM jN s m n (a:=a) (k:=k) (d:=d) (contact k) (rightM k) (rightN k)).app z) := by
  obtain ⟨x,y⟩ := z
  have result := (@mixedRightIdentityOnNativeProduct_app.{v,u} B _ M N jM jN s m n a k d (contact k) (rightM k) (rightN k) x y).symm
  useRightComponent result

private theorem nativeSquare {A C : Type*} [Category* A] [Category* C] (F : C ⥤ C) (I : A ⥤ C)
    (e : ∀ z, F.obj z ≅ z) (η : I ⋙ F ≅ I) (h : ∀ z, HEq (e (I.obj z)) (η.app z))
    {p q : A} (f : p ⟶ q) : F.map (I.map f) ≫ (e (I.obj q)).hom = (e (I.obj p)).hom ≫ I.map f := by
  rw [eq_of_heq (h q),eq_of_heq (h p)]
  exact η.hom.naturality f

/-- The chosen objectwise right unit is natural on every arrow of the native product at any middle label. -/
theorem mixedRightIdentityOnObjects_native
    {p q : (row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩} (f : p ⟶ q) :
    let I := insertion (row M a) (column N d) k
    let e := mixedRightIdentityOnObjects.{v,u} M N jM jN s m n (a:=a) (d:=d) (fun i y => (contact i).app y)
      (fun i x => (rightM i).app x) (fun i y => (rightN i).app y)
    (mixedRightIdentityComposite.{v,u} M N jM jN s m n a d).map (I.map f) ≫ (e (I.obj q)).hom =
      (e (I.obj p)).hom ≫ I.map f := by
  let F := mixedRightIdentityComposite.{v,u} M N jM jN s m n a d
  let I := insertion (row M a) (column N d) k
  let e := mixedRightIdentityOnObjects.{v,u} M N jM jN s m n (a:=a) (d:=d) (fun i y => (contact i).app y)
    (fun i x => (rightM i).app x) (fun i y => (rightN i).app y)
  let η := @mixedRightIdentityOnNativeProduct.{v,u} B _ M N jM jN s m n a k d (contact k) (rightM k) (rightN k)
  have h := @mixedRightIdentityOnObjects_nativeComponent.{v,u} B _ M N jM jN s m n a k d contact rightM rightN
  have compare := @nativeSquare ((row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩) (Tensor (row M a) (column N d)) _ _ F I
  useRightComponent compare e η h p q f

end ContextualComposition.RelativeTensor.Iterated
