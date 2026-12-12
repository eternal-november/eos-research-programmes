module
public import ContextualComposition.RelativeTensorMixedRightIdentity
import all ContextualComposition.RelativeTensorMixedRightIdentity
import all ContextualComposition.RelativeTensorMixedLeftNativeNaturality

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
variable {a k d : B}

/-- Apply already elaborated local arguments without repeating conversion on the full four-factor carriers. The kernel checks the resulting term. -/
local elab "applyRightUnit " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let term (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let head ← term h
  let rest ← args.mapM term
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN head rest)
  Lean.Elab.Tactic.replaceMainGoal []

section Pasting
universe w
variable {X Y P D E C : Type w} [Category.{w} X] [Category.{w} Y] [Category.{w} P]
  [Category.{w} D] [Category.{w} E] [Category.{w} C]

/-- The functors and verified boundaries at a fixed native product, shared by the vertex and natural constructions. -/
private structure RightFrame (X Y P D E C : Type w) [Category.{w} X] [Category.{w} Y] [Category.{w} P]
    [Category.{w} D] [Category.{w} E] [Category.{w} C] where
  actual : X × Y ⥤ C
  insert : X × Y ⥤ C
  payload : X × P ⥤ E
  expose : D ≌ E
  contract : D ⥤ C
  opposed : X × Y ⥤ D
  before : Y ⥤ P
  after : Y ⥤ P
  absorbX : X ⥤ X
  absorbY : Y ⥤ Y
  sourceEq : actual = ((𝟭 X).prod before) ⋙ payload ⋙ expose.inverse ⋙ contract
  decodeEq : ((𝟭 X).prod after) ⋙ payload = opposed ⋙ expose.functor
  contractEq : opposed ⋙ contract = (absorbX.prod absorbY) ⋙ insert

private def rightAt (F : RightFrame X Y P D E C) (z : X × Y)
    (c : F.before.obj z.2 ≅ F.after.obj z.2) (l : F.absorbX.obj z.1 ≅ z.1) (r : F.absorbY.obj z.2 ≅ z.2) :
    F.actual.obj z ≅ F.insert.obj z :=
  eqToIso (Functor.congr_obj F.sourceEq z) ≪≫
    F.contract.mapIso (F.expose.inverse.mapIso (F.payload.mapIso ((Iso.refl z.1).prod c))) ≪≫
    F.contract.mapIso (F.expose.inverse.mapIso (eqToIso (Functor.congr_obj F.decodeEq z)) ≪≫ F.expose.unitIso.symm.app (F.opposed.obj z)) ≪≫
    eqToIso (Functor.congr_obj F.contractEq z) ≪≫ F.insert.mapIso (l.prod r)

private def rightPaste (F : RightFrame X Y P D E C)
    (c : F.before ≅ F.after) (l : F.absorbX ≅ 𝟭 X) (r : F.absorbY ≅ 𝟭 Y) : F.actual ≅ F.insert :=
  calc
    F.actual ≅ ((𝟭 X).prod F.before) ⋙ F.payload ⋙ F.expose.inverse ⋙ F.contract := eqToIso F.sourceEq
    _ ≅ ((𝟭 X).prod F.after) ⋙ F.payload ⋙ F.expose.inverse ⋙ F.contract := Functor.isoWhiskerRight (NatIso.prod (Iso.refl _) c) _
    _ ≅ (((𝟭 X).prod F.after) ⋙ F.payload) ⋙ F.expose.inverse ⋙ F.contract := eqToIso rfl
    _ ≅ (F.opposed ⋙ F.expose.functor) ⋙ F.expose.inverse ⋙ F.contract := Functor.isoWhiskerRight (eqToIso F.decodeEq) _
    _ ≅ (F.opposed ⋙ (F.expose.functor ⋙ F.expose.inverse)) ⋙ F.contract := eqToIso rfl
    _ ≅ (F.opposed ⋙ 𝟭 D) ⋙ F.contract := Functor.isoWhiskerRight (Functor.isoWhiskerLeft F.opposed F.expose.unitIso.symm) F.contract
    _ ≅ F.opposed ⋙ F.contract := eqToIso rfl
    _ ≅ (F.absorbX.prod F.absorbY) ⋙ F.insert := eqToIso F.contractEq
    _ ≅ ((𝟭 X).prod (𝟭 Y)) ⋙ F.insert := Functor.isoWhiskerRight (NatIso.prod l r) F.insert
    _ ≅ F.insert := eqToIso rfl

private theorem rightPaste_app (F : RightFrame X Y P D E C)
    (c : F.before ≅ F.after) (l : F.absorbX ≅ 𝟭 X) (r : F.absorbY ≅ 𝟭 Y) (z : X × Y) :
    (rightPaste F c l r).app z = rightAt F z (c.app z.2) (l.app z.1) (r.app z.2) := by
  apply Iso.ext
  change (rightPaste F c l r).hom.app z = _
  simp only [rightAt, rightPaste, Trans.trans, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.mapIso_hom, Iso.symm_hom,
    eqToIso.hom, eqToHom_app, Functor.comp_map, Functor.map_comp, eqToHom_refl, Category.comp_id, Category.assoc]
  rfl

private def rightProduct (F : RightFrame X Y P D E C)
    (c : F.before ≅ F.after) (l : F.absorbX ≅ 𝟭 X) (r : F.absorbY ≅ 𝟭 Y) : F.actual ≅ F.insert :=
  NatIso.ofComponents (fun z => rightAt F z (c.app z.2) (l.app z.1) (r.app z.2)) (by
    intro p q f
    rw [← rightPaste_app F c l r p,← rightPaste_app F c l r q]
    exact (rightPaste F c l r).hom.naturality f)

private theorem rightProduct_component (F : RightFrame X Y P D E C) (c : F.before ≅ F.after) (l : F.absorbX ≅ 𝟭 X) (r : F.absorbY ≅ 𝟭 Y) (z : X × Y) :
    HEq ((rightProduct F c l r).app z) (rightAt F z (c.app z.2) (l.app z.1) (r.app z.2)) := HEq.rfl

end Pasting

set_option maxHeartbeats 240000 in
private noncomputable def actualRightFrame (a k d : B) : RightFrame
    ((row M a).obj ⟨k⟩) ((column N d).obj ⟨op k⟩) (Tensor (row M k) (column N d))
    (opposedPairs (row M a) M N (column N d)) (innerLeft (row M a) M N (column N d)) (Tensor (row M a) (column N d)) where
  actual := insertion (row M a) (column N d) k ⋙ mixedRightIdentityComposite.{v,u} M N jM jN s m n a d
  insert := insertion (row M a) (column N d) k
  payload := rightPayload.{v,u} M N jN M N a k d
  expose := exposeMiddle (row M a) M N (column N d)
  contract := mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)
  opposed := rightTarget.{v,u} M N jM jN a k d
  before := rightContactDomain.{v,u} M N jM s k d
  after := rightContactCodomain.{v,u} M N jM k d
  absorbX := rightNativeAbsorption.{v,u} M jM m a k
  absorbY := rightNativeAbsorption.{v,u} N jN n k d
  sourceEq := rightSourceBoundary.{v,u} M N jM jN s m n
  decodeEq := (rightDecode.{v,u} M N jM jN).symm
  contractEq := rightContract.{v,u} M N jM jN m n

set_option maxHeartbeats 280000 in
/-- Right multiplication at an individual retained vertex uses just its crossing contact and two one-sided right absorptions. -/
@[no_expose]
noncomputable def mixedRightIdentityAt (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op k⟩)
    (c : (rightContactDomain.{v,u} M N jM s k d).obj y ≅ (rightContactCodomain.{v,u} M N jM k d).obj y)
    (l : (rightNativeAbsorption.{v,u} M jM m a k).obj x ≅ x) (r : (rightNativeAbsorption.{v,u} N jN n k d).obj y ≅ y) :
    (mixedRightIdentityComposite.{v,u} M N jM jN s m n a d).obj (nativeRetained.{v,u} M N (a:=a) (k:=k) (d:=d) x y) ≅
      nativeRetained.{v,u} M N (a:=a) (k:=k) (d:=d) x y :=
  by
    let F := actualRightFrame.{v,u} M N jM jN s m n a k d
    let z := (x,y)
    let build := @rightAt.{max u v} ((row M a).obj ⟨k⟩) ((column N d).obj ⟨op k⟩)
      (Tensor (row M k) (column N d)) (opposedPairs (row M a) M N (column N d))
      (innerLeft (row M a) M N (column N d)) (Tensor (row M a) (column N d)) _ _ _ _ _ _ F
    applyRightUnit build z c l r

set_option maxHeartbeats 280000 in
/-- Right multiplication by the actual mixed unit recovers insertion naturally on simultaneous native product arrows. -/
@[no_expose]
noncomputable def mixedRightIdentityOnNativeProduct
    (c : rightContactDomain.{v,u} M N jM s k d ≅ rightContactCodomain.{v,u} M N jM k d)
    (l : rightNativeAbsorption.{v,u} M jM m a k ≅ 𝟭 _)
    (r : rightNativeAbsorption.{v,u} N jN n k d ≅ 𝟭 _) :
    insertion (row M a) (column N d) k ⋙ mixedRightIdentityComposite.{v,u} M N jM jN s m n a d ≅ insertion (row M a) (column N d) k :=
  by
    let F := actualRightFrame.{v,u} M N jM jN s m n a k d
    let build := @rightProduct.{max u v} ((row M a).obj ⟨k⟩) ((column N d).obj ⟨op k⟩)
      (Tensor (row M k) (column N d)) (opposedPairs (row M a) M N (column N d))
      (innerLeft (row M a) M N (column N d)) (Tensor (row M a) (column N d)) _ _ _ _ _ _ F
    applyRightUnit build c l r

/-- The native product isomorphism uses the chosen right-unit vertex component. -/
theorem mixedRightIdentityOnNativeProduct_app
    (c : rightContactDomain.{v,u} M N jM s k d ≅ rightContactCodomain.{v,u} M N jM k d)
    (l : rightNativeAbsorption.{v,u} M jM m a k ≅ 𝟭 _)
    (r : rightNativeAbsorption.{v,u} N jN n k d ≅ 𝟭 _)
    (x : (row M a).obj ⟨k⟩) (y : (column N d).obj ⟨op k⟩) :
    HEq ((mixedRightIdentityOnNativeProduct.{v,u} M N jM jN s m n (a:=a) (k:=k) (d:=d) c l r).app (x,y))
      (mixedRightIdentityAt.{v,u} M N jM jN s m n (a:=a) (k:=k) (d:=d) x y (c.app y) (l.app x) (r.app y)) := by
  let F := actualRightFrame.{v,u} M N jM jN s m n a k d
  let z := (x,y)
  have component := @rightProduct_component.{max u v} ((row M a).obj ⟨k⟩) ((column N d).obj ⟨op k⟩)
    (Tensor (row M k) (column N d)) (opposedPairs (row M a) M N (column N d))
    (innerLeft (row M a) M N (column N d)) (Tensor (row M a) (column N d)) _ _ _ _ _ _ F
  applyRightUnit component c l r z

end ContextualComposition.RelativeTensor.Iterated
