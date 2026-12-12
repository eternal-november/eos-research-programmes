module
public import ContextualComposition.RelativeTensorAbsorptionVertex
public import ContextualComposition.RelativeTensorMixedLeftContractedBalance

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 175000

/-- Reuse a fully elaborated proof without re-elaborating its dependent endpoints. The kernel checks the complete term. -/
local elab "useSquareProof " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a d i j : B}

abbrev firstAbsorptionAt (p : (row M a).obj ⟨i⟩)
    (l : ((m.app ⟨i⟩).app ⟨op a⟩).toFunctor.obj (rowInputM M jM p) ≅ p) :=
  eqToIso (firstUnitPair_value.{v,u} M jM m p) ≪≫ l

/-- The naturality equation for two specified components of an endofunctor comparison. -/
abbrev absorptionNaturality {T : Type*} [Category* T] (F : T ⥤ T) {z w : T}
    (g : z ⟶ w) (l : F.obj z ≅ z) (r : F.obj w ≅ w) : Prop :=
  F.map g ≫ r.hom = l.hom ≫ g

private theorem restoreSquare {T : Type*} [Category* T] (F : T ⥤ T) {z w : T} (f : z ⟶ w)
    {a b : T} (g : a ⟶ b) (l : F.obj z ≅ z) (r : F.obj w ≅ w)
    (p : F.obj z = a) (q : F.obj w = b) (L : a ≅ z) (R : b ≅ w)
    (hl : l = eqToIso p ≪≫ L) (hr : r = eqToIso q ≪≫ R)
    (im : OuterRow.pack (F.map f) = OuterRow.pack g)
    (eq : g ≫ R.hom = L.hom ≫ f) : absorptionNaturality F f l r := by
  subst l; subst r
  exact absorption_square_of_transport (F.map f) g f p q L R im eq

/-- Naturality at a retained balance for the original mixed left-identity composite and the original vertex comparison. -/
theorem mixedLeftIdentityAt_balance (f : i ⟶ j) (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)
    (c : beforeContact.{v,u} M N jN s x ≅ afterContact.{v,u} M N jN x)
    (c' : beforeContact.{v,u} M N jN s ((forward (row M a) f).obj x) ≅ afterContact.{v,u} M N jN ((forward (row M a) f).obj x))
    (l : ((m.app ⟨i⟩).app ⟨op a⟩).toFunctor.obj (rowInputM.{v,u} M jM (a := a) (k := i) x) ≅ x)
    (l' : ((m.app ⟨j⟩).app ⟨op a⟩).toFunctor.obj (rowInputM.{v,u} M jM (a := a) (k := j) ((forward (row M a) f).obj x)) ≅ (forward (row M a) f).obj x)
    (r : ((n.app ⟨d⟩).app ⟨op i⟩).toFunctor.obj (rowInputN.{v,u} N jN (k := i) (d := d) ((backward (column N d) f).obj y)) ≅ (backward (column N d) f).obj y)
    (r' : ((n.app ⟨d⟩).app ⟨op j⟩).toFunctor.obj (rowInputN.{v,u} N jN (k := j) (d := d) y) ≅ y)
    (contact : ContactSquare.{v,u} M N jN s f x c c')
    (left : FirstAbsorptionSquare.{v,u} M jM (rowMultiplication.{max u v,u,max u v,max u v} M m a) f x
      (firstAbsorptionAt.{v,u} M jM m x l) (firstAbsorptionAt.{v,u} M jM m ((forward (row M a) f).obj x) l'))
    (right : SecondAbsorptionSquare.{v,u} N jN (n.app ⟨d⟩) f y r r') :
    let x' := (forward (row M a) f).obj x
    let y' := (backward (column N d) f).obj y
    let e := mixedLeftIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) x y' (nativeRetained.{v,u} M N (a := a) (k := i) (d := d) x y') rfl c l r
    let e' := mixedLeftIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := j) x' y (nativeRetained.{v,u} M N (a := a) (k := j) (d := d) x' y) rfl c' l' r'
    let g := (balancing (row M a) (column N d) f x y).hom
    absorptionNaturality (T := (Tensor (row M a) (column N d))) (mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d)
      (z := nativeRetained.{v,u} M N (a := a) (k := i) (d := d) x y')
      (w := nativeRetained.{v,u} M N (a := a) (k := j) (d := d) x' y) g e e' := by
  let x' := (forward (row M a) f).obj x
  let y' := (backward (column N d) f).obj y
  let P := rowMultiplication.{max u v,u,max u v,max u v} M m a
  let Q := n.app ⟨d⟩
  let l₀ := firstAbsorptionAt.{v,u} M jM m x l
  let l₁ := firstAbsorptionAt.{v,u} M jM m x' l'
  let z := (balancing (row M a) (column N d) f x y).hom
  let F := mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d
  let W := (exposeMiddle (row M a) M N (column N d)).inverse ⋙ mapBoth P Q
  let g := W.map (framedCrossing.{v,u} M N jM jN s f x y)
  have im := mixedLeftIdentityComposite_balance.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) (l := j) f x y
  have eq := absorbedVertex_square.{v,u} M N jM jN (a := a) (d := d) (i := i) (j := j) P Q s f x y c c' l₀ l₁ r r' contact left right
  have p := mixedLeft_absorptionSource.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) x y'
  have q := mixedLeft_absorptionSource.{v,u} M N jM jN s m n (a := a) (d := d) (k := j) x' y
  let L := absorbedVertex.{v,u} M N jM jN (a := a) (d := d) (i := i) P Q s x y' c l₀ r
  let R := absorbedVertex.{v,u} M N jM jN (a := a) (d := d) (i := j) P Q s x' y c' l₁ r'
  have el := mixedLeftIdentityAt_absorbed.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) x y' c l r
  have er := mixedLeftIdentityAt_absorbed.{v,u} M N jM jN s m n (a := a) (k := j) (d := d) x' y c' l' r'
  let vi := nativeRetained.{v,u} M N (a := a) (d := d) (k := i) x y'
  let vj := nativeRetained.{v,u} M N (a := a) (d := d) (k := j) x' y
  let li := mixedLeftIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) x y' vi rfl c l r
  let rj := mixedLeftIdentityAt.{v,u} M N jM jN s m n (a := a) (d := d) (k := j) x' y vj rfl c' l' r'
  have step := @restoreSquare (Tensor (row M a) (column N d)) _ F vi vj z
    (W.obj ((frameRow (row M a) (middleComposite M N) (column N d) (nativeUnitValue jM (𝟙 a)) i y').obj (beforeContact.{v,u} M N jN s x)))
    (W.obj ((frameRow (row M a) (middleComposite M N) (column N d) (nativeUnitValue jM (𝟙 a)) j y).obj (beforeContact.{v,u} M N jN s x')))
  useSquareProof step g li rj p q L R el er im eq

end ContextualComposition.RelativeTensor.Iterated
