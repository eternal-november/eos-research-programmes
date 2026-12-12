module
public import ContextualComposition.RelativeTensorMixedLeftUnitLaws
public import ContextualComposition.RelativeTensorMixedLeftNativeComparison

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 100000
universe uI vI uF vF uG vG
/-- Natural comparisons on the native products and the balance squares determine the comparison on the full quotient. -/
def isoOfProductSquares {I : Type uI} [Category.{vI} I] {F : LocallyDiscrete I ⥤ᵖ Cat.{vF,uF}}
    {G : LocallyDiscrete Iᵒᵖ ⥤ᵖ Cat.{vG,uG}} (H : Tensor F G ⥤ Tensor F G) (e : ∀ z, H.obj z ≅ z)
    (native : ∀ {i : I} {p q : F.obj ⟨i⟩ × G.obj ⟨op i⟩} (f : p ⟶ q),
      H.map ((insertion F G i).map f) ≫ (e ((insertion F G i).obj q)).hom =
        (e ((insertion F G i).obj p)).hom ≫ (insertion F G i).map f)
    (slide : ∀ {i j : I} (u : i ⟶ j) (x : F.obj ⟨i⟩) (y : G.obj ⟨op j⟩),
      absorptionNaturality H (balancing F G u x y).hom
        (e ((insertion F G i).obj (x,(backward G u).obj y))) (e ((insertion F G j).obj ((forward F u).obj x,y)))) :
    H ≅ 𝟭 (Tensor F G) :=
  isoOfGenerators (H := H) (K := 𝟭 (Tensor F G)) e (fun f g => native (productMap f g)) (fun u x y => slide u x y)

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a d : B}
variable (contact : ∀ i, leftContactDomain.{v,u} M N jN s a i ≅ leftContactCodomain.{v,u} M N jN a i)
variable (leftM : ∀ i, leftNativeAbsorption.{v,u} M jM m a i ≅ 𝟭 _)
variable (leftN : ∀ i, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)

variable (laws : LeftAbsorptionLaws.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN)

/-- Left multiplication by the mixed unit at the identity label is naturally isomorphic to the identity on the full retained tensor. -/
noncomputable def mixedLeftIdentityIso :
    mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d ≅ 𝟭 (Tensor (row M a) (column N d)) :=
  isoOfProductSquares (F := row M a) (G := column N d) (mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d)
    (mixedLeftIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
      (fun k p => (contact k).app p) (fun k p => (leftM k).app p) (fun k q => (leftN k).app q))
    (fun {k} {_ _} f => mixedLeftIdentityOnObjects_native.{v,u} M N jM jN s m n (a := a) (k := k) (d := d) contact leftM leftN f)
    (fun f x y => mixedLeftIdentityOnObjects_balance.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws f x y)

theorem mixedLeftIdentityIso_app (z : Tensor (row M a) (column N d)) :
    (mixedLeftIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws).hom.app z =
      (mixedLeftIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
        (fun k p => (contact k).app p) (fun k p => (leftM k).app p) (fun k q => (leftN k).app q) z).hom := rfl

/-- Reuse a fully elaborated proof without re-elaborating its dependent endpoints. The kernel checks the complete term. -/
local elab "useRestriction " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

private theorem recoverNativeProduct {A C : Type*} [Category* A] [Category* C]
    (F : C ⥤ C) (I : A ⥤ C) (e : F ≅ 𝟭 C) (c : ∀ z, F.obj z ≅ z)
    (app : ∀ z, e.hom.app z = (c z).hom) (native : I ⋙ F ≅ I)
    (matched : ∀ p, HEq (c (I.obj p)) (native.app p)) :
    Functor.isoWhiskerLeft I e = native := by
  apply Iso.ext; apply NatTrans.ext; funext p
  exact (app (I.obj p)).trans (congrArg Iso.hom (eq_of_heq (matched p)))

/-- The quotient isomorphism recovers the original natural isomorphism on every native product. -/
theorem mixedLeftIdentityIso_restrict (i : B) :
    Functor.isoWhiskerLeft (insertion (row M a) (column N d) i)
      (mixedLeftIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws) =
    mixedLeftIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (d := d) (k := i) (contact i) (leftM i) (leftN i) := by
  let I := insertion (row M a) (column N d) i
  let F := mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d
  let e := mixedLeftIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws
  let c := mixedLeftIdentityOnObjects.{v,u} M N jM jN s m n (a := a) (d := d)
    (fun k p => (contact k).app p) (fun k p => (leftM k).app p) (fun k q => (leftN k).app q)
  let η := mixedLeftIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) (contact i) (leftM i) (leftN i)
  have app := mixedLeftIdentityIso_app.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws
  have matched := mixedLeftIdentityOnObjects_nativeComponent.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) contact leftM leftN
  have recover := @recoverNativeProduct ((row M a).obj ⟨i⟩ × (column N d).obj ⟨op i⟩) (Tensor (row M a) (column N d)) _ _ F I
  useRestriction recover e c app η matched

private theorem uniqueFromProducts {I : Type uI} [Category.{vI} I] {F : LocallyDiscrete I ⥤ᵖ Cat.{vF,uF}}
    {G : LocallyDiscrete Iᵒᵖ ⥤ᵖ Cat.{vG,uG}} (H : Tensor F G ⥤ Tensor F G)
    (c : ∀ i, insertion F G i ⋙ H ≅ insertion F G i) (l r : H ≅ 𝟭 (Tensor F G))
    (hl : ∀ i, Functor.isoWhiskerLeft (insertion F G i) l = c i)
    (hr : ∀ i, Functor.isoWhiskerLeft (insertion F G i) r = c i) : l = r := by
  apply Iso.ext; apply NatTrans.ext; funext z
  obtain ⟨⟨i,x,y⟩⟩ := z
  exact NatTrans.congr_app (congrArg Iso.hom ((hl i).trans (hr i).symm)) (x,y)

/-- The native product comparisons determine the quotient comparison uniquely. -/
theorem mixedLeftIdentityIso_unique
    (e : mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d ≅ 𝟭 (Tensor (row M a) (column N d)))
    (he : ∀ i, Functor.isoWhiskerLeft (insertion (row M a) (column N d) i) e =
      mixedLeftIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) (contact i) (leftM i) (leftN i)) :
    e = mixedLeftIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws := by
  let H := mixedLeftIdentityComposite.{v,u} M N jM jN s m n a d
  let c (i : B) := mixedLeftIdentityOnNativeProduct.{v,u} M N jM jN s m n (a := a) (k := i) (d := d) (contact i) (leftM i) (leftN i)
  let r := mixedLeftIdentityIso.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws
  have hr := mixedLeftIdentityIso_restrict.{v,u} M N jM jN s m n (a := a) (d := d) contact leftM leftN laws
  have unq := uniqueFromProducts (F := row M a) (G := column N d) H
  useRestriction unq c e r he hr

end ContextualComposition.RelativeTensor.Iterated
