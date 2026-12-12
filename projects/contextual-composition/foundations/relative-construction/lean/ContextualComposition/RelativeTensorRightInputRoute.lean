module
public import ContextualComposition.RelativeTensorExposedAbsorptionInput
public import ContextualComposition.RelativeTensorRightModification
import all ContextualComposition.RelativeTensorExposedAbsorptionInput
import all ContextualComposition.RelativeTensorMixedRightBalanceExposure

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 60000

/-- Reuse elaborated terms without repeating the conversion of the tensor endpoints. The kernel checks the application. -/
local elab "useInput " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

open OuterRow (TypedArrow pack)

section
variable {C C' D D' E E' T T' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] [Category* E] [Category* E'] [Category* T] [Category* T']

private theorem packEq {x y z : E} (e : x = y) (f : y ⟶ z) :
    pack (eqToHom e ≫ f) = pack f := by subst y; simp

private theorem packPrefix {u : C ⥤ C'} {v : D ⥤ D'} {w : E ⥤ E'}
    {f : C ⥤ D} {f' : C' ⥤ D'} {g : D ⥤ E} {g' : D' ⥤ E'}
    (σ : u ⋙ f' ≅ f ⋙ v) (τ : v ⋙ g' ≅ g ⋙ w)
    (x : C) (e : f'.obj (u.obj x) = v.obj (f.obj x)) (he : σ.hom.app x = eqToHom e) :
    pack ((pasteInputSquare σ τ).hom.app x) = pack (τ.hom.app (f.obj x)) := by
  change pack (g'.map (σ.hom.app x) ≫ τ.hom.app (f.obj x)) = _
  rw [he, eqToHom_map]
  exact packEq _ _

private theorem packCrossing {u : C ⥤ C'} {v : D ⥤ D'} {w : E ⥤ E'} {t : T ⥤ T'}
    {f : C ⥤ D} {f' : C' ⥤ D'} {g : D ⥤ E} {g' : D' ⥤ E'} {q : E ⥤ T} {q' : E' ⥤ T'}
    (σ : u ⋙ f' ≅ f ⋙ v) (τ : v ⋙ g' ≅ g ⋙ w) (θ : w ⋙ q' ≅ q ⋙ t)
    (x : C) (e : f'.obj (u.obj x) = v.obj (f.obj x)) (he : σ.hom.app x = eqToHom e) :
    pack ((pasteInputSquare (pasteInputSquare σ τ) θ).hom.app x) =
      pack ((pasteInputSquare τ θ).hom.app (f.obj x)) := by
  refine Eq.trans ?_ (packPrefix σ (pasteInputSquare τ θ) x e he)
  change pack (q'.map (g'.map (σ.hom.app x) ≫ τ.hom.app (f.obj x)) ≫ θ.hom.app (g.obj (f.obj x))) =
    pack (q'.map (g'.map (σ.hom.app x)) ≫ q'.map (τ.hom.app (f.obj x)) ≫ θ.hom.app (g.obj (f.obj x)))
  rw [Functor.map_comp, Category.assoc]

private theorem packRowTransport {u : C ⥤ C'} {v : D ⥤ D'} {w : E ⥤ E'}
    {f : C ⥤ D} {f' : C' ⥤ D'} {g : D ⥤ E} {g' : D' ⥤ E'}
    (p : u ⋙ f' = f ⋙ v) (τ : v ⋙ g' ≅ g ⋙ w) (x : C) :
    pack ((pasteInputSquare (eqToIso p) τ).hom.app x) = pack (τ.hom.app (f.obj x)) :=
  packPrefix (eqToIso p) τ x (Functor.congr_obj p x) (eqToHom_app p x)

private theorem packDoubleChange {K K' : Type*} [Category* K] [Category* K']
    {u : C ⥤ C'} {v : D ⥤ D'} {w : E ⥤ E'} {t : T ⥤ T'} {r : K ⥤ K'}
    {f : C ⥤ D} {f' : C' ⥤ D'} {g : D ⥤ E} {g' : D' ⥤ E'} {q : E ⥤ T} {q' : E' ⥤ T'}
    {m : T ⥤ K} {m' : T' ⥤ K'}
    (σ : u ⋙ f' ≅ f ⋙ v) (p : v ⋙ g' = g ⋙ w) (θ : w ⋙ q' ≅ q ⋙ t) (η : t ⋙ m' ≅ m ⋙ r)
    (x : C) (hs : ∃ z : _, σ = eqToIso z) :
    pack ((pasteInputSquare (pasteInputSquare σ (pasteInputSquare (eqToIso p) θ)) η).hom.app x) =
      pack ((pasteInputSquare θ η).hom.app (g.obj (f.obj x))) := by
  obtain ⟨z,rfl⟩ := hs
  exact (packCrossing (eqToIso z) (pasteInputSquare (eqToIso p) θ) η x (Functor.congr_obj z x) (eqToHom_app z x)).trans
    (packCrossing (eqToIso p) θ η (f.obj x) (Functor.congr_obj p (f.obj x)) (eqToHom_app p (f.obj x)))

def SameInputPort {A B U : Type*} [Category* A] [Category* B] [Category* U] {F G : A ⥤ U} {P Q : B ⥤ U}
    (σ : F ≅ G) (τ : P ≅ Q) (x : A) (y : B) : Prop :=
  pack (σ.hom.app x) = pack (τ.hom.app y)

private theorem compareRoute {A A' K K' : Type*} [Category* A] [Category* A'] [Category* K] [Category* K']
    {a : A ⥤ A'} {u : C ⥤ C'} {v : D ⥤ D'} {w : E ⥤ E'} {t : T ⥤ T'} {r : K ⥤ K'}
    {s : A ⥤ C} {s' : A' ⥤ C'} {f : C ⥤ D} {f' : C' ⥤ D'} {g : D ⥤ E} {g' : D' ⥤ E'} {q : E ⥤ T} {q' : E' ⥤ T'}
    {m : T ⥤ K} {m' : T' ⥤ K'}
    (r₀ : a ⋙ s' = s ⋙ u) (σ : u ⋙ f' ≅ f ⋙ v) (p : v ⋙ g' = g ⋙ w) (θ : w ⋙ q' ≅ q ⋙ t) (η : t ⋙ m' ≅ m ⋙ r)
    (x : A) (y : E) (hs : ∃ z : _, σ = eqToIso z) (hy : g.obj (f.obj (s.obj x)) = y) :
    SameInputPort (pasteInputSquare (eqToIso r₀) (pasteInputSquare (pasteInputSquare σ (pasteInputSquare (eqToIso p) θ)) η)) (pasteInputSquare θ η) x y := by
  subst y
  exact (packRowTransport r₀ (pasteInputSquare (pasteInputSquare σ (pasteInputSquare (eqToIso p) θ)) η) x).trans (packDoubleChange σ p θ η (s.obj x) hs)
end

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a b k d : B} (f : a ⟶ b)
local notation "H" => middleComposite M N


/-- After exposing the crossing, input reindexing acts by the actual inverse mate and contraction square. -/
noncomputable def rightInputTail (d : B) :
    mapFirst (G := column N d) (firstMap (Middle.change M f.op.toLoc) H) ⋙ mixedRightContractionTail.{v,u} M N m n a d ≅
      mixedRightContractionTail.{v,u} M N m n b d ⋙ mapFirst (G := column N d) (Middle.change M f.op.toLoc) :=
  pasteInputSquare (reverseInputSquare (exposeMiddle (row M b) M N (column N d))
    (exposeMiddle (row M a) M N (column N d)) (exposeMiddleInput (Middle.change M f.op.toLoc) M N (column N d)))
    (mixedContractionInput.{max u v,u,max u v,max u v,max u v,max u v} M N m n f d)

/-- The input cell at the actual identity insertion has the same typed arrow as the decoding and contraction square at its crossed contact. -/
theorem mixedRightIdentity_inputRoute (x : (row M b).obj ⟨k⟩) (y : (column N d).obj ⟨op k⟩) :
    SameInputPort (mixedMultiplicationInput.{max u v,u,max u v,max u v,max u v,max u v} M N s m n f d) (rightInputTail.{v,u} M N m n f d)
      ((mixedRightIdentityInsertion.{v,u} M N jM jN b d).obj (nativeRetained.{v,u} M N (a := b) (k := k) (d := d) x y))
      ((frameRow (row M b) H (column N d) x d (nativeUnitValue jN (𝟙 d))).obj
          ((rightContactDomain.{v,u} M N jM s k d).obj y)) := by
  let z := nativeRetained.{v,u} M N (a := b) (k := k) (d := d) x y
  let q := (mixedRightIdentityInsertion.{v,u} M N jM jN b d).obj z
  let y₀ := (frameRow (row M b) H (column N d) x d (nativeUnitValue jN (𝟙 d))).obj ((rightContactDomain.{v,u} M N jM s k d).obj y)
  let t := Middle.change M f.op.toLoc
  let r₀ := rightRow_change M N f.op.toLoc (column H d)
  let σ := exposeMiddleInput t N M (column N d)
  let τ := exposedCrossing_input t M N (column N d) s
  let θ := reverseInputSquare (exposeMiddle (row M b) M N (column N d))
    (exposeMiddle (row M a) M N (column N d)) (exposeMiddleInput t M N (column N d))
  let η := mixedContractionInput.{max u v,u,max u v,max u v,max u v,max u v} M N m n f d
  have hs := exposeInput_transport t N M (column N d)
  let X := mapFirst (G := column N d) (liftCrossing (row M b) M N s)
  let P := (exposeMiddle (row M b) N M (column N d)).functor
  have loc := Functor.congr_obj (normalizeRightUnit.{v,u} M N jM jN b d) z
  have hy := congrArg (fun p => X.obj (P.obj p)) loc
  have step := compareRoute r₀ σ τ θ η
  useInput step q y₀ hs hy

end ContextualComposition.RelativeTensor.Iterated
