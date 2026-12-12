module
public import ContextualComposition.RelativeTensorExposeMiddleOutput

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 75000


/-- Reuse elaborated terms without repeating the conversion of the tensor endpoints. The kernel checks the application. -/
local elab "useOutput " h:ident args:ident* : tactic => Lean.Elab.Tactic.withMainContext do
  let ctx ← Lean.getLCtx
  let lookup (id : Lean.Syntax) : Lean.Elab.Tactic.TacticM Lean.Expr := do
    let some decl := ctx.findFromUserName? id.getId | throwError "unknown local term {id}"
    pure decl.toExpr
  let proof ← lookup h
  let terms ← args.mapM fun arg => lookup arg
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkAppN proof terms)
  Lean.Elab.Tactic.replaceMainGoal []

private theorem insertSecond {A D T : Type*} [Category* A] [Category* D] [Category* T]
    (J : A × D ⥤ T) {x x' : A} {a b c : D} (l : x ⟶ x') (r : a ⟶ c) (f : a ⟶ b) (g : b ⟶ c) (h : r = f ≫ g) :
    J.map (productMap l r) = J.map (productMap (𝟙 x) f) ≫ J.map (productMap l g) := by
  rw [← Functor.map_comp]
  exact congrArg J.map (Prod.ext (Category.id_comp _).symm h)

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a i d k : B} (g : d ⟶ k)
local notation "H" => middleComposite M N

/-- The extra one-sided law for the second module. Its output square uses the original strong cell of n at the pair (unit, y). -/
def LeftAbsorptionOutput (second : ∀ i d, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _) : Prop :=
  ∀ {d k : B} (g : d ⟶ k) (i : B) (y : (column N d).obj ⟨op i⟩),
    (second i k).hom.app ((Second.part (N.map g.toLoc) i).obj y) =
      ((n.naturality g.toLoc).hom.as.app ⟨op i⟩).toNatTrans.app (secondUnitPair.{v,u} N jN (d := d) (i := i) y) ≫
        (Second.part (N.map g.toLoc) i).map ((second i d).hom.app y)

variable (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩)
variable (P : leftInner (row M a) M ⟶ row M a) (l : (First.part P i).obj (firstUnitPair.{v,u} M jM x) ≅ x)
variable (second : ∀ i d, leftNativeAbsorption.{v,u} N jN n i d ≅ 𝟭 _)

theorem leftContraction_output (h : LeftAbsorptionOutput.{v,u} N jN n second) :
    let t := N.map g.toLoc
    let τ := contractChangeLast P ((middleComposite N N).map g.toLoc) t (n.app ⟨d⟩) (n.app ⟨k⟩) (n.naturality g.toLoc)
    let y' := (Second.part t i).obj y
    ((insertion (row M a) (column N k) i).mapIso (l.prod ((second i k).app y'))).hom =
      τ.hom.app (absorptionPair.{v,u} M N jM jN x y) ≫
      (mapSecond (F := row M a) t).map ((insertion (row M a) (column N d) i).mapIso (l.prod ((second i d).app y))).hom := by
  dsimp only [Functor.mapIso_hom]
  change (insertion (row M a) (column N k) i).map (productMap l.hom ((second i k).hom.app ((Second.part (N.map g.toLoc) i).obj y))) =
    _ ≫ (mapSecond (F := row M a) (N.map g.toLoc)).map ((insertion (row M a) (column N d) i).map (productMap l.hom ((second i d).hom.app y)))
  rw [contractChangeLast_app, Second.on_native]
  let f := ((n.naturality g.toLoc).hom.as.app ⟨op i⟩).toNatTrans.app (secondUnitPair.{v,u} N jN (d := d) (i := i) y)
  let r := (second i k).hom.app ((Second.part (N.map g.toLoc) i).obj y)
  let q := (Second.part (N.map g.toLoc) i).map ((second i d).hom.app y)
  have step := insertSecond (insertion (row M a) (column N k) i) l.hom r f q (h g i y)
  useOutput step


end ContextualComposition.RelativeTensor.Iterated
