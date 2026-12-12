module
public import ContextualComposition.RelativeTensorRightAbsorptionInput
public import ContextualComposition.RelativeTensorAbsorptionOutput
public import ContextualComposition.RelativeTensorExposedAbsorptionInput

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 45000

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

open OuterRow (TypedArrow pack pack_injective)

/-- The input exposure cell is an identity and the changed contact is the image of the original contact, with all endpoints retained. -/
def InputContactChange {C : Type*} [Category* C] {x y s t i j : C} (f : x ⟶ y) (g : s ⟶ t) (h : i ⟶ j) : Prop :=
  pack g = pack (𝟙 s) ∧ pack f = pack h

theorem InputContactChange.comp {C : Type*} [Category* C] {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (e : InputContactChange f g h) : f ≫ g = h := by
  obtain ⟨hg,hf⟩ := e
  have hz : z = y := congrArg TypedArrow.target hg
  subst z
  rw [pack_injective hg, Category.comp_id, pack_injective hf]

private theorem composeFrame {C : Type*} [Category* C] {x y w : C} (f : x ⟶ y) (g : w ⟶ w) (h : x ⟶ y)
    (hg : g = 𝟙 w) (hf : f = h) : InputContactChange f g h := by subst g; subst h; exact ⟨rfl,rfl⟩

section
universe v u vM uM vN uN vX uX vY uY
variable {B : Type u} [Category.{v} B]
variable {X X' : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX}} (t : X ⟶ X')
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vN,uN}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})

private theorem changeFrameAt (a i : B) (x : X.obj ⟨a⟩) (y : Y.obj ⟨op i⟩)
    (p q : (row (middleComposite M N) a).obj ⟨i⟩) (c : p ≅ q) (w : opposedPairs X M N Y) :
    InputContactChange ((frameRow X' (middleComposite M N) Y ((First.part t a).obj x) i y).map c.hom)
      ((exposeMiddleInput t M N Y).hom.app w)
      ((mapFirst (G := Y) (firstMap t (middleComposite M N))).map ((frameRow X (middleComposite M N) Y x i y).map c.hom)) := by
  exact composeFrame _ _ _ (exposeMiddleInput_app t M N Y w)
    (frameRow_first t (middleComposite M N) Y (a := a) (i := i) (p := p) (q := q) x y c.hom).symm
end

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a b k d : B} (f : a ⟶ b) (x : (row M b).obj ⟨k⟩) (y : (column N d).obj ⟨op k⟩)

/-- Reindexing the outside input transports the same middle contact with the same rightmost unit. -/
theorem rightFramedContact_input
    (c : (rightContactDomain.{v,u} M N jM s k d).obj y ≅ (rightContactCodomain.{v,u} M N jM k d).obj y) :
    let t := Middle.change M f.op.toLoc
    let w := rightAbsorptionPair.{v,u} M N jM jN (a := b) (i := k) (d := d) x y
    let c₀ := rightFramedContact.{v,u} M N jM jN s (a := b) (d := d) (i := k) x y c
    let c₁ := rightFramedContact.{v,u} M N jM jN s (a := a) (d := d) (i := k) ((backward (column M k) f).obj x) y c
    InputContactChange c₁.hom ((exposeMiddleInput t M N (column N d)).hom.app w)
      ((mapFirst (G := column N d) (firstMap t (middleComposite M N))).map c₀.hom) := by
  let t := Middle.change M f.op.toLoc
  let w := rightAbsorptionPair.{v,u} M N jM jN (a := b) (i := k) (d := d) x y
  let u := nativeUnitValue jN (𝟙 d)
  let p := (rightContactDomain.{v,u} M N jM s k d).obj y
  let q := (rightContactCodomain.{v,u} M N jM k d).obj y
  have step := changeFrameAt t M N (column N d)
  useInput step k d x u p q c w


end ContextualComposition.RelativeTensor.Iterated
