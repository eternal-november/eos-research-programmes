module
public import ContextualComposition.RelativeTensorMixedBundlingInterfaces
public import ContextualComposition.RelativeTensorCrossingInterchange
public import ContextualComposition.RelativeTensorOuterAssociator
import all ContextualComposition.RelativeTensorOuterAssociator

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
/-- Assign a previously elaborated component equation; the kernel checks the equality at the actual endpoints. -/
local elab "useSecondFace " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let some value := (← Lean.getLCtx).findFromUserName? h.getId | throwError "unknown local equation {h}"
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign value.toExpr
  Lean.Elab.Tactic.replaceMainGoal []

private theorem cubePadding {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (r : C ⥤ E) (l : D ⥤ E) (x : C) (y : D) (f g : l.obj y ⟶ r.obj x) (eq : f = g) :
    f ≫ r.map (𝟙 x) ≫ 𝟙 _ = l.map (𝟙 y) ≫ 𝟙 _ ≫ g := by simp [eq]

universe vA uA vB uB vD uD vK uK vU uU
variable {A : Type uA} {B : Type uB} {D : Type uD}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vD} D]
variable (K : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Aᵒᵖ ⥤ᵖ Cat.{vK,uK}))
variable {U V : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vU,uU})} (s : U ⟶ V)

/-- Applying a strong second-factor map at one output gives a strong map on the actual first-index diagram. -/
def secondModuleColumn (d : D) : (middleComposite K U).obj ⟨d⟩ ⟶ (middleComposite K V).obj ⟨d⟩ :=
  Factorization.Endpoint.Indexed.reindex (Middle.transpose K) (Parametric.vary (s.app ⟨d⟩))

def secondModuleOutput {d e : D} (f : d ⟶ e) (a : LocallyDiscrete Aᵒᵖ) :
    (((middleComposite K U).map f.toLoc).app a).toFunctor ⋙ ((secondModuleColumn K s e).app a).toFunctor ≅
      ((secondModuleColumn K s d).app a).toFunctor ⋙ (((middleComposite K V).map f.toLoc).app a).toFunctor :=
  Cat.Hom.toNatIso (crossingSquare (row K a.as.unop) s f.toLoc)

private theorem square_first {X X' : LocallyDiscrete B ⥤ᵖ Cat.{vK,uK}} (t : X ⟶ X') {d e : D} (f : d ⟶ e) (z : Tensor X (U.obj ⟨d⟩)) :
    (crossingSquare X' s f.toLoc).hom.toNatTrans.app ((mapFirst (G := U.obj ⟨d⟩) t).obj z) =
      (mapFirst (G := V.obj ⟨e⟩) t).map ((crossingSquare X s f.toLoc).hom.toNatTrans.app z) := by
  rw [crossingSquare_app,crossingSquare_app,First.on_native,Functor.map_id]
  rfl

theorem secondModuleCube {d e : D} (f : d ⟶ e) :
    ColumnCubeLaw ((middleComposite K U).map f.toLoc) ((middleComposite K V).map f.toLoc)
      (secondModuleColumn K s d) (secondModuleColumn K s e) (secondModuleOutput K s f) := by
  intro a b v z
  let t := Middle.change K v
  change (crossingSquare (row K b.as.unop) s f.toLoc).hom.toNatTrans.app ((mapFirst (G := U.obj ⟨d⟩) t).obj z) ≫
    (mapSecond (F := row K b.as.unop) (V.map f.toLoc)).map ((Parametric.interchange t (s.app ⟨d⟩)).hom.toNatTrans.app z) ≫
    (Parametric.interchange t (V.map f.toLoc)).hom.toNatTrans.app ((mapSecond (F := row K a.as.unop) (s.app ⟨d⟩)).obj z) =
    (mapSecond (F := row K b.as.unop) (s.app ⟨e⟩)).map ((Parametric.interchange t (U.map f.toLoc)).hom.toNatTrans.app z) ≫
    (Parametric.interchange t (s.app ⟨e⟩)).hom.toNatTrans.app ((mapSecond (F := row K a.as.unop) (U.map f.toLoc)).obj z) ≫
    (mapFirst (G := V.obj ⟨e⟩) t).map ((crossingSquare (row K a.as.unop) s f.toLoc).hom.toNatTrans.app z)
  simp only [Parametric.interchange_app]
  let R := mapSecond (F := row K b.as.unop) (V.map f.toLoc)
  let L := mapSecond (F := row K b.as.unop) (s.app ⟨e⟩)
  let x := (mapFirst t ⋙ mapSecond (s.app ⟨d⟩)).obj z
  let y := (mapFirst t ⋙ mapSecond (U.map f.toLoc)).obj z
  have h := square_first s t f z
  exact cubePadding R L x y _ _ h

private theorem evaluatedIdentity (T : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vU,uU}))
    (d : D) (a : LocallyDiscrete Aᵒᵖ) (z : Tensor (row K a.as.unop) (column T d)) :
    (((middleComposite K T).mapId ⟨d⟩).hom.as.app a).toNatTrans.app z =
      ((leftInner (row K a.as.unop) T).mapId ⟨d⟩).hom.toNatTrans.app z := by
  rw [middleId]
  change _ = (Second.mapCell (F := row K a.as.unop) (T.mapId ⟨d⟩).hom.as).app z ≫ (Second.identityIso _ _).hom.toNatTrans.app z
  rw [Second.identity_hom_app]
  exact (Category.comp_id ((Second.mapCell (F := row K a.as.unop) (T.mapId ⟨d⟩).hom.as).app z)).symm

private theorem evaluatedComp (T : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vU,uU}))
    {d e t : D} (f : d ⟶ e) (g : e ⟶ t) (a : LocallyDiscrete Aᵒᵖ) (z : Tensor (row K a.as.unop) (column T d)) :
    (((middleComposite K T).mapComp f.toLoc g.toLoc).hom.as.app a).toNatTrans.app z =
      ((leftInner (row K a.as.unop) T).mapComp f.toLoc g.toLoc).hom.toNatTrans.app z := by
  rw [middleComp]
  change _ = (Second.mapCell (F := row K a.as.unop) (T.mapComp f.toLoc g.toLoc).hom.as).app z ≫ (Second.compositeIso _ _ _).hom.toNatTrans.app z
  rw [Second.composite_hom_app]
  exact (Category.comp_id ((Second.mapCell (F := row K a.as.unop) (T.mapComp f.toLoc g.toLoc).hom.as).app z)).symm

theorem secondModuleId : OrdinaryRawUnit (secondModuleColumn K s) (fun f a => secondModuleOutput K s f a) := by
  intro d a z
  let X := row K a.as.unop
  let T := crossingPayload X s
  have h := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (T.naturality_id ⟨d⟩)) z
  change (crossingSquare X s (𝟙 (⟨d⟩ : LocallyDiscrete D))).hom.toNatTrans.app z ≫ ((leftInner X V).mapId ⟨d⟩).hom.toNatTrans.app _ =
    (mapSecond (F := X) (s.app ⟨d⟩)).map (((leftInner X U).mapId ⟨d⟩).hom.toNatTrans.app z) ≫ 𝟙 _ ≫ 𝟙 _ at h
  change _ ≫ (((middleComposite K V).mapId ⟨d⟩).hom.as.app a).toNatTrans.app _ =
    (mapSecond (F := X) (s.app ⟨d⟩)).map ((((middleComposite K U).mapId ⟨d⟩).hom.as.app a).toNatTrans.app z)
  rw [evaluatedIdentity,evaluatedIdentity]
  simp only [Category.comp_id] at h
  useSecondFace h

theorem secondModuleComp : OrdinaryRawComp (secondModuleColumn K s) (fun f a => secondModuleOutput K s f a) := by
  intro d e t f g a z
  let X := row K a.as.unop
  let T := crossingPayload X s
  have h := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (T.naturality_comp f.toLoc g.toLoc)) z
  change (crossingSquare X s (f.toLoc ≫ g.toLoc)).hom.toNatTrans.app z ≫ ((leftInner X V).mapComp f.toLoc g.toLoc).hom.toNatTrans.app _ =
    (mapSecond (F := X) (s.app ⟨t⟩)).map (((leftInner X U).mapComp f.toLoc g.toLoc).hom.toNatTrans.app z) ≫
    𝟙 _ ≫ (crossingSquare X s g.toLoc).hom.toNatTrans.app _ ≫ 𝟙 _ ≫
    (mapSecond (F := X) (V.map g.toLoc)).map ((crossingSquare X s f.toLoc).hom.toNatTrans.app z) ≫ 𝟙 _ at h
  change _ ≫ (((middleComposite K V).mapComp f.toLoc g.toLoc).hom.as.app a).toNatTrans.app _ =
    (mapSecond (F := X) (s.app ⟨t⟩)).map ((((middleComposite K U).mapComp f.toLoc g.toLoc).hom.as.app a).toNatTrans.app z) ≫ _ ≫ _
  rw [evaluatedComp,evaluatedComp]
  simp only [Category.id_comp,Category.comp_id] at h
  useSecondFace h

/-- Tensoring on the left takes strong maps of actual curried modules to strong maps on both outer indices. -/
def middleMapSecond : middleComposite K U ⟶ middleComposite K V :=
  strongCurriedFromOrdinaryRawLaws (F := middleComposite K U) (G := middleComposite K V)
    (secondModuleColumn K s) (fun f a => secondModuleOutput K s f a) (fun f => secondModuleCube K s f)
    (secondModuleId K s) (secondModuleComp K s)

theorem middleMapSecond_app (a : A) (d : D) :
    (((middleMapSecond K s).app ⟨d⟩).app ⟨op a⟩).toFunctor = mapSecond (F := row K a) (s.app ⟨d⟩) := rfl

end ContextualComposition.RelativeTensor.Iterated
