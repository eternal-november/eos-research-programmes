module
public import ContextualComposition.RetainedScopeNativePair

@[expose] public section
namespace ContextualComposition.RetainedScope.WordPresentation
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open ContextualComposition.NativeFinitePush ContextualComposition.NativeFinitePush.DependentFibre
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory

universe u v x y
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "𝒮" => binary (Additive.sum (Additive.ofBraided (C:=C)))
local notation "Zₐ" => 𝟙_ C
set_option backward.isDefEq.respectTransparency false

section Word
variable {X : Type x} {Y : Type y} [DecidableEq Y] {xs : List X} {ys : List Y}
variable (V : X → C) (W : Y → C) (f : X → Y) (hy : ys.Nodup) (g : Hom (standardPush (C:=C)) (wordFamily V xs) (wordFamily W ys))

/-- A named presentation of the given native arrow, with equality on its entire coefficient data. -/
structure WordImage where
  support : ∀ p ∈ xs, f p ∈ ys
  cells : ∀ q ∈ ys, fold 𝒮 Zₐ V (wordFibre xs f q) ⟶ W q
  recovers : wordNativeMap f support hy V W (fun j => cells ys[j] (List.getElem_mem _)) = g

/-- Indexing a dependent field by a supported raw tag is equivalent to indexing it by the
position in the target word. The tag map only needs to be injective on this word. -/
noncomputable def fieldAt {Y : Type y} {ys : List Y} (hy : ys.Nodup) (D : Y → Type*) (h : ∀ i : Fin ys.length, D ys[i])
    (q : Y) (hq : q ∈ ys) : D q :=
  let e := wordPositions ys hy
  let j := e.symm ⟨q,hq⟩
  Eq.mp (congrArg D (congrArg Subtype.val (e.apply_symm_apply ⟨q,hq⟩))) (h j)

theorem fieldAt_get {Y : Type y} {ys : List Y} (hy : ys.Nodup) (D : Y → Type*) (h : ∀ i : Fin ys.length, D ys[i])
    (j : Fin ys.length) : fieldAt hy D h ys[j] (List.getElem_mem _) = h j := by
  have congr {i k : Fin ys.length} (e : i = k) : HEq (h i) (h k) := by subst k; rfl
  unfold fieldAt
  exact eq_of_heq ((cast_heq _ _).trans (congr ((wordPositions ys hy).symm_apply_apply j)))

/-- Reuse the exact finite direct-image coefficients of g, including an empty fibre cell,
under a function on raw names with the specified action on supported positions. -/
noncomputable def presentWord (hx : xs.Nodup) (read : ∀ i : Fin xs.length, ys[g.addr i] = f xs[i]) :
    WordImage V W f hy g := by
  have support : ∀ p ∈ xs, f p ∈ ys := by
    intro p hp
    let e := wordPositions xs hx
    let i := e.symm ⟨p,hp⟩
    have pAt : xs[i] = p := congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)
    rw [← pAt, ← read i]
    exact List.getElem_mem _
  have carrier : wordCarrier f support hy = g.addr := by
    funext i
    exact (wordCarrier_eq_iff f support hy i _).mpr (read i).symm
  let cell (j : Fin ys.length) : fold 𝒮 Zₐ V (wordFibre xs f ys[j]) ⟶ W ys[j] :=
    eqToHom ((wordCarrier_fibre_pin f support hy V j).symm.trans
      (congrArg (fun h => standardPushObj h (wordFamily V xs).val j) carrier)) ≫ g.cell j
  let D (q : Y) := fold 𝒮 Zₐ V (wordFibre xs f q) ⟶ W q
  refine ⟨support,fieldAt hy D cell,?_⟩
  have same : (fun j : Fin ys.length => fieldAt hy D cell ys[j] (List.getElem_mem _)) = cell :=
    funext (fieldAt_get hy D cell)
  rw [same]
  apply (native_hom_iff_cell carrier _ _).2
  intro j
  dsimp only [wordNativeMap,cell]
  rw [eqToHom_trans_assoc]

end Word

section Pair
variable {I : C} {A B : OrderedDependentAugData I}

noncomputable abbrev parentWord (A : OrderedDependentAugData I) := wordAug A.V A.xs A.ε
noncomputable abbrev childWord (A : OrderedDependentAugData I) (x : A.X) := wordAug (A.A x) (A.us x) (A.δ x)

/-- Finite native parent and child morphisms with their supported address reads. -/
structure PairCoordinates (A B : OrderedDependentAugData I) where
  parent : A.X → B.X
  child : A.X → A.U → B.U
  parentMap : AugHom (standardPush (C:=C)) (parentWord A) (parentWord B)
  childMap : ∀ x, x ∈ A.xs → AugHom (standardPush (C:=C)) (childWord A x) (childWord B (parent x))
  parent_read : ∀ i : Fin A.xs.length, B.xs[parentMap.native.addr i] = parent A.xs[i]
  child_read : ∀ x (hx : x ∈ A.xs) (i : Fin (A.us x).length),
    (B.us (parent x))[(childMap x hx).native.addr i] = child x (A.us x)[i]

namespace PairCoordinates
variable (g : PairCoordinates A B)

noncomputable def parentImage :=
  letI := B.eqX
  presentWord A.V B.V g.parent B.xs_unique g.parentMap.native A.xs_unique g.parent_read

noncomputable def childImage (x : A.X) (hx : x ∈ A.xs) :=
  letI := B.eqX
  letI := B.eqU
  presentWord (A.A x) (B.A (g.parent x)) (g.child x)
    (B.us_unique _ (g.parentImage.support x hx)) (g.childMap x hx).native (A.us_unique x hx) (g.child_read x hx)

noncomputable def buildMap :
    @OrderedDependentMap C _ _ _ A.X A.U B.X B.U B.eqX B.eqU A.xs A.us B.xs B.us A.V A.A B.V B.A := by
  letI := B.eqX
  letI := B.eqU
  exact {
    parent := g.parent
    child := g.child
    parent_mem := g.parentImage.support
    child_mem := fun x hx => (g.childImage x hx).support
    outer := g.parentImage.cells
    inner := fun x hx => (g.childImage x hx).cells }

noncomputable def arrow : OrderedDependentAugArrow A B where
  map := g.buildMap
  preserves := by
    let := B.eqX
    let := B.eqU
    constructor
    · exact (congrArg (fun (p : Hom (standardPush (C:=C)) (parentWord A).base (parentWord B).base) => p.comp (parentWord B).ε) g.parentImage.recovers).trans g.parentMap.preserves
    · intro x hx
      exact (congrArg (fun (p : Hom (standardPush (C:=C)) (childWord A x).base (childWord B (g.parent x)).base) => p.comp (childWord B (g.parent x)).ε) (g.childImage x hx).recovers).trans (g.childMap x hx).preserves

theorem parent_recovers :
    letI := B.eqX
    letI := B.eqU
    g.arrow.map.outerNative B.xs_unique = g.parentMap.native := by
  let := B.eqX
  let := B.eqU
  exact g.parentImage.recovers

theorem child_recovers (x : A.X) (hx : x ∈ A.xs) :
    letI := B.eqU
    letI := B.eqX
    g.arrow.map.innerNative x hx (B.us_unique (g.parent x) (g.parentImage.support x hx)) = (g.childMap x hx).native := by
  let := B.eqX
  let := B.eqU
  exact (g.childImage x hx).recovers

end PairCoordinates
end Pair
end ContextualComposition.RetainedScope.WordPresentation
