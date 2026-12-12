module
public import ContextualComposition.RetainedScopeProductCells
public import ContextualComposition.NativeDependentPresentation

@[expose] public section
namespace ContextualComposition.RetainedScope.Native
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open ContextualComposition.NativeFinitePush ContextualComposition.NativeFinitePush.DependentFibre
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open ContextualComposition.RetainedScope.WordPresentation
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {I : C}
noncomputable section

abbrev conditionalTag {A B : OrderedDependentAugData I} (p : OrderedDependentAugArrow A B) (x : A.X) : A.U → B.U :=
  letI := B.eqX
  letI := B.eqU
  p.map.child x

theorem parent_mem {A B : OrderedDependentAugData I} (p : OrderedDependentAugArrow A B) (x : A.X) (hx : x ∈ A.xs) :
    parentTagOf p x ∈ B.xs := by
  let := B.eqX
  let := B.eqU
  exact p.map.parent_mem x hx

theorem parent_comp {A B D : OrderedDependentAugData I} (p : OrderedDependentAugArrow A B) (q : OrderedDependentAugArrow B D) :
    parentMapOf (p.comp q) = (parentMapOf p).comp (parentMapOf q) := by
  let := B.eqX
  let := B.eqU
  let := D.eqX
  let := D.eqU
  exact p.map.compose_outer q.map B.xs_unique D.xs_unique
    (fun x hx => B.us_unique _ (p.map.parent_mem x hx)) (fun x hx => D.us_unique _ (q.map.parent_mem x hx))

theorem child_comp {A B D : OrderedDependentAugData I} (p : OrderedDependentAugArrow A B) (q : OrderedDependentAugArrow B D) (x : A.X) (hx : x ∈ A.xs) :
    childMapOf (p.comp q) x hx = (childMapOf p x hx).comp (childMapOf q (parentTagOf p x) (parent_mem p x hx)) := by
  let := B.eqX
  let := B.eqU
  let := D.eqX
  let := D.eqU
  exact p.map.compose_inner q.map B.xs_unique D.xs_unique
    (fun x hx => B.us_unique _ (p.map.parent_mem x hx)) (fun x hx => D.us_unique _ (q.map.parent_mem x hx)) x hx

/-- A square of represented dependent maps follows from equality of the name composites and
the genuine parent and conditional coefficient squares. -/
theorem pair_square {A B B' D : OrderedDependentAugData I}
    (p : OrderedDependentAugArrow A B) (q : OrderedDependentAugArrow B D)
    (p' : OrderedDependentAugArrow A B') (q' : OrderedDependentAugArrow B' D)
    (hp : ∀ x, parentTagOf q (parentTagOf p x) = parentTagOf q' (parentTagOf p' x))
    (hc : ∀ x y, conditionalTag q (parentTagOf p x) (conditionalTag p x y) =
      conditionalTag q' (parentTagOf p' x) (conditionalTag p' x y))
    (pco : (parentMapOf p).comp (parentMapOf q) = (parentMapOf p').comp (parentMapOf q'))
    (cco : ∀ x hx, HEq ((childMapOf p x hx).comp (childMapOf q (parentTagOf p x) (parent_mem p x hx)))
      ((childMapOf p' x hx).comp (childMapOf q' (parentTagOf p' x) (parent_mem p' x hx)))) :
    p.comp q = p'.comp q' := by
  let := D.eqX
  let := D.eqU
  apply OrderedDependentAugArrow.ext_map
  apply OrderedDependentMap.ext_of_native _ _ D.xs_unique D.us_unique (funext hp) (funext fun x => funext (hc x))
  · exact (parent_comp p q).trans (pco.trans (parent_comp p' q').symm)
  · intro x hx
    exact (heq_of_eq (child_comp p q x hx)).trans ((cco x hx).trans (heq_of_eq (child_comp p' q' x hx).symm))

/-- Compare two squares by reading the four fully typed native arrows into one common
middle category. No faithfulness of a scalar or set-valued observation is used. -/
theorem read_square {U V W Z U' V' W' Z' : Family C}
    {a : Hom (standardPush (C:=C)) U V} {b : Hom (standardPush (C:=C)) V Z}
    {c : Hom (standardPush (C:=C)) U W} {d : Hom (standardPush (C:=C)) W Z}
    {a' : Hom (standardPush (C:=C)) U' V'} {b' : Hom (standardPush (C:=C)) V' Z'}
    {c' : Hom (standardPush (C:=C)) U' W'} {d' : Hom (standardPush (C:=C)) W' Z'}
    (hu : U = U') (hv : V = V') (hw : W = W') (hz : Z = Z')
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d') (h : a'.comp b' = c'.comp d') :
    a.comp b = c.comp d :=
  eq_of_heq ((nativeHom_comp_heq a b a' b' hu hv hz ha hb).trans
    ((heq_of_eq h).trans (nativeHom_comp_heq c d c' d' hu hw hz hc hd).symm))

end
end ContextualComposition.RetainedScope.Native
