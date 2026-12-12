module
public import ContextualComposition.RetainedScopeProductChart
public import ContextualComposition.NativeIndependentAssocNaturality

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
variable {T : Bi (coeff (C:=C))}
variable (R : Gather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (L : LeftGather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (J : UnitCompat R I)
variable (N : GridBinary (symmetricCross (C:=C)) R L) (NR : GatherOuterNat R) (NL : GatherLeftNat L)
variable [∀ a : C, (leftFactor T a).LaxBraided] [∀ b : C, (rightFactor (T:=T) b).LaxBraided]
variable (hl : ∀ a : C, SameLeftGather T a L) (hr : ∀ b : C, SameRightGather R b)

def parentMapOf {A B : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) :
    Hom (standardPush (C:=C)) (parentWord A).base (parentWord B).base :=
  letI := B.eqX
  letI := B.eqU
  f.map.outerNative B.xs_unique

abbrev parentTagOf {A B : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) : A.X → B.X :=
  letI := B.eqX
  letI := B.eqU
  f.map.parent

def childMapOf {A B : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) (x : A.X) (hx : x ∈ A.xs) :
    Hom (standardPush (C:=C)) (childWord A x).base (childWord B (parentTagOf f x)).base :=
  letI := B.eqX
  letI := B.eqU
  f.map.innerNative x hx (B.us_unique _ (f.map.parent_mem x hx))

theorem wordProduct_parent {A B D E : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) (g : OrderedDependentAugArrow D E) :
    HEq (parentMapOf (f.product R L J N NR NL hl hr g)) (independentNativeWordMap T (parentMapOf f) (parentMapOf g) R L) := by
  let := B.eqX
  let := B.eqU
  let := E.eqX
  let := E.eqU
  exact (rectangularWordMap_read_heq R L f.map.parent g.map.parent f.map.parent_mem g.map.parent_mem
    A.V D.V B.V E.V B.xs_unique E.xs_unique f.map.outer g.map.outer).symm

theorem wordProduct_child {A B D E : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) (g : OrderedDependentAugArrow D E)
    (x : A.X) (hx : x ∈ A.xs) (z : D.X) (hz : z ∈ D.xs) :
    HEq (childMapOf (f.product R L J N NR NL hl hr g) (x,z) ((mem_ordered_product A.xs D.xs _).mpr ⟨hx,hz⟩))
      (independentNativeWordMap T (childMapOf f x hx) (childMapOf g z hz) R L) := by
  let := B.eqX
  let := B.eqU
  let := E.eqX
  let := E.eqU
  exact (rectangularWordMap_read_heq R L (f.map.child x) (g.map.child z) (f.map.child_mem x hx) (g.map.child_mem z hz)
    (A.A x) (D.A z) (B.A (f.map.parent x)) (E.A (g.map.parent z))
    (B.us_unique _ (f.map.parent_mem x hx)) (E.us_unique _ (g.map.parent_mem z hz)) (f.map.inner x hx) (g.map.inner z hz)).symm

variable {A B D E : NativeDependentPair I} (f : NativeDependentPairHom A B) (g : NativeDependentPairHom D E)

theorem canonicalProduct_parent :
    HEq (parentMapOf (f.ordered.product R L J N NR NL hl hr g.ordered)) (independentNativeWordMap T f.parent.native g.parent.native R L) := by
  exact (wordProduct_parent R L J N NR NL hl hr f.ordered g.ordered).trans
    (independentNativeWordMap_heq R L A.parentView.family_eq B.parentView.family_eq
      D.parentView.family_eq E.parentView.family_eq (parentMapOf f.ordered) (parentMapOf g.ordered)
      f.parent.native g.parent.native f.outer_recovers g.outer_recovers)

theorem canonicalProduct_child (r : A.ordered.X) (hr₀ : r ∈ A.ordered.xs) (s : D.ordered.X) (hs₀ : s ∈ D.ordered.xs) :
    HEq (childMapOf (f.ordered.product R L J N NR NL hl hr g.ordered) (r,s) ((mem_ordered_product A.ordered.xs D.ordered.xs _).mpr ⟨hr₀,hs₀⟩))
      (independentNativeWordMap T (f.child r.down).native (g.child s.down).native R L) := by
  exact (wordProduct_child R L J N NR NL hl hr f.ordered g.ordered r hr₀ s hs₀).trans
    (independentNativeWordMap_heq R L (A.childView r.down).family_eq (B.childView (f.parent.native.addr r.down)).family_eq
      (D.childView s.down).family_eq (E.childView (g.parent.native.addr s.down)).family_eq
      (childMapOf f.ordered r hr₀) (childMapOf g.ordered s hs₀) (f.child r.down).native (g.child s.down).native
      (f.inner_recovers r hr₀) (g.inner_recovers s hs₀))

end
end ContextualComposition.RetainedScope.Native
