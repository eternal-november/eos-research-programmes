module
public import ContextualComposition.RetainedScopeNativeWord

@[expose] public section
namespace ContextualComposition.RetainedScope.Native
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open ContextualComposition.NativeFinitePush ContextualComposition.NativeFinitePush.DependentFibre
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open ContextualComposition.RetainedScope.WordPresentation
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe u v w z
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {I : C}

noncomputable section

/-- Reading the same position in two differently named words needs agreement only on that word. -/
theorem namedPosition {X : Type w} {Y : Type z} (f : X → Y) {xs : List X} {ys : List Y}
    (e : xs.map f = ys) (i : Fin ys.length) (j : Fin xs.length) (h : i.val = j.val) : ys[i] = f xs[j] := by
  subst ys
  cases i with | mk i hi =>
    cases j with | mk j hj =>
      change i = j at h
      subst j
      exact List.getElem_map _

abbrev scopePair (A : Aug (standardPush (C:=C)) I) (P : Fin A.base.n → Aug (standardPush (C:=C)) I) : NativeDependentPair I := ⟨A,P⟩

variable {T : Bi (coeff (C:=C))}
variable (R : Gather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (L : LeftGather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (J : UnitCompat R I)
variable (A : Aug (standardPush (C:=C)) I) (P Q : Fin A.base.n → Aug (standardPush (C:=C)) I)

abbrev jointWord := (scopePair A P).ordered.product R L J (scopePair A Q).ordered
abbrev pointwisePair := scopePair A fun r => independentAug R L (J.ρ I) (P r) (Q r)

variable (delta : AugHom (standardPush (C:=C)) A (separateScope R L J A))
variable (diag : ∀ r, pairAddress R L J A (delta.native.addr r) = (r,r))

/-- Present the original native parent diagonal in the target product word without changing
its coefficient arrows, including those whose addressing fibre is empty. -/
def productParent : AugHom (standardPush (C:=C)) A (parentWord (jointWord R L J A P Q)) :=
  castArrow delta rfl (NativeDependentPair.product_parent_aug R L J (scopePair A P) (scopePair A Q))

theorem productParent_native : HEq (productParent R L J A P Q delta).native delta.native :=
  castArrow_native delta rfl (NativeDependentPair.product_parent_aug R L J (scopePair A P) (scopePair A Q))

include diag in
theorem productParent_name (r : Fin A.base.n) :
    (jointWord R L J A P Q).xs[(productParent R L J A P Q delta).native.addr r] =
      ((⟨r⟩ : (scopePair A P).ParentTag),(⟨r⟩ : (scopePair A Q).ParentTag)) := by
  let tag : Fin A.base.n × Fin A.base.n → (jointWord R L J A P Q).X := Prod.map ULift.up ULift.up
  have words : (independentWord A.base A.base).map tag = (jointWord R L J A P Q).xs :=
    map_product_word ULift.up ULift.up (List.finRange A.base.n) (List.finRange A.base.n)
  have cpu := castArrow_addr delta rfl (NativeDependentPair.product_parent_aug R L J (scopePair A P) (scopePair A Q)) r
  refine (namedPosition tag words ((productParent R L J A P Q delta).native.addr r) (delta.native.addr r)
    (congrArg Fin.val cpu)).trans ?_
  exact congrArg tag (diag r)

def productChild (r : Fin A.base.n) :
    AugHom (standardPush (C:=C)) ((pointwisePair R L J A P Q).child r)
      (childWord (jointWord R L J A P Q) ((jointWord R L J A P Q).xs[(productParent R L J A P Q delta).native.addr r])) :=
  castArrow (AugHom.ident ((pointwisePair R L J A P Q).child r)) rfl
    ((congrArg (childWord (jointWord R L J A P Q)) (productParent_name R L J A P Q delta diag r)).trans
      (NativeDependentPair.product_child_aug R L J (scopePair A P) (scopePair A Q) r r))

theorem productChild_native (r : Fin A.base.n) :
    HEq (productChild R L J A P Q delta diag r).native (Hom.ident (S:=(standardPush (C:=C))) ((pointwisePair R L J A P Q).child r).base) :=
  castArrow_native (AugHom.ident ((pointwisePair R L J A P Q).child r)) rfl _

/-- The two optional child name types need no global equivalence. The extra tag is used
only when a name of the canonical source does not occur at this parent. -/
abbrev emptyProductTag : (jointWord R L J A P Q).U := (⟨none⟩,⟨none⟩)

/-- The copied dependent pair is presented directly in the ordered product required by
native binary Fubini. Its actual parent/child maps are independently recovered below. -/
def productChart : OrderedDependentAugArrow (pointwisePair R L J A P Q).ordered (jointWord R L J A P Q) :=
  (fromNative (pointwisePair R L J A P Q) (jointWord R L J A P Q) (productParent R L J A P Q delta)
    (productChild R L J A P Q delta diag) (emptyProductTag R L J A P Q)).arrow

set_option linter.defProp false in
def productChart_parent :=
  let S := pointwisePair R L J A P Q
  let W := jointWord R L J A P Q
  letI := W.eqX
  letI := W.eqU
  (fromNative_parent S W (productParent R L J A P Q delta) (productChild R L J A P Q delta diag)
    (emptyProductTag R L J A P Q)).trans (productParent_native R L J A P Q delta)

set_option linter.defProp false in
def productChart_child (x : (pointwisePair R L J A P Q).ordered.X) (hx : x ∈ (pointwisePair R L J A P Q).ordered.xs) :=
  let S := pointwisePair R L J A P Q
  let W := jointWord R L J A P Q
  letI := W.eqX
  letI := W.eqU
  (fromNative_child S W (productParent R L J A P Q delta) (productChild R L J A P Q delta diag)
    (emptyProductTag R L J A P Q) x hx).trans (productChild_native R L J A P Q delta diag x.down)

variable (N : GridBinary (symmetricCross (C:=C)) R L) (NR : GatherOuterNat R) (NL : GatherLeftNat L)
variable [∀ a : C, (leftFactor T a).LaxBraided] [∀ b : C, (rightFactor (T:=T) b).LaxBraided]
variable (hl : ∀ a : C, SameLeftGather T a L) (hr : ∀ b : C, SameRightGather R b)
variable (m : Middle T I) (mi : MiddleInv m) (h : MedialLinear m R L) (j : MedialInner m R L)
variable (unit_middle : m.cell I I I I ≫ unitCollapse R J = unitCollapse R J)

/-- A native diagonal yields a genuine comparison from integrating the pointwise tensor to
the independent tensor of the two separately integrated objects, at the original coefficients. -/
def binaryComparison :
    (integrate R L J N NR NL hl hr A).obj (fun r => independentAug R L (J.ρ I) (P r) (Q r)) ⟶
      independentAug R L (J.ρ I) ((integrate R L J N NR NL hl hr A).obj P) ((integrate R L J N NR NL hl hr A).obj Q) :=
  ((productChart R L J A P Q delta diag).accumulate R L J N NL hl).comp
    (((scopePair A P).ordered.binaryFubini R L J N NR NL hl hr m mi h j unit_middle (scopePair A Q).ordered).inv)

end
end ContextualComposition.RetainedScope.Native
