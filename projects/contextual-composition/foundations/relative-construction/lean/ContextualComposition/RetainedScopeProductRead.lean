module
public import ContextualComposition.RetainedScopeProductChart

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

def orderedTags {A B : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) : A.X × A.U → B.X × B.U :=
  letI := B.eqX
  letI := B.eqU
  origDepCarrier f.map

omit [(b : C) → (rightFactor (T:=T) b).LaxBraided] in
/-- An accumulated arrow reads both tags of its original supported dependent map. -/
theorem ordered_read_map {A B : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) (i : Fin (A.accumulate R L J).base.n) :
    B.read R L J ((f.accumulate R L J N NL hl).native.addr i) =
      orderedTags f (A.read R L J i) := by
  let := A.eqX
  let := B.eqX
  let := B.eqU
  exact wordCarrier_get (origDepCarrier f.map) (origDepCarrier_support f.map) (dependentWord_nodup B.xs_unique B.us_unique) i

omit [(b : C) → (rightFactor (T:=T) b).LaxBraided] in
/-- The target read of a represented arrow is determined by the genuine finite parent and child
indices; unsupported tag defaults do not participate in the formula. -/
theorem presented_read (A : NativeDependentPair I) (B : OrderedDependentAugData I)
    (p : AugHom (standardPush (C:=C)) A.parent (parentWord B))
    (q : ∀ r, AugHom (standardPush (C:=C)) (A.child r) (childWord B (parentName A B p r))) (fb : B.U)
    (i : Fin (A.accumulate R L J).base.n) :
    let r := A.readBranch R L J i
    B.read R L J (((fromNative A B p q fb).arrow.accumulate R L J N NL hl).native.addr i) =
      (parentName A B p r.1, (B.us (parentName A B p r.1))[(q r.1).native.addr r.2]) := by
  intro z
  let D := (fromNative A B p q fb).arrow
  let calcTag := orderedTags D
  calc
    _ = calcTag (A.ordered.read R L J i) := ordered_read_map R L J N NL hl D i
    _ = calcTag (A.rawBranch z) := congrArg calcTag (A.read_rawBranch R L J i).symm
    _ = _ := congrArg (fun w : B.U => (parentName A B p z.1,w)) (extendTags_at (A.childTag z.1) (A.childView z.1).tag_injective
      (fun j => (B.us (parentName A B p z.1))[(q z.1).native.addr j]) fb z.2)

variable (A : Aug (standardPush (C:=C)) I) (P Q : Fin A.base.n → Aug (standardPush (C:=C)) I)
variable (delta : AugHom (standardPush (C:=C)) A (separateScope R L J A))
variable (diag : ∀ r, pairAddress R L J A (delta.native.addr r) = (r,r))

omit [(a : C) → (leftFactor T a).LaxBraided] [(b : C) → (rightFactor (T:=T) b).LaxBraided] in
theorem productChild_name (r : Fin A.base.n) (i : Fin ((pointwisePair R L J A P Q).child r).base.n) :
    let W := jointWord R L J A P Q
    let z := parentName (pointwisePair R L J A P Q) W (productParent R L J A P Q delta) r
    let raw := independentPairEquiv (P r).base (Q r).base i
    (W.us z)[(productChild R L J A P Q delta diag r).native.addr i] =
      ((scopePair A P).childTag r raw.1, (scopePair A Q).childTag r raw.2) := by
  intro W z raw
  let tag := Prod.map ((scopePair A P).childTag r) ((scopePair A Q).childTag r)
  have hz : z = ((⟨r⟩ : (scopePair A P).ParentTag),(⟨r⟩ : (scopePair A Q).ParentTag)) := productParent_name R L J A P Q delta diag r
  have words : (independentWord (P r).base (Q r).base).map tag = W.us z :=
    (map_product_word ((scopePair A P).childTag r) ((scopePair A Q).childTag r) (List.finRange _) (List.finRange _)).trans (congrArg W.us hz).symm
  have k := castArrow_addr (AugHom.ident ((pointwisePair R L J A P Q).child r)) rfl
    ((congrArg (childWord W) hz).trans (NativeDependentPair.product_child_aug R L J (scopePair A P) (scopePair A Q) r r)) i
  exact namedPosition tag words ((productChild R L J A P Q delta diag r).native.addr i) i (congrArg Fin.val k)

attribute [local irreducible] presentWord in
set_option maxHeartbeats 600000 in
theorem productChart_read (i : Fin ((pointwisePair R L J A P Q).accumulate R L J).base.n) :
    let z := (pointwisePair R L J A P Q).readBranch R L J i
    let k := independentPairEquiv (P z.1).base (Q z.1).base z.2
    (jointWord R L J A P Q).read R L J (((productChart R L J A P Q delta diag).accumulate R L J N NL hl).native.addr i) =
      (((⟨z.1⟩ : (scopePair A P).ParentTag),(⟨z.1⟩ : (scopePair A Q).ParentTag)),((scopePair A P).childTag z.1 k.1,(scopePair A Q).childTag z.1 k.2)) := by
  intro z k
  exact (presented_read R L J N NL hl (pointwisePair R L J A P Q) (jointWord R L J A P Q) (productParent R L J A P Q delta) (productChild R L J A P Q delta diag)
    (emptyProductTag R L J A P Q) i).trans
    (Prod.ext (productParent_name R L J A P Q delta diag z.1) (productChild_name R L J A P Q delta diag z.1 z.2))

variable (m : Middle T I) (mi : MiddleInv m) (h : MedialLinear m R L) (j : MedialInner m R L)
variable (unit_middle : m.cell I I I I ≫ unitCollapse R J = unitCollapse R J)

/-- The final binary comparison carries each original branch (r,x,y) to the ordered pair of
branches ((r,x),(r,y)), including branches with repeated or invisible coefficient labels. -/
theorem binaryComparison_address (i : Fin ((pointwisePair R L J A P Q).accumulate R L J).base.n) :
    let z := (pointwisePair R L J A P Q).readBranch R L J i
    let xy := independentPairEquiv (P z.1).base (Q z.1).base z.2
    let e := (binaryComparison R L J A P Q delta diag N NR NL hl hr m mi h j unit_middle).native.addr i
    let pair := independentPairEquiv ((scopePair A P).accumulate R L J).base ((scopePair A Q).accumulate R L J).base e
    ((scopePair A P).readBranch R L J pair.1,(scopePair A Q).readBranch R L J pair.2) =
      (⟨z.1,xy.1⟩,⟨z.1,xy.2⟩) := by
  intro z xy e pair
  let P₀ := scopePair A P
  let Q₀ := scopePair A Q
  let W := jointWord R L J A P Q
  let f := P₀.ordered.binaryFubini R L J N NR NL hl hr m mi h j unit_middle Q₀.ordered
  let k := (((productChart R L J A P Q delta diag).accumulate R L J N NL hl).native.addr i)
  have inv : f.hom.native.addr e = k := congrArg (fun g => (AugHom.native g).addr k) f.inv_hom
  have src := productChart_read R L J N NL hl A P Q delta diag i
  have raw := P₀.ordered.binaryFubini_read_pair R L N NR NL hl hr J m mi h j unit_middle Q₀.ordered e
  let swap (v : W.X × W.U) := ((v.1.1,v.2.1),(v.1.2,v.2.2))
  have middle := (congrArg swap ((congrArg (W.read R L J) inv).trans src)).symm.trans raw
  apply Prod.ext
  · apply P₀.rawBranch_inj
    exact (P₀.read_rawBranch R L J pair.1).trans (congrArg Prod.fst middle).symm
  · apply Q₀.rawBranch_inj
    exact (Q₀.read_rawBranch R L J pair.2).trans (congrArg Prod.snd middle).symm

end
end ContextualComposition.RetainedScope.Native
