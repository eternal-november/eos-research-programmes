module
public import ContextualComposition.RetainedScopeConditionalMaps
public import ContextualComposition.RetainedScopeProductRead
public import ContextualComposition.RetainedScopeProductCells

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
variable (A : Aug (standardPush (C:=C)) I) (P Q : Fin A.base.n → Aug (standardPush (C:=C)) I)
variable (delta : AugHom (standardPush (C:=C)) A (separateScope R L J A))
variable (diag : ∀ r, pairAddress R L J A (delta.native.addr r) = (r,r))

abbrev childTagOf {A B : OrderedDependentAugData I} (f : OrderedDependentAugArrow A B) (x : A.X) : A.U → B.U :=
  letI := B.eqX
  letI := B.eqU
  f.map.child x

abbrev childName (x : Fin A.base.n) := childTagOf (productChart R L J A P Q delta diag) ⟨x⟩

theorem childName_at (r : Fin A.base.n) (i : Fin ((pointwisePair R L J A P Q).child r).base.n) :
    let k := independentPairEquiv (P r).base (Q r).base i
    childName R L J A P Q delta diag r ((pointwisePair R L J A P Q).childTag r i) =
      ((scopePair A P).childTag r k.1,(scopePair A Q).childTag r k.2) := by
  intro k
  let S := pointwisePair R L J A P Q
  let W := jointWord R L J A P Q
  let q := productChild R L J A P Q delta diag r
  let x := parentName S W (productParent R L J A P Q delta) r
  exact (extendTags_at (S.childTag r) (S.childView r).tag_injective (fun j => (W.us x)[q.native.addr j])
    (emptyProductTag R L J A P Q) i).trans (productChild_name R L J A P Q delta diag r i)

private theorem extend_miss {X U V : Type*} (t : X → U) (f : X → V) (d : V) (z : U) (h : ∀ x, t x ≠ z) :
    extendTags t f d z = d := by
  classical
  unfold extendTags
  exact dite_eq_right (fun ⟨x,hx⟩ => h x hx)

theorem childName_empty (r : Fin A.base.n) :
    childName R L J A P Q delta diag r ⟨none⟩ = emptyProductTag R L J A P Q := by
  let S := pointwisePair R L J A P Q
  let W := jointWord R L J A P Q
  let q := productChild R L J A P Q delta diag r
  let x := parentName S W (productParent R L J A P Q delta) r
  let op := fun j => (W.us x)[q.native.addr j]
  refine extend_miss (S.childTag r) op (emptyProductTag R L J A P Q) ⟨none⟩ ?_
  intro i h
  have impossible : some (Sigma.mk r i) = (none : Option S.Branch) := congrArg (fun t : S.ChildTag => t.down) h
  cases impossible

theorem childName_other {r s : Fin A.base.n} (i : Fin ((pointwisePair R L J A P Q).child s).base.n) (e : r ≠ s) :
    childName R L J A P Q delta diag r ((pointwisePair R L J A P Q).childTag s i) = emptyProductTag R L J A P Q := by
  let S := pointwisePair R L J A P Q
  let W := jointWord R L J A P Q
  let q := productChild R L J A P Q delta diag r
  let x := parentName S W (productParent R L J A P Q delta) r
  let op := fun j => (W.us x)[q.native.addr j]
  refine extend_miss (S.childTag r) op (emptyProductTag R L J A P Q) (S.childTag s i) ?_
  intro k h
  exact e (congrArg Sigma.fst (Option.some.inj (congrArg ULift.down h)))

variable (N : GridBinary (symmetricCross (C:=C)) R L) (NR : GatherOuterNat R) (NL : GatherLeftNat L)
variable [∀ a : C, (leftFactor T a).LaxBraided] [∀ b : C, (rightFactor (T:=T) b).LaxBraided]
variable (hl : ∀ a : C, SameLeftGather T a L) (hr : ∀ b : C, SameRightGather R b)
variable {P Q} {P' Q' : Fin A.base.n → Aug (standardPush (C:=C)) I}
variable (f : ∀ r, P r ⟶ P' r) (g : ∀ r, Q r ⟶ Q' r)

/-- The two products of chart changes agree on every auxiliary child name, including the
absent tag and supported tags of a different parent. -/
theorem chart_child_change (r : Fin A.base.n) (z : (pointwisePair R L J A P Q).ChildTag) :
    let s := parallelConditionalMap R L J N NR NL hl hr A f g
    childName R L J A P' Q' delta diag r (s.childFunction r z) =
      Prod.map ((conditionalMap A f).childFunction r) ((conditionalMap A g).childFunction r)
        (childName R L J A P Q delta diag r z) := by
  intro s
  rcases z with ⟨_ | ⟨t,k⟩⟩
  · change childName R L J A P' Q' delta diag r ⟨none⟩ =
      Prod.map _ _ (childName R L J A P Q delta diag r ⟨none⟩)
    rw [childName_empty,childName_empty]
    rfl
  · let S := pointwisePair R L J A P Q
    let S' := pointwisePair R L J A P' Q'
    let k' := (independentAugMap R L (J.ρ I) N NR NL hl hr (f t) (g t)).native.addr k
    change childName R L J A P' Q' delta diag r (S'.childTag t k') = Prod.map _ _ (childName R L J A P Q delta diag r (S.childTag t k))
    by_cases ht : r = t
    · subst t
      have x := childName_at R L J A P' Q' delta diag r k'
      have y := childName_at R L J A P Q delta diag r k
      refine x.trans (Eq.trans ?_ (congrArg (Prod.map ((conditionalMap A f).childFunction r) ((conditionalMap A g).childFunction r)) y).symm)
      exact congrArg (Prod.map ((scopePair A P').childTag r) ((scopePair A Q').childTag r))
        (independentPairEquiv_addr R L (f r).native (g r).native k)
    · rw [childName_other R L J A P' Q' delta diag k' ht,childName_other R L J A P Q delta diag k ht]
      rfl

end
end ContextualComposition.RetainedScope.Native
