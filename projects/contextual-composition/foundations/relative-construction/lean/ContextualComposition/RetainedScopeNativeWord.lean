module
public import ContextualComposition.RetainedScopeWordPresentation

@[expose] public section
namespace ContextualComposition.RetainedScope.WordPresentation
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open ContextualComposition.NativeFinitePush ContextualComposition.NativeFinitePush.DependentFibre
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {I : C}

noncomputable section

/-- Retype a native augmented arrow at equal source/target presentations.
The full original coefficient arrow is used. -/
def castArrow {A B A' B' : Aug (standardPush (C:=C)) I} (f : AugHom (standardPush (C:=C)) A B) (h : A' = A) (k : B' = B) : AugHom (standardPush (C:=C)) A' B' := by
  subst A'; subst B'; exact f

theorem castArrow_native {A B A' B' : Aug (standardPush (C:=C)) I} (f : AugHom (standardPush (C:=C)) A B) (h : A' = A) (k : B' = B) :
    HEq (castArrow f h k).native f.native := by subst A'; subst B'; rfl

theorem castArrow_addr {A B A' B' : Aug (standardPush (C:=C)) I} (f : AugHom (standardPush (C:=C)) A B) (h : A' = A) (k : B' = B) (i : Fin A'.base.n) :
    Fin.cast (congrArg (fun b => b.base.n) k) ((castArrow f h k).native.addr i) =
      f.native.addr (Fin.cast (congrArg (fun a => a.base.n) h) i) := by subst A'; subst B'; rfl

/-- Extend a map given on actual finite addresses to auxiliary tags. Only supported tags enter
the word maps; the supplied fallback handles extra tags without selecting nonexistent addresses. -/
def extendTags {A U V : Type*} (t : A → U) (f : A → V) (fallback : V) (z : U) : V := by
  classical
  exact if h : ∃ i, t i = z then f h.choose else fallback

theorem extendTags_at {A U V : Type*} (t : A → U) (inj : Function.Injective t) (f : A → V) (fallback : V) (i : A) :
    extendTags t f fallback (t i) = f i := by
  classical
  have h : ∃ j, t j = t i := ⟨i,rfl⟩
  exact (dite_eq_left h).trans (congrArg f (inj h.choose_spec))

variable (A : NativeDependentPair I) (B : OrderedDependentAugData I)
variable (p : AugHom (standardPush (C:=C)) A.parent (parentWord B))

abbrev parentName (i : Fin A.parent.base.n) : B.X := B.xs[p.native.addr i]

variable (q : ∀ i, AugHom (standardPush (C:=C)) (A.child i) (childWord B (parentName A B p i))) (fallback : B.U)

/-- Present an actual native input arrow in an arbitrary supported target word. The source
uses its original finite views. No bijection between the two ambient tag types is required. -/
def fromNative : PairCoordinates A.ordered B where
  parent z := parentName A B p z.down
  child z := extendTags (A.childTag z.down) (fun i => (B.us (parentName A B p z.down))[(q z.down).native.addr i]) fallback
  parentMap := castArrow p A.parent_recovers rfl
  childMap x _ := castArrow (q x.down) (A.child_recovers x) rfl
  parent_read i := by
    have h := castArrow_addr (B' := parentWord B) p A.parent_recovers rfl i
    have read := A.parentView.word_get i
    change B.xs[(castArrow p A.parent_recovers rfl).native.addr i] =
      B.xs[p.native.addr (A.parentView.word[i]).down]
    apply congrArg (fun j : Fin B.xs.length => B.xs[j])
    exact h.trans (congrArg (fun z : A.ParentTag => p.native.addr z.down) read.symm)
  child_read x _ i := by
    have h := castArrow_addr (B' := childWord B (parentName A B p x.down)) (q x.down) (A.child_recovers x) rfl i
    have read := (A.childView x.down).word_get i
    change (B.us (parentName A B p x.down))[(castArrow (q x.down) (A.child_recovers x) rfl).native.addr i] =
      extendTags (A.childTag x.down) _ fallback ((A.childView x.down).word[i])
    have recover := extendTags_at (A.childTag x.down) (A.childView x.down).tag_injective
      (fun i => (B.us (parentName A B p x.down))[(q x.down).native.addr i]) fallback
      (Fin.cast (A.childView x.down).word_len i)
    exact (congrArg (fun j : Fin (B.us (parentName A B p x.down)).length =>
      (B.us (parentName A B p x.down))[j]) h).trans (recover.symm.trans
        (congrArg (extendTags (A.childTag x.down) (fun i => (B.us (parentName A B p x.down))[(q x.down).native.addr i]) fallback) read.symm))

theorem fromNative_parent :
    letI := B.eqX
    letI := B.eqU
    HEq ((fromNative A B p q fallback).arrow.map.outerNative B.xs_unique) p.native := by
  let := B.eqX
  let := B.eqU
  exact (heq_of_eq (fromNative A B p q fallback).parent_recovers).trans (castArrow_native p A.parent_recovers rfl)

theorem fromNative_child (z : A.ordered.X) (hz : z ∈ A.ordered.xs) :
    letI := B.eqX
    letI := B.eqU
    let g := fromNative A B p q fallback
    HEq (g.arrow.map.innerNative z hz (B.us_unique (g.parent z) (g.parentImage.support z hz))) (q z.down).native := by
  let := B.eqX
  let := B.eqU
  exact (heq_of_eq ((fromNative A B p q fallback).child_recovers z hz)).trans (castArrow_native (q z.down) (A.child_recovers z) rfl)

end
end ContextualComposition.RetainedScope.WordPresentation
