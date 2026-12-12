module
public import ContextualComposition.NativeDependentPairFubini
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

@[expose] public section
namespace ContextualComposition.RetainedScope.Native

open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open ContextualComposition.NativeFinitePush ContextualComposition.NativeFinitePush.DependentFibre
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory

universe u v w
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {I : C}
local notation "ℙ" => standardPush (C:=C)

noncomputable section

/-- Regard an externally indexed conditional family as a native dependent pair over the
fixed scope, using the given address readout. -/
def fixedPair {X : Type w} (A : Aug ℙ I) (read : Fin A.base.n → X) :
    (X → Aug ℙ I) ⥤ NativeDependentPair I where
  obj P := ⟨A, fun r => P (read r)⟩
  map {P Q} h := { parent := AugHom.ident A, child := fun r => h (read r) }
  map_id _ := rfl
  map_comp {P Q U} f g := by
    apply NativeDependentPairHom.ext_native
    · exact (AugHom.ident_comp (AugHom.ident A)).symm
    · intro r
      rfl

private theorem mapTransport {D : Type*} [Category* D] {X : Type*}
    (P Q : X → D) (f : ∀ r, P r ⟶ Q r) {a b : X} (h : a = b) :
    f a ≫ eqToHom (congrArg Q h) = eqToHom (congrArg P h) ≫ f b := by
  subst b
  simp

/-- A native parent arrow over the indexing readout lifts to a natural transformation of
dependent pairs. The coefficient arrow on each target fibre is the supplied parent's own cell. -/
def changePair {X : Type w} {A B : Aug ℙ I} (d : A ⟶ B)
    (q : Fin A.base.n → X) (s : Fin B.base.n → X) (h : ∀ r, q r = s (d.native.addr r)) :
    fixedPair A q ⟶ fixedPair B s where
  app P := { parent := d, child := fun r => eqToHom (congrArg P (h r)) }
  naturality {P Q} f := by
    apply NativeDependentPairHom.ext_native
    · exact (AugHom.ident_comp d).trans (AugHom.comp_ident d).symm
    · intro r
      exact heq_of_eq (mapTransport P Q f (h r))

theorem changePair_parent {X : Type w} {A B : Aug ℙ I} (d : A ⟶ B)
    (q : Fin A.base.n → X) (s : Fin B.base.n → X) (h : ∀ r, q r = s (d.native.addr r)) (P : X → Aug ℙ I) :
    ((changePair d q s h).app P).parent = d := rfl

/-- Every native map to the terminal augmented family is the original native augmentation. -/
theorem discard_unique (A : Aug ℙ I) (f : A ⟶ AugHom.unit (S := ℙ) I) :
    f = AugHom.terminate A := AugHom.terminal f

variable {T : Bi (coeff (C:=C))}
variable (R : Gather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (L : LeftGather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (J : UnitCompat R I)
variable (N : GridBinary (symmetricCross (C:=C)) R L) (NR : GatherOuterNat R) (NL : GatherLeftNat L)
variable [∀ a : C, (leftFactor T a).LaxBraided] [∀ b : C, (rightFactor (T:=T) b).LaxBraided]
variable (hl : ∀ a : C, SameLeftGather T a L) (hr : ∀ b : C, SameRightGather R b)

/-- Fixed-scope integration is the actual original accumulation functor applied to dependent
pairs over a constant native parent. -/
def integrate (A : Aug ℙ I) :
    (Fin A.base.n → Aug ℙ I) ⥤ Aug ℙ I :=
  fixedPair A id ⋙ nativeAccumulationFunctor R L J N NR NL hl hr

abbrev separateScope (A : Aug ℙ I) := independentAug R L (J.ρ I) A A

/-- Decode the actual position in the independent tensor via its ordered product word. -/
def pairAddress (A : Aug ℙ I) (r : Fin (separateScope R L J A).base.n) : Fin A.base.n × Fin A.base.n :=
  (independentWord A.base A.base)[r]

/-- A supplied diagonal native parent map produces the integrated comparison to the scope
with two independently addressed parent occurrences. All off-diagonal parent cells are retained. -/
def splitAlongDiagonal (A : Aug ℙ I) (d : A ⟶ separateScope R L J A)
    (hd : ∀ r, pairAddress R L J A (d.native.addr r) = (r,r)) :
    fixedPair A (fun r => (r,r)) ⋙ nativeAccumulationFunctor R L J N NR NL hl hr ⟶
      fixedPair (separateScope R L J A) (pairAddress R L J A) ⋙ nativeAccumulationFunctor R L J N NR NL hl hr :=
  Functor.whiskerRight (changePair d (fun r => (r,r)) (pairAddress R L J A) (fun r => (hd r).symm))
    (nativeAccumulationFunctor R L J N NR NL hl hr)

/-- Use the actual independent tensor on each pair of conditional native families, with
the original aggregation maps at all fibre sizes. -/
def splitIndependent (A : Aug ℙ I) (d : A ⟶ separateScope R L J A)
    (hd : ∀ r, pairAddress R L J A (d.native.addr r) = (r,r)) (P Q : Fin A.base.n → Aug ℙ I) :
    (integrate R L J N NR NL hl hr A).obj (fun r => independentAug R L (J.ρ I) (P r) (Q r)) ⟶
      (integrate R L J N NR NL hl hr (separateScope R L J A)).obj (fun k =>
        independentAug R L (J.ρ I) (P (pairAddress R L J A k).1) (Q (pairAddress R L J A k).2)) :=
  (splitAlongDiagonal R L J N NR NL hl hr A d hd).app
    (fun z => independentAug R L (J.ρ I) (P z.1) (Q z.2))

end
end ContextualComposition.RetainedScope.Native
