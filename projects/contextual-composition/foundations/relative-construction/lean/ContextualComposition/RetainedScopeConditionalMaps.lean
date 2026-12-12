module
public import ContextualComposition.RetainedScopeProductChart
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
variable {T : Bi (coeff (C:=C))}
variable (R : Gather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (L : LeftGather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (J : UnitCompat R I)
variable (N : GridBinary (symmetricCross (C:=C)) R L) (NR : GatherOuterNat R) (NL : GatherLeftNat L)
variable [∀ a : C, (leftFactor T a).LaxBraided] [∀ b : C, (rightFactor (T:=T) b).LaxBraided]
variable (hl : ∀ a : C, SameLeftGather T a L) (hr : ∀ b : C, SameRightGather R b)
variable (A : Aug (standardPush (C:=C)) I)
variable {P P' Q Q' : Fin A.base.n → Aug (standardPush (C:=C)) I}

def conditionalMap (f : ∀ r, P r ⟶ P' r) : NativeDependentPairHom (scopePair A P) (scopePair A P') :=
  (fixedPair A id).map f

def parallelConditionalMap (f : ∀ r, P r ⟶ P' r) (g : ∀ r, Q r ⟶ Q' r) :
    NativeDependentPairHom (pointwisePair R L J A P Q) (pointwisePair R L J A P' Q') :=
  conditionalMap A (fun r => independentAugMap R L (J.ρ I) N NR NL hl hr (f r) (g r))

def productConditionalMap (f : ∀ r, P r ⟶ P' r) (g : ∀ r, Q r ⟶ Q' r) :
    OrderedDependentAugArrow (jointWord R L J A P Q) (jointWord R L J A P' Q') :=
  (conditionalMap A f).ordered.product R L J N NR NL hl hr (conditionalMap A g).ordered

abbrev ScopeContexts (A : Aug (standardPush (C:=C)) I) := Fin A.base.n → Aug (standardPush (C:=C)) I

/-- Pointwise independent tensor on native conditional families and every pair of their native maps. -/
def conditionalTensor : (ScopeContexts A × ScopeContexts A) ⥤ ScopeContexts A where
  obj P r := independentAug R L (J.ρ I) (P.1 r) (P.2 r)
  map f r := independentAugMap R L (J.ρ I) N NR NL hl hr (f.1 r) (f.2 r)
  map_id x := funext fun r => independentAugMap_ident R L (J.ρ I) N NR NL hl hr (x.1 r) (x.2 r)
  map_comp f g := funext fun r => independentAugMap_comp R L (J.ρ I) N NR NL hl hr (f.1 r) (f.2 r) (g.1 r) (g.2 r)

/-- Integration followed by the independent product on the two separate copies of the scope. -/
def separateIntegrations : (ScopeContexts A × ScopeContexts A) ⥤ Aug (standardPush (C:=C)) I where
  obj x := independentAug R L (J.ρ I) ((integrate R L J N NR NL hl hr A).obj x.1) ((integrate R L J N NR NL hl hr A).obj x.2)
  map f := independentAugMap R L (J.ρ I) N NR NL hl hr ((integrate R L J N NR NL hl hr A).map f.1) ((integrate R L J N NR NL hl hr A).map f.2)
  map_id x := by
    change independentAugMap _ _ _ _ _ _ _ _ ((integrate R L J N NR NL hl hr A).map (𝟙 x.1)) ((integrate R L J N NR NL hl hr A).map (𝟙 x.2)) = _
    rw [Functor.map_id,Functor.map_id]
    exact independentAugMap_ident _ _ _ _ _ _ _ _ _ _
  map_comp f g := by
    change independentAugMap _ _ _ _ _ _ _ _ ((integrate R L J N NR NL hl hr A).map (f.1 ≫ g.1)) ((integrate R L J N NR NL hl hr A).map (f.2 ≫ g.2)) = _
    rw [Functor.map_comp,Functor.map_comp]
    exact independentAugMap_comp _ _ _ _ _ _ _ _ _ _ _ _

abbrev contextPairHom (f : ∀ r, P r ⟶ P' r) (g : ∀ r, Q r ⟶ Q' r) :
    (show ScopeContexts A × ScopeContexts A from (P,Q)) ⟶ (P',Q') := ⟨f,g⟩

variable (delta : AugHom (standardPush (C:=C)) A (separateScope R L J A))
variable (diag : ∀ r, pairAddress R L J A (delta.native.addr r) = (r,r))
variable (m : Middle T I) (mi : MiddleInv m) (h : MedialLinear m R L) (j : MedialInner m R L)
variable (unit_middle : m.cell I I I I ≫ unitCollapse R J = unitCollapse R J)

private theorem mate {D : Type*} [Category* D] {a b c d : D} (f : a ⟶ b) (g : c ⟶ d)
    (x : a ≅ c) (y : b ≅ d) (comm : f ≫ y.hom = x.hom ≫ g) :
    g ≫ y.inv = x.inv ≫ f := by
  apply (cancel_epi x.hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,← comm,Category.assoc,Iso.hom_inv_id,Category.comp_id]

private def asIso {U V : Aug (standardPush (C:=C)) I} (e : NativeAugmentedIso U V) : U ≅ V where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv
  inv_hom_id := e.inv_hom

private theorem paste_comp {D : Type*} [Category* D] {a b c d e f : D}
    (k : a ⟶ b) (u : a ⟶ c) (v : b ⟶ d) (g : c ⟶ d) (w : e ⟶ f) (i : e ≅ c) (l : f ≅ d)
    (first : k ≫ v = u ≫ g) (second : w ≫ l.hom = i.hom ≫ g) :
    k ≫ v ≫ l.inv = (u ≫ i.inv) ≫ w := by
  rw [← Category.assoc,first,Category.assoc,mate w g i l second,Category.assoc]

/-- A square of ordered dependent arrows gives the square after accumulation and inverse
binary Fubini. Both maps in the result are independently computed native maps. -/
theorem fubini_square {U U' V V' W W' : OrderedDependentAugData I}
    (p : OrderedDependentAugArrow U U') (f : OrderedDependentAugArrow V V') (g : OrderedDependentAugArrow W W')
    (c : OrderedDependentAugArrow U (V.product R L J W)) (c' : OrderedDependentAugArrow U' (V'.product R L J W'))
    (square : p.comp c' = c.comp (f.product R L J N NR NL hl hr g)) :
    (p.accumulate R L J N NL hl).comp ((c'.accumulate R L J N NL hl).comp
        (V'.binaryFubini R L J N NR NL hl hr m mi h j unit_middle W').inv) =
      ((c.accumulate R L J N NL hl).comp (V.binaryFubini R L J N NR NL hl hr m mi h j unit_middle W).inv).comp
        (independentAugMap R L (J.ρ I) N NR NL hl hr (f.accumulate R L J N NL hl) (g.accumulate R L J N NL hl)) := by
  let acc {U V : OrderedDependentAugData I} (k : OrderedDependentAugArrow U V) := k.accumulate R L J N NL hl
  let prd := f.product R L J N NR NL hl hr g
  have first : (acc p).comp (acc c') = (acc c).comp (acc prd) :=
    (OrderedDependentAugArrow.accumulate_comp R L J N NR NL hl hr p c').symm.trans
      ((congrArg (fun a => acc a) square).trans (OrderedDependentAugArrow.accumulate_comp R L J N NR NL hl hr c prd))
  let t := independentAugMap R L (J.ρ I) N NR NL hl hr (acc f) (acc g)
  let i := asIso (V.binaryFubini R L J N NR NL hl hr m mi h j unit_middle W)
  let l := asIso (V'.binaryFubini R L J N NR NL hl hr m mi h j unit_middle W')
  have second := OrderedDependentAugArrow.binaryFubini_natural R L J N NR NL hl hr m mi h j unit_middle f g
  exact paste_comp (D := Aug (standardPush (C:=C)) I) (acc p) (acc c) (acc c') (acc prd) t i l first second

set_option linter.defProp false in
/-- The Fubini pasting on the actual native families specializes to the represented chart square. -/
def binary_natural_of_chart (f : ∀ r, P r ⟶ P' r) (g : ∀ r, Q r ⟶ Q' r)
    (sq : (parallelConditionalMap R L J N NR NL hl hr A f g).ordered.comp (productChart R L J A P' Q' delta diag) =
      (productChart R L J A P Q delta diag).comp (productConditionalMap R L J N NR NL hl hr A f g)) :=
  fubini_square R L J N NR NL hl hr m mi h j unit_middle
    (parallelConditionalMap R L J N NR NL hl hr A f g).ordered (conditionalMap A f).ordered (conditionalMap A g).ordered
    (productChart R L J A P Q delta diag) (productChart R L J A P' Q' delta diag) sq

end
end ContextualComposition.RetainedScope.Native
