module
public import ContextualComposition.RetainedScopeChartTags
public import ContextualComposition.RetainedScopePairSquares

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

private theorem child_relabel {U V : OrderedDependentAugData I} (d : OrderedDependentAugArrow U V)
    {x y : U.X} (e : x=y) (hx : x ∈ U.xs) (hy : y ∈ U.xs) :
    HEq (childMapOf d x hx) (childMapOf d y hy) := by subst y; rfl

variable {T : Bi (coeff (C:=C))}
variable (R : Gather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (L : LeftGather (binary (Additive.ofBraided (C:=C)).sum) T (𝟙_ C))
variable (J : UnitCompat R I)
variable (N : GridBinary (symmetricCross (C:=C)) R L) (NR : GatherOuterNat R) (NL : GatherLeftNat L)
variable [∀ a : C, (leftFactor T a).LaxBraided] [∀ b : C, (rightFactor (T:=T) b).LaxBraided]
variable (hl : ∀ a : C, SameLeftGather T a L) (hr : ∀ b : C, SameRightGather R b)
variable (A : Aug (standardPush (C:=C)) I)
variable {P P' Q Q' : Fin A.base.n → Aug (standardPush (C:=C)) I}
variable (delta : AugHom (standardPush (C:=C)) A (separateScope R L J A))
variable (diag : ∀ r, pairAddress R L J A (delta.native.addr r) = (r,r))
variable (f : ∀ r, P r ⟶ P' r) (g : ∀ r, Q r ⟶ Q' r)






theorem chart_parent_square :
    (parentMapOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered).comp (parentMapOf (productChart R L J A P' Q' delta diag)) = (parentMapOf (productChart R L J A P Q delta diag)).comp (parentMapOf (productConditionalMap R L J N NR NL hl hr A f g)) := by
  let P₀ := scopePair A P
  let Q₀ := scopePair A Q
  let P₁ := scopePair A P'
  let Q₁ := scopePair A Q'
  let hprod := (canonicalProduct_parent R L J N NR NL hl hr (conditionalMap A f) (conditionalMap A g)).trans
    (heq_of_eq (independentNativeWordMap_ident R L A.base A.base hl hr))
  exact read_square (congrArg Aug.base (pointwisePair R L J A P Q).parent_recovers)
    (congrArg Aug.base (pointwisePair R L J A P' Q').parent_recovers)
    (congrArg Aug.base (NativeDependentPair.product_parent_aug R L J P₀ Q₀))
    (congrArg Aug.base (NativeDependentPair.product_parent_aug R L J P₁ Q₁))
    (parallelConditionalMap R L J N NR NL hl hr A f g).outer_recovers (productChart_parent R L J A P' Q' delta diag) (productChart_parent R L J A P Q delta diag) hprod
    ((Hom.ident_comp delta.native).trans (Hom.comp_ident delta.native).symm)

private theorem childAtPair {U V : NativeDependentPair I} {t : (U.ordered.product R L J V.ordered).X} (x : Fin U.parent.base.n) (z : Fin V.parent.base.n)
    (e : t = ((⟨x⟩ : U.ParentTag),(⟨z⟩ : V.ParentTag))) :
    childWord (U.ordered.product R L J V.ordered) t = independentAug R L (J.ρ I) (U.child x) (V.child z) := by
  subst t
  exact NativeDependentPair.product_child_aug R L J U V x z

theorem chart_child_square (x : (pointwisePair R L J A P Q).ordered.X) (hx : x ∈ (pointwisePair R L J A P Q).ordered.xs) :
    HEq ((childMapOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x hx).comp (childMapOf (productChart R L J A P' Q' delta diag) (parentTagOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x) (parent_mem (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x hx)))
      ((childMapOf (productChart R L J A P Q delta diag) x hx).comp (childMapOf (productConditionalMap R L J N NR NL hl hr A f g) (parentTagOf (productChart R L J A P Q delta diag) x) (parent_mem (productChart R L J A P Q delta diag) x hx))) := by
  let P₀ := scopePair A P
  let Q₀ := scopePair A Q
  let P₁ := scopePair A P'
  let Q₁ := scopePair A Q'
  let G := (independentAugMap R L (J.ρ I) N NR NL hl hr (f x.down) (g x.down)).native
  let id₀ := Hom.ident (S:=standardPush (C:=C)) ((pointwisePair R L J A P Q).child x.down).base
  let id₁ := Hom.ident (S:=standardPush (C:=C)) ((pointwisePair R L J A P' Q').child x.down).base
  have x₀ : parentTagOf (productChart R L J A P Q delta diag) x = ((⟨x.down⟩ : P₀.ParentTag),(⟨x.down⟩ : Q₀.ParentTag)) := productParent_name R L J A P Q delta diag x.down
  have x₁ : parentTagOf (productChart R L J A P' Q' delta diag) (parentTagOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x) = ((⟨x.down⟩ : P₁.ParentTag),(⟨x.down⟩ : Q₁.ParentTag)) :=
    productParent_name R L J A P' Q' delta diag x.down
  have y₁ : parentTagOf (productConditionalMap R L J N NR NL hl hr A f g) (parentTagOf (productChart R L J A P Q delta diag) x) = ((⟨x.down⟩ : P₁.ParentTag),(⟨x.down⟩ : Q₁.ParentTag)) :=
    congrArg (parentTagOf (productConditionalMap R L J N NR NL hl hr A f g)) x₀
  let hpx : (⟨x.down⟩ : P₀.ParentTag) ∈ P₀.ordered.xs := by
    exact List.mem_map.mpr ⟨x.down,List.mem_finRange _,rfl⟩
  let hqx : (⟨x.down⟩ : Q₀.ParentTag) ∈ Q₀.ordered.xs := by
    exact List.mem_map.mpr ⟨x.down,List.mem_finRange _,rfl⟩
  have swap := (child_relabel (productConditionalMap R L J N NR NL hl hr A f g) x₀ (parent_mem (productChart R L J A P Q delta diag) x hx) ((mem_ordered_product _ _ _).mpr ⟨hpx,hqx⟩)).trans
    (canonicalProduct_child R L J N NR NL hl hr (conditionalMap A f) (conditionalMap A g) ⟨x.down⟩ hpx ⟨x.down⟩ hqx)
  have left := nativeHom_comp_heq (childMapOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x hx) (childMapOf (productChart R L J A P' Q' delta diag) (parentTagOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x) (parent_mem (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x hx)) G id₁
    (congrArg Aug.base ((pointwisePair R L J A P Q).child_recovers x))
    (congrArg Aug.base ((pointwisePair R L J A P' Q').child_recovers (parentTagOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x)))
    (congrArg Aug.base (childAtPair R L J (U:=P₁) (V:=Q₁) x.down x.down x₁))
    ((parallelConditionalMap R L J N NR NL hl hr A f g).inner_recovers x hx) (productChart_child R L J A P' Q' delta diag (parentTagOf (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x) (parent_mem (parallelConditionalMap R L J N NR NL hl hr A f g).ordered x hx))
  have right := nativeHom_comp_heq (childMapOf (productChart R L J A P Q delta diag) x hx) (childMapOf (productConditionalMap R L J N NR NL hl hr A f g) (parentTagOf (productChart R L J A P Q delta diag) x) (parent_mem (productChart R L J A P Q delta diag) x hx)) id₀ G
    (congrArg Aug.base ((pointwisePair R L J A P Q).child_recovers x))
    (congrArg Aug.base (childAtPair R L J (U:=P₀) (V:=Q₀) x.down x.down x₀))
    (congrArg Aug.base (childAtPair R L J (U:=P₁) (V:=Q₁) x.down x.down y₁))
    (productChart_child R L J A P Q delta diag x hx) swap
  exact left.trans ((heq_of_eq ((Hom.comp_ident G).trans (Hom.ident_comp G).symm)).trans right.symm)

/-- Naturality in the complete ordered dependent map, including all coefficient components. -/
theorem chart_naturality :
    (parallelConditionalMap R L J N NR NL hl hr A f g).ordered.comp (productChart R L J A P' Q' delta diag) = (productChart R L J A P Q delta diag).comp (productConditionalMap R L J N NR NL hl hr A f g) := by
  apply pair_square (parallelConditionalMap R L J N NR NL hl hr A f g).ordered (productChart R L J A P' Q' delta diag) (productChart R L J A P Q delta diag) (productConditionalMap R L J N NR NL hl hr A f g)
  · intro x
    exact (productParent_name R L J A P' Q' delta diag x.down).trans
      (congrArg (parentTagOf (productConditionalMap R L J N NR NL hl hr A f g)) (productParent_name R L J A P Q delta diag x.down)).symm
  · intro x z
    exact chart_child_change R L J A delta diag N NR NL hl hr f g x.down z
  · exact chart_parent_square R L J N NR NL hl hr A delta diag f g
  · exact chart_child_square R L J N NR NL hl hr A delta diag f g

variable (m : Middle T I) (mi : MiddleInv m) (h : MedialLinear m R L) (j : MedialInner m R L)
variable (unit_middle : m.cell I I I I ≫ unitCollapse R J = unitCollapse R J)

/-- The complete binary scope split is natural in both conditional families on native arrows. -/
def naturalBinaryComparison :
    conditionalTensor R L J N NR NL hl hr A ⋙ integrate R L J N NR NL hl hr A ⟶ separateIntegrations R L J N NR NL hl hr A where
  app x := binaryComparison R L J A x.1 x.2 delta diag N NR NL hl hr m mi h j unit_middle
  naturality {x y} f := binary_natural_of_chart R L J N NR NL hl hr A delta diag m mi h j unit_middle f.1 f.2
    (chart_naturality R L J N NR NL hl hr A delta diag f.1 f.2)

end
end ContextualComposition.RetainedScope.Native
