module
public import ContextualComposition.FiniteCoefficientDayOnGenerator
public import ContextualComposition.FiniteCoefficientDayFourGenerators
public import ContextualComposition.FiniteCoefficientDayLeftExpansion

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C}
variable {F G H K R : C ⥤ Type u}

/-- The two binary Day sums in a product can be tested independently at all four entries. -/
theorem grid_ext {l r : convolution T (convolution S F G) (convolution S H K) ⟶ R}
    (h : ∀ (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d),
      l.app _ (generator T (convolution S F G) (convolution S H K) _ _ (generator S F G a b x y) (generator S H K c d z w)) =
      r.app _ (generator T (convolution S F G) (convolution S H K) _ _ (generator S F G a b x y) (generator S H K c d z w))) :
    l = r := by
  apply triple_ext (T:=T) (S:=S) (F:=convolution S F G) (G:=H) (H:=K)
  intro i c d t z w
  let y := generator S H K c d z w
  have h' : partialLast (S:=T) (G:=convolution S F G) (K:=convolution S H K) l (combine S c d) y =
      partialLast (S:=T) (G:=convolution S F G) (K:=convolution S H K) r (combine S c d) y :=
    generator_ext S (fun a b p q => h a b c d p q z w)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' i) t

variable [BraidedCategory C] (δ : Distributor S T)
variable (F G H K : C ⥤ Type u)
variable (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d)

omit [BraidedCategory C] in
theorem onSecond :
    OnGenerator (δ.arrow a b c) (expand δ F G H)
      (generator T F (convolution S G H) a _ x (generator S G H b c y z))
      (generator S (convolution T F G) (convolution T F H) _ _ (generator T F G a b x y) (generator T F H a c x z)) :=
  expand_generator δ F G H a b c x y z

theorem onFirst :
    OnGenerator (leftArrow δ a b c) (expandLeft δ F G H)
      (generator T (convolution S F G) H _ c (generator S F G a b x y) z)
      (generator S (convolution T F H) (convolution T G H) _ _ (generator T F H a c x z) (generator T G H b c y z)) :=
  expandLeft_generator δ F G H a b c x y z

end ContextualComposition.FiniteCoefficientFamilies.Expansion
