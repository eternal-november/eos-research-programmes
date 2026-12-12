module
public import ContextualComposition.FiniteCoefficientDayTreeGenerators
public import ContextualComposition.FiniteCoefficientDayMedial

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} (δ : Distributor S T)
variable (F G H K : C ⥤ Type u)

/-- The last argument is a sum. Both base paths start with the two right-associated products. -/
def LastSumLaw : Prop := ∀ a b c d : C,
  pairMap S (rebracket T a b c) (rebracket T a b d) ≫ δ.arrow (combine T a b) c d =
    δ.arrow a (combine T b c) (combine T b d) ≫ pairMap T (𝟙 a) (δ.arrow b c d) ≫
      rebracket T a b (combine S c d)

theorem expand_assoc_last (h : LastSumLaw δ) :
    expand δ (convolution T F G) H K ≫
      convolutionMap S (associateDay T F G H) (associateDay T F G K) =
    associateDay T F G (convolution S H K) ≫
      convolutionMap T (𝟙 F) (expand δ G H K) ≫
      expand δ F (convolution T G H) (convolution T G K) := by
  apply lastTree_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H) (K:=K)
  intro a b c d x y z w
  have p := onSecond δ (convolution T F G) H K _ c d (generator T F G a b x y) z w
  have q := OnGenerator.pair S (associateDay_onGenerator T F G H a b c x y z)
    (associateDay_onGenerator T F G K a b d x y w)
  have i := associateDay_onGenerator T F G (convolution S H K) a b _ x y (generator S H K c d z w)
  have j := OnGenerator.pair T (onIdentity F a x) (onSecond δ G H K b c d y z w)
  have k := onSecond δ F (convolution T G H) (convolution T G K) a _ _ x
    (generator T G H b c y z) (generator T G K b d y w)
  have e := p.comp q
  have u := i.comp (j.comp k)
  rw [h a b c d, ← Category.assoc] at e
  exact Eq.trans e (Eq.symm u)

variable [BraidedCategory C]

/-- The sum in the middle crosses the right and left factors in opposite orders. -/
def MiddleSumLaw : Prop := ∀ a b c d : C,
  pairMap S (rebracket T a b d) (rebracket T a c d) ≫
    leftArrow δ (combine T a b) (combine T a c) d ≫ pairMap T (δ.arrow a b c) (𝟙 d) =
  δ.arrow a (combine T b d) (combine T c d) ≫
    pairMap T (𝟙 a) (leftArrow δ b c d) ≫ rebracket T a (combine S b c) d

theorem expand_assoc_middle (h : MiddleSumLaw δ) :
    convolutionMap T (expand δ F G H) (𝟙 K) ≫
      expandLeft δ (convolution T F G) (convolution T F H) K ≫
      convolutionMap S (associateDay T F G K) (associateDay T F H K) =
    associateDay T F (convolution S G H) K ≫
      convolutionMap T (𝟙 F) (expandLeft δ G H K) ≫
      expand δ F (convolution T G K) (convolution T H K) := by
  apply middleTree_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H) (K:=K)
  intro a b c d x y z w
  have p := OnGenerator.pair T (onSecond δ F G H a b c x y z) (onIdentity K d w)
  have q := onFirst δ (convolution T F G) (convolution T F H) K _ _ d
    (generator T F G a b x y) (generator T F H a c x z) w
  have r := OnGenerator.pair S (associateDay_onGenerator T F G K a b d x y w)
    (associateDay_onGenerator T F H K a c d x z w)
  have i := associateDay_onGenerator T F (convolution S G H) K a _ d x (generator S G H b c y z) w
  have j := OnGenerator.pair T (onIdentity F a x) (onFirst δ G H K b c d y z w)
  have k := onSecond δ F (convolution T G K) (convolution T H K) a _ _ x
    (generator T G K b d y w) (generator T H K c d z w)
  have e := p.comp (q.comp r)
  have u := i.comp (j.comp k)
  rw [Category.assoc, h a b c d, ← Category.assoc] at e
  exact Eq.trans e (Eq.symm u)

/-- The first argument is a sum. Use the same braid-induced comparison in both paths. -/
def FirstSumLaw : Prop := ∀ a b c d : C,
  pairMap S (rebracket T a c d) (rebracket T b c d) ≫
    leftArrow δ (combine T a c) (combine T b c) d ≫ pairMap T (leftArrow δ a b c) (𝟙 d) =
  leftArrow δ a b (combine T c d) ≫ rebracket T (combine S a b) c d

theorem expand_assoc_first (h : FirstSumLaw δ) :
    convolutionMap T (expandLeft δ F G H) (𝟙 K) ≫
      expandLeft δ (convolution T F H) (convolution T G H) K ≫
      convolutionMap S (associateDay T F H K) (associateDay T G H K) =
    associateDay T (convolution S F G) H K ≫ expandLeft δ F G (convolution T H K) := by
  apply firstTree_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H) (K:=K)
  intro a b c d x y z w
  have p := OnGenerator.pair T (onFirst δ F G H a b c x y z) (onIdentity K d w)
  have q := onFirst δ (convolution T F H) (convolution T G H) K _ _ d
    (generator T F H a c x z) (generator T G H b c y z) w
  have r := OnGenerator.pair S (associateDay_onGenerator T F H K a c d x z w)
    (associateDay_onGenerator T G H K b c d y z w)
  have i := associateDay_onGenerator T (convolution S F G) H K _ c d (generator S F G a b x y) z w
  have j := onFirst δ F G (convolution T H K) a b _ x y (generator T H K c d z w)
  have e := p.comp (q.comp r)
  rw [Category.assoc, h a b c d] at e
  exact Eq.trans e (Eq.symm (i.comp j))

end ContextualComposition.FiniteCoefficientFamilies.Expansion
