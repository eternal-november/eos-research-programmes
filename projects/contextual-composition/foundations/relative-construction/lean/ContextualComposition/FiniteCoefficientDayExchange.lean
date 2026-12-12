module
public import ContextualComposition.FiniteCoefficientDayGrid
public import ContextualComposition.FiniteCoefficientDayMedial

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {T : MonoidalCategory C} (βT : @BraidedCategory C _ T) {S : MonoidalCategory C} [βS : @BraidedCategory C _ S]
variable (δ : Distributor S T)

def columns (a b c d : C) :
    combine S (combine S (combine T a c) (combine T a d)) (combine S (combine T b c) (combine T b d)) ⟶
      combine T (combine S a b) (combine S c d) :=
  medial S (combine T a c) (combine T a d) (combine T b c) (combine T b d) ≫
    pairMap S (leftArrow δ a b c) (leftArrow δ a b d) ≫ δ.arrow (combine S a b) c d

def rows (a b c d : C) :
    combine S (combine S (combine T a c) (combine T a d)) (combine S (combine T b c) (combine T b d)) ⟶
      combine T (combine S a b) (combine S c d) :=
  pairMap S (δ.arrow a c d) (δ.arrow b c d) ≫ leftArrow δ a b (combine S c d)

variable (F G H K : C ⥤ Type u)
abbrev gridSource (S T : MonoidalCategory C) (F G H K : C ⥤ Type u) :=
  convolution T (convolution S F G) (convolution S H K)
abbrev gridTarget (S T : MonoidalCategory C) (F G H K : C ⥤ Type u) :=
  convolution S (result S T F H K) (result S T G H K)

def expandColumns : gridSource S T F G H K ⟶ gridTarget S T F G H K :=
  expand δ (convolution S F G) H K ≫
    convolutionMap S (expandLeft δ F G H) (expandLeft δ F G K) ≫
      medialDay S (convolution T F H) (convolution T G H) (convolution T F K) (convolution T G K)

def expandRows : gridSource S T F G H K ⟶ gridTarget S T F G H K :=
  expandLeft δ F G (convolution S H K) ≫ convolutionMap S (expand δ F H K) (expand δ G H K)


variable (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d)

def gridInput (S T : MonoidalCategory C) :
    (gridSource S T F G H K).obj (combine T (combine S a b) (combine S c d)) :=
  generator T (convolution S F G) (convolution S H K) _ _ (generator S F G a b x y) (generator S H K c d z w)

def gridOutput (S T : MonoidalCategory C) :
    (gridTarget S T F G H K).obj
      (combine S (combine S (combine T a c) (combine T a d)) (combine S (combine T b c) (combine T b d))) :=
  generator S (result S T F H K) (result S T G H K) _ _
    (generator S (convolution T F H) (convolution T F K) _ _ (generator T F H a c x z) (generator T F K a d x w))
    (generator S (convolution T G H) (convolution T G K) _ _ (generator T G H b c y z) (generator T G K b d y w))

omit βS in
theorem rows_generator :
    OnGenerator (rows βT δ a b c d) (expandRows βT δ F G H K)
      (gridInput F G H K a b c d x y z w S T) (gridOutput F G H K a b c d x y z w S T) :=
  (onFirst δ F G (convolution S H K) a b _ x y (generator S H K c d z w)).comp
    (OnGenerator.pair S (onSecond δ F H K a c d x z w) (onSecond δ G H K b c d y z w))

theorem columns_generator :
    OnGenerator (columns βT δ a b c d) (expandColumns βT δ F G H K)
      (gridInput F G H K a b c d x y z w S T) (gridOutput F G H K a b c d x y z w S T) := by
  have u := onSecond δ (convolution S F G) H K _ c d (generator S F G a b x y) z w
  have v := OnGenerator.pair S (onFirst δ F G H a b c x y z) (onFirst δ F G K a b d x y w)
  have m := medialDay_generator S (convolution T F H) (convolution T G H) (convolution T F K) (convolution T G K)
    (combine T a c) (combine T b c) (combine T a d) (combine T b d)
    (generator T F H a c x z) (generator T G H b c y z) (generator T F K a d x w) (generator T G K b d y w)
  unfold columns
  rw [← Category.assoc]
  exact u.comp (v.comp m)

/-- A single base grid comparison suffices for the full Day square at two independently varying binary sums. -/
theorem expansion_exchange (h : ∀ i j k l, columns βT δ i j k l = rows βT δ i j k l) :
    expandColumns βT δ F G H K = expandRows βT δ F G H K := by
  apply grid_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H) (K:=K)
  intro i j k l p q r s
  have h₁ := columns_generator βT δ F G H K i j k l p q r s
  have h₂ := rows_generator βT δ F G H K i j k l p q r s
  rw [h] at h₁
  exact Eq.trans h₁ (Eq.symm h₂)

/-- The matching contraction equation in the opposite envelope uses the opposite of the actual Day middle swap. -/
theorem contraction_exchange (h : ∀ i j k l, columns βT δ i j k l = rows βT δ i j k l) :
    (medialDay S (convolution T F H) (convolution T G H) (convolution T F K) (convolution T G K)).op ≫
      (convolutionMap S (expandLeft δ F G H) (expandLeft δ F G K)).op ≫ contraction δ (convolution S F G) H K =
    (convolutionMap S (expand δ F H K) (expand δ G H K)).op ≫ contractLeft δ F G (convolution S H K) := by
  apply Quiver.Hom.unop_inj
  change (expand δ (convolution S F G) H K ≫ convolutionMap S (expandLeft δ F G H) (expandLeft δ F G K)) ≫
    medialDay S (convolution T F H) (convolution T G H) (convolution T F K) (convolution T G K) = _
  rw [Category.assoc]
  exact expansion_exchange βT δ F G H K h

end ContextualComposition.FiniteCoefficientFamilies.Expansion
