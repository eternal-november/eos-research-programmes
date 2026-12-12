module
public import ContextualComposition.FiniteCoefficientDayGrid

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} {F G H K R : C ⥤ Type u}

/-- The sum lies in the first argument of (F times G) times H. -/
theorem firstTree_ext {l r : convolution T (convolution T (convolution S F G) H) K ⟶ R}
    (h : ∀ (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d),
      l.app _ (generator T (convolution T (convolution S F G) H) K _ d (generator T (convolution S F G) H _ c (generator S F G a b x y) z) w) =
      r.app _ (generator T (convolution T (convolution S F G) H) K _ d (generator T (convolution S F G) H _ c (generator S F G a b x y) z) w)) :
    l = r := by
  apply generator_ext T
  intro i d t w
  let p := partialLast (S:=T) (G:=convolution T (convolution S F G) H) (K:=K) l d w
  let q := partialLast (S:=T) (G:=convolution T (convolution S F G) H) (K:=K) r d w
  have h' : p = q := by
    apply generator_ext T
    intro j c u z
    have e : partialLast (S:=T) (G:=convolution S F G) (K:=H) p c z =
        partialLast (S:=T) (G:=convolution S F G) (K:=H) q c z :=
      generator_ext S (fun a b x y => h a b c d x y z w)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e j) u
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' i) t

/-- The sum lies in the middle argument. -/
theorem middleTree_ext {l r : convolution T (convolution T F (convolution S G H)) K ⟶ R}
    (h : ∀ (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d),
      l.app _ (generator T (convolution T F (convolution S G H)) K _ d (generator T F (convolution S G H) a _ x (generator S G H b c y z)) w) =
      r.app _ (generator T (convolution T F (convolution S G H)) K _ d (generator T F (convolution S G H) a _ x (generator S G H b c y z)) w)) :
    l = r := by
  apply generator_ext T
  intro i d t w
  have h' : partialLast (S:=T) (G:=convolution T F (convolution S G H)) (K:=K) l d w =
      partialLast (S:=T) (G:=convolution T F (convolution S G H)) (K:=K) r d w :=
    triple_ext (S:=S) (T:=T) (F:=F) (G:=G) (H:=H) (fun a b c x y z => h a b c d x y z w)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' i) t

/-- The sum lies in the last argument. -/
theorem lastTree_ext {l r : convolution T (convolution T F G) (convolution S H K) ⟶ R}
    (h : ∀ (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d),
      l.app _ (generator T (convolution T F G) (convolution S H K) _ _ (generator T F G a b x y) (generator S H K c d z w)) =
      r.app _ (generator T (convolution T F G) (convolution S H K) _ _ (generator T F G a b x y) (generator S H K c d z w))) :
    l = r := by
  apply triple_ext (T:=T) (S:=S) (F:=convolution T F G) (G:=H) (H:=K)
  intro i c d t z w
  let y := generator S H K c d z w
  have e : partialLast (S:=T) (G:=convolution T F G) (K:=convolution S H K) l (combine S c d) y =
      partialLast (S:=T) (G:=convolution T F G) (K:=convolution S H K) r (combine S c d) y :=
    generator_ext T (fun a b p q => h a b c d p q z w)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e i) t

end ContextualComposition.FiniteCoefficientFamilies.Expansion
