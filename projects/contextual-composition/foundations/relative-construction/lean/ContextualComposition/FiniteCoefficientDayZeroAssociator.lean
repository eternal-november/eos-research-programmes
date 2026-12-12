module
public import ContextualComposition.FiniteCoefficientDayZeroGrid

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C}
variable {F G H R : C ⥤ Type u}

/-- The first factor of a left-associated product can be tested at the universal zero point. -/
private theorem first_zero_ext {p q : convolution T (convolution T (zeroDay S) F) G ⟶ R}
    (e : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      p.app _ (generator T (convolution T (zeroDay S) F) G _ b
        (generator T (zeroDay S) F (unitObj S) a (zeroPoint S) x) y) =
      q.app _ (generator T (convolution T (zeroDay S) F) G _ b
        (generator T (zeroDay S) F (unitObj S) a (zeroPoint S) x) y)) : p = q := by
  apply generator_ext T
  intro i b w y
  have h : partialLast (S:=T) (G:=convolution T (zeroDay S) F) (K:=G) p b y =
      partialLast (S:=T) (G:=convolution T (zeroDay S) F) (K:=G) q b y := by
    apply generator_ext T
    intro j a z x
    have t := generator_map T (zeroDay S) F (zeroIndex S z) (𝟙 a) (zeroPoint S) x
    rw [zeroPoint_generates, F.map_id] at t
    erw [← t, NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg ((fixRight T b ⋙ R).map (pairMap T (zeroIndex S z) (𝟙 a))) (e a b x y)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h i) w

private theorem middle_zero_ext {p q : convolution T (convolution T F (zeroDay S)) G ⟶ R}
    (e : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      p.app _ (generator T (convolution T F (zeroDay S)) G _ b
        (generator T F (zeroDay S) a (unitObj S) x (zeroPoint S)) y) =
      q.app _ (generator T (convolution T F (zeroDay S)) G _ b
        (generator T F (zeroDay S) a (unitObj S) x (zeroPoint S)) y)) : p = q := by
  apply generator_ext T
  intro i b w y
  have h : partialLast (S:=T) (G:=convolution T F (zeroDay S)) (K:=G) p b y =
      partialLast (S:=T) (G:=convolution T F (zeroDay S)) (K:=G) q b y := by
    apply generator_ext T
    intro a j x z
    have t := generator_map T F (zeroDay S) (𝟙 a) (zeroIndex S z) x (zeroPoint S)
    rw [zeroPoint_generates, F.map_id] at t
    erw [← t, NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg ((fixRight T b ⋙ R).map (pairMap T (𝟙 a) (zeroIndex S z))) (e a b x y)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h i) w

private theorem last_zero_ext {p q : convolution T (convolution T F G) (zeroDay S) ⟶ R}
    (e : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      p.app _ (generator T (convolution T F G) (zeroDay S) _ (unitObj S)
        (generator T F G a b x y) (zeroPoint S)) =
      q.app _ (generator T (convolution T F G) (zeroDay S) _ (unitObj S)
        (generator T F G a b x y) (zeroPoint S))) : p = q := by
  have h : partialLast (S:=T) (G:=convolution T F G) (K:=zeroDay S) p (unitObj S) (zeroPoint S) =
      partialLast (S:=T) (G:=convolution T F G) (K:=zeroDay S) q (unitObj S) (zeroPoint S) :=
    generator_ext T (fun a b x y => e a b x y)
  apply generator_ext T
  intro i j w z
  have t := generator_map T (convolution T F G) (zeroDay S) (𝟙 i) (zeroIndex S z) w (zeroPoint S)
  rw [zeroPoint_generates, CategoryTheory.Functor.map_id] at t
  erw [← t, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (R.map (pairMap T (𝟙 i) (zeroIndex S z))) (ConcreteCategory.congr_hom (NatTrans.congr_app h i) w)

private theorem onMultiplicativeAssoc (T : MonoidalCategory C) (F G H : C ⥤ Type u) (a b c : C)
    (x : F.obj a) (y : G.obj b) (z : H.obj c) :
    OnGenerator (rebracket T a b c) (associateDay T F G H)
      (generator T (convolution T F G) H _ c (generator T F G a b x y) z)
      (generator T F (convolution T G H) a _ x (generator T G H b c y z)) :=
  associateDay_generator T F G H a b c x y z

variable (l : LeftZero S T) (r : RightZero S T) (F G : C ⥤ Type u)

/-- Both base paths go from the additive unit to the product with zero in its first slot. -/
def FirstZeroAssocLaw : Prop := ∀ a b : C,
  l.arrow b ≫ pairMap T (l.arrow a) (𝟙 b) =
    l.arrow (combine T a b) ≫ rebracket T (unitObj S) a b

/-- The middle slot involves both independently supplied zero arrows. -/
def MiddleZeroAssocLaw : Prop := ∀ a b : C,
  l.arrow b ≫ pairMap T (r.arrow a) (𝟙 b) =
    r.arrow a ≫ pairMap T (𝟙 a) (l.arrow b) ≫ rebracket T a (unitObj S) b

/-- The forward Day associator reindexes by the inverse base associator. -/
def LastZeroAssocLaw : Prop := ∀ a b : C,
  r.arrow (combine T a b) =
    r.arrow a ≫ pairMap T (𝟙 a) (r.arrow b) ≫ rebracket T a b (unitObj S)

theorem expand_assoc_first_zero (h : FirstZeroAssocLaw l) :
    convolutionMap T (expandLeftZero l F) (𝟙 G) ≫ expandLeftZero l G =
      associateDay T (zeroDay S) F G ≫ expandLeftZero l (convolution T F G) := by
  apply first_zero_ext (S:=S) (T:=T) (F:=F) (G:=G)
  intro a b x y
  have p := (OnGenerator.pair T (onLeftZero l F a x) (onIdentity G b y)).comp (onLeftZero l G b y)
  have q := (onMultiplicativeAssoc T (zeroDay S) F G (unitObj S) a b (zeroPoint S) x y).comp
    (onLeftZero l (convolution T F G) (combine T a b) (generator T F G a b x y))
  rw [h a b] at p
  exact Eq.trans p (Eq.symm q)

theorem expand_assoc_middle_zero (h : MiddleZeroAssocLaw l r) :
    convolutionMap T (expandRightZero r F) (𝟙 G) ≫ expandLeftZero l G =
      associateDay T F (zeroDay S) G ≫ convolutionMap T (𝟙 F) (expandLeftZero l G) ≫ expandRightZero r F := by
  apply middle_zero_ext (S:=S) (T:=T) (F:=F) (G:=G)
  intro a b x y
  have p := (OnGenerator.pair T (onRightZero r F a x) (onIdentity G b y)).comp (onLeftZero l G b y)
  have q := (onMultiplicativeAssoc T F (zeroDay S) G a (unitObj S) b x (zeroPoint S) y).comp
    ((OnGenerator.pair T (onIdentity F a x) (onLeftZero l G b y)).comp (onRightZero r F a x))
  rw [h a b, ← Category.assoc] at p
  exact Eq.trans p (Eq.symm q)

theorem expand_assoc_last_zero (h : LastZeroAssocLaw r) :
    expandRightZero r (convolution T F G) =
      associateDay T F G (zeroDay S) ≫ convolutionMap T (𝟙 F) (expandRightZero r G) ≫ expandRightZero r F := by
  apply last_zero_ext (S:=S) (T:=T) (F:=F) (G:=G)
  intro a b x y
  have p := onRightZero r (convolution T F G) (combine T a b) (generator T F G a b x y)
  have q := (onMultiplicativeAssoc T F G (zeroDay S) a b (unitObj S) x y (zeroPoint S)).comp
    ((OnGenerator.pair T (onIdentity F a x) (onRightZero r G b y)).comp (onRightZero r F a x))
  rw [h a b, ← Category.assoc] at p
  exact Eq.trans p (Eq.symm q)

theorem contract_assoc_first_zero (h : FirstZeroAssocLaw l) :
    contractLeftZero l G ≫ (convolutionMap T (expandLeftZero l F) (𝟙 G)).op =
      contractLeftZero l (convolution T F G) ≫ (associateDay T (zeroDay S) F G).op :=
  Quiver.Hom.unop_inj (expand_assoc_first_zero l F G h)

theorem contract_assoc_middle_zero (h : MiddleZeroAssocLaw l r) :
    contractLeftZero l G ≫ (convolutionMap T (expandRightZero r F) (𝟙 G)).op =
      contractRightZero r F ≫ (convolutionMap T (𝟙 F) (expandLeftZero l G)).op ≫
        (associateDay T F (zeroDay S) G).op := by
  rw [← Category.assoc]
  exact Quiver.Hom.unop_inj (expand_assoc_middle_zero l r F G h)

theorem contract_assoc_last_zero (h : LastZeroAssocLaw r) :
    contractRightZero r (convolution T F G) =
      contractRightZero r F ≫ (convolutionMap T (𝟙 F) (expandRightZero r G)).op ≫
        (associateDay T F G (zeroDay S)).op := by
  rw [← Category.assoc]
  exact Quiver.Hom.unop_inj (expand_assoc_last_zero r F G h)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
