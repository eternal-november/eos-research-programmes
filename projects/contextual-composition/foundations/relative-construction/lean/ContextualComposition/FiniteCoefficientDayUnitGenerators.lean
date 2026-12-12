module
public import ContextualComposition.FiniteCoefficientDayZero
public import ContextualComposition.FiniteCoefficientDayPairs
public import ContextualComposition.FiniteCoefficientDayTripleGenerators

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
universe u
variable {C : Type u} [SmallCategory C]
variable (S : MonoidalCategory C)
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal

abbrev leftBaseInv (a : C) : a ⟶ combine S (unitObj S) a := (λ_ a).inv
abbrev rightBaseInv (a : C) : a ⟶ combine S a (unitObj S) := (ρ_ a).inv

def leftDay (G : C ⥤ Type u) : convolution S (zeroDay S) G ⟶ G := (λ_ G).hom
def rightDay (G : C ⥤ Type u) : convolution S G (zeroDay S) ⟶ G := (ρ_ G).hom

theorem leftDay_generator (G : C ⥤ Type u) (a : C) (y : G.obj a) :
    (leftDay S G).app _ (generator S (zeroDay S) G (unitObj S) a (zeroPoint S) y) =
      G.map (leftBaseInv S a) y := dayPair_left G a y

theorem rightDay_generator (G : C ⥤ Type u) (a : C) (y : G.obj a) :
    (rightDay S G).app _ (generator S G (zeroDay S) a (unitObj S) y (zeroPoint S)) =
      G.map (rightBaseInv S a) y := dayPair_right G a y

/-- Every element of the additive unit is the image of its generator along its own index. -/
theorem zeroPoint_generates {b : C} (z : (zeroDay S).obj b) :
    (zeroDay S).map (zeroIndex S z) (zeroPoint S) = z := by
  let := SmallDay.nullary C
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (RepresentableDay.nullaryIso (SmallDay.unit C)).hom_inv_id b) z
  exact (RepresentableDay.nullaryIso_inv (SmallDay.unit C) (zeroIndex S z)).symm.trans h

variable {S} {T : MonoidalCategory C}
variable {G R : C ⥤ Type u}

private theorem leftUnit_ext {l r : convolution S (zeroDay S) G ⟶ R}
    (w : ∀ (b : C) (y : G.obj b),
      l.app _ (generator S (zeroDay S) G (unitObj S) b (zeroPoint S) y) =
      r.app _ (generator S (zeroDay S) G (unitObj S) b (zeroPoint S) y)) : l = r := by
  apply generator_ext S
  intro a b z y
  have e := generator_map S (zeroDay S) G (zeroIndex S z) (𝟙 b) (zeroPoint S) y
  rw [G.map_id, zeroPoint_generates] at e
  erw [← e, NatTrans.naturality_apply, NatTrans.naturality_apply, w b y]

private theorem rightUnit_ext {l r : convolution S G (zeroDay S) ⟶ R}
    (w : ∀ (b : C) (y : G.obj b),
      l.app _ (generator S G (zeroDay S) b (unitObj S) y (zeroPoint S)) =
      r.app _ (generator S G (zeroDay S) b (unitObj S) y (zeroPoint S))) : l = r := by
  apply generator_ext S
  intro b a y z
  have e := generator_map S G (zeroDay S) (𝟙 b) (zeroIndex S z) y (zeroPoint S)
  rw [G.map_id, zeroPoint_generates] at e
  erw [← e, NatTrans.naturality_apply, NatTrans.naturality_apply, w b y]

variable {F : C ⥤ Type u}

theorem outer_leftUnit_ext {l r : convolution T F (convolution S (zeroDay S) G) ⟶ R}
    (w : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      l.app _ (generator T F (convolution S (zeroDay S) G) a _
        x (generator S (zeroDay S) G (unitObj S) b (zeroPoint S) y)) =
      r.app _ (generator T F (convolution S (zeroDay S) G) a _
        x (generator S (zeroDay S) G (unitObj S) b (zeroPoint S) y))) : l = r := by
  apply generator_ext T
  intro a b x y
  have h : partialGenerator (T:=T) (F:=F) (G:=convolution S (zeroDay S) G) l a x =
      partialGenerator (T:=T) (F:=F) (G:=convolution S (zeroDay S) G) r a x :=
    leftUnit_ext (S:=S) (G:=G) (fun j v => w a j x v)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h b) y

theorem outer_rightUnit_ext {l r : convolution T F (convolution S G (zeroDay S)) ⟶ R}
    (w : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      l.app _ (generator T F (convolution S G (zeroDay S)) a _
        x (generator S G (zeroDay S) b (unitObj S) y (zeroPoint S))) =
      r.app _ (generator T F (convolution S G (zeroDay S)) a _
        x (generator S G (zeroDay S) b (unitObj S) y (zeroPoint S)))) : l = r := by
  apply generator_ext T
  intro a b x y
  have h : partialGenerator (T:=T) (F:=F) (G:=convolution S G (zeroDay S)) l a x =
      partialGenerator (T:=T) (F:=F) (G:=convolution S G (zeroDay S)) r a x :=
    rightUnit_ext (S:=S) (G:=G) (fun j v => w a j x v)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h b) y

variable (δ : Distributor S T) (r : RightZero S T)

/-- The left additive unit equation in the base, for the second tensor variable. -/
def LeftUnitLaw : Prop := ∀ a b : C,
  leftBaseInv S (combine T a b) ≫ pairMap S (r.arrow a) (𝟙 (combine T a b)) ≫ δ.arrow a (unitObj S) b =
    pairMap T (𝟙 a) (leftBaseInv S b)

/-- The right additive unit equation in the base, for the second tensor variable. -/
def RightUnitLaw : Prop := ∀ a b : C,
  rightBaseInv S (combine T a b) ≫ pairMap S (𝟙 (combine T a b)) (r.arrow a) ≫ δ.arrow a b (unitObj S) =
    pairMap T (𝟙 a) (rightBaseInv S b)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
