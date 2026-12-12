module
public import ContextualComposition.FiniteCoefficientDayGrid
public import ContextualComposition.FiniteCoefficientDayUnitGenerators

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} {F G R : C ⥤ Type u}

/-- The outer tensor unit is the T-unit, independently of the inner S-sum. -/
private theorem leftTimes_ext {l r : convolution T (zeroDay T) (convolution S F G) ⟶ R}
    (e : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      l.app _ (generator T (zeroDay T) (convolution S F G) (unitObj T) _
        (zeroPoint T) (generator S F G a b x y)) =
      r.app _ (generator T (zeroDay T) (convolution S F G) (unitObj T) _
        (zeroPoint T) (generator S F G a b x y))) : l = r := by
  have h : partialGenerator (T:=T) (F:=zeroDay T) (G:=convolution S F G) l (unitObj T) (zeroPoint T) =
      partialGenerator (T:=T) (F:=zeroDay T) (G:=convolution S F G) r (unitObj T) (zeroPoint T) :=
    generator_ext S (fun a b x y => e a b x y)
  apply generator_ext T
  intro i j z w
  have p := generator_map T (zeroDay T) (convolution S F G) (zeroIndex T z) (𝟙 j) (zeroPoint T) w
  rw [zeroPoint_generates, CategoryTheory.Functor.map_id] at p
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h j) w
  erw [← p, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (R.map (pairMap T (zeroIndex T z) (𝟙 j))) q

private theorem rightTimes_ext {l r : convolution T (convolution S F G) (zeroDay T) ⟶ R}
    (e : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      l.app _ (generator T (convolution S F G) (zeroDay T) _ (unitObj T)
        (generator S F G a b x y) (zeroPoint T)) =
      r.app _ (generator T (convolution S F G) (zeroDay T) _ (unitObj T)
        (generator S F G a b x y) (zeroPoint T))) : l = r := by
  have h : partialLast (S:=T) (G:=convolution S F G) (K:=zeroDay T) l (unitObj T) (zeroPoint T) =
      partialLast (S:=T) (G:=convolution S F G) (K:=zeroDay T) r (unitObj T) (zeroPoint T) :=
    generator_ext S (fun a b x y => e a b x y)
  apply generator_ext T
  intro i j w z
  have p := generator_map T (convolution S F G) (zeroDay T) (𝟙 i) (zeroIndex T z) w (zeroPoint T)
  rw [zeroPoint_generates, CategoryTheory.Functor.map_id] at p
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h i) w
  erw [← p, NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (R.map (pairMap T (𝟙 i) (zeroIndex T z))) q

private theorem twoUnits_ext {U V : MonoidalCategory C}
    {l r : convolution T (zeroDay U) (zeroDay V) ⟶ R}
    (e : l.app _ (generator T (zeroDay U) (zeroDay V) (unitObj U) (unitObj V) (zeroPoint U) (zeroPoint V)) =
         r.app _ (generator T (zeroDay U) (zeroDay V) (unitObj U) (unitObj V) (zeroPoint U) (zeroPoint V))) :
    l = r := by
  apply generator_ext T
  intro i j x y
  have p := generator_map T (zeroDay U) (zeroDay V) (zeroIndex U x) (zeroIndex V y) (zeroPoint U) (zeroPoint V)
  rw [zeroPoint_generates, zeroPoint_generates] at p
  rw [← p, NatTrans.naturality_apply, NatTrans.naturality_apply, e]

private theorem onLeftTimes (T : MonoidalCategory C) (F : C ⥤ Type u) (a : C) (x : F.obj a) :
    OnGenerator (leftBaseInv T a) (leftDay T F)
      (generator T (zeroDay T) F (unitObj T) a (zeroPoint T) x) x :=
  leftDay_generator T F a x

private theorem onRightTimes (T : MonoidalCategory C) (F : C ⥤ Type u) (a : C) (x : F.obj a) :
    OnGenerator (rightBaseInv T a) (rightDay T F)
      (generator T F (zeroDay T) a (unitObj T) x (zeroPoint T)) x :=
  rightDay_generator T F a x

variable (δ : Distributor S T) (F G : C ⥤ Type u)

/-- The multiplicative left unitor preserves binary Day addition under the corresponding base equation. -/
theorem multiply_left_binary (h : ∀ a b : C,
    pairMap S (leftBaseInv T a) (leftBaseInv T b) ≫ δ.arrow (unitObj T) a b = leftBaseInv T (combine S a b)) :
    expand δ (zeroDay T) F G ≫ convolutionMap S (leftDay T F) (leftDay T G) =
      leftDay T (convolution S F G) := by
  apply leftTimes_ext (S:=S) (T:=T) (F:=F) (G:=G) (R:=convolution S F G)
  intro a b x y
  have p := OnGenerator.pair S (onLeftTimes T F a x) (onLeftTimes T G b y)
  have q := (onSecond δ (zeroDay T) F G (unitObj T) a b (zeroPoint T) x y).comp p
  rw [h a b] at q
  exact Eq.trans q (Eq.symm (onLeftTimes T (convolution S F G) (combine S a b) (generator S F G a b x y)))

/-- Multiplication by its own unit on the left agrees at the additive zero with the given right-zero comparison. -/
theorem multiply_left_zero (r : RightZero S T)
    (h : r.arrow (unitObj T) = leftBaseInv T (unitObj S)) :
    expandRightZero r (zeroDay T) = leftDay T (zeroDay S) := by
  apply twoUnits_ext (T:=T) (U:=T) (V:=S) (R:=zeroDay S)
  rw [expandRightZero_point, leftDay_generator, h]

/-- The right unitor equation at zero is independent of the choice of multiplicative braiding. -/
theorem multiply_right_zero (l : LeftZero S T)
    (h : l.arrow (unitObj T) = rightBaseInv T (unitObj S)) :
    expandLeftZero l (zeroDay T) = rightDay T (zeroDay S) := by
  apply twoUnits_ext (T:=T) (U:=S) (V:=T) (R:=zeroDay S)
  rw [expandLeftZero_point, rightDay_generator, h]

variable [BraidedCategory C]

/-- The multiplicative right unitor preserves binary Day addition for the first-slot distributor induced by the chosen braiding. -/
theorem multiply_right_binary (h : ∀ a b : C,
    pairMap S (rightBaseInv T a) (rightBaseInv T b) ≫ leftArrow δ a b (unitObj T) = rightBaseInv T (combine S a b)) :
    expandLeft δ F G (zeroDay T) ≫ convolutionMap S (rightDay T F) (rightDay T G) =
      rightDay T (convolution S F G) := by
  apply rightTimes_ext (S:=S) (T:=T) (F:=F) (G:=G) (R:=convolution S F G)
  intro a b x y
  have p := OnGenerator.pair S (onRightTimes T F a x) (onRightTimes T G b y)
  have q := (onFirst δ F G (zeroDay T) a b (unitObj T) x y (zeroPoint T)).comp p
  rw [h a b] at q
  exact Eq.trans q (Eq.symm (onRightTimes T (convolution S F G) (combine S a b) (generator S F G a b x y)))

end ContextualComposition.FiniteCoefficientFamilies.Expansion
