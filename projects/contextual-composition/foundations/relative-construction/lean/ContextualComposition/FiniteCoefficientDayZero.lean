module
public import ContextualComposition.FiniteCoefficientDayContraction
public import ContextualComposition.FiniteCoefficientDayMap
public import ContextualComposition.RepresentableDayMap

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable (S : MonoidalCategory C)

abbrev unitObj : C := 𝟙_ C
abbrev zeroDay : C ⥤ Type u := SmallDay.unit C

def zeroPoint : (zeroDay S).obj (unitObj S) :=
  (SmallDay.nullary C).can PUnit.unit

/-- A point of the additive Day unit carries an actual arrow out of the base additive unit. -/
def zeroIndex {a : C} (z : (zeroDay S).obj a) : unitObj S ⟶ a := by
  letI := SmallDay.nullary C
  exact (RepresentableDay.nullaryIso (SmallDay.unit C)).hom.app a z

theorem zeroIndex_map {a b : C} (g : a ⟶ b) (z : (zeroDay S).obj a) :
    zeroIndex S ((zeroDay S).map g z) = zeroIndex S z ≫ g := by
  let := SmallDay.nullary C
  exact (RepresentableDay.nullaryIso (SmallDay.unit C)).hom.naturality_apply g z

theorem zeroIndex_leg {b : C} (g : unitObj S ⟶ b) :
    zeroIndex S ((zeroDay S).map g (zeroPoint S)) = g := by
  let := SmallDay.nullary C
  exact RepresentableDay.nullaryIso_leg (SmallDay.unit C) g

theorem zeroIndex_point : zeroIndex S (zeroPoint S) = 𝟙 (unitObj S) := by
  let := SmallDay.nullary C
  exact RepresentableDay.nullaryIso_unit (SmallDay.unit C)

variable (T : MonoidalCategory C)

/-- The right factor is zero. No uniqueness or invertibility of the supplied arrows is required. -/
structure RightZero where
  arrow (a : C) : unitObj S ⟶ combine T a (unitObj S)
  natural {a a' : C} (f : a ⟶ a') : arrow a ≫ pairMap T f (𝟙 (unitObj S)) = arrow a'

/-- The left factor is zero. This datum can be supplied independently of the right-zero datum. -/
structure LeftZero where
  arrow (a : C) : unitObj S ⟶ combine T (unitObj S) a
  natural {a a' : C} (f : a ⟶ a') : arrow a ≫ pairMap T (𝟙 (unitObj S)) f = arrow a'

private theorem pair_comp {a b c d e k : C} (f : a ⟶ b) (g : d ⟶ e) (h : b ⟶ c) (i : e ⟶ k) :
    pairMap T f g ≫ pairMap T h i = pairMap T (f ≫ h) (g ≫ i) :=
  tensorHom_comp_tensorHom f g h i

variable {S T}
variable (r : RightZero S T) (l : LeftZero S T)

def RightZero.leg (a : C) {b : C} (z : (zeroDay S).obj b) : unitObj S ⟶ combine T a b :=
  r.arrow a ≫ pairMap T (𝟙 a) (zeroIndex S z)

def LeftZero.leg {a : C} (b : C) (z : (zeroDay S).obj a) : unitObj S ⟶ combine T a b :=
  l.arrow b ≫ pairMap T (zeroIndex S z) (𝟙 b)

theorem RightZero.leg_map {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') (z : (zeroDay S).obj b) :
    r.leg a z ≫ pairMap T f g = r.leg a' ((zeroDay S).map g z) := by
  unfold RightZero.leg
  rw [Category.assoc, ← r.natural f, Category.assoc, pair_comp, pair_comp, zeroIndex_map]
  simp only [Category.id_comp, Category.comp_id]

theorem LeftZero.leg_map {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') (z : (zeroDay S).obj a) :
    l.leg b z ≫ pairMap T f g = l.leg b' ((zeroDay S).map f z) := by
  unfold LeftZero.leg
  rw [Category.assoc, ← l.natural g, Category.assoc, pair_comp, pair_comp, zeroIndex_map]
  simp only [Category.id_comp, Category.comp_id]

variable (F : C ⥤ Type u)

/-- Discard the element of F and retain the actual right-zero leg. -/
def expandRightZero : convolution T F (zeroDay S) ⟶ zeroDay S :=
  lift T (F:=F) (G:=zeroDay S) (R:=zeroDay S)
    (fun a _ _ z => (zeroDay S).map (r.leg a z) (zeroPoint S)) (by
      intro a a' b b' f g x z
      rw [← act_twice, r.leg_map])

/-- Discard the element of F and retain the actual left-zero leg. -/
def expandLeftZero : convolution T (zeroDay S) F ⟶ zeroDay S :=
  lift T (F:=zeroDay S) (G:=F) (R:=zeroDay S)
    (fun _ b z _ => (zeroDay S).map (l.leg b z) (zeroPoint S)) (by
      intro a a' b b' f g z x
      rw [← act_twice, l.leg_map])

theorem expandRightZero_generator (a b : C) (x : F.obj a) (z : (zeroDay S).obj b) :
    (expandRightZero r F).app _ (generator T F (zeroDay S) a b x z) =
      (zeroDay S).map (r.leg a z) (zeroPoint S) := by
  unfold expandRightZero
  rw [lift_generator]
  intros
  rw [← act_twice, r.leg_map]

theorem expandLeftZero_generator (a b : C) (z : (zeroDay S).obj a) (x : F.obj b) :
    (expandLeftZero l F).app _ (generator T (zeroDay S) F a b z x) =
      (zeroDay S).map (l.leg b z) (zeroPoint S) := by
  unfold expandLeftZero
  rw [lift_generator]
  intros
  rw [← act_twice, l.leg_map]

theorem expandRightZero_point (a : C) (x : F.obj a) :
    (expandRightZero r F).app _ (generator T F (zeroDay S) a (unitObj S) x (zeroPoint S)) =
      (zeroDay S).map (r.arrow a) (zeroPoint S) := by
  rw [expandRightZero_generator, RightZero.leg, zeroIndex_point]
  have h : pairMap T (𝟙 a) (𝟙 (unitObj S)) = 𝟙 _ := id_tensorHom_id _ _
  rw [h, Category.comp_id]

theorem expandLeftZero_point (a : C) (x : F.obj a) :
    (expandLeftZero l F).app _ (generator T (zeroDay S) F (unitObj S) a (zeroPoint S) x) =
      (zeroDay S).map (l.arrow a) (zeroPoint S) := by
  rw [expandLeftZero_generator, LeftZero.leg, zeroIndex_point]
  have h : pairMap T (𝟙 (unitObj S)) (𝟙 a) = 𝟙 _ := id_tensorHom_id _ _
  rw [h, Category.comp_id]

/-- At the pair of universal elements the comparison recovers the supplied right-zero arrow. -/
theorem expandRightZero_represented (a : C) :
    zeroIndex S ((expandRightZero r (RepresentableDay.represented a)).app _
      (generator T (RepresentableDay.represented a) (zeroDay S) a (unitObj S) (𝟙 a) (zeroPoint S))) =
      r.arrow a := by
  rw [expandRightZero_point, zeroIndex_leg]

/-- At the pair of universal elements the comparison recovers the supplied left-zero arrow. -/
theorem expandLeftZero_represented (a : C) :
    zeroIndex S ((expandLeftZero l (RepresentableDay.represented a)).app _
      (generator T (zeroDay S) (RepresentableDay.represented a) (unitObj S) a (zeroPoint S) (𝟙 a))) =
      l.arrow a := by
  rw [expandLeftZero_point, zeroIndex_leg]

variable {F} {G : C ⥤ Type u} (p : F ⟶ G)

theorem expandRightZero_natural :
    convolutionMap T p (𝟙 (zeroDay S)) ≫ expandRightZero r G = expandRightZero r F := by
  apply generator_ext T
  intro a b x z
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, convolutionMap_generator,
    expandRightZero_generator, expandRightZero_generator]
  rfl

theorem expandLeftZero_natural :
    convolutionMap T (𝟙 (zeroDay S)) p ≫ expandLeftZero l G = expandLeftZero l F := by
  apply generator_ext T
  intro a b z x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, convolutionMap_generator,
    expandLeftZero_generator, expandLeftZero_generator]
  rfl

def contractRightZero (F : C ⥤ Type u) : op (zeroDay S) ⟶ op (convolution T F (zeroDay S)) :=
  (expandRightZero r F).op

def contractLeftZero (F : C ⥤ Type u) : op (zeroDay S) ⟶ op (convolution T (zeroDay S) F) :=
  (expandLeftZero l F).op

theorem contractRightZero_natural (q : op F ⟶ op G) :
    contractRightZero r F ≫ (convolutionMap T q.unop (𝟙 (zeroDay S))).op = contractRightZero r G :=
  Quiver.Hom.unop_inj (expandRightZero_natural r q.unop)

theorem contractLeftZero_natural (q : op F ⟶ op G) :
    contractLeftZero l F ≫ (convolutionMap T (𝟙 (zeroDay S)) q.unop).op = contractLeftZero l G :=
  Quiver.Hom.unop_inj (expandLeftZero_natural l q.unop)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
