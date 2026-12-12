module
public import ContextualComposition.FiniteCoefficientDayZero

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C}
variable (r : RightZero S T) (l : LeftZero S T)

private theorem pair_zero_comp (T : MonoidalCategory C) {a b c d e k : C}
    (f : a ⟶ b) (g : d ⟶ e) (p : b ⟶ c) (q : e ⟶ k) :
    pairMap T f g ≫ pairMap T p q = pairMap T (f ≫ p) (g ≫ q) :=
  tensorHom_comp_tensorHom f g p q

/-- Each path transports the common base arrow along the same pair of actual zero indices. -/
theorem zero_leg_overlap (h : r.arrow (unitObj S) = l.arrow (unitObj S))
    {a b : C} (x : (zeroDay S).obj a) (y : (zeroDay S).obj b) :
    r.leg a y = l.leg b x := by
  unfold RightZero.leg LeftZero.leg
  rw [← r.natural (zeroIndex S x), ← l.natural (zeroIndex S y), h,
    Category.assoc, Category.assoc, pair_zero_comp, pair_zero_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- The two paths out of the covariant Day product of two additive units agree. -/
theorem expand_zero_overlap (h : r.arrow (unitObj S) = l.arrow (unitObj S)) :
    expandRightZero r (zeroDay S) = expandLeftZero l (zeroDay S) := by
  apply generator_ext T
  intro a b x y
  rw [expandRightZero_generator, expandLeftZero_generator, zero_leg_overlap r l h x y]

/-- Both opposite contractions give the same arrow from the additive unit to its multiplicative square. -/
theorem contract_zero_overlap (h : r.arrow (unitObj S) = l.arrow (unitObj S)) :
    contractRightZero r (zeroDay S) = contractLeftZero l (zeroDay S) :=
  Quiver.Hom.unop_inj (expand_zero_overlap r l h)

/-- Evaluation at the two universal points detects the exact base condition. -/
theorem contract_zero_overlap_iff :
    contractRightZero r (zeroDay S) = contractLeftZero l (zeroDay S) ↔
      r.arrow (unitObj S) = l.arrow (unitObj S) := by
  refine ⟨fun h => ?_, contract_zero_overlap r l⟩
  have e : expandRightZero r (zeroDay S) = expandLeftZero l (zeroDay S) :=
    congrArg Quiver.Hom.unop h
  let z := generator T (zeroDay S) (zeroDay S) (unitObj S) (unitObj S) (zeroPoint S) (zeroPoint S)
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app e _) z
  unfold z at w
  rw [expandRightZero_point, expandLeftZero_point] at w
  exact (zeroIndex_leg S _).symm.trans ((congrArg (zeroIndex S) w).trans (zeroIndex_leg S _))

end ContextualComposition.FiniteCoefficientFamilies.Expansion
