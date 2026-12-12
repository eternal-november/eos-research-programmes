module
public import ContextualComposition.FiniteCoefficientDayFactorSwap
public import ContextualComposition.FiniteCoefficientDayZeroSwap
public import ContextualComposition.FiniteCoefficientDayLeftExpansion
public import ContextualComposition.LaxMonoidalTransport

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite LaxMonoidalTransport
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {T : MonoidalCategory C} (tSymm : @SymmetricCategory C _ T) {S : MonoidalCategory C} [sBraid : @BraidedCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided

variable (δ : Distributor S T) (r : RightZero S T)
variable (hl : LeftUnitLaw δ r) (hr : RightUnitLaw δ r)
variable (ha : ∀ a b c d, fromLeft δ a b c d = fromRight δ a b c d)
variable (hb : BraidLaw δ)

/-- Multiplication by a fixed last factor, transported through the actual multiplicative symmetry. -/
@[instance_reducible] def otherContraction (F : C ⥤ Type u) : (multiplyOther T F).op.LaxBraided := by
  letI := fixedContraction δ r hl hr ha F hb
  exact transportLaxBraided (factorSwap T F)

/-- The binary comparison is the first-slot contraction already computed on generators. -/
theorem otherContraction_binary (F G H : C ⥤ Type u) :
    letI := otherContraction tSymm δ r hl hr ha hb F
    CategoryTheory.Functor.LaxMonoidal.μ (multiplyOther T F).op (op G) (op H) = contractLeft δ G H F := by
  let := fixedContraction δ r hl hr ha F hb
  let := otherContraction tSymm δ r hl hr ha hb F
  apply Quiver.Hom.unop_inj
  change ((swapDay T (convolution S G H) F ≫ expand δ F G H) ≫
    convolutionMap S (swapDay T F G) (swapDay T F H)) = expandLeft δ G H F
  exact Category.assoc _ _ _

theorem otherContraction_zero (l : LeftZero S T) (h : ZeroSwapLaw r l) (F : C ⥤ Type u) :
    letI := otherContraction tSymm δ r hl hr ha hb F
    CategoryTheory.Functor.LaxMonoidal.ε (multiplyOther T F).op = contractLeftZero l F := by
  let := fixedContraction δ r hl hr ha F hb
  let := otherContraction tSymm δ r hl hr ha hb F
  exact (contractLeftZero_swap r l h F).symm

theorem changeOther_isMonoidal {F G : C ⥤ Type u} (q : op F ⟶ op G) :
    letI := otherContraction tSymm δ r hl hr ha hb F
    letI := otherContraction tSymm δ r hl hr ha hb G
    (changeOther T q).IsMonoidal := by
  let := fixedContraction δ r hl hr ha F hb
  let := fixedContraction δ r hl hr ha G hb
  let := otherContraction tSymm δ r hl hr ha hb F
  let := otherContraction tSymm δ r hl hr ha hb G
  rw [changeOther_eq T q]
  have : NatTrans.IsMonoidal (factorSwap T F).inv := transportLax_inv (factorSwap T F)
  have : NatTrans.IsMonoidal (factorSwap T G).hom := transportLax_hom (factorSwap T G)
  have : NatTrans.IsMonoidal (changeFactor T q) := changeFactor_isMonoidal δ r hl hr ha hb q
  infer_instance

end ContextualComposition.FiniteCoefficientFamilies.Expansion
