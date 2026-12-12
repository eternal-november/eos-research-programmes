module
public import ContextualComposition.FiniteCoefficientDayBaseAction

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {C : Type u} [SmallCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal

/-- Change the fixed coefficient by an arbitrary morphism of the opposite Day envelope. -/
def changeFactor (T : MonoidalCategory C) {F G : C ⥤ Type u} (q : op F ⟶ op G) :
    (multiply T F).op ⟶ (multiply T G).op :=
  NatTrans.op (show multiply T G ⟶ multiply T F from
    { app X := q.unop ▷ X
      naturality _ _ f := whisker_exchange q.unop f })

variable {T S : MonoidalCategory C} [BraidedCategory C]
variable (δ : Distributor S T) (r : RightZero S T)
variable (hl : LeftUnitLaw δ r) (hr : RightUnitLaw δ r)
variable (ha : ∀ a b c d, fromLeft δ a b c d = fromRight δ a b c d)
variable (hb : BraidLaw δ)
attribute [local instance] SmallDay.braided

/-- The entire varying family of fixed-factor contractions is natural as lax monoidal functors. -/
theorem changeFactor_isMonoidal {F G : C ⥤ Type u} (q : op F ⟶ op G) :
    letI := fixedContraction δ r hl hr ha F hb
    letI := fixedContraction δ r hl hr ha G hb
    (changeFactor T q).IsMonoidal := by
  let := fixedContraction δ r hl hr ha F hb
  let := fixedContraction δ r hl hr ha G hb
  constructor
  · exact contractRightZero_natural r q
  · intro X Y
    have h := (contraction_natural δ q.unop (𝟙 X.unop) (𝟙 Y.unop)).symm
    rw [convolutionMap_id S X.unop Y.unop] at h
    exact h

end ContextualComposition.FiniteCoefficientFamilies.Expansion
