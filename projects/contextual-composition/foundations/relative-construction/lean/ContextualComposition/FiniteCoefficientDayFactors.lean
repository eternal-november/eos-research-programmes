module
public import ContextualComposition.FiniteCoefficientDayGather

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]

variable {T : MonoidalCategory C} (tSymm : @SymmetricCategory C _ T) {S : MonoidalCategory C} [sSymm : @SymmetricCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite
variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)
variable (hl : LeftUnitLaw δ r) (hr : RightUnitLaw δ r)
variable (ha : ∀ a b c d, fromLeft δ a b c d = fromRight δ a b c d)
variable (hb : BraidLaw δ)

/-- The left factor functor of the native adapter uses the actual Day action. -/
@[instance_reducible] def leftFactorBraided (A : (C ⥤ Type u)ᵒᵖ) :
    (leftFactor (dayBi T) A).LaxBraided :=
  fixedContraction δ r hl hr ha A.unop hb

/-- The fixed last factor acts by transport through the original Day symmetry. -/
@[instance_reducible] def rightFactorBraided (A : (C ⥤ Type u)ᵒᵖ) :
    (rightFactor (T:=dayBi T) A).LaxBraided :=
  otherContraction tSymm δ r hl hr ha hb A.unop

theorem leftGather_agrees (A : (C ⥤ Type u)ᵒᵖ) :
    letI := leftFactorBraided δ r hl hr ha hb A
    SameLeftGather (dayBi T) A (dayLeftGather δ r) := by
  let := leftFactorBraided δ r hl hr ha hb A
  exact ⟨rfl, fun _ _ => rfl⟩

theorem rightGather_agrees (h : ZeroSwapLaw r l) (A : (C ⥤ Type u)ᵒᵖ) :
    letI := rightFactorBraided tSymm δ r hl hr ha hb A
    SameRightGather (dayGather δ l) A := by
  let := rightFactorBraided tSymm δ r hl hr ha hb A
  exact ⟨otherContraction_zero tSymm δ r hl hr ha hb l h A.unop,
    fun X Y => otherContraction_binary tSymm δ r hl hr ha hb A.unop X.unop Y.unop⟩

end ContextualComposition.FiniteCoefficientFamilies.Expansion
