module
public import ContextualComposition.FiniteCoefficientDayFixedAction
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {C : Type u} [SmallCategory C]

private theorem separate (T : MonoidalCategory C) {a b a' b' : C} (f : a ⟶ a') (g : b ⟶ b') :
    pairMap T f g = (reindex T f).app b ≫ (fixLeft T a').map g :=
  tensorHom_def f g

variable (T : MonoidalCategory C) [S : MonoidalCategory C] [BraidedCategory C]
variable [∀ a, (fixLeft T a).LaxBraided] [∀ {a b : C} (f : a ⟶ b), (reindex T f).IsMonoidal]

/-- The lower action on coefficients supplies the actual natural base comparison. -/
def baseDistributor : Distributor S T where
  arrow a b d := μ (fixLeft T a) b d
  natural {a a' b b' d d'} f g r := by
    rw [separate T f, ← Category.assoc, NatTrans.IsMonoidal.tensor, Category.assoc]
    rw [← μ_natural]
    rw [separate T f g, separate T f r]
    change _ = ((_ ≫ _) ⊗ₘ (_ ≫ _)) ≫ _
    rw [← tensorHom_comp_tensorHom, Category.assoc]

def baseRightZero : RightZero S T where
  arrow a := ε (fixLeft T a)
  natural {a a'} f := by
    have e : pairMap T f (𝟙 (unitObj S)) = (reindex T f).app (unitObj S) := by
      let := T
      exact tensorHom_id _ _
    rw [e]
    exact NatTrans.IsMonoidal.unit (τ := reindex T f)

theorem base_left : LeftUnitLaw (baseDistributor T) (baseRightZero T) := by
  intro a b
  rw [fixLeft_map T]
  change _ ≫ (_ ⊗ₘ 𝟙 _) ≫ _ = _
  rw [tensorHom_id]
  exact left_unitality_inv (fixLeft T a) b

theorem base_right : RightUnitLaw (baseDistributor T) (baseRightZero T) := by
  intro a b
  rw [fixLeft_map T]
  change _ ≫ (𝟙 (combine T a b) ⊗ₘ ε (fixLeft T a)) ≫ _ = _
  rw [id_tensorHom]
  exact right_unitality_inv (fixLeft T a) b

theorem base_reassociation (a b c d : C) :
    fromLeft (baseDistributor T) a b c d = fromRight (baseDistributor T) a b c d := by
  unfold fromLeft fromRight
  rw [fixLeft_map T]
  simp only [pairMap, tensorHom_id, id_tensorHom]
  exact (associativity_inv (fixLeft T a) b c d).symm

theorem base_braid : BraidLaw (baseDistributor T) := by
  intro a b d
  rw [fixLeft_map T]
  exact (CategoryTheory.Functor.LaxBraided.braided (F := fixLeft T a) d b).symm

attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided

/-- Any fixed envelope coefficient acts lax braidedly on Day addition when the corresponding lower functors and changes are braided lax and monoidal. -/
@[instance_reducible] def liftedLeftAction (F : C ⥤ Type u) : (multiply T F).op.LaxBraided :=
  fixedContraction (baseDistributor T) (baseRightZero T) (base_left T) (base_right T) (base_reassociation T) F (base_braid T)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
