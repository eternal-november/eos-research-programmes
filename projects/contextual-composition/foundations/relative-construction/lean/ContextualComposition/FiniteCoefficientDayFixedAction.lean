module
public import ContextualComposition.FiniteCoefficientDayExpansionUnit
public import ContextualComposition.FiniteCoefficientDayAssociativity
public import ContextualComposition.FiniteCoefficientDayBraidedAction
public import ContextualComposition.FiniteCoefficientOppositeAction

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal

/-- Multiplication by a fixed functor in the first variable. -/
def multiply (T : MonoidalCategory C) (F : C ⥤ Type u) : (C ⥤ Type u) ⥤ (C ⥤ Type u) :=
  tensorLeft F

theorem convolutionMap_id (M : MonoidalCategory C) (F G : C ⥤ Type u) :
    convolutionMap M (𝟙 F) (𝟙 G) = 𝟙 _ := id_tensorHom_id F G

variable {T S : MonoidalCategory C} (δ : Distributor S T) (r : RightZero S T)
variable (hl : LeftUnitLaw δ r) (hr : RightUnitLaw δ r)
variable (ha : ∀ a b c d, fromLeft δ a b c d = fromRight δ a b c d)
variable (F : C ⥤ Type u)

/-- The natural expansion maps form an oplax monoidal structure for Day addition. -/
@[instance_reducible] def fixedExpansion : (multiply T F).OplaxMonoidal where
  η := expandRightZero r F
  δ := expand δ F
  δ_natural_left {X Y} f G := by
    have h := expand_natural δ (𝟙 F) f (𝟙 G)
    rw [convolutionMap_id T F G] at h
    exact h.symm
  δ_natural_right {X Y} G f := by
    have h := expand_natural δ (𝟙 F) (𝟙 G) f
    rw [convolutionMap_id T F G] at h
    exact h.symm
  oplax_associativity := fun G H K => expansion_associativity δ F G H K ha
  oplax_left_unitality G := by
    have h := expand_leftUnit δ r F G hl
    change _ = (multiply T F).map (λ_ G).hom at h
    apply (cancel_mono (λ_ ((multiply T F).obj G)).hom).1
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc]
    erw [h, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  oplax_right_unitality G := by
    have h := expand_rightUnit δ r F G hr
    change _ = (multiply T F).map (ρ_ G).hom at h
    apply (cancel_mono (ρ_ ((multiply T F).obj G)).hom).1
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc]
    erw [h, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

attribute [local instance] SmallDay.braided

/-- In the opposite envelope, multiplication by F is lax braided for addition under the four base equations. -/
@[instance_reducible] def fixedContraction [BraidedCategory C] (hb : BraidLaw δ) :
    (multiply T F).op.LaxBraided := by
  letI := fixedExpansion δ r hl hr ha F
  exact oppositeLaxBraided _ (fun G H => expand_braiding δ F G H hb)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
