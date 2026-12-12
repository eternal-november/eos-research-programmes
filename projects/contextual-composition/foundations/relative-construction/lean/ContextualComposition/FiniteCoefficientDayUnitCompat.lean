module
public import ContextualComposition.FiniteCoefficientDayGather
public import ContextualComposition.FiniteCoefficientDayMultiplicativeUnit
public import ContextualComposition.DependentAugmentation

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]

section Unitor
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal
variable (T : MonoidalCategory C)

/-- Its opposite is the right unitor for native coefficients in the envelope. -/
def rightDayInv (F : C ⥤ Type u) : F ⟶ convolution T F (zeroDay T) := (ρ_ F).inv

theorem rightDayInv_natural {F G : C ⥤ Type u} (p : F ⟶ G) :
    rightDayInv T F ≫ convolutionMap T p (𝟙 (zeroDay T)) = p ≫ rightDayInv T G := by
  change (ρ_ F).inv ≫ (p ⊗ₘ 𝟙 (𝟙_ (C ⥤ Type u))) = p ≫ (ρ_ G).inv
  rw [tensorHom_id, rightUnitor_inv_naturality]

private theorem rightDayInv_hom (F : C ⥤ Type u) :
    rightDayInv T F ≫ rightDay T F = 𝟙 F := (ρ_ F).inv_hom_id

private theorem rightDay_hom_inv (F : C ⥤ Type u) :
    rightDay T F ≫ rightDayInv T F = 𝟙 (convolution T F (zeroDay T)) := (ρ_ F).hom_inv_id

end Unitor

variable {S T : MonoidalCategory C} [βT : @BraidedCategory C _ T]
variable (δ : Distributor S T) (l : LeftZero S T)
variable (h0 : l.arrow (unitObj T) = rightBaseInv T (unitObj S))
variable (h2 : ∀ a b : C, pairMap S (rightBaseInv T a) (rightBaseInv T b) ≫
  leftArrow δ a b (unitObj T) = rightBaseInv T (combine S a b))

include h2 in
theorem rightDayInv_binary (F G : C ⥤ Type u) :
    rightDayInv T (convolution S F G) ≫ expandLeft δ F G (zeroDay T) =
      convolutionMap S (rightDayInv T F) (rightDayInv T G) := by
  have e : convolutionMap S (rightDay T F) (rightDay T G) ≫
      convolutionMap S (rightDayInv T F) (rightDayInv T G) =
        𝟙 (convolution S (convolution T F (zeroDay T)) (convolution T G (zeroDay T))) := by
    rw [convolutionMap_comp, rightDay_hom_inv, rightDay_hom_inv, convolutionMap_id]
  rw [← Category.comp_id (expandLeft δ F G (zeroDay T)), ← e, ← Category.assoc (expandLeft δ F G (zeroDay T)),
    multiply_right_binary δ F G h2, ← Category.assoc, rightDayInv_hom, Category.id_comp]

/-- The native right unitor uses the multiplicative Day unit and the actual contraction at additive zero. Only structural unitors are inverted. -/
def dayUnitCompat : UnitCompat (dayGather δ l) (op (zeroDay T)) where
  ρ F := (rightDayInv T F.unop).op
  natural {F G} p := Quiver.Hom.unop_inj (rightDayInv_natural T p.unop)
  nil := by
    apply Quiver.Hom.unop_inj
    change rightDayInv T (zeroDay S) ≫ expandLeftZero l (zeroDay T) = 𝟙 (zeroDay S)
    rw [multiply_right_zero l h0, rightDayInv_hom]
  cons F G := Quiver.Hom.unop_inj (rightDayInv_binary δ h2 F.unop G.unop)

/-- The unitor component is the opposite of the inverse structural Day unitor on the given functor. -/
theorem dayUnitCompat_ρ (F : (C ⥤ Type u)ᵒᵖ) :
    (dayUnitCompat δ l h0 h2).ρ F = (rightDayInv T F.unop).op := rfl

end ContextualComposition.FiniteCoefficientFamilies.Expansion
