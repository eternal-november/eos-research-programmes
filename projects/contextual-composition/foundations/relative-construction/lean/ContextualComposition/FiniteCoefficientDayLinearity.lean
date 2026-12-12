module
public import ContextualComposition.FiniteCoefficientDayAssociatorLinearity
public import ContextualComposition.StandardRigLinearity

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

variable {S T : MonoidalCategory C} [SymmetricCategory C] (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite

private theorem swap_twice (F G : C ⥤ Type u) :
    swapDay T F G ≫ swapDay T G F = 𝟙 _ := SymmetricCategory.symmetry F G

private theorem swap_expansion (F G H : C ⥤ Type u) :
    expandLeft δ G H F ≫ convolutionMap S (swapDay T G F) (swapDay T H F) =
      swapDay T (convolution S G H) F ≫ expand δ F G H := by
  unfold expandLeft
  rw [Category.assoc, Category.assoc, convolutionMap_comp, swap_twice, swap_twice, convolutionMap_id, Category.comp_id]

/-- Moving a fixed first factor to the last position respects both primitive gathers. -/
theorem day_sl (h : ZeroSwapLaw r l) (A : (C ⥤ Type u)ᵒᵖ) :
    LinSquare (lf (dayLeftGather δ r) A) (rf (dayGather δ l) A) (fun B => (β_ A B).hom) where
  nil := (contractLeftZero_swap r l h A.unop).symm
  cons B D := Quiver.Hom.unop_inj (swap_expansion δ A.unop B.unop D.unop).symm

theorem day_sr (h : ZeroSwapLaw r l) (B : (C ⥤ Type u)ᵒᵖ) :
    LinSquare (rf (dayGather δ l) B) (lf (dayLeftGather δ r) B) (fun A => (β_ A B).hom) :=
  (day_sl δ r l h B).reverse (fun A => ⟨(β_ A B).hom, SymmetricCategory.symmetry B A, SymmetricCategory.symmetry A B⟩)

/-- All six associator squares and the two symmetry squares use the actual opposite Day operations. -/
theorem dayPrimitiveLinearity (hz : ZeroSwapLaw r l)
    (hf : FirstSumLaw δ) (hm : MiddleSumLaw δ) (hk : LastSumLaw δ)
    (zf : FirstZeroAssocLaw l) (zm : MiddleZeroAssocLaw l r) (zk : LastZeroAssocLaw r) :
    PrimitiveLinearity (dayGather δ l) (dayLeftGather δ r) (tensorPrimitives (C:=(C ⥤ Type u)ᵒᵖ)) where
  ar := day_ar δ l hf zf
  am := day_am δ l r hm zm
  al := day_al δ r hk zk
  ur := day_ur δ l hf zf
  um := day_um δ l r hm zm
  ul := day_ul δ r hk zk
  sr := day_sr δ r l hz
  sl := day_sl δ r l hz

end ContextualComposition.FiniteCoefficientFamilies.Expansion
