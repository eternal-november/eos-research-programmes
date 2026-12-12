module
public import ContextualComposition.FiniteCoefficientDayGather
public import ContextualComposition.FiniteCoefficientDayMultiplyAssociator
public import ContextualComposition.FiniteCoefficientDayZeroAssociator
public import ContextualComposition.StructuralLinearity

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]

section Associator
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal

/-- The actual opposite Day associator for the specified tensor. -/
abbrev dayOppositeAssoc (T : MonoidalCategory C) (A B D : (C ⥤ Type u)ᵒᵖ) :
    (dayBi T).obj ((dayBi T).obj A B) D ≅ (dayBi T).obj A ((dayBi T).obj B D) :=
  α_ A B D

theorem dayOppositeAssoc_inv (T : MonoidalCategory C) (A B D : (C ⥤ Type u)ᵒᵖ) :
    (dayOppositeAssoc T A B D).inv = (associateDay T A.unop B.unop D.unop).op := rfl

private def unassocInverse (T : MonoidalCategory C) (A B D : (C ⥤ Type u)ᵒᵖ) :
    NativeFinitePush.DependentFibre.Inv (K:=coeff (C:=(C ⥤ Type u)ᵒᵖ)) (dayOppositeAssoc T A B D).inv :=
  ⟨(dayOppositeAssoc T A B D).hom, (dayOppositeAssoc T A B D).inv_hom_id, (dayOppositeAssoc T A B D).hom_inv_id⟩
end Associator

private theorem regroup {E : Type*} [Category E] {a b c d : E}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {k : a ⟶ d} (e : f ≫ g ≫ h = k) :
    k = (f ≫ g) ≫ h :=
  e.symm.trans (Category.assoc f g h).symm

variable {S T : MonoidalCategory C} (δ : Distributor S T) (l : LeftZero S T) (r : RightZero S T)

/-- The last variable uses only the specified second-slot comparison and right-zero family. -/
theorem day_ul (hs : LastSumLaw δ) (hz : LastZeroAssocLaw r) (A B : (C ⥤ Type u)ᵒᵖ) :
    LinSquare ((lf (dayLeftGather δ r) B).comp (lf (dayLeftGather δ r) A))
      (lf (dayLeftGather δ r) ((dayBi T).obj A B)) (fun D => (dayOppositeAssoc T A B D).inv) where
  nil := Quiver.Hom.unop_inj (expand_assoc_last_zero r A.unop B.unop hz).symm
  cons F G := Quiver.Hom.unop_inj (expand_assoc_last δ A.unop B.unop F.unop G.unop hs).symm

theorem day_al (hs : LastSumLaw δ) (hz : LastZeroAssocLaw r) (A B : (C ⥤ Type u)ᵒᵖ) :
    LinSquare (lf (dayLeftGather δ r) ((dayBi T).obj A B))
      ((lf (dayLeftGather δ r) B).comp (lf (dayLeftGather δ r) A)) (fun D => (dayOppositeAssoc T A B D).hom) :=
  (day_ul δ r hs hz A B).reverse (fun D => unassocInverse T A B D)

variable [BraidedCategory C]

/-- The middle variable uses the adjacent right-zero and left-zero operations together. -/
theorem day_um (hs : MiddleSumLaw δ) (hz : MiddleZeroAssocLaw l r) (A D : (C ⥤ Type u)ᵒᵖ) :
    LinSquare ((rf (dayGather δ l) D).comp (lf (dayLeftGather δ r) A))
      ((lf (dayLeftGather δ r) A).comp (rf (dayGather δ l) D)) (fun B => (dayOppositeAssoc T A B D).inv) where
  nil := Quiver.Hom.unop_inj (expand_assoc_middle_zero l r A.unop D.unop hz).symm
  cons F G := Quiver.Hom.unop_inj (regroup (expand_assoc_middle δ A.unop F.unop G.unop D.unop hs))

theorem day_am (hs : MiddleSumLaw δ) (hz : MiddleZeroAssocLaw l r) (A D : (C ⥤ Type u)ᵒᵖ) :
    LinSquare ((lf (dayLeftGather δ r) A).comp (rf (dayGather δ l) D))
      ((rf (dayGather δ l) D).comp (lf (dayLeftGather δ r) A)) (fun B => (dayOppositeAssoc T A B D).hom) :=
  (day_um δ l r hs hz A D).reverse (fun B => unassocInverse T A B D)

/-- The first variable uses the braid-induced comparison and the independently given left-zero family. -/
theorem day_ur (hs : FirstSumLaw δ) (hz : FirstZeroAssocLaw l) (B D : (C ⥤ Type u)ᵒᵖ) :
    LinSquare (rf (dayGather δ l) ((dayBi T).obj B D))
      ((rf (dayGather δ l) B).comp (rf (dayGather δ l) D)) (fun A => (dayOppositeAssoc T A B D).inv) where
  nil := Quiver.Hom.unop_inj (expand_assoc_first_zero l B.unop D.unop hz).symm
  cons F G := Quiver.Hom.unop_inj (regroup (expand_assoc_first δ F.unop G.unop B.unop D.unop hs))

theorem day_ar (hs : FirstSumLaw δ) (hz : FirstZeroAssocLaw l) (B D : (C ⥤ Type u)ᵒᵖ) :
    LinSquare ((rf (dayGather δ l) B).comp (rf (dayGather δ l) D))
      (rf (dayGather δ l) ((dayBi T).obj B D)) (fun A => (dayOppositeAssoc T A B D).hom) :=
  (day_ur δ l hs hz B D).reverse (fun A => unassocInverse T A B D)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
