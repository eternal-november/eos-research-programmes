module
public import ContextualComposition.FiniteCoefficientDaySwap
public import ContextualComposition.FiniteCoefficientDayActionChange

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric
variable (T : MonoidalCategory C)

def multiplyOther (F : C ⥤ Type u) : (C ⥤ Type u) ⥤ (C ⥤ Type u) :=
  tensorRight F

variable [SymmetricCategory C] (F : C ⥤ Type u)

/-- Use the positive braid in both directions. Its inverse equations use symmetry of multiplication. -/
def factorSwap : (multiply T F).op ≅ (multiplyOther T F).op where
  hom := {
    app X := (swapDay T X.unop F).op
    naturality := by
      intro X Y f
      apply Quiver.Hom.unop_inj
      exact (BraidedCategory.braiding_naturality_left f.unop F).symm }
  inv := {
    app X := (swapDay T F X.unop).op
    naturality := by
      intro X Y f
      apply Quiver.Hom.unop_inj
      exact (BraidedCategory.braiding_naturality_right F f.unop).symm }
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    apply Quiver.Hom.unop_inj
    exact SymmetricCategory.symmetry F X.unop
  inv_hom_id := by
    apply NatTrans.ext
    funext X
    apply Quiver.Hom.unop_inj
    exact SymmetricCategory.symmetry X.unop F

/-- Change of the other fixed factor in the opposite Day envelope. -/
def changeOther {F G : C ⥤ Type u} (q : Opposite.op F ⟶ Opposite.op G) :
    (multiplyOther T F).op ⟶ (multiplyOther T G).op :=
  NatTrans.op (show multiplyOther T G ⟶ multiplyOther T F from
    { app X := X ◁ q.unop
      naturality _ _ f := (whisker_exchange f q.unop).symm })

theorem changeOther_eq {F G : C ⥤ Type u} (q : Opposite.op F ⟶ Opposite.op G) :
    changeOther T q = (factorSwap T F).inv ≫ changeFactor T q ≫ (factorSwap T G).hom := by
  apply NatTrans.ext
  funext X
  apply Quiver.Hom.unop_inj
  change X.unop ◁ q.unop = ((β_ X.unop G).hom ≫ q.unop ▷ X.unop) ≫ (β_ F X.unop).hom
  rw [← BraidedCategory.braiding_naturality_right, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

end ContextualComposition.FiniteCoefficientFamilies.Expansion
