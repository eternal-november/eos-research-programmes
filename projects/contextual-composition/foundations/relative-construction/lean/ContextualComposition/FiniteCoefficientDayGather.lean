module
public import ContextualComposition.FiniteCoefficientDayOtherAction
public import ContextualComposition.NativeIndependentRect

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


/-- The raw bifunctor on co-presheaves uses the chosen covariant Day operation in the opposite direction. -/
abbrev dayBi (M : MonoidalCategory C) : Bi (coeff (C:=(C ⥤ Type u)ᵒᵖ)) where
  obj F G := op (convolution M F.unop G.unop)
  map f g := (convolutionMap M f.unop g.unop).op
  map_id F G := Quiver.Hom.unop_inj (convolutionMap_id M F.unop G.unop)
  map_seq p q r s := Quiver.Hom.unop_inj (convolutionMap_comp M q.unop s.unop p.unop r.unop).symm

variable {S T : MonoidalCategory C} (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)

def dayLeftGather : LeftGather (dayBi S) (dayBi T) (op (zeroDay S)) where
  nil a := contractRightZero r a.unop
  cons a b d := contraction δ a.unop b.unop d.unop

theorem dayLeftNat : GatherLeftNat (dayLeftGather δ r) where
  inner a := ⟨fun p q => contraction_natural δ (𝟙 a.unop) p.unop q.unop⟩
  outer {a b} p := by
    refine ⟨contractRightZero_natural r p, ?_⟩
    intro x y
    have h := (contraction_natural δ p.unop (𝟙 x.unop) (𝟙 y.unop)).symm
    rw [convolutionMap_id S] at h
    exact h

variable [BraidedCategory C]

def dayGather : Gather (dayBi S) (dayBi T) (op (zeroDay S)) where
  nil d := contractLeftZero l d.unop
  cons a b d := contractLeft δ a.unop b.unop d.unop
  nil_nat p := contractLeftZero_natural l p
  cons_nat a b {c d} p := by
    have h := (contractLeft_natural δ (𝟙 a.unop) (𝟙 b.unop) p.unop).symm
    rw [convolutionMap_id S] at h
    exact h

theorem dayOuterNat : GatherOuterNat (dayGather δ l) where
  cons p q c := contractLeft_natural δ p.unop q.unop (𝟙 c.unop)

section Symmetric
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric

/-- Install locally for either chosen symmetric Day operation. -/
@[instance_reducible] def symmetricOpposite (C : Type u) [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricCategory (C ⥤ Type u)ᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)
end Symmetric
end ContextualComposition.FiniteCoefficientFamilies.Expansion
