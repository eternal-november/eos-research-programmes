module
public import ContextualComposition.FiniteCoefficientDayGather
public import ContextualComposition.FiniteCoefficientDayExchange
public import ContextualComposition.FiniteCoefficientDayZeroExchange
public import ContextualComposition.FiniteCoefficientDayZeroOverlap
public import ContextualComposition.ContextualRigAdapter

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
universe u

section
variable {D : Type*} [Category* D]

private theorem splitFirst {A B E K : D} {p : A ⟶ B} {q : B ⟶ E} {r : E ⟶ K} {s : A ⟶ K}
    (h : s = p ≫ q ≫ r) : (p ≫ q) ≫ r = s :=
  (Category.assoc _ _ _).trans h.symm

private theorem mergeFirst {A B E K : D} (e : A ≅ B) {p : A ⟶ E} {q : E ⟶ K} {r : B ⟶ K}
    (h : r = e.inv ≫ p ≫ q) : e.hom ≫ r = p ≫ q := by
  rw [h, Iso.hom_inv_id_assoc]

variable [MonoidalCategory D] [SymmetricCategory D]

/-- The native grid starts in column order. Reverse only the structural middle swap. -/
private theorem columnOrder (a b c d : D) {U V W : D}
    {f : (a ⊗ c) ⊗ b ⊗ d ⟶ U} {g : U ⟶ W}
    {p : (a ⊗ b) ⊗ c ⊗ d ⟶ V} {q : V ⟶ W}
    (h : tensorμ a b c d ≫ f ≫ g = p ≫ q) :
    (tensorμ a c b d ≫ p) ≫ q = f ≫ g := by
  have e : tensorμ a c b d ≫ tensorμ a b c d = 𝟙 _ := add_middle_involutive a c b d
  rw [Category.assoc, ← h, ← Category.assoc, e, Category.id_comp]
end

variable {C : Type u} [SmallCategory C]
variable {T : MonoidalCategory C} (βT : @BraidedCategory C _ T)
variable {S : MonoidalCategory C} [σS : @SymmetricCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite

private theorem medial_op (F G H K : C ⥤ Type u) :
    (medialDay S F G H K).op = tensorμ (op F) (op H) (op G) (op K) :=
  BraidedCategory.op_tensorμ F H G K

variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)

/-- The four base exchange equations supply the native binary grid on the actual opposite Day gathers. -/
theorem dayGridBinary
    (h22 : ∀ a b c d, columns βT δ a b c d = rows βT δ a b c d)
    (h20 : BinaryZeroLaw δ r) (h02 : ZeroBinaryLaw δ l)
    (h00 : r.arrow (unitObj S) = l.arrow (unitObj S)) :
    GridBinary (symmetricCross (C:=(C ⥤ Type u)ᵒᵖ)) (dayGather δ l) (dayLeftGather δ r) where
  mergeInv := (λ_ (𝟙_ (C ⥤ Type u)ᵒᵖ)).inv_hom_id
  splitInv := (λ_ (𝟙_ (C ⥤ Type u)ᵒᵖ)).hom_inv_id
  bin a b := by
    constructor
    · exact splitFirst (contract_binary_zero δ r a.unop b.unop h20)
    · intro c d
      have h := contraction_exchange βT δ a.unop b.unop c.unop d.unop h22
      rw [medial_op] at h
      exact columnOrder _ _ _ _ h
  nil := by
    constructor
    · exact (Category.id_comp (contractLeftZero l (zeroDay S))).trans (contract_zero_overlap r l h00).symm
    · intro c d
      exact mergeFirst (λ_ (𝟙_ (C ⥤ Type u)ᵒᵖ)) (contract_zero_binary δ l c.unop d.unop h02)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
