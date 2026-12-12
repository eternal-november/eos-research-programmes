module
public import ContextualComposition.FiniteCoefficientDayLeftExpansion
public import ContextualComposition.FiniteCoefficientDayComparisonIso

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory RepresentableDay
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable (S T : MonoidalCategory C) (a b d : C)

def leftSubstitution :
    represented (combine T (combine S a b) d) ⟶
      convolution T (convolution S (represented a) (represented b)) (represented d) :=
  (present T (combine S a b) d).hom ≫ convolutionMap T (present S a b).hom (𝟙 (represented d))

def leftBranches :
    represented (combine S (combine T a d) (combine T b d)) ⟶
      leftResult S T (represented a) (represented b) (represented d) :=
  (present S (combine T a d) (combine T b d)).hom ≫ convolutionMap S (present T a d).hom (present T b d).hom

theorem leftSubstitution_isIso : IsIso (leftSubstitution S T a b d) := by
  unfold leftSubstitution
  let := convolutionMap_isIso T (present S a b).hom (𝟙 (represented d))
  infer_instance

theorem leftBranches_isIso : IsIso (leftBranches S T a b d) := by
  unfold leftBranches
  let := convolutionMap_isIso S (present T a d).hom (present T b d).hom
  infer_instance

theorem leftSubstitution_identity :
    (leftSubstitution S T a b d).app (combine T (combine S a b) d) (𝟙 _) =
     generator T (convolution S (represented a) (represented b)) (represented d) (combine S a b) d
       (generator S (represented a) (represented b) a b (𝟙 a) (𝟙 b)) (𝟙 d) := by
  unfold leftSubstitution
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, present_identity]
  erw [convolutionMap_generator, present_identity]
  rfl

theorem leftBranches_identity :
    (leftBranches S T a b d).app (combine S (combine T a d) (combine T b d)) (𝟙 _) =
      generator S (convolution T (represented a) (represented d)) (convolution T (represented b) (represented d))
        (combine T a d) (combine T b d) (generator T (represented a) (represented d) a d (𝟙 a) (𝟙 d))
        (generator T (represented b) (represented d) b d (𝟙 b) (𝟙 d)) := by
  unfold leftBranches
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, present_identity]
  erw [convolutionMap_generator, present_identity, present_identity]

variable {S T} [BraidedCategory C] (δ : Distributor S T)

/-- On representables this choice in the first variable is the base distributor transported by the braiding. -/
theorem left_represented_expansion :
    leftSubstitution S T a b d ≫ expandLeft δ (represented a) (represented b) (represented d) =
      coyoneda.map (leftArrow δ a b d).op ≫ leftBranches S T a b d := by
  apply coyonedaEquiv.injective
  let X := combine S (combine T a d) (combine T b d)
  let Y := combine T (combine S a b) d
  change (expandLeft δ (represented a) (represented b) (represented d)).app Y ((leftSubstitution S T a b d).app Y (𝟙 Y)) =
    (leftBranches S T a b d).app Y (leftArrow δ a b d ≫ 𝟙 Y)
  rw [Category.comp_id, leftSubstitution_identity, expandLeft_generator]
  have h := (leftBranches S T a b d).naturality_apply (leftArrow δ a b d) (𝟙 X)
  change (leftBranches S T a b d).app Y (𝟙 X ≫ leftArrow δ a b d) = _ at h
  rw [Category.id_comp, leftBranches_identity] at h
  exact h.symm

theorem left_represented_contraction :
    contractLeft δ (represented a) (represented b) (represented d) ≫ (leftSubstitution S T a b d).op =
      (leftBranches S T a b d).op ≫ (coyoneda (C:=C)).rightOp.map (leftArrow δ a b d) :=
  Quiver.Hom.unop_inj (left_represented_expansion a b d δ)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
