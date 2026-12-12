module
public import ContextualComposition.FiniteCoefficientDayNaturality
public import ContextualComposition.FiniteCoefficientDayTensorator

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
open RepresentableDay
variable {S T : MonoidalCategory C} (δ : Distributor S T)
variable (a b d : C)

/-- The comparison before taking opposites, with the choice of tensor explicit. -/
def present (M : MonoidalCategory C) (a b : C) :
    represented (combine M a b) ≅ convolution M (represented a) (represented b) :=
  (binaryIso a b (SmallDay.binary (represented a) (represented b))).symm

theorem present_identity (M : MonoidalCategory C) (a b : C) :
    (present M a b).hom.app (combine M a b) (𝟙 _) =
      generator M (represented a) (represented b) a b (𝟙 _) (𝟙 _) :=
  dayTensorator_gen a b

def substitution (S T : MonoidalCategory C) (a b d : C) :
    represented (combine T a (combine S b d)) ⟶
      convolution T (represented a) (convolution S (represented b) (represented d)) :=
  (present T a (combine S b d)).hom ≫ convolutionMap T (𝟙 (represented a)) (present S b d).hom

def branches (S T : MonoidalCategory C) (a b d : C) :
    represented (combine S (combine T a b) (combine T a d)) ⟶
      result S T (represented a) (represented b) (represented d) :=
  (present S (combine T a b) (combine T a d)).hom ≫ convolutionMap S (present T a b).hom (present T a d).hom

theorem substitution_identity (S T : MonoidalCategory C) (a b d : C) :
    (substitution S T a b d).app (combine T a (combine S b d)) (𝟙 _) =
     generator T (represented a) (convolution S (represented b) (represented d)) a (combine S b d) (𝟙 a)
       (generator S (represented b) (represented d) b d (𝟙 b) (𝟙 d)) := by
  unfold substitution
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, present_identity]
  erw [convolutionMap_generator, present_identity]
  rfl

theorem branches_identity (S T : MonoidalCategory C) (a b d : C) :
    (branches S T a b d).app (combine S (combine T a b) (combine T a d)) (𝟙 _) =
      generator S (convolution T (represented a) (represented b)) (convolution T (represented a) (represented d))
        (combine T a b) (combine T a d) (generator T (represented a) (represented b) a b (𝟙 a) (𝟙 b))
        (generator T (represented a) (represented d) a d (𝟙 a) (𝟙 d)) := by
  unfold branches
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, present_identity]
  erw [convolutionMap_generator, present_identity, present_identity]

/-- The expansion acts on represented inputs by precomposition with the existing base distributor. -/
theorem represented_expansion :
    substitution S T a b d ≫ expand δ (represented a) (represented b) (represented d) =
      coyoneda.map (δ.arrow a b d).op ≫ branches S T a b d := by
  apply coyonedaEquiv.injective
  let X := combine S (combine T a b) (combine T a d)
  let Y := combine T a (combine S b d)
  change (expand δ (represented a) (represented b) (represented d)).app Y ((substitution S T a b d).app Y (𝟙 Y)) =
    (branches S T a b d).app Y (δ.arrow a b d ≫ 𝟙 Y)
  rw [Category.comp_id, substitution_identity, expand_generator]
  have h := (branches S T a b d).naturality_apply (δ.arrow a b d) (𝟙 X)
  change (branches S T a b d).app Y (𝟙 X ≫ δ.arrow a b d) = _ at h
  rw [Category.id_comp, branches_identity] at h
  exact h.symm

theorem represented_contraction :
    contraction δ (represented a) (represented b) (represented d) ≫ (substitution S T a b d).op =
      (branches S T a b d).op ≫ (coyoneda (C:=C)).rightOp.map (δ.arrow a b d) :=
  Quiver.Hom.unop_inj (represented_expansion δ a b d)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
