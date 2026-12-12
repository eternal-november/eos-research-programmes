module
public import ContextualComposition.FiniteCoefficientRepresentedCells
public import ContextualComposition.FiniteCoefficientAdditiveCoherence
public import ContextualComposition.FiniteCoefficientWordComparison

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open CoproductPush CocartesianBaseDay
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (c : CocartesianTensor C)
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))

/-- Restriction along all the summands identifies the comparison with precisely the unit and tensorators of co-Yoneda. -/
theorem representedFibreIso_hom {n m : ℕ} (f : Fin n → Fin m) (A : Fin n → C) (j : Fin m) :
    letI := additiveMonoidal c
    (representedFibreIso c f A j envelopeCoproduct).hom = wordComparison 𝓨 A (fibreList f j) := by
  let := additiveMonoidal c
  exact fibreComparison_eq_word c envelopeCoproduct 𝓨 f A j

/-- Every new aggregation is the given old one after the iterated monoidal comparison. -/
theorem inclusion_structural_cell {I : C} {A B : Aug (standardPush (C:=C)) I} (p : A ⟶ B) (j : Fin B.base.n) :
    letI := additiveMonoidal c
    ((representedInclusion c I).map p).native.cell j =
      wordComparison 𝓨 A.base.val (fibreList p.native.addr j) ≫ (𝓨).map (p.native.cell j) := by
  let := additiveMonoidal c
  exact (representedInclusion_cell c p j).trans
    (congrArg (fun h => h ≫ (𝓨).map (p.native.cell j)) (representedFibreIso_hom c p.native.addr A.base.val j))

theorem inclusion_structural_augmentation {I : C} (A : Aug (standardPush (C:=C)) I) (j : Fin 1) :
    letI := additiveMonoidal c
    ((representedInclusion c I).obj A).ε.cell j =
      wordComparison 𝓨 A.base.val (fibreList A.ε.addr j) ≫ (𝓨).map (A.ε.cell j) := by
  let := additiveMonoidal c
  exact (representedInclusion_augmentation c A j).trans
    (congrArg (fun h => h ≫ (𝓨).map (A.ε.cell j)) (representedFibreIso_hom c A.ε.addr A.base.val j))

end ContextualComposition.FiniteCoefficientFamilies
