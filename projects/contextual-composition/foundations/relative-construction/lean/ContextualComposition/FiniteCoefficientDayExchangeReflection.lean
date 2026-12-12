module
public import ContextualComposition.FiniteCoefficientDayExchange
public import ContextualComposition.FiniteCoefficientDayComparisonIso

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory RepresentableDay
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable (S T : MonoidalCategory C) (a b c d : C)

abbrev gridGrade :=
  combine S (combine S (combine T a c) (combine T a d)) (combine S (combine T b c) (combine T b d))

abbrev representedGrid := gridTarget S T (represented a) (represented b) (represented c) (represented d)

def gridPresentation : represented (gridGrade S T a b c d) ≅ representedGrid S T a b c d :=
  let i := combine S (combine T a c) (combine T a d)
  let j := combine S (combine T b c) (combine T b d)
  let := branches_isIso S T a c d
  let := branches_isIso S T b c d
  let := convolutionMap_isIso S (branches S T a c d) (branches S T b c d)
  present S i j ≪≫ asIso (convolutionMap S (branches S T a c d) (branches S T b c d))

def gridPoint :=
  gridOutput (represented a) (represented b) (represented c) (represented d)
    a b c d (𝟙 a) (𝟙 b) (𝟙 c) (𝟙 d) S T

theorem gridPresentation_identity :
    (gridPresentation S T a b c d).hom.app _ (𝟙 (gridGrade S T a b c d)) = gridPoint S T a b c d := by
  unfold gridPresentation gridPoint gridOutput
  dsimp only [Iso.trans_hom, asIso_hom, NatTrans.comp_app]
  rw [ConcreteCategory.comp_apply, present_identity]
  erw [convolutionMap_generator, branches_identity, branches_identity]

theorem gridPoint_map {Z : C} (k : gridGrade S T a b c d ⟶ Z) :
    (representedGrid S T a b c d).map k (gridPoint S T a b c d) =
      (gridPresentation S T a b c d).hom.app Z k := by
  have h := (gridPresentation S T a b c d).hom.naturality_apply k (𝟙 (gridGrade S T a b c d))
  rw [gridPresentation_identity] at h
  change (gridPresentation S T a b c d).hom.app Z (𝟙 _ ≫ k) = _ at h
  rw [Category.id_comp] at h
  exact h.symm

variable {T S} (βT : @BraidedCategory C _ T) [βS : @BraidedCategory C _ S] (δ : Distributor S T)

/-- The four representables detect the original grid equation at their four representing objects. -/
theorem exchange_reflects (h :
    expandColumns βT δ (represented a) (represented b) (represented c) (represented d) =
      expandRows βT δ (represented a) (represented b) (represented c) (represented d)) :
    columns βT δ a b c d = rows βT δ a b c d := by
  have h₁ := columns_generator βT δ (represented a) (represented b) (represented c) (represented d)
    a b c d (𝟙 a) (𝟙 b) (𝟙 c) (𝟙 d)
  have h₂ := rows_generator βT δ (represented a) (represented b) (represented c) (represented d)
    a b c d (𝟙 a) (𝟙 b) (𝟙 c) (𝟙 d)
  rw [h] at h₁
  let e := gridPresentation S T a b c d
  have eq := (gridPoint_map S T a b c d (columns βT δ a b c d)).symm.trans
    ((Eq.trans (Eq.symm h₁) h₂).trans (gridPoint_map S T a b c d (rows βT δ a b c d)))
  let Z := combine T (combine S a b) (combine S c d)
  exact (CategoryTheory.Iso.toEquiv (e.app Z)).injective eq

/-- The binary exchange diagram on every four co-presheaves is equivalent to the single base family of grid equations. -/
theorem exchange_iff :
    (∀ F G H K, expandColumns βT δ F G H K = expandRows βT δ F G H K) ↔
      ∀ i j k l, columns βT δ i j k l = rows βT δ i j k l :=
  ⟨fun h i j k l => exchange_reflects i j k l βT δ (h _ _ _ _),
    fun h F G H K => expansion_exchange βT δ F G H K h⟩

end ContextualComposition.FiniteCoefficientFamilies.Expansion
