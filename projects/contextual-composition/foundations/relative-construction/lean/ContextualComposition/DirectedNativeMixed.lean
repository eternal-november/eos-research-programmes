module
public import ContextualComposition.DirectedNativeCoefficients
public import ContextualComposition.NativeFubiniDependentAssocTree
public import ContextualComposition.NativeFubiniStructuralLaws

@[expose] public section

/-! Mixed Fubini and dependent reassociation for finite trees of ragged three-level inputs with directed coefficient contractions. -/

namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.DirectedNativeCoefficients
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open DependentFubiniTree
open scoped MonoidalCategory
universe u v
variable {C : Type u} [cat : Category.{v} C] [add : MonoidalCategory C] [sa : SymmetricCategory C]
variable (M : TensorSemantics C) (K : DirectedNativeCoefficients M)

set_option quotPrecheck false in
local notation "Iₘ" => @MonoidalCategoryStruct.tensorUnit C cat M.tensor.toMonoidalCategoryStruct
set_option quotPrecheck false in
local notation "P" => @tensorPrimitives C cat M.tensor M.symmetric.toBraidedCategory
set_option quotPrecheck false in
local notation "m" => additiveMiddle (@Additive.ofBraided C cat M.tensor M.symmetric.toBraidedCategory)
set_option quotPrecheck false in
local notation "mi" => additiveMiddleInv (@Additive.ofBraided C cat M.tensor M.symmetric.toBraidedCategory)
set_option quotPrecheck false in
local notation "R" => K.rightGather M
set_option quotPrecheck false in
local notation "L" => K.leftGathering M
set_option quotPrecheck false in
local notation "J" => K.unit M
set_option quotPrecheck false in
local notation "G" => K.gridBinary M
set_option quotPrecheck false in
local notation "NR" => K.right_natural M
set_option quotPrecheck false in
local notation "NL" => K.left_natural M
set_option quotPrecheck false in
local notation "hl" => K.leftSame M
set_option quotPrecheck false in
local notation "hr" => K.rightSame M

set_option backward.isDefEq.respectTransparency false

/-- Fubini followed by the parent comparison for the left-associated dependent data. -/
noncomputable def mixedLeft (d : DependentThirdTree Iₘ) :
    NativeAugmentedIso ((d.leftTree R L J).separate R L J)
      ((d.third R L J).leftData R L J |>.accumulate R L J) := by
  letI := K.leftLax M
  letI := K.rightLax M
  letI := K.unit_isIso M Iₘ
  exact d.leftMixed R L J G NR NL hl hr m mi (K.medialLinear M).1 (K.medialLinear M).2 (K.unitMiddle M)

/-- Fubini followed by the tail comparison for the right-associated dependent data. -/
noncomputable def mixedRight (d : DependentThirdTree Iₘ) :
    NativeAugmentedIso ((d.rightTree R L J).separate R L J)
      ((d.third R L J).rightData R L J |>.accumulate R L J) := by
  letI := K.leftLax M
  letI := K.rightLax M
  letI := K.unit_isIso M Iₘ
  exact d.rightMixed R L J G NR NL hl hr m mi (K.medialLinear M).1 (K.medialLinear M).2 (K.unitMiddle M)

/-- Reassociate each input separately and combine the resulting native augmented isomorphisms. -/
noncomputable def mixedSeparateAssoc (d : DependentThirdTree Iₘ) :
    NativeAugmentedIso ((d.leftTree R L J).separate R L J) ((d.rightTree R L J).separate R L J) := by
  letI := K.leftLax M
  letI := K.rightLax M
  exact d.separateAssoc R L J P G NR NL (K.primitive M) (K.associatorUnit M) hl hr (associator_isIso M)

/-- Reassociate the joint dependent data after taking the independent product. -/
noncomputable def mixedJointAssoc (d : DependentThirdTree Iₘ) :
    NativeAugmentedIso ((d.third R L J).leftData R L J |>.accumulate R L J)
      ((d.third R L J).rightData R L J |>.accumulate R L J) := by
  letI := K.leftLax M
  exact (d.third R L J).associator R L J P NL (K.primitive M) (K.associatorUnit M) hl (associator_isIso M)

/-- The two composites agree as native augmented maps, including their aggregation cells. -/
theorem mixed_coherent (d : DependentThirdTree Iₘ) :
    (K.mixedLeft M d).hom.comp (K.mixedJointAssoc M d).hom =
      (K.mixedSeparateAssoc M d).hom.comp (K.mixedRight M d).hom := by
  let _ := K.leftLax M
  let _ := K.rightLax M
  let _ := K.unit_isIso M Iₘ
  exact d.mixed_coherent R L J P G NR NL (K.primitive M) (K.associatorUnit M) hl hr (associator_isIso M)
    m mi (K.medialLinear M).1 (K.medialLinear M).2 (K.unitMiddle M)
    (standardMedialDependentAssoc M.tensor M.symmetric.toBraidedCategory)

end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.DirectedNativeCoefficients
