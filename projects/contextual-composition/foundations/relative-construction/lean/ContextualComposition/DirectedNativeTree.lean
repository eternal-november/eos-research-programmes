module
public import ContextualComposition.DirectedNativeCoefficients
public import ContextualComposition.NativeAdmissibleFubiniPathCoherence

@[expose] public section
noncomputable section
namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.DirectedNativeCoefficients
open CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open DependentFubiniTree IndexedNativeFamily IndexedNativeFamily.AdmissibleFubiniTree
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe u v
variable {C : Type u} [cat : Category.{v} C] [add : MonoidalCategory C] [sa : SymmetricCategory C]
variable (M : TensorSemantics C) (K : DirectedNativeCoefficients M)
variable {A : Type u} {projCls : NativeProjectionClass.{u}}

section
set_option quotPrecheck false
local notation "Iₘ" => @MonoidalCategoryStruct.tensorUnit C cat M.tensor.toMonoidalCategoryStruct
local notation "P" => @tensorPrimitives C cat M.tensor M.symmetric.toBraidedCategory
local notation "m" => additiveMiddle (@Additive.ofBraided C cat M.tensor M.symmetric.toBraidedCategory)
local notation "mi" => additiveMiddleInv (@Additive.ofBraided C cat M.tensor M.symmetric.toBraidedCategory)
local notation "R" => rightGather M K
local notation "L" => leftGathering M K
local notation "J" => K.unit M
local notation "G" => K.gridBinary M
local notation "NR" => K.right_natural M
local notation "NL" => K.left_natural M
local notation "hl" => K.leftSame M
local notation "hr" => K.rightSame M

/-- Compare separate and joint evaluation in the given full subcategory of admissible indexed families. -/
def treeFubini (a : AdmissibleFubiniTree projCls A Iₘ) :
    a.separateDisplay R L J ≅ a.jointDisplay R L J := by
  letI := K.leftLax M
  letI := K.rightLax M
  letI := K.unit_isIso M Iₘ
  exact a.comparison R L J G NR NL hl hr m mi (K.medialLinear M).1 (K.medialLinear M).2 (K.unitMiddle M)

/-- Naturality for a fixed tree shape with arbitrary admissible native arrows at its leaves. -/
theorem treeFubini_natural {a b : AdmissibleFubiniTree projCls A Iₘ}
    (f : AdmissibleFubiniTree.Map a b) :
    letI := K.leftLax M
    letI := K.rightLax M
    f.separate R L J G NR NL hl hr ≫ (K.treeFubini M b).hom =
      (K.treeFubini M a).hom ≫ f.joint R L J G NR NL hl hr := by
  let := K.leftLax M
  let := K.rightLax M
  have := K.unit_isIso M Iₘ
  exact AdmissibleFubiniTree.Map.comparison_natural R L J G NR NL hl hr m mi
    (K.medialLinear M).1 (K.medialLinear M).2 (K.unitMiddle M) f

/-- The separate display follows the specified path at each base point. -/
def treePathSeparate {a b : AdmissibleFubiniTree projCls A Iₘ}
    (p : ∀ x : A, StructuralPath (a.eval x) (b.eval x)) :
    a.separateDisplay R L J ≅ b.separateDisplay R L J := by
  letI := K.leftLax M
  letI := K.rightLax M
  exact pathSeparateIso R L J G NR NL hl hr P (K.primitive M) (K.associatorUnit M)
    (associator_isIso M) (K.swapUnit M) (swap_isIso M) (K.unit_isIso M) p

/-- The joint display follows the same family of structural paths. -/
def treePathJoint {a b : AdmissibleFubiniTree projCls A Iₘ}
    (p : ∀ x : A, StructuralPath (a.eval x) (b.eval x)) :
    a.jointDisplay R L J ≅ b.jointDisplay R L J := by
  letI := K.leftLax M
  letI := K.rightLax M
  exact pathJointIso R L J G NR NL hl hr P (K.primitive M) (K.associatorUnit M)
    (associator_isIso M) (K.swapUnit M) (swap_isIso M) (K.unit_isIso M) p

/-- Fubini comparison commutes with rebracketing, swaps and unit moves along arbitrary structural paths. -/
theorem treePath_fubini {a b : AdmissibleFubiniTree projCls A Iₘ}
    (p : ∀ x : A, StructuralPath (a.eval x) (b.eval x)) :
    (K.treePathSeparate M p).hom ≫ (K.treeFubini M b).hom =
      (K.treeFubini M a).hom ≫ (K.treePathJoint M p).hom := by
  let := K.leftLax M
  let := K.rightLax M
  exact path_fubini R L J G NR NL hl hr m mi (K.medialLinear M).1 (K.medialLinear M).2
    (K.unitMiddle M) P (K.primitive M) (K.associatorUnit M) (associator_isIso M)
    (K.swapUnit M) (swap_isIso M) (K.unit_isIso M) p (K.treeLaws M)

/-- Agreement of the transported occurrence words at each base point suffices, even for repeated leaf data. -/
theorem treePath_coherent {a b : AdmissibleFubiniTree projCls A Iₘ}
    (p q : ∀ x : A, StructuralPath (a.eval x) (b.eval x))
    (tags : ∀ x, ((p x).tagTransport (tagsFrom 0 (a.eval x))).target.expr.leaves =
      ((q x).tagTransport (tagsFrom 0 (a.eval x))).target.expr.leaves) :
    (K.treePathSeparate M p).hom = (K.treePathSeparate M q).hom ∧
      (K.treePathJoint M p).hom = (K.treePathJoint M q).hom := by
  let := K.leftLax M
  let := K.rightLax M
  exact path_coherent_of_tag_word M R L J G NR NL (K.primitive M) (K.associatorUnit M) hl hr
    (associator_isIso M) (swap_isIso M) (K.unit_isIso M) (K.swapUnit M) (K.unit_eq M)
    m mi (K.medialLinear M).1 (K.medialLinear M).2 (K.unitMiddle M) p q (K.treeLaws M) tags

end
end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.DirectedNativeCoefficients
