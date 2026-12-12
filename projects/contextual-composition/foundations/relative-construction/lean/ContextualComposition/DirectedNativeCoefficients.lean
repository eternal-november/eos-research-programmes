module
public import ContextualComposition.NativeSymmetricRigInterface

@[expose] public section
namespace ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
open DependentFubiniTree CategoryTheory MonoidalCategory ContextualComposition.RigGrid
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [cat : Category.{v} C] [add : MonoidalCategory C] [sa : SymmetricCategory C]
local notation "S" => Additive.ofBraided (C:=C)
variable (M : TensorSemantics C)
set_option quotPrecheck false in
local notation "Iₘ" => @MonoidalCategoryStruct.tensorUnit C cat M.tensor.toMonoidalCategoryStruct
set_option quotPrecheck false in
local notation "rho" => fun a => (@MonoidalCategoryStruct.rightUnitor C cat M.tensor.toMonoidalCategoryStruct a).hom
set_option quotPrecheck false in
local notation "P" => @tensorPrimitives C cat M.tensor M.symmetric.toBraidedCategory
set_option quotPrecheck false in
local notation "m" => additiveMiddle (@Additive.ofBraided C cat M.tensor M.symmetric.toBraidedCategory)
set_option quotPrecheck false in
local notation "Tₘ" => binary (@Binary.ofMonoidal C cat M.tensor)

/-- Directed local data for the native Fubini calculus. Only the structural tensor cells are invertible. -/
structure DirectedNativeCoefficients where
  right : Gather (binary (S).sum) Tₘ (𝟙_ C)
  left : LeftGather (binary (S).sum) Tₘ (𝟙_ C)
  grid : GridBinary (symmetricCross (C:=C)) right left
  outer : GatherOuterNat right
  inner : GatherLeftNat left
  fixedLeft (a : C) : (leftFactor Tₘ a).LaxBraided
  fixedRight (a : C) : (rightFactor (T:=Tₘ) a).LaxBraided
  agreeLeft (a : C) : letI := fixedLeft a; SameLeftGather Tₘ a left
  agreeRight (a : C) : letI := fixedRight a; SameRightGather right a
  unitor : UnitCompat right Iₘ
  unitor_eq (a : C) : unitor.ρ a = rho a
  linear : PrimitiveLinearity right left P

namespace DirectedNativeCoefficients
variable (K : DirectedNativeCoefficients M)

abbrev rightGather := K.right
abbrev leftGathering := K.left
local notation "R" => rightGather M K
local notation "L" => leftGathering M K

theorem gridBinary : GridBinary (symmetricCross (C:=C)) R L := K.grid
theorem right_natural : GatherOuterNat R := K.outer
theorem left_natural : GatherLeftNat L := K.inner
abbrev leftLax (a : C) := K.fixedLeft a
abbrev rightLax (a : C) := K.fixedRight a

theorem leftSame (a : C) : letI := K.leftLax M a
    SameLeftGather Tₘ a L := K.agreeLeft a

theorem rightSame (a : C) : letI := K.rightLax M a
    SameRightGather R a := K.agreeRight a

abbrev unit : UnitCompat R Iₘ := K.unitor
theorem unit_eq (a : C) : (K.unit M).ρ a = rho a := K.unitor_eq a
theorem primitive : PrimitiveLinearity R L P := K.linear

theorem medialLinear : MedialLinear m R L ∧ MedialInner m R L :=
  all_middle_linearity R L _ K.linear K.outer K.inner _
    (@middle_formula C cat M.tensor M.symmetric.toBraidedCategory)

theorem associatorUnit : AssocRightUnit R (K.unit M) P := by
  intro a b
  rw [K.unit_eq M, K.unit_eq M]
  let := M.tensor
  change (α_ a b (𝟙_ C)).hom ≫ (𝟙 a ⊗ₘ (ρ_ b).hom) = (ρ_ (a ⊗ b)).hom
  rw [id_tensorHom]
  monoidal

omit add sa in
theorem associator_isIso (a b c : C) : IsIso ((P).assoc a b c) :=
  inferInstanceAs (IsIso ((@MonoidalCategoryStruct.associator C cat M.tensor.toMonoidalCategoryStruct a b c).hom))

omit add sa in
theorem swap_isIso (a b : C) : IsIso ((P).swap a b) :=
  inferInstanceAs (IsIso ((@BraidedCategory.braiding C cat M.tensor M.symmetric.toBraidedCategory a b).hom))

theorem unit_isIso (a : C) : IsIso ((K.unit M).ρ a) := by
  rw [K.unit_eq M]
  infer_instance

theorem swapUnit : (P).swap Iₘ Iₘ ≫ (K.unit M).ρ Iₘ = (K.unit M).ρ Iₘ := by
  rw [K.unit_eq M]
  let := M.tensor
  let := M.symmetric
  change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom
  rw [braiding_rightUnitor]
  monoidal

theorem unitMiddle : (m).cell Iₘ Iₘ Iₘ Iₘ ≫ unitCollapse R (K.unit M) = unitCollapse R (K.unit M) :=
  @standard_unit_middle C cat M.tensor M.symmetric.toBraidedCategory _ _ R (K.unit M) (K.unit_eq M _)

theorem treeLaws : FubiniTreeLaws R (K.unit M) P m :=
  standardFubiniTreeLaws M.tensor M.symmetric R (K.unit M) (K.unit_eq M)

end DirectedNativeCoefficients
end ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter
