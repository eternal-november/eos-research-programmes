module
public import Mathlib.CategoryTheory.Adjunction.Limits
public import ContextualComposition.FiniteCoefficientSliceMaps

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "ℙ" => standardPush (C:=C)

variable (k : Components C) {I : C}

theorem augmentation_ext {X : Family C} {f g : Hom ℙ X (terminalShape I)}
    (h : ∀ i, summand k f i = summand k g i) : f = g := by
  obtain ⟨a,p⟩ := f
  obtain ⟨b,q⟩ := g
  obtain rfl : a = b := funext fun i => Subsingleton.elim (α:=Fin 1) (a i) (b i)
  exact congrArg (Hom.mk a) ((k.cells X (terminalShape I) a).injective (funext h))

/-- Reassemble all fibre cells from the given arrows over I. The slice equations are exactly the augmentation equation. -/
def unsliceMap {A B : Aug ℙ I} (p : sliced k A ⟶ sliced k B) : AugHom ℙ A B where
  native := assemble k p.hom.f (fun i => (p.hom.φ i).left)
  preserves := by
    apply augmentation_ext k
    intro i
    let m := assemble k (X:=A.base) (Y:=B.base) p.hom.f (fun i => (p.hom.φ i).left)
    refine (k.split m B.ε i).trans ?_
    change summand k m i ≫ summand k B.ε (p.hom.f i) = summand k A.ε i
    unfold m
    rw [summand_assemble]
    exact Over.w (p.hom.φ i)

def comparisonFullyFaithful (I : C) : (comparison k I).FullyFaithful where
  preimage := unsliceMap k
  map_preimage {A B} p := by
    apply ObjectProperty.hom_ext
    refine FormalCoproduct.hom_ext ?_ ?_
    · rfl
    intro i
    rw [eqToHom_refl, Category.comp_id]
    apply Over.OverMorphism.ext
    exact summand_assemble k (X:=A.base) (Y:=B.base) p.hom.f (fun i => (p.hom.φ i).left) i
  preimage_map p := AugHom.ext (assemble_summand k p.native)

/-- Enumeration by a finite ordinal is used only to construct an inverse image of a family. -/
def enumerated (X : Fam (Over I)) {n : ℕ} (e : Fin n ≃ X.obj.I) : Aug ℙ I where
  base := ⟨n, fun i => (X.obj.obj (e i)).left⟩
  ε := assemble k (fun _ => (0 : Fin 1)) (fun i => (X.obj.obj (e i)).hom)

def enumerationIso (X : Fam (Over I)) {n : ℕ} (e : Fin n ≃ X.obj.I) :
    sliced k (enumerated k X e) ≅ X :=
  ObjectProperty.isoMk (finiteAddresses (Over I)) (FormalCoproduct.isoOfComponents e fun i =>
    Over.isoMk (Iso.refl _) (by
      rw [Iso.refl_hom, Category.id_comp]
      exact (summand_assemble k (X:=(enumerated k X e).base) (Y:=terminalShape I) (fun _ => (0 : Fin 1)) (fun j => (X.obj.obj (e j)).hom) i).symm))

theorem comparisonIsEquivalence (I : C) : (comparison k I).IsEquivalence where
  faithful := (comparisonFullyFaithful k I).faithful
  full := (comparisonFullyFaithful k I).full
  essSurj := ⟨fun X => by
    let : Fintype X.obj.I := @Fintype.ofFinite _ X.property
    let e := (Fintype.equivFin X.obj.I).symm
    exact ⟨enumerated k X e, ⟨enumerationIso k X e⟩⟩⟩

/-- The equivalence uses the original carriers and address functions. -/
def nativeCarrier (I : C) : Aug ℙ I ⥤ Type where
  obj A := Fin A.base.n
  map h := TypeCat.ofHom h.native.addr
  map_id _ := rfl
  map_comp _ _ := rfl

theorem comparison_carrier (I : C) : comparison k I ⋙ carrier (Over I) = nativeCarrier I := rfl

include k in
theorem nativeFiniteLimits [HasFiniteLimits C] (I : C) : HasFiniteLimits (Aug ℙ I) where
  out _ _ _ := by
    have := comparisonIsEquivalence k I
    exact Adjunction.hasLimitsOfShape_of_equivalence (comparison k I)

include k in
theorem nativeCarrierPreserves [HasFiniteLimits C] (I : C) : PreservesFiniteLimits (nativeCarrier I) := by
  have := comparisonIsEquivalence k I
  rw [← comparison_carrier k I]
  infer_instance

end ContextualComposition.FiniteCoefficientFamilies
