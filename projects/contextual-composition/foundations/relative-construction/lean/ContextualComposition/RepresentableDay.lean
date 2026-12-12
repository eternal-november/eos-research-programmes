module
public import Mathlib.CategoryTheory.Monoidal.DayConvolution
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

@[expose] public section
namespace ContextualComposition.RepresentableDay
open CategoryTheory Limits Functor MonoidalCategory Opposite
open scoped MonoidalCategory ExternalProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Covariant representables take values in the hom universe. -/
abbrev represented (A : C) : C ⥤ Type v := coyoneda.obj (op A)

/-- On representables the binary Day unit tensors the two input arrows in the source category. -/
def binaryUnit (A B : C) :
    represented A ⊠ represented B ⟶ tensor C ⋙ represented (A ⊗ B) where
  app X := TypeCat.ofHom fun p : (A ⟶ X.1) × (B ⟶ X.2) => p.1 ⊗ₘ p.2
  naturality X Y m := by
    apply ConcreteCategory.hom_ext
    intro p
    change (A ⟶ X.1) × (B ⟶ X.2) at p
    change ((p.1 ≫ m.1) ⊗ₘ (p.2 ≫ m.2)) = (p.1 ⊗ₘ p.2) ≫ (m.1 ⊗ₘ m.2)
    rw [tensorHom_comp_tensorHom]

/-- The cocone at Z sends the pair of arrows to their tensor followed by the chosen leg to Z. -/
theorem binaryLeg (A B Z : C) (p : CostructuredArrow (tensor C) Z) (f : A ⟶ p.left.1) (g : B ⟶ p.left.2) :
    ((LeftExtension.mk _ (binaryUnit A B)).coconeAt Z).ι.app p (f,g) = (f ⊗ₘ g) ≫ p.hom := rfl

/-- Evaluate a cocone at the identities of A and B on the leg h. Every other element factors through this one by the comma arrow given by its pair of maps. -/
def binaryIsColimit (A B Z : C) : IsColimit ((LeftExtension.mk _ (binaryUnit A B)).coconeAt Z) where
  desc q := TypeCat.ofHom fun h : A ⊗ B ⟶ Z =>
    q.ι.app (CostructuredArrow.mk (Y := (A,B)) h) (𝟙 A, 𝟙 B)
  fac q p := by
    apply ConcreteCategory.hom_ext
    intro a
    change (A ⟶ p.left.1) × (B ⟶ p.left.2) at a
    obtain ⟨f,g⟩ := a
    let j : CostructuredArrow (tensor C) Z := CostructuredArrow.mk (Y := (A,B)) ((f ⊗ₘ g) ≫ p.hom)
    let m : j ⟶ p := CostructuredArrow.homMk (f ×ₘ g) (by rfl)
    have e := ConcreteCategory.congr_hom (CC := fun X => X) (q.w m) (𝟙 A, 𝟙 B)
    change q.ι.app p (𝟙 A ≫ f, 𝟙 B ≫ g) = q.ι.app j (𝟙 A, 𝟙 B) at e
    rw [Category.id_comp, Category.id_comp] at e
    exact e.symm
  uniq q m hm := by
    apply ConcreteCategory.hom_ext
    intro h
    let j : CostructuredArrow (tensor C) Z := CostructuredArrow.mk (Y := (A,B)) h
    have e := ConcreteCategory.congr_hom (CC := fun X => X) (hm j) (𝟙 A, 𝟙 B)
    change m ((𝟙 A ⊗ₘ 𝟙 B) ≫ h) = q.ι.app j (𝟙 A, 𝟙 B) at e
    rw [id_tensorHom_id, Category.id_comp] at e
    exact e

/-- The represented tensor is a pointwise left Kan extension for the given monoidal structure. -/
@[instance_reducible]
def binary (A B : C) : DayConvolution (represented A) (represented B) where
  convolution := represented (A ⊗ B)
  unit := binaryUnit A B
  isPointwiseLeftKanExtensionUnit := binaryIsColimit A B

/-- The represented unit is the nullary extension. Its universal element is the identity on the source unit. -/
@[instance_reducible]
def nullary : DayConvolutionUnit (represented (𝟙_ C)) where
  can := TypeCat.ofHom fun _ => 𝟙 (𝟙_ C)
  isPointwiseLeftKanExtensionCan Z := by
    refine {
      desc := fun q => TypeCat.ofHom fun h : 𝟙_ C ⟶ Z =>
        q.ι.app (CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) h) PUnit.unit
      fac := ?_
      uniq := ?_ }
    · intro q p
      apply ConcreteCategory.hom_ext
      intro a
      let j : CostructuredArrow (Functor.fromPUnit.{0} (𝟙_ C)) Z :=
        CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) p.hom
      let m : j ⟶ p := CostructuredArrow.homMk (eqToHom (Subsingleton.elim j.left p.left)) (Category.id_comp _)
      have e := ConcreteCategory.congr_hom (CC := fun X => X) (q.w m) PUnit.unit
      change q.ι.app (CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) (𝟙 (𝟙_ C) ≫ p.hom)) PUnit.unit = q.ι.app p a
      change PUnit.{v+1} at a
      cases a
      erw [Category.id_comp p.hom]
      exact e.symm
    · intro q m hm
      apply ConcreteCategory.hom_ext
      intro h
      let j : CostructuredArrow (Functor.fromPUnit.{0} (𝟙_ C)) Z := CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) h
      have e := ConcreteCategory.congr_hom (CC := fun X => X) (hm j) PUnit.unit
      change m (𝟙 (𝟙_ C) ≫ h) = q.ι.app j PUnit.unit at e
      rw [Category.id_comp] at e
      exact e

/-- Comparison from an arbitrary Day presentation to the represented source tensor. -/
noncomputable def binaryIso (A B : C) (D : DayConvolution (represented A) (represented B)) :
    D.convolution ≅ represented (A ⊗ B) := D.uniqueUpToIso (binary A B)

/-- Comparison from an arbitrary Day unit to the represented source unit. -/
noncomputable def nullaryIso (U : C ⥤ Type v) [D : DayConvolutionUnit U] : U ≅ represented (𝟙_ C) := by
  letI := nullary (C := C)
  letI : U.IsLeftKanExtension (DayConvolutionUnit.φ U) := D.isPointwiseLeftKanExtensionCan.isLeftKanExtension
  letI : (represented (𝟙_ C)).IsLeftKanExtension (DayConvolutionUnit.φ (represented (𝟙_ C))) :=
    (nullary (C := C)).isPointwiseLeftKanExtensionCan.isLeftKanExtension
  exact Functor.leftKanExtensionUnique U (DayConvolutionUnit.φ U) _ (DayConvolutionUnit.φ (represented (𝟙_ C)))

end ContextualComposition.RepresentableDay
