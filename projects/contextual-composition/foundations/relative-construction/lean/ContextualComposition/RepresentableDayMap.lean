module
public import ContextualComposition.RepresentableDay

@[expose] public section
namespace ContextualComposition.RepresentableDay
open CategoryTheory Functor MonoidalCategory Opposite
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Binary
variable (A B : C) (D : DayConvolution (represented A) (represented B))

/-- The comparison evaluates a pair of input maps by tensoring them. -/
theorem binaryIso_unit (X Y : C) :
    D.unit.app (X,Y) ≫ (binaryIso A B D).hom.app (X ⊗ Y) = (binaryUnit A B).app (X,Y) :=
  NatTrans.congr_app (D.unit_uniqueUpToIso_hom (binary A B)) (X,Y)

/-- Evaluation at an arbitrary comma leg includes postcomposition by that leg. -/
theorem binaryIso_leg {X Y Z : C} (f : A ⟶ X) (g : B ⟶ Y) (k : X ⊗ Y ⟶ Z) :
    (binaryIso A B D).hom.app Z (D.convolution.map k (D.unit.app (X,Y) (f,g))) = (f ⊗ₘ g) ≫ k := by
  have e := ConcreteCategory.congr_hom (CC := fun X => X) (binaryIso_unit A B D X Y) (f,g)
  change (binaryIso A B D).hom.app (X ⊗ Y) (D.unit.app (X,Y) (f,g)) = f ⊗ₘ g at e
  rw [NatTrans.naturality_apply, e]
  rfl

/-- The inverse comparison sends a single arrow to the two identities at its own comma leg. -/
theorem binaryIso_inv {Z : C} (h : A ⊗ B ⟶ Z) :
    (binaryIso A B D).inv.app Z h = D.convolution.map h (D.unit.app (A,B) (𝟙 A, 𝟙 B)) := by
  have e := NatTrans.congr_app (D.unit_uniqueUpToIso_inv (binary A B)) (A,B)
  have u := ConcreteCategory.congr_hom (CC := fun X => X) e (𝟙 A, 𝟙 B)
  change (binaryIso A B D).inv.app (A ⊗ B) (𝟙 A ⊗ₘ 𝟙 B) = D.unit.app (A,B) (𝟙 A, 𝟙 B) at u
  rw [id_tensorHom_id] at u
  have n := (binaryIso A B D).inv.naturality_apply h (𝟙 (A ⊗ B))
  change (binaryIso A B D).inv.app Z (𝟙 (A ⊗ B) ≫ h) = D.convolution.map h ((binaryIso A B D).inv.app (A ⊗ B) (𝟙 (A ⊗ B))) at n
  rwa [Category.id_comp, u] at n
end Binary

section Nullary
variable (U : C ⥤ Type v) [D : DayConvolutionUnit U]

/-- The chosen nullary generator is sent to the identity of the tensor unit. -/
theorem nullaryIso_unit :
    (nullaryIso U).hom.app (𝟙_ C) (D.can PUnit.unit) = 𝟙 (𝟙_ C) := by
  let := nullary (C := C)
  have e : DayConvolutionUnit.φ U ≫ Functor.whiskerLeft (Functor.fromPUnit.{0} (𝟙_ C)) (nullaryIso U).hom =
      DayConvolutionUnit.φ (represented (𝟙_ C)) := by simp [nullaryIso]
  exact ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app e ⟨PUnit.unit⟩) PUnit.unit

/-- Each arrow out of the unit is recovered from the corresponding comma leg. -/
theorem nullaryIso_leg {Z : C} (h : 𝟙_ C ⟶ Z) :
    (nullaryIso U).hom.app Z (U.map h (D.can PUnit.unit)) = h := by
  rw [NatTrans.naturality_apply, nullaryIso_unit]
  exact Category.id_comp h

/-- The inverse comparison sends a unit arrow to the image of the chosen generator. -/
theorem nullaryIso_inv {Z : C} (h : 𝟙_ C ⟶ Z) :
    (nullaryIso U).inv.app Z h = U.map h (D.can PUnit.unit) := by
  have e := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (nullaryIso U).hom_inv_id Z) (U.map h (D.can PUnit.unit))
  change (nullaryIso U).inv.app Z ((nullaryIso U).hom.app Z (U.map h (D.can PUnit.unit))) = _ at e
  rw [nullaryIso_leg] at e
  exact e
end Nullary

section Naturality
variable {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B')

/-- Naturality in the representing objects is contravariant on the functor side. -/
theorem binaryUnit_map (X Y : C) :
    (binaryUnit A' B').app (X,Y) ≫ (coyoneda.map (f ⊗ₘ g).op).app (X ⊗ Y) =
      ((coyoneda.map f.op).app X ⊗ₘ (coyoneda.map g.op).app Y) ≫ (binaryUnit A B).app (X,Y) := by
  apply ConcreteCategory.hom_ext
  intro p
  change (A' ⟶ X) × (B' ⟶ Y) at p
  exact tensorHom_comp_tensorHom f g p.1 p.2

/-- For the represented Day choices, the induced map is precomposition by the tensor of the two source arrows. -/
theorem binaryMap :
    letI := binary A B
    letI := binary A' B'
    DayConvolution.map (coyoneda.map f.op) (coyoneda.map g.op) = coyoneda.map (f ⊗ₘ g).op := by
  let := binary A B
  let := binary A' B'
  apply Functor.hom_ext_of_isLeftKanExtension _ (DayConvolution.unit (represented A') (represented B'))
  apply NatTrans.ext
  funext p
  obtain ⟨X,Y⟩ := p
  exact (DayConvolution.unit_app_map_app (coyoneda.map f.op) (coyoneda.map g.op) X Y).trans (binaryUnit_map f g X Y).symm

/-- Naturality of the comparison for arbitrary choices of both Day convolutions. -/
theorem binaryIso_naturality [D : DayConvolution (represented A) (represented B)]
    [D' : DayConvolution (represented A') (represented B')] :
    DayConvolution.map (coyoneda.map f.op) (coyoneda.map g.op) ≫ (binaryIso A B D).hom =
      (binaryIso A' B' D').hom ≫ coyoneda.map (f ⊗ₘ g).op := by
  apply Functor.hom_ext_of_isLeftKanExtension _ (DayConvolution.unit (represented A') (represented B'))
  apply NatTrans.ext
  funext p
  obtain ⟨X,Y⟩ := p
  change D'.unit.app (X,Y) ≫ (DayConvolution.map (coyoneda.map f.op) (coyoneda.map g.op)).app (X ⊗ Y) ≫
      (binaryIso A B D).hom.app (X ⊗ Y) =
    D'.unit.app (X,Y) ≫ (binaryIso A' B' D').hom.app (X ⊗ Y) ≫ (coyoneda.map (f ⊗ₘ g).op).app (X ⊗ Y)
  rw [← Category.assoc, DayConvolution.unit_app_map_app, Category.assoc, binaryIso_unit A B D,
    ← Category.assoc (D'.unit.app (X,Y)), binaryIso_unit A' B' D', binaryUnit_map]
end Naturality

/-- The envelope comparison is covariant after taking the opposite of the inverse isomorphism. -/
noncomputable def oppositeBinaryIso (A B : C) (D : DayConvolution (represented A) (represented B)) :
    op D.convolution ≅ (coyoneda (C := C)).rightOp.obj (A ⊗ B) := (binaryIso A B D).symm.op

/-- The represented source unit receives the envelope unit comparison. -/
noncomputable def oppositeNullaryIso (U : C ⥤ Type v) [DayConvolutionUnit U] :
    op U ≅ (coyoneda (C := C)).rightOp.obj (𝟙_ C) := (nullaryIso U).symm.op

/-- Both coefficient arrows act covariantly on the envelope comparison. -/
theorem oppositeBinaryIso_naturality {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B')
    [D : DayConvolution (represented A) (represented B)] [D' : DayConvolution (represented A') (represented B')] :
    Quiver.Hom.op (DayConvolution.map (coyoneda.map f.op) (coyoneda.map g.op)) ≫ (oppositeBinaryIso A' B' D').hom =
      (oppositeBinaryIso A B D).hom ≫ (coyoneda (C := C)).rightOp.map (f ⊗ₘ g) := by
  apply Quiver.Hom.unop_inj
  change (binaryIso A' B' D').inv ≫ DayConvolution.map (coyoneda.map f.op) (coyoneda.map g.op) =
    coyoneda.map (f ⊗ₘ g).op ≫ (binaryIso A B D).inv
  apply (cancel_mono (binaryIso A B D).hom).1
  rw [Category.assoc, binaryIso_naturality, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ContextualComposition.RepresentableDay
