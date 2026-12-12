module
public import ContextualComposition.NativeCoproductTensor
public import Mathlib.CategoryTheory.Monoidal.DayConvolution
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

@[expose] public section
namespace ContextualComposition.CocartesianBaseDay
open CategoryTheory Limits Functor MonoidalCategory
open ContextualComposition.NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open scoped MonoidalCategory ExternalProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
universe v u w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : CocartesianTensor C)
variable {V : Type t} [Category.{w} V] [MonoidalCategory V]

theorem tensorCopair {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) = copair c (f ≫ inl c.initial A' B') (g ≫ inr c.initial A' B') := by
  have idpair : copair c (inl c.initial A' B') (inr c.initial A' B') = 𝟙 _ :=
    hom_ext c (by simp) (by simp)
  have h := tensor_copair c f g (inl c.initial A' B') (inr c.initial A' B')
  rw [idpair,Category.comp_id] at h
  exact h

omit [MonoidalCategory C] in
theorem external_map (F G : C ⥤ V) {x y : C × C} (f : x ⟶ y) :
    (F ⊠ G).map f = F.map f.1 ⊗ₘ G.map f.2 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨a',b'⟩ := y
  obtain ⟨f,g⟩ := f
  simp [tensorHom_def]

/-- The universal covariant Day map sends the two variables into their native coproduct by its two injections. -/
def binaryUnit (F G : C ⥤ V) : F ⊠ G ⟶ tensor C ⋙ (F ⊗ G) where
  app X := F.map (inl c.initial X.1 X.2) ⊗ₘ G.map (inr c.initial X.1 X.2)
  naturality X Y f := by
    rw [external_map]
    change (F.map f.1 ⊗ₘ G.map f.2) ≫ (F.map (inl c.initial Y.1 Y.2) ⊗ₘ G.map (inr c.initial Y.1 Y.2)) =
      (F.map (inl c.initial X.1 X.2) ⊗ₘ G.map (inr c.initial X.1 X.2)) ≫ (F.map (f.1 ⊗ₘ f.2) ⊗ₘ G.map (f.1 ⊗ₘ f.2))
    rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,← F.map_comp,← G.map_comp,← F.map_comp,← G.map_comp,tensorCopair c f.1 f.2,inl_copair,inr_copair]

def terminalLeg {J U : Type*} [Category* J] [Category* U] {D : J ⥤ U} (K : Cocone D) (j : J) (e : D.obj j ≅ K.pt)
    (atj : K.ι.app j = e.hom) (legs : ∀ i, ∃ f : i ⟶ j, D.map f ≫ e.hom = K.ι.app i) : IsColimit K where
  desc q := e.inv ≫ q.ι.app j
  fac q i := by
    obtain ⟨f,h⟩ := legs i
    rw [← h,Category.assoc,e.hom_inv_id_assoc]
    exact q.w f
  uniq q m hm := by
    have h := hm j
    rw [atj] at h
    exact (e.inv_hom_id_assoc m).symm.trans (congrArg (e.inv ≫ ·) h)

/-- The comma-diagram leg at an arbitrary pair over Z is given by its restrictions to the two coprojections. -/
theorem binaryLeg (F G : C ⥤ V) (Z : C) (p : CostructuredArrow (tensor C) Z) :
    ((LeftExtension.mk (F ⊗ G) (binaryUnit c F G)).coconeAt Z).ι.app p =
      F.map (inl c.initial p.left.1 p.left.2 ≫ p.hom) ⊗ₘ G.map (inr c.initial p.left.1 p.left.2 ≫ p.hom) := by
  change (F.map (inl c.initial p.left.1 p.left.2) ⊗ₘ G.map (inr c.initial p.left.1 p.left.2)) ≫ (F.map p.hom ⊗ₘ G.map p.hom) = _
  rw [tensorHom_comp_tensorHom,F.map_comp,G.map_comp]

/-- The actual pointwise tensor is a pointwise left Kan extension along the native coproduct tensor. -/
@[instance_reducible] def binary (F G : C ⥤ V) : DayConvolution F G where
  convolution := F ⊗ G
  unit := binaryUnit c F G
  isPointwiseLeftKanExtensionUnit Z := by
    let j : CostructuredArrow (tensor C) Z := CostructuredArrow.mk (Y := (Z,Z)) (copair c (𝟙 Z) (𝟙 Z))
    let E := LeftExtension.mk (F ⊗ G) (binaryUnit c F G)
    apply terminalLeg (E.coconeAt Z) j (Iso.refl _)
    · rw [binaryLeg]
      change (F.map (inl c.initial Z Z ≫ copair c (𝟙 Z) (𝟙 Z)) ⊗ₘ G.map (inr c.initial Z Z ≫ copair c (𝟙 Z) (𝟙 Z))) = 𝟙 _
      rw [inl_copair,inr_copair,F.map_id,G.map_id,id_tensorHom_id]
    · intro p
      let l := inl c.initial p.left.1 p.left.2 ≫ p.hom
      let r := inr c.initial p.left.1 p.left.2 ≫ p.hom
      have factor : (l ⊗ₘ r) ≫ copair c (𝟙 Z) (𝟙 Z) = p.hom := by
        rw [tensor_copair,Category.comp_id,Category.comp_id]
        exact hom_ext c (inl_copair c l r) (inr_copair c l r)
      let m : p ⟶ j := CostructuredArrow.homMk (l ×ₘ r) factor
      refine ⟨m,?_⟩
      change (F ⊠ G).map (l ×ₘ r) ≫ 𝟙 (F.obj Z ⊗ G.obj Z) = (E.coconeAt Z).ι.app p
      exact (Category.comp_id _).trans ((external_map F G (l ×ₘ r)).trans (binaryLeg c F G Z p).symm)

/-- Any other Day presentation is canonically isomorphic to the pointwise tensor through its Kan unit. -/
noncomputable def binaryIso (F G : C ⥤ V) (D : DayConvolution F G) : D.convolution ≅ F ⊗ G := D.uniqueUpToIso (binary c F G)

/-- The pointwise unit is the nullary covariant Day object because the source unit is initial. -/
@[instance_reducible] def nullary : DayConvolutionUnit (𝟙_ (C ⥤ V)) where
  can := 𝟙 (𝟙_ V)
  isPointwiseLeftKanExtensionCan Z := by
    let j : CostructuredArrow (Functor.fromPUnit.{0} (𝟙_ C)) Z :=
      CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) (c.initial.to Z)
    apply terminalLeg _ j (Iso.refl _)
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 (𝟙_ V)
      exact Category.id_comp _
    · intro p
      let m : p ⟶ j := CostructuredArrow.homMk (eqToHom (Subsingleton.elim p.left j.left)) (c.initial.hom_ext _ _)
      refine ⟨m,?_⟩
      change 𝟙 (𝟙_ V) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rfl

noncomputable def nullaryIso (U : C ⥤ V) [D : DayConvolutionUnit U] : U ≅ 𝟙_ (C ⥤ V) := by
  letI := nullary (V := V) c
  letI : U.IsLeftKanExtension (DayConvolutionUnit.φ U) := D.isPointwiseLeftKanExtensionCan.isLeftKanExtension
  letI : (𝟙_ (C ⥤ V)).IsLeftKanExtension (DayConvolutionUnit.φ (𝟙_ (C ⥤ V))) :=
    (nullary (V := V) c).isPointwiseLeftKanExtensionCan.isLeftKanExtension
  exact Functor.leftKanExtensionUnique U (DayConvolutionUnit.φ U) _ (DayConvolutionUnit.φ (𝟙_ (C ⥤ V)))

end ContextualComposition.CocartesianBaseDay
