module
public import ContextualComposition.RelativeTensorCurriedLeftUnitor
public import ContextualComposition.RelativeTensorModuleRows

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

section
variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
variable (S : A ⥤ C) [S.IsEquivalence] (F G : C ⥤ D)

/-- Along an equivalence, every isomorphism of the restrictions has a unique extension. -/
noncomputable def extendAlongSection (h : S ⋙ F ≅ S ⋙ G) : F ≅ G :=
  ((Functor.whiskeringLeft A C D).obj S).preimageIso h

theorem extendAlongSection_restrict (h : S ⋙ F ≅ S ⋙ G) :
    Functor.isoWhiskerLeft S (extendAlongSection S F G h) = h := by
  apply Iso.ext
  exact ((Functor.whiskeringLeft A C D).obj S).map_preimage h.hom

theorem extendAlongSection_unique (h : S ⋙ F ≅ S ⋙ G) (k : F ≅ G) (hk : Functor.isoWhiskerLeft S k = h) :
    k = extendAlongSection S F G h := by
  apply Iso.ext
  apply ((Functor.whiskeringLeft A C D).obj S).map_injective
  exact congrArg Iso.hom (hk.trans (extendAlongSection_restrict S F G h).symm)
end

section
universe v u vY uY
variable {B : Type u} [Category.{v} B]
variable (a : B) (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})

/-- The identity-labelled section in the original curried hom row. -/
def pureLeftSection : Y.obj ⟨op a⟩ ⥤ Tensor (row (unitModule B) a) Y :=
  CategoryTheory.Prod.sectR (Discrete.mk (𝟙 a)) _ ⋙ insertion (row (unitModule B) a) Y a

/-- Evaluate the pure label by the contravariant action of the right factor. -/
def pureLeftEvaluation : Tensor (row (unitModule B) a) Y ⥤ Y.obj ⟨op a⟩ :=
  mapFirst (G := Y) (unitRowMap a) ⋙ LeftUnit.evaluation a Y

theorem pureLeftSection_row :
    pureLeftSection a Y ⋙ mapFirst (G := Y) (unitRowMap a) = LeftUnit.sectionFunctor a Y := by
  fapply Functor.ext
  · intro y; rfl
  · intro y z f
    simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
    exact First.on_native (G := Y) (i := a) (unitRowMap a) (𝟙 (Discrete.mk (𝟙 a))) f

def pureLeftSection_evaluation : pureLeftSection a Y ⋙ pureLeftEvaluation a Y ≅ 𝟭 _ :=
  eqToIso (congrArg (· ⋙ LeftUnit.evaluation a Y) (pureLeftSection_row a Y)) ≪≫ LeftUnit.sectionEvaluation a Y

theorem pureLeftSection_isEquivalence : (pureLeftSection a Y).IsEquivalence := by
  let : (pureLeftEvaluation a Y).IsEquivalence :=
    ((whiskerFirst (unitRowEquivalence a) Y).trans (LeftUnit.equivalence a Y)).isEquivalence_functor
  let : (pureLeftSection a Y ⋙ pureLeftEvaluation a Y).IsEquivalence :=
    Functor.isEquivalence_of_iso (pureLeftSection_evaluation a Y).symm
  exact Functor.isEquivalence_of_comp_right _ (pureLeftEvaluation a Y)
end

section
universe v u vY uY
variable {B : Type u} [Category.{v} B]
variable {M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v,v})}
variable (jM : unitModule B ⟶ M) (a : B) (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})

/-- Applying the unit to the identity-labelled section inserts its actual identity value. -/
theorem pureLeftSection_unit :
    pureLeftSection a Y ⋙ mapFirst (G := Y) (rowMap jM a) =
      CategoryTheory.Prod.sectR (((jM.app ⟨a⟩).app ⟨op a⟩).toFunctor.obj (Discrete.mk (𝟙 a))) (Y.obj ⟨op a⟩) ⋙
        insertion (row M a) Y a := by
  fapply Functor.ext
  · intro y; rfl
  · intro y z f
    simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
    have h := First.on_native (G := Y) (i := a) (rowMap jM a) (𝟙 (Discrete.mk (𝟙 a))) f
    rw [Functor.map_id] at h
    exact h
end

end ContextualComposition.RelativeTensor.Iterated
