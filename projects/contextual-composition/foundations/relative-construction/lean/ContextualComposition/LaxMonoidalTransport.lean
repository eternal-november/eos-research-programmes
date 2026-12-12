module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
namespace ContextualComposition.LaxMonoidalTransport

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open scoped MonoidalCategory
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D]
variable {F G : C ⥤ D}

section Lax
variable [F.LaxMonoidal] (e : F ≅ G)

/-- Conjugate the lax structure by a natural isomorphism. Only the components of the isomorphism are inverted. -/
@[instance_reducible]
def transportLax : G.LaxMonoidal :=
  ofTensorHom (F := G) (ε F ≫ e.hom.app (𝟙_ C))
    (fun X Y => (e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ F X Y ≫ e.hom.app (X ⊗ Y))
    (by
      intro X Y X' Y' f g
      rw [tensorHom_comp_tensorHom_assoc, e.inv.naturality, e.inv.naturality,
        ← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc,
        Category.assoc, Category.assoc, ← e.hom.naturality])
    (by
      intro X Y Z
      simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.id_comp]
      rw [← e.hom.naturality, ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft,
        Category.assoc, Category.assoc, associativity_assoc, associator_naturality_assoc])
    (by
      intro X
      simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.id_comp]
      rw [← e.hom.naturality, tensorHom_def', Category.assoc, ← left_unitality_assoc,
        leftUnitor_naturality_assoc, e.inv_hom_id_app, Category.comp_id])
    (by
      intro X
      simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.id_comp]
      rw [← e.hom.naturality, tensorHom_def, Category.assoc, ← right_unitality_assoc,
        rightUnitor_naturality_assoc, e.inv_hom_id_app, Category.comp_id])

theorem transportLax_ε : letI := transportLax e
    ε G = ε F ≫ e.hom.app (𝟙_ C) := rfl

theorem transportLax_μ (X Y : C) : letI := transportLax e
    μ G X Y = (e.inv.app X ⊗ₘ e.inv.app Y) ≫ μ F X Y ≫ e.hom.app (X ⊗ Y) := rfl

theorem transportLax_hom : letI := transportLax e
    NatTrans.IsMonoidal e.hom := by
  let _ := transportLax e
  refine ⟨rfl, fun X Y => ?_⟩
  rw [transportLax_μ e, tensorHom_comp_tensorHom_assoc, e.hom_inv_id_app,
    e.hom_inv_id_app, id_tensorHom_id, Category.id_comp]

theorem transportLax_inv : letI := transportLax e
    NatTrans.IsMonoidal e.inv := by
  let _ := transportLax e
  let _ := transportLax_hom e
  infer_instance

end Lax

variable [BraidedCategory C] [BraidedCategory D] [F.LaxBraided] (e : F ≅ G)

/-- Braided compatibility of the transported lax structure follows from monoidality of the same isomorphism. -/
@[instance_reducible]
def transportLaxBraided : G.LaxBraided :=
  letI := transportLax e
  letI := transportLax_hom e
  Functor.LaxBraided.ofNatIso e

end ContextualComposition.LaxMonoidalTransport
