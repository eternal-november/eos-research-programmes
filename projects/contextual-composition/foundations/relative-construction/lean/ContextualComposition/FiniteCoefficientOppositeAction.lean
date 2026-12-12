module
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

@[expose] public section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory CategoryTheory.Functor.OplaxMonoidal
open scoped MonoidalCategory
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.OplaxMonoidal]

/-- Opposites turn the given expansion cells into lax contraction cells on the same functor. -/
@[instance_reducible] def oppositeLax : F.op.LaxMonoidal where
  ε := (η F).op
  μ A B := (δ F A.unop B.unop).op
  μ_natural_left f B := Quiver.Hom.unop_inj (δ_natural_left F f.unop B.unop)
  μ_natural_right A f := Quiver.Hom.unop_inj (δ_natural_right F A.unop f.unop)
  associativity A B E := by
    apply Quiver.Hom.unop_inj
    simp only [Functor.op_obj, Functor.op_map, Quiver.Hom.unop_op, unop_comp, Category.assoc]
    exact (associativity_inv F A.unop B.unop E.unop).symm
  left_unitality A := by
    apply Quiver.Hom.unop_inj
    simp only [Functor.op_obj, Functor.op_map, Quiver.Hom.unop_op, unop_comp, Category.assoc]
    exact oplax_left_unitality F A.unop
  right_unitality A := by
    apply Quiver.Hom.unop_inj
    simp only [Functor.op_obj, Functor.op_map, Quiver.Hom.unop_op, unop_comp, Category.assoc]
    exact oplax_right_unitality F A.unop

/-- Braiding compatibility passes to opposites with the two arguments exchanged. -/
@[instance_reducible] def oppositeLaxBraided [BraidedCategory C] [BraidedCategory D]
    (h : ∀ A B, δ F A B ≫ (β_ (F.obj A) (F.obj B)).hom = F.map (β_ A B).hom ≫ δ F B A) :
    F.op.LaxBraided where
  toLaxMonoidal := oppositeLax F
  braided A B := Quiver.Hom.unop_inj (h B.unop A.unop).symm

end ContextualComposition.FiniteCoefficientFamilies.Expansion
