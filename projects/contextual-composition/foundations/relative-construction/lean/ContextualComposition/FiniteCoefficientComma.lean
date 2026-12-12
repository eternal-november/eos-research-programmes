module
public import Mathlib.CategoryTheory.Comma.Basic

@[expose] public section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory

universe vA vB vV vD uA uB uV uD
variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
variable {V : Type uV} [Category.{vV} V] {D : Type uD} [Category.{vD} D]
variable (J : A ⥤ B) (E : B ⥤ D) (P : V ⥤ D)

/-- Change the left category of a comma presentation while retaining the right object and the body arrow. -/
abbrev commaInclusion : Comma (J ⋙ E) P ⥤ Comma E P := Comma.preLeft J E P

theorem commaInclusion_obj_left (X : Comma (J ⋙ E) P) :
    ((commaInclusion J E P).obj X).left = J.obj X.left := rfl

theorem commaInclusion_obj_right (X : Comma (J ⋙ E) P) :
    ((commaInclusion J E P).obj X).right = X.right := rfl

theorem commaInclusion_obj_hom (X : Comma (J ⋙ E) P) :
    ((commaInclusion J E P).obj X).hom = X.hom := rfl

variable {X Y : Comma (J ⋙ E) P}

theorem commaInclusion_map_left (f : X ⟶ Y) :
    ((commaInclusion J E P).map f).left = J.map f.left := rfl

theorem commaInclusion_map_right (f : X ⟶ Y) :
    ((commaInclusion J E P).map f).right = f.right := rfl

/-- Lift the left edge of a square using the specified preimage for J. The body equation then follows from map-preimage for J, with no hypotheses on E or P. -/
def commaInclusionFullyFaithful (h : J.FullyFaithful) : (commaInclusion J E P).FullyFaithful where
  preimage {X Y} g := {
    left := h.preimage g.left
    right := g.right
    w := by
      change E.map (J.map (h.preimage g.left)) ≫ Y.hom = X.hom ≫ P.map g.right
      rw [h.map_preimage]
      exact g.w }
  map_preimage g := CommaMorphism.ext (h.map_preimage g.left) rfl
  preimage_map f := CommaMorphism.ext (h.preimage_map f.left) rfl

variable (h : J.FullyFaithful) (g : (commaInclusion J E P).obj X ⟶ (commaInclusion J E P).obj Y)

theorem commaInclusion_preimage_left :
    ((commaInclusionFullyFaithful J E P h).preimage g).left = h.preimage g.left := rfl

theorem commaInclusion_preimage_right :
    ((commaInclusionFullyFaithful J E P h).preimage g).right = g.right := rfl

end ContextualComposition.FiniteCoefficientFamilies
