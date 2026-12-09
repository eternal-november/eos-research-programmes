import Mathlib
open CategoryTheory
universe u v u' v'
namespace PartialRefinement
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
def ExtendsAll {L W : C} (l : L ⟶ W) : Prop :=
  ∀ (X : C) (f : L ⟶ X), ∃ g : W ⟶ X, l ≫ g = f

theorem extension_test {L W : C} (l : L ⟶ W) :
    ExtendsAll l ↔ ∃ r : W ⟶ L, l ≫ r = 𝟙 L := by
  constructor
  · intro h; exact h L (𝟙 L)
  · rintro ⟨r, hr⟩ X f
    exact ⟨r ≫ f, by rw [← Category.assoc, hr, Category.id_comp]⟩

theorem reflects_extension_of_split_units
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R)
    (split : ∀ X : C, ∃ r : R.obj (F.obj X) ⟶ X, a.unit.app X ≫ r = 𝟙 X)
    {L W : C} (l : L ⟶ W) (h : ExtendsAll (F.map l)) :
    ExtendsAll l := by
  obtain ⟨s, hs⟩ := (extension_test _).mp h
  obtain ⟨r, hr⟩ := split L
  apply (extension_test l).mpr
  refine ⟨a.unit.app W ≫ R.map s ≫ r, ?_⟩
  have hn : l ≫ a.unit.app W = a.unit.app L ≫ R.map (F.map l) := a.unit.naturality l
  calc
    l ≫ a.unit.app W ≫ R.map s ≫ r = a.unit.app L ≫ R.map (F.map l ≫ s) ≫ r := by
      simp only [← Category.assoc, hn, Functor.map_comp]
    _ = 𝟙 L := by simp [hs, hr]

theorem conservative_units
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R)
    (reflect : ∀ {L W : C} (l : L ⟶ W), ExtendsAll (F.map l) → ExtendsAll l)
    (X : C) : ∃ r : R.obj (F.obj X) ⟶ X, a.unit.app X ≫ r = 𝟙 X := by
  apply (extension_test (a.unit.app X)).mp
  apply reflect
  exact (extension_test _).mpr ⟨a.counit.app (F.obj X), a.left_triangle_components X⟩

theorem hom_support_reflects
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) :
    (∀ X Y : C, Nonempty (F.obj X ⟶ F.obj Y) → Nonempty (X ⟶ Y)) ↔
    (∀ Y : C, Nonempty (R.obj (F.obj Y) ⟶ Y)) := by
  constructor
  · intro h Y
    exact h (R.obj (F.obj Y)) Y ⟨a.counit.app (F.obj Y)⟩
  · rintro h X Y ⟨f⟩
    obtain ⟨g⟩ := h Y
    exact ⟨a.homEquiv X (F.obj Y) f ≫ g⟩

theorem possible_lineage_extension
    {B : Type u'} (W : B → C) (allowed : B → Prop) (L : C)
    (l : ∀ b : B, L ⟶ W b) :
    (∀ (X : C) (g : L ⟶ X), ∃ b, allowed b ∧ ∃ f : W b ⟶ X, l b ≫ f = g) ↔
    (∃ b, allowed b ∧ ∃ r : W b ⟶ L, l b ≫ r = 𝟙 L) := by
  constructor
  · intro h
    exact h L (𝟙 L)
  · rintro ⟨b,hb,r,hr⟩ X g
    exact ⟨b,hb,r ≫ g,by rw [← Category.assoc,hr,Category.id_comp]⟩

section OriginMarks
universe w
variable {J : Type u} [Category.{v} J] {I : Type u'}
variable (c : I → J) (A : J ⥤ Type w) (d : ∀ i, A.obj (c i))

def indistinguishable {j : J} (x y : A.obj j) : Prop :=
  ∀ i (r : j ⟶ c i), (A.map r x = d i ↔ A.map r y = d i)

theorem mark_equivalence (j : J) :
    Equivalence (indistinguishable c A d (j := j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x i r; rfl
  · intro x y h i r; exact (h i r).symm
  · intro x y z h g i r; exact (h i r).trans (g i r)

theorem mark_congruence {j k : J} (h : j ⟶ k) {x y : A.obj j}
    (he : indistinguishable c A d x y) :
    indistinguishable c A d (A.map h x) (A.map h y) := by
  intro i r
  simpa only [Functor.map_comp, types_comp_apply] using he i (h ≫ r)

theorem mark_preserves_identity (i : I) (x : A.obj (c i))
    (he : indistinguishable c A d x (d i)) : x = d i := by
  have hx := he i (𝟙 (c i))
  simpa using hx

theorem mark_is_greatest {N : J ⥤ Type w} (q : A ⟶ N)
    (keeps : ∀ i (x : A.obj (c i)), q.app (c i) x = q.app (c i) (d i) → x = d i)
    {j : J} {x y : A.obj j} (h : q.app j x = q.app j y) :
    indistinguishable c A d x y := by
  intro i r
  have hq : q.app (c i) (A.map r x) = q.app (c i) (A.map r y) := by
    have h1 := congrArg (fun f => f x) (q.naturality r)
    have h2 := congrArg (fun f => f y) (q.naturality r)
    simp only [types_comp_apply] at h1 h2
    rw [h1,h2,h]
  constructor
  · intro hx
    apply keeps i
    rw [← hq,hx]
  · intro hy
    apply keeps i
    rw [hq,hy]
end OriginMarks
end PartialRefinement
