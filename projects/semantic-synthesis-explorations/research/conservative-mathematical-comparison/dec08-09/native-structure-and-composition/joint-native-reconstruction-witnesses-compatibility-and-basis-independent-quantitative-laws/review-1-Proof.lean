import Mathlib
namespace RetractNucleusAudit
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
variable [∀ X Y : C, PartialOrder (X ⟶ Y)]
variable (mc : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
variable (O : C → Prop)
structure PNuc where
  k : ∀ {X Y : C}, O X → O Y → (X ⟶ Y) → (X ⟶ Y)
  ext : ∀ {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y), f ≤ k hx hy f
  mono : ∀ {X Y : C} (hx : O X) (hy : O Y) {f g : X ⟶ Y}, f ≤ g → k hx hy f ≤ k hx hy g
  idem : ∀ {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y), k hx hy (k hx hy f) = k hx hy f
  mul : ∀ {X Y Z : C} (hx : O X) (hy : O Y) (hz : O Z) (f : X ⟶ Y) (g : Y ⟶ Z), k hx hy f ≫ k hy hz g ≤ k hx hz (f ≫ g)
variable (K : PNuc O)
variable (B : C → C) (hb : ∀ X, O (B X))
variable (i : ∀ X, X ⟶ B X) (r : ∀ X, B X ⟶ X)
variable (sp : ∀ X, i X ≫ r X = 𝟙 X)
def extend {X Y : C} (f : X ⟶ Y) : X ⟶ Y :=
  i X ≫ K.k (hb X) (hb Y) (r X ≫ f ≫ i Y) ≫ r Y

omit [∀ X Y : C, PartialOrder (X ⟶ Y)] in
include sp in
theorem sandwich {X Y : C} (f : X ⟶ Y) :
    i X ≫ (r X ≫ f ≫ i Y) ≫ r Y = f := by
  simp only [← Category.assoc, sp, Category.id_comp]
  rw [Category.assoc, sp, Category.comp_id]

include mc sp in
theorem ext_of_extension {X Y : C} (f : X ⟶ Y) :
    f ≤ extend O K B hb i r f := by
  have h := mc (le_refl (i X)) (mc (K.ext (hb X) (hb Y) (r X ≫ f ≫ i Y)) (le_refl (r Y)))
  rw [sandwich B i r sp f] at h
  exact h

include mc in
theorem mono_of_extension {X Y : C} {f g : X ⟶ Y} (h : f ≤ g) :
    extend O K B hb i r f ≤ extend O K B hb i r g := by
  exact mc le_rfl (mc (K.mono _ _ (mc le_rfl (mc h le_rfl))) le_rfl)

include mc in
theorem shuttle {X Y Z U : C} (hx : O X) (hy : O Y) (hz : O Z) (hu : O U)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ U) :
    f ≫ K.k hy hz g ≫ h ≤ K.k hx hu (f ≫ g ≫ h) := by
  calc
    _ ≤ K.k hx hy f ≫ K.k hy hz g ≫ K.k hz hu h := mc (K.ext hx hy f) (mc le_rfl (K.ext hz hu h))
    _ ≤ K.k hx hy f ≫ K.k hy hu (g ≫ h) := mc le_rfl (K.mul hy hz hu g h)
    _ ≤ _ := K.mul hx hy hu f (g ≫ h)

include mc sp in
theorem raw_restrict {X Y : C} (hx : O X) (hy : O Y) (f : X ⟶ Y) :
    extend O K B hb i r f = K.k hx hy f := by
  apply le_antisymm
  · have h := shuttle mc O K hx (hb X) (hb Y) hy (i X) (r X ≫ f ≫ i Y) (r Y)
    rw [sandwich B i r sp f] at h
    exact h
  · have h := shuttle mc O K (hb X) hx hy (hb Y) (r X) f (i Y)
    have h' := mc (le_refl (i X)) (mc h (le_refl (r Y)))
    rw [sandwich B i r sp (K.k hx hy f)] at h'
    exact h'

end RetractNucleusAudit
