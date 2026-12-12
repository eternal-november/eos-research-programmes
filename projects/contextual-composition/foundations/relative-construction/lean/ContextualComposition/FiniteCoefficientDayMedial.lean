module
public import ContextualComposition.FiniteCoefficientDayOnGenerator
public import ContextualComposition.FiniteCoefficientDayFourGenerators
public import ContextualComposition.FiniteCoefficientDaySwap

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false
universe u
variable {C : Type u} [SmallCategory C]
variable (S : MonoidalCategory C)
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided

/-- The forward Day associator reindexes a nested generator by the inverse base associator. -/
theorem associateDay_onGenerator (F G H : C ⥤ Type u) (a b c : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) :
    OnGenerator (α_ a b c).inv (α_ F G H).hom
      (generator S (convolution S F G) H _ c (generator S F G a b x y) z)
      (generator S F (convolution S G H) a _ x (generator S G H b c y z)) :=
  associateDay_generator S F G H a b c x y z

/-- The inverse Day associator reindexes by the forward base associator. -/
theorem unassociateDay_onGenerator (F G H : C ⥤ Type u) (a b c : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) :
    OnGenerator (α_ a b c).hom (α_ F G H).inv
      (generator S F (convolution S G H) a _ x (generator S G H b c y z))
      (generator S (convolution S F G) H _ c (generator S F G a b x y) z) :=
  ConcreteCategory.congr_hom (CC:=fun Z => Z)
    (DayConvolution.associator_inv_unit_unit F G H a b c) (x,y,z)

variable [BraidedCategory C]

/-- Mathlib's middle interchange in the chosen base tensor. -/
def medial (a b c d : C) :
    combine S (combine S a b) (combine S c d) ⟶ combine S (combine S a c) (combine S b d) :=
  tensorμ a b c d

/-- The same interchange in the covariant Day tensor. -/
def medialDay (F G H K : C ⥤ Type u) :
    convolution S (convolution S F G) (convolution S H K) ⟶ convolution S (convolution S F H) (convolution S G K) :=
  tensorμ F G H K

private theorem swap_step (G H : C ⥤ Type u) (b c : C) (y : G.obj b) (z : H.obj c) :
    OnGenerator (swapBase S c b) (swapDay S G H) (generator S G H b c y z) (generator S H G c b z y) :=
  swapDay_generator S G H b c y z

private theorem medial_base (a b c d : C) :
    (((((α_ a c (b ⊗ d)).hom ≫ pairMap S (𝟙 a) (α_ c b d).inv) ≫
      pairMap S (𝟙 a) (pairMap S (swapBase S c b) (𝟙 d))) ≫
      pairMap S (𝟙 a) (α_ b c d).hom) ≫ (α_ a b (c ⊗ d)).inv) = medial S a c b d := by
  simp only [medial, tensorμ, pairMap, swapBase, id_tensorHom, tensorHom_id, Category.assoc]

/-- The middle two elements exchange places. Reindex the resulting generator by the positive base braid with the two middle indices exchanged. -/
theorem medialDay_generator (F G H K : C ⥤ Type u) (a b c d : C)
    (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d) :
    (medialDay S F G H K).app _
      (generator S (convolution S F G) (convolution S H K) _ _
        (generator S F G a b x y) (generator S H K c d z w)) =
    (convolution S (convolution S F H) (convolution S G K)).map (medial S a c b d)
      (generator S (convolution S F H) (convolution S G K) _ _
        (generator S F H a c x z) (generator S G K b d y w)) := by
  have p := associateDay_onGenerator S F G (convolution S H K) a b _ x y (generator S H K c d z w)
  have q := OnGenerator.pair S (onIdentity F a x) (unassociateDay_onGenerator S G H K b c d y z w)
  have r := OnGenerator.pair S (onIdentity F a x) (OnGenerator.pair S (swap_step S G H b c y z) (onIdentity K d w))
  have t := OnGenerator.pair S (onIdentity F a x) (associateDay_onGenerator S H G K c b d z y w)
  have u := unassociateDay_onGenerator S F H (convolution S G K) a c _ x z (generator S G K b d y w)
  have h := p.comp (q.comp (r.comp (t.comp u)))
  rw [medial_base] at h
  exact h

end ContextualComposition.FiniteCoefficientFamilies.Expansion
