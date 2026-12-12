module
public import ContextualComposition.FiniteCoefficientDayContraction
public import ContextualComposition.FiniteCoefficientDayMap

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {F G H F' G' : C ⥤ Type u} {i j k i' j' : C}

/-- On the indicated element the transformation is reindexing along an arrow into the input grade. -/
def OnGenerator (s : j ⟶ i) (p : F ⟶ G) (x : F.obj i) (y : G.obj j) : Prop :=
  p.app i x = G.map s y

theorem onIdentity (F : C ⥤ Type u) (i : C) (x : F.obj i) : OnGenerator (𝟙 i) (𝟙 F) x x := by
  unfold OnGenerator
  rw [F.map_id]
  rfl

theorem OnGenerator.comp {s : j ⟶ i} {t : k ⟶ j} {p : F ⟶ G} {q : G ⟶ H}
    {x : F.obj i} {y : G.obj j} {z : H.obj k} (h : OnGenerator s p x y) (l : OnGenerator t q y z) :
    OnGenerator (t ≫ s) (p ≫ q) x z := by
  unfold OnGenerator at *
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h, NatTrans.naturality_apply, l, act_twice]

theorem OnGenerator.pair (S : MonoidalCategory C) {s : j ⟶ i} {t : j' ⟶ i'} {p : F ⟶ G} {q : F' ⟶ G'}
    {x : F.obj i} {y : G.obj j} {x' : F'.obj i'} {y' : G'.obj j'}
    (h : OnGenerator s p x y) (l : OnGenerator t q x' y') :
    OnGenerator (pairMap S s t) (convolutionMap S p q) (generator S F F' i i' x x') (generator S G G' j j' y y') := by
  unfold OnGenerator at *
  rw [convolutionMap_generator, h, l, generator_map]

end ContextualComposition.FiniteCoefficientFamilies.Expansion
