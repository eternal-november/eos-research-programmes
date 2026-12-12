module
public import ContextualComposition.SmallDay

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory ExternalProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable (M : MonoidalCategory C)
variable {F G R : C ⥤ Type u}

/-- Make the chosen base tensor explicit to allow different indexing and value operations in one expression. -/
abbrev combine (a b : C) := a ⊗ b
abbrev pairMap {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') : combine M a b ⟶ combine M a' b' := f ⊗ₘ g
abbrev convolution (F G : C ⥤ Type u) : C ⥤ Type u := (SmallDay.binary F G).convolution

def generator (F G : C ⥤ Type u) (a b : C) (x : F.obj a) (y : G.obj b) :
    (convolution M F G).obj (combine M a b) :=
  (SmallDay.binary F G).unit.app (a,b) (x,y)

theorem generator_map (F G : C ⥤ Type u) {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') (x : F.obj a) (y : G.obj b) :
    (convolution M F G).map (pairMap M f g) (generator M F G a b x y) =
      generator M F G a' b' (F.map f x) (G.map g y) := by
  let := SmallDay.binary F G
  exact (ConcreteCategory.congr_hom (CC:=fun X => X) (DayConvolution.unit_naturality F G f g) (x,y)).symm

variable (k : ∀ a b : C, F.obj a → G.obj b → R.obj (combine M a b))
variable (h : ∀ {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') (x : F.obj a) (y : G.obj b),
  R.map (pairMap M f g) (k a b x y) = k a' b' (F.map f x) (G.map g y))

def generatorMap : F ⊠ G ⟶ tensor C ⋙ R where
  app p := TypeCat.ofHom fun z => k p.1 p.2 z.1 z.2
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (h f.1 f.2 z.1 z.2).symm

def lift : convolution M F G ⟶ R := by
  let := SmallDay.binary F G
  exact (DayConvolution.convolution F G).descOfIsLeftKanExtension (DayConvolution.unit F G) R (generatorMap M k h)

theorem lift_generator (a b : C) (x : F.obj a) (y : G.obj b) :
    (lift M k h).app (combine M a b) (generator M F G a b x y) = k a b x y := by
  let := SmallDay.binary F G
  exact ConcreteCategory.congr_hom (CC:=fun X => X)
    ((DayConvolution.convolution F G).descOfIsLeftKanExtension_fac_app (DayConvolution.unit F G) R (generatorMap M k h) (a,b)) (x,y)

theorem generator_ext {l r : convolution M F G ⟶ R}
    (w : ∀ (a b : C) (x : F.obj a) (y : G.obj b),
      l.app _ (generator M F G a b x y) = r.app _ (generator M F G a b x y)) : l = r := by
  let := SmallDay.binary F G
  apply CategoryTheory.Functor.hom_ext_of_isLeftKanExtension _ (DayConvolution.unit F G)
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro z
  exact w p.1 p.2 z.1 z.2

end ContextualComposition.FiniteCoefficientFamilies.Expansion
