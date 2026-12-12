module
public import ContextualComposition.FiniteCoefficientDayExtension

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable (S T : MonoidalCategory C)

/-- The base comparison goes from a sum of tensors to a tensor with a sum in its second variable. -/
structure Distributor where
  arrow (a b d : C) : combine S (combine T a b) (combine T a d) ⟶ combine T a (combine S b d)
  natural {a a' b b' d d' : C} (f : a ⟶ a') (g : b ⟶ b') (r : d ⟶ d') :
    arrow a b d ≫ pairMap T f (pairMap S g r) =
      pairMap S (pairMap T f g) (pairMap T f r) ≫ arrow a' b' d'

variable {S T} (δ : Distributor S T) (F G H : C ⥤ Type u)

abbrev result (S T : MonoidalCategory C) (F G H : C ⥤ Type u) :=
  convolution S (convolution T F G) (convolution T F H)

theorem act_twice (K : C ⥤ Type u) {a b d : C} (f : a ⟶ b) (g : b ⟶ d) (x : K.obj a) :
    K.map (f ≫ g) x = K.map g (K.map f x) :=
  ConcreteCategory.congr_hom (K.map_comp f g) x

/-- At a generic triple, the two branches receive exactly the same first element. -/
def diagonal (a b d : C) (x : F.obj a) (y : G.obj b) (z : H.obj d) :
    (result S T F G H).obj (combine T a (combine S b d)) :=
  (result S T F G H).map (δ.arrow a b d)
    (generator S (convolution T F G) (convolution T F H) (combine T a b) (combine T a d)
      (generator T F G a b x y) (generator T F H a d x z))

theorem diagonal_map {a a' b b' d d' : C} (f : a ⟶ a') (g : b ⟶ b') (r : d ⟶ d')
    (x : F.obj a) (y : G.obj b) (z : H.obj d) :
    (result S T F G H).map (pairMap T f (pairMap S g r)) (diagonal δ F G H a b d x y z) =
      diagonal δ F G H a' b' d' (F.map f x) (G.map g y) (H.map r z) := by
  unfold diagonal
  rw [← act_twice, δ.natural, act_twice]
  erw [generator_map, generator_map, generator_map]

abbrev fixLeft (T : MonoidalCategory C) (a : C) := tensorLeft a

theorem fixLeft_map (T : MonoidalCategory C) (a : C) {b d : C} (f : b ⟶ d) :
    pairMap T (𝟙 a) f = (fixLeft T a).map f := id_tensorHom _ _

def inner (a : C) (x : F.obj a) : convolution S G H ⟶ fixLeft T a ⋙ result S T F G H :=
  lift S (F:=G) (G:=H) (R:=fixLeft T a ⋙ result S T F G H) (fun b d => diagonal δ F G H a b d x) (by
    intro b b' d d' g r y z
    have h := diagonal_map δ F G H (𝟙 a) g r x y z
    rw [F.map_id, fixLeft_map] at h
    exact h)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
