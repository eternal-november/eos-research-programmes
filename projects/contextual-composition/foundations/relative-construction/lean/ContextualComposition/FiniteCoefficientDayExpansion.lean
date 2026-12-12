module
public import ContextualComposition.FiniteCoefficientDayContraction

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} (δ : Distributor S T) (F G H : C ⥤ Type u)

theorem inner_generator (a b d : C) (x : F.obj a) (y : G.obj b) (z : H.obj d) :
    (inner δ F G H a x).app _ (generator S G H b d y z) = diagonal δ F G H a b d x y z := by
  unfold inner
  rw [lift_generator]
  intro b b' d d' g r y z
  have h := diagonal_map δ F G H (𝟙 a) g r x y z
  rw [F.map_id, fixLeft_map] at h
  exact h

def reindex (T : MonoidalCategory C) {a a' : C} (f : a ⟶ a') : fixLeft T a ⟶ fixLeft T a' where
  app b := f ▷ b
  naturality _ _ h := whisker_exchange f h

theorem inner_change {a a' : C} (f : a ⟶ a') (x : F.obj a) :
    inner δ F G H a x ≫ CategoryTheory.Functor.whiskerRight (reindex T f) (result S T F G H) =
      inner δ F G H a' (F.map f x) := by
  apply generator_ext S
  intro b d y z
  have h := diagonal_map δ F G H f (𝟙 b) (𝟙 d) x y z
  change (result S T F G H).map ((reindex T f).app (combine S b d))
    ((inner δ F G H a x).app _ (generator S G H b d y z)) = _
  rw [inner_generator, inner_generator]
  have h1 : pairMap S (𝟙 b) (𝟙 d) = 𝟙 _ := by
    let := S
    exact id_tensorHom_id _ _
  have h2 : pairMap T f (𝟙 (combine S b d)) = (reindex T f).app (combine S b d) := by
    let := T
    exact tensorHom_id _ _
  rw [h1, h2, G.map_id, H.map_id] at h
  exact h

theorem inner_natural {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') (x : F.obj a) (y : (convolution S G H).obj b) :
    (result S T F G H).map (pairMap T f g) ((inner δ F G H a x).app b y) =
      (inner δ F G H a' (F.map f x)).app b' ((convolution S G H).map g y) := by
  have decomp : pairMap T f g = (reindex T f).app b ≫ (fixLeft T a').map g := by
    let := T
    exact tensorHom_def f g
  rw [decomp, act_twice]
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (inner_change δ F G H f x) b) y
  change (result S T F G H).map ((reindex T f).app b) ((inner δ F G H a x).app b y) = _ at e
  erw [e]
  exact ((inner δ F G H a' (F.map f x)).naturality_apply g y).symm

/-- Covariant expansion in the second variable. Taking opposites gives the native contraction direction. -/
def expand : convolution T F (convolution S G H) ⟶ result S T F G H :=
  lift T (fun a b x y => (inner δ F G H a x).app b y) (inner_natural δ F G H)

theorem expand_generator (a b d : C) (x : F.obj a) (y : G.obj b) (z : H.obj d) :
    (expand δ F G H).app _ (generator T F (convolution S G H) a (combine S b d) x (generator S G H b d y z)) =
      diagonal δ F G H a b d x y z := by
  unfold expand
  rw [lift_generator]
  exact inner_generator δ F G H a b d x y z

def contraction : Opposite.op (result S T F G H) ⟶ Opposite.op (convolution T F (convolution S G H)) :=
  (expand δ F G H).op

end ContextualComposition.FiniteCoefficientFamilies.Expansion
