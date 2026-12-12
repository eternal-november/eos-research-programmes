module
public import ContextualComposition.FiniteCoefficientDayTripleGenerators
public import ContextualComposition.FiniteCoefficientDayTensorator

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C} {F G H K R : C ⥤ Type u}

abbrev fixRight (S : MonoidalCategory C) (b : C) := tensorRight b

theorem fixRight_map (S : MonoidalCategory C) (d : C) {a b : C} (f : a ⟶ b) :
    pairMap S f (𝟙 d) = (fixRight S d).map f := tensorHom_id _ _

def partialLast (l : convolution S G K ⟶ R) (d : C) (z : K.obj d) :
    G ⟶ fixRight S d ⋙ R where
  app b := TypeCat.ofHom fun y => l.app _ (generator S G K b d y z)
  naturality b c g := by
    apply ConcreteCategory.hom_ext
    intro y
    have h := generator_map S G K g (𝟙 d) y z
    rw [K.map_id, fixRight_map] at h
    change l.app _ (generator S G K c d (G.map g y) z) =
      R.map ((fixRight S d).map g) (l.app _ (generator S G K b d y z))
    erw [← h]
    exact l.naturality_apply ((fixRight S d).map g) _

/-- A composite out of F times ((G plus H) plus K) is detected on all four generic elements. -/
theorem four_ext {l r : convolution T F (convolution S (convolution S G H) K) ⟶ R}
    (e : ∀ (a b c d : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) (w : K.obj d),
      l.app _ (generator T F (convolution S (convolution S G H) K) a _ x (generator S (convolution S G H) K _ d (generator S G H b c y z) w)) =
      r.app _ (generator T F (convolution S (convolution S G H) K) a _ x (generator S (convolution S G H) K _ d (generator S G H b c y z) w))) :
    l = r := by
  apply generator_ext T
  intro a b x y
  let L := partialGenerator (T:=T) (F:=F) (G:=convolution S (convolution S G H) K) l a x
  let R' := partialGenerator (T:=T) (F:=F) (G:=convolution S (convolution S G H) K) r a x
  have h : L = R' := by
    apply generator_ext S
    intro b d t w
    have h' : partialLast (S:=S) (G:=convolution S G H) (K:=K) L d w =
        partialLast (S:=S) (G:=convolution S G H) (K:=K) R' d w :=
      generator_ext S (fun i j v z => e a i j d x v z w)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h' b) t
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h b) y

abbrev rebracket (S : MonoidalCategory C) (a b c : C) :
    combine S a (combine S b c) ⟶ combine S (combine S a b) c := (α_ a b c).inv

attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal

def associateDay (S : MonoidalCategory C) (F G H : C ⥤ Type u) :
    convolution S (convolution S F G) H ⟶ convolution S F (convolution S G H) := (α_ F G H).hom

theorem associateDay_generator (S : MonoidalCategory C) (F G H : C ⥤ Type u)
    (a b c : C) (x : F.obj a) (y : G.obj b) (z : H.obj c) :
    (associateDay S F G H).app _ (generator S (convolution S F G) H _ c (generator S F G a b x y) z) =
      (convolution S F (convolution S G H)).map (rebracket S a b c)
        (generator S F (convolution S G H) a _ x (generator S G H b c y z)) :=
  dayPair_assoc F G H a b c x y z

end ContextualComposition.FiniteCoefficientFamilies.Expansion
