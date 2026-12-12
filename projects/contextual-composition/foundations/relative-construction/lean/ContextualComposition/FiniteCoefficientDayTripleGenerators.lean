module
public import ContextualComposition.FiniteCoefficientDayExpansion

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {S T : MonoidalCategory C}
variable {F G H R : C ⥤ Type u}

/-- Fix the first generator but retain functorial dependence on the second input. -/
def partialGenerator (l : convolution T F G ⟶ R) (a : C) (x : F.obj a) :
    G ⟶ fixLeft T a ⋙ R where
  app b := TypeCat.ofHom fun y => l.app _ (generator T F G a b x y)
  naturality b d g := by
    apply ConcreteCategory.hom_ext
    intro y
    have h := generator_map T F G (𝟙 a) g x y
    rw [F.map_id, fixLeft_map] at h
    change l.app _ (generator T F G a d x (G.map g y)) =
      R.map ((fixLeft T a).map g) (l.app _ (generator T F G a b x y))
    erw [← h]
    exact l.naturality_apply ((fixLeft T a).map g) _

/-- Agreement on generic triples suffices, including at every nonidentity comma leg of both Day extensions. -/
theorem triple_ext {l r : convolution T F (convolution S G H) ⟶ R}
    (e : ∀ (a b d : C) (x : F.obj a) (y : G.obj b) (z : H.obj d),
      l.app _ (generator T F (convolution S G H) a _ x (generator S G H b d y z)) =
      r.app _ (generator T F (convolution S G H) a _ x (generator S G H b d y z))) :
    l = r := by
  apply generator_ext T
  intro a b x y
  have h : partialGenerator (T:=T) (F:=F) (G:=convolution S G H) l a x =
      partialGenerator (T:=T) (F:=F) (G:=convolution S G H) r a x :=
    generator_ext S (fun i j u v => e a i j x u v)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h b) y

end ContextualComposition.FiniteCoefficientFamilies.Expansion
