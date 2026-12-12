module
public import ContextualComposition.RelativeTensorInterchange

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

section Balance
universe v u vF uF vG uG
variable {B : Type u} [Category.{v} B]
variable {F F' : LocallyDiscrete B ⥤ᵖ Cat.{vF,uF}} {G G' : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vG,uG}}
variable (P : F' ⟶ F) (Q : G' ⟶ G)
variable {i j : B} (f : i ⟶ j)

/-- A balance with a change of the right payload before the slide and a change of the left payload after it. -/
def adjustedBalance {p : F'.obj ⟨i⟩} {q : G'.obj ⟨op j⟩} {r : F'.obj ⟨j⟩} {s : G'.obj ⟨op i⟩}
    (a : (forward F' f).obj p ⟶ r) (b : s ⟶ (backward G' f).obj q) :=
  (insertion F' G' i).map (productMap (𝟙 p) b) ≫ (balancing F' G' f p q).hom ≫
    (insertion F' G' j).map (productMap a (𝟙 q))

/-- Two one-sided absorption equations imply the whole balance square after contraction. The two payload adjustments may be noninvertible. -/
theorem contraction_balance {p : F'.obj ⟨i⟩} {q : G'.obj ⟨op j⟩} {r : F'.obj ⟨j⟩} {s : G'.obj ⟨op i⟩}
    (a : (forward F' f).obj p ⟶ r) (b : s ⟶ (backward G' f).obj q)
    {x : F.obj ⟨i⟩} {y : G.obj ⟨op j⟩}
    (l : (First.part P i).obj p ⟶ x) (k : (First.part P j).obj r ⟶ (forward F f).obj x)
    (m : (Second.part Q i).obj s ⟶ (backward G f).obj y) (n : (Second.part Q j).obj q ⟶ y)
    (left : (First.port P f p).hom ≫ (First.part P j).map a ≫ k = (forward F f).map l)
    (right : (Second.part Q i).map b ≫ (Second.port Q f q).hom ≫ (backward G f).map n = m) :
    (mapBoth P Q).map (adjustedBalance (F' := F') (G' := G') f a b) ≫ (insertion F G j).map (productMap k n) =
      (insertion F G i).map (productMap l m) ≫ (balancing F G f x y).hom := by
  have natural := (restrict (𝟭 (Tensor F G))).natural f l n
  change (insertion F G i).map (productMap l ((backward G f).map n)) ≫ (balancing F G f x y).hom =
    (balancing F G f _ _).hom ≫ (insertion F G j).map (productMap ((forward F f).map l) n) at natural
  unfold adjustedBalance
  simp only [Functor.map_comp, mapBoth_native, mapBoth_balance, Functor.map_id, Category.assoc]
  have h₁ : (insertion F G j).map (productMap (First.port P f p).hom (𝟙 _)) ≫
      (insertion F G j).map (productMap ((First.part P j).map a) (𝟙 ((Second.part Q j).obj q))) ≫
      (insertion F G j).map (productMap k n) =
      (insertion F G j).map (productMap ((forward F f).map l) n) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (insertion F G j).map (Prod.ext left ((Category.id_comp _).trans (Category.id_comp _)))
  rw [h₁, ← natural, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (fun h => (insertion F G i).map h ≫ (balancing F G f x y).hom)
  exact Prod.ext (by simp) ((Category.assoc _ _ _).trans right)
end Balance

end ContextualComposition.RelativeTensor.Iterated
