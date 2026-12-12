module
public import ContextualComposition.RelativeTensorRowMapChange

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
universe v u vC uC vM uM
variable {B : Type u} [Category.{v} B] {C : Type uC} [Category.{vC} C]
variable {M N : LocallyDiscrete C ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM})} (s : M ⟶ N)

/-- A map of weak curried modules acts on rows, with its original column squares as the components of the transposed comparison. -/
def transposeModuleMap : Middle.transpose M ⟶ Middle.transpose N where
  app a := rowMap s a.as.unop
  naturality f := rowMap_changeIso s f.as.unop
  naturality_naturality {a b f g} n := by
    obtain rfl := LocallyDiscrete.eq_of_hom n
    obtain rfl := Subsingleton.elim n (𝟙 f)
    rw [PrelaxFunctor.map₂_id,PrelaxFunctor.map₂_id]
    simp
  naturality_id a := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro d
    exact (s.app d).naturality_id a
  naturality_comp f g := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro d
    exact (s.app d).naturality_comp f g

theorem transposeModuleMap_component (i : LocallyDiscrete Bᵒᵖ) :
    (transposeModuleMap s).app i = rowMap s i.as.unop := rfl

theorem transposeModuleMap_square {i j : LocallyDiscrete Bᵒᵖ} (f : i ⟶ j) (d : LocallyDiscrete C) :
    ((transposeModuleMap s).naturality f).hom.as.app d = ((s.app d).naturality f).hom := rfl

end ContextualComposition.RelativeTensor.Iterated
