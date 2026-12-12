module
public import ContextualComposition.RelativeTensorLeftContractionOutput

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a i d k : B} (g : d ⟶ k)
local notation "H" => middleComposite M N

/-- The exposed contact square under change of the last payload. The crossing itself and the two unit values stay fixed. -/
theorem leftFramedContact_output (x : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩)
    (c : beforeContact.{v,u} M N jN s x ≅ afterContact.{v,u} M N jN x) :
    let t := N.map g.toLoc
    let w := absorptionPair.{v,u} M N jM jN (a := a) (i := i) (d := d) x y
    let c₀ := framedContact.{v,u} M N jM jN s (a := a) (i := i) (d := d) x y c
    let c₁ := framedContact.{v,u} M N jM jN s (a := a) (i := i) (d := k) x ((Second.part t i).obj y) c
    c₁.hom ≫ (exposeMiddleOutput (row M a) M N t).hom.app w =
      (mapSecond (F := leftInner (row M a) H) t).map c₀.hom := by
  intro t w c₀ c₁
  rw [exposeMiddleOutput_app]
  refine (Category.comp_id c₁.hom).trans ?_
  exact frameRow_output (row M a) H t (a := a) (i := i) (nativeUnitValue jM (𝟙 a)) y
    (p := beforeContact.{v,u} M N jN s x) (q := afterContact.{v,u} M N jN x) c.hom

end ContextualComposition.RelativeTensor.Iterated
