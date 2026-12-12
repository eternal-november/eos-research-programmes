module
public import ContextualComposition.RelativeTensorPureLeftSection
public import ContextualComposition.RelativeTensorMixedBundlingInterfaces

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

private theorem reversePortSquare {C : Type*} [Category* C] {a b c d e : C}
    (p : a ≅ b) (q : b ≅ c) (r : a ≅ d) (t : d ≅ e) (k : e ⟶ c)
    (h : p.hom ≫ q.hom = r.hom ≫ t.hom ≫ k) :
    (k ≫ q.inv) ≫ p.inv = t.inv ≫ r.inv := by
  apply (cancel_epi (r.hom ≫ t.hom)).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  rw [← Category.assoc t.hom k, ← Category.assoc r.hom (t.hom ≫ k), ← h, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

universe v u vY uY
variable {B : Type u} [Category.{v} B]
variable {Y Z : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v vY uY,max u v uY}}
variable (s : Y ⟶ Z) (a : B)

/-- The output comparison of pure evaluation is the inverse of the supplied structural cell at the pure label. -/
def evaluateLeftChange :
    mapSecond (F := row (unitModule B) a) s ⋙ pureLeftEvaluation a Z ≅
    pureLeftEvaluation a Y ⋙ Second.part s a :=
  isoOfGenerators (fun z => (Second.port s z.as.first.as z.as.second).symm)
    (by
      intro i p p' y y' g f
      obtain ⟨p⟩ := p
      obtain ⟨p'⟩ := p'
      obtain rfl : p = p' := Discrete.eq_of_hom g
      obtain rfl : g = 𝟙 (Discrete.mk p) := Discrete.hom_eq
      rw [Functor.comp_map,Functor.comp_map,Second.on_native]
      change (Second.part (leftUnitor.{v,u,vY,uY} Z) a).map _ ≫ _ =
        _ ≫ (Second.part s a).map ((Second.part (leftUnitor.{v,u,vY,uY} Y) a).map _)
      erw [leftUnitor_native,leftUnitor_native]
      exact (s.naturality p.op.toLoc).inv.toNatTrans.naturality f)
    (by
      intro i j f p y
      obtain ⟨p⟩ := p
      rw [Functor.comp_map,Functor.comp_map,Second.on_balance,Functor.map_comp]
      change ((Second.part (leftUnitor.{v,u,vY,uY} Z) a).map _ ≫ (Second.part (leftUnitor.{v,u,vY,uY} Z) a).map _) ≫ _ =
        _ ≫ (Second.part s a).map ((Second.part (leftUnitor.{v,u,vY,uY} Y) a).map _)
      erw [leftUnitor_native,leftUnitor_balance,leftUnitor_balance]
      exact reversePortSquare (Second.port s (p ≫ f) y)
        ((Cat.Hom.toNatIso (Z.mapComp f.op.toLoc p.op.toLoc)).app ((Second.part s j).obj y))
        ((Second.part s a).mapIso ((Cat.Hom.toNatIso (Y.mapComp f.op.toLoc p.op.toLoc)).app y))
        (Second.port s p ((backward Y f).obj y)) ((backward Z p).map (Second.port s f y).hom)
        (Second.port_comp s p f y))

theorem evaluateLeftChange_app (z : Tensor (row (unitModule B) a) Y) :
    (evaluateLeftChange.{v,u,vY,uY} s a).hom.app z = (Second.port s z.as.first.as z.as.second).inv := rfl

end ContextualComposition.RelativeTensor.Iterated
