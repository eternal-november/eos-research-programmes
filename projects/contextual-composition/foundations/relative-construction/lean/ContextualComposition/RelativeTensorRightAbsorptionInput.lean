module
public import ContextualComposition.RelativeTensorMixedRightBalanceDescent
public import ContextualComposition.RelativeTensorMixedInputComposition

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 450000

section
universe v u vX uX vY uY
variable {B : Type u} [Category.{v} B]
variable {F F' X X' : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX}}
variable {G Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY}}
variable {t : F ⟶ F'} {t' : X ⟶ X'} {r : F ⟶ X} {r' : F' ⟶ X'} (n : G ⟶ Y)
variable (e : t ≫ r' ≅ r ≫ t')

/-- A compatible first absorption and an unchanged second absorption give the contraction comparison on the tensor. -/
theorem contractChange_absorption {i : B} (p : F.obj ⟨i⟩) (y : G.obj ⟨op i⟩) {x : X.obj ⟨i⟩} {z : Y.obj ⟨op i⟩}
    (l : (First.part r i).obj p ≅ x) (l' : (First.part r' i).obj ((First.part t i).obj p) ≅ (First.part t' i).obj x)
    (k : (Second.part n i).obj y ≅ z)
    (hl : l'.hom = (e.hom.as.app ⟨i⟩).toNatTrans.app p ≫ (First.part t' i).map l.hom) :
    ((insertion X' Y i).mapIso (l'.prod k)).hom =
      (contractChange t t' r r' n e).hom.app ((insertion F G i).obj (p,y)) ≫
        (mapFirst (G := Y) t').map ((insertion X Y i).mapIso (l.prod k)).hom := by
  rw [contractChange_hom_app]
  change (insertion X' Y i).map (productMap l'.hom k.hom) =
    (insertion X' Y i).map (productMap ((e.hom.as.app ⟨i⟩).toNatTrans.app p) (𝟙 _)) ≫
      (mapFirst (G := Y) t').map ((insertion X Y i).map (productMap l.hom k.hom))
  rw [First.on_native, ← Functor.map_comp]
  exact congrArg (insertion X' Y i).map (Prod.ext hl (Category.id_comp _).symm)
end

open OuterRow
section
variable {K : Type*} [Category* K] {F F' G G' X X' : LocallyDiscrete K ⥤ᵖ Cat}
variable {s : F ⟶ G} {s' : F' ⟶ G'} (hF : F = F') (hG : G = G') (hs : HEq s s')

private theorem transportRowSquare_point (r : F ⟶ X) (r' : G ⟶ X') (t : X ⟶ X') (e : s ≫ r' ≅ r ≫ t)
    (i : LocallyDiscrete K) (x : F.obj i) (x' : F'.obj i) (hx : HEq x x') :
    pack (((transportRowSquare hF hG hs r r' t e).hom.as.app i).toNatTrans.app x') =
      pack ((e.hom.as.app i).toNatTrans.app x) := by
  subst F'
  subst G'
  cases eq_of_heq hs
  cases eq_of_heq hx
  rfl
end

private theorem absorptionAt_transport {C D : Type*} [Category* C] [Category* D] (u : C ⥤ D)
    {a b x : C} {a' b' : D} (f : a' ⟶ u.obj a) (g : b' ⟶ u.obj b)
    (p : a = b) (p' : a' = b') (l : b ≅ x) (l' : b' ≅ u.obj x)
    (he : pack f = pack g) (h : g ≫ u.map l.hom = l'.hom) :
    (eqToIso p' ≪≫ l').hom = f ≫ u.map (eqToIso p ≪≫ l).hom := by
  subst b
  subst b'
  rw [pack_injective he]
  simpa using h.symm

universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (m : middleComposite M M ⟶ M)
variable {a b k : B} (f : a ⟶ b) (x : (row M b).obj ⟨k⟩)

/-- The native input law for M at a fixed output k survives transport to the covariant rows used by the actual contraction. -/
theorem rightFirstAbsorptionAt_input
    (l : (rightNativeAbsorption.{v,u} M jM m b k).obj x ≅ x)
    (l' : (rightNativeAbsorption.{v,u} M jM m a k).obj ((backward (column M k) f).obj x) ≅ (backward (column M k) f).obj x)
    (h : RightSecondAbsorptionSquare.{v,u} M jM (m.app ⟨k⟩) f x l' l) :
    (rightFirstAbsorptionAt.{v,u} M jM m (a := a) (i := k) ((backward (column M k) f).obj x) l').hom =
      ((rowMultiplication_change.{max u v,u,max u v,max u v} M m f).hom.as.app ⟨k⟩).toNatTrans.app ((rightNativeUnitPair.{v,u} M jM b k).obj x) ≫
        (backward (column M k) f).map (rightFirstAbsorptionAt.{v,u} M jM m (a := b) (i := k) x l).hom := by
  let p := (rightNativeUnitPair.{v,u} M jM b k).obj x
  have he := transportRowSquare_point (middleRow M M b) (middleRow M M a) (middleRow_change M M f.op.toLoc)
    (rowMap m b) (rowMap m a) (Middle.change M f.op.toLoc) (rowMap_changeIso m f) ⟨k⟩ p p HEq.rfl
  exact absorptionAt_transport (backward (column M k) f)
    (((rowMultiplication_change.{max u v,u,max u v,max u v} M m f).hom.as.app ⟨k⟩).toNatTrans.app p)
    (Second.port (m.app ⟨k⟩) f p).hom
    (rightFirstUnitPair_value.{v,u} M jM m (a := b) (k := k) x)
    (rightFirstUnitPair_value.{v,u} M jM m (a := a) (k := k) ((backward (column M k) f).obj x)) l l' he h

end ContextualComposition.RelativeTensor.Iterated
