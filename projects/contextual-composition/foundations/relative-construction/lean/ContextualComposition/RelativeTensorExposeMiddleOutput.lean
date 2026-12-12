module
public import ContextualComposition.RelativeTensorAbsorptionOutput

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

universe v u vM uM vN uN vX uX vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vN,uN}))
variable {Y Y' : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY}} (t : Y ⟶ Y')

private theorem associatorCounit (z : Right X M Y) :
    (associator X M Y).counitIso.hom.app z = 𝟙 _ := by
  change (eqToHom (roundtrip_right X M Y)).app z = _
  rw [eqToHom_app]
  rfl

private theorem lastMate (z : Right X M Y) :
    (reverseInputSquare (associator X M Y) (associator X M Y')
      (eqToIso (last_naturality X M t))).hom.app z = 𝟙 _ := by
  have h := reverseInputSquare_counit (associator X M Y) (associator X M Y') (eqToIso (last_naturality X M t)) z
  erw [associatorCounit, associatorCounit, Functor.map_id, eqToIso.hom, eqToHom_app] at h
  apply (associator X M Y').functor.map_injective
  erw [Functor.map_id]
  change (associator X M Y').functor.map ((reverseInputSquare (associator X M Y) (associator X M Y') (eqToIso (last_naturality X M t))).hom.app z) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ at h
  erw [Category.comp_id] at h
  exact h

/-- In the exposed bracketing the output change leaves the other three payloads fixed. -/
theorem exposeMiddleOutput_app (z : opposedPairs X M N Y) :
    (exposeMiddleOutput X M N t).hom.app z = 𝟙 _ := by
  let e := reverseInputSquare (associator (leftInner X M) N Y) (associator (leftInner X M) N Y')
    (eqToIso (last_naturality (leftInner X M) N t))
  let r := outerAssociator X M N
  change (mapFirst (G := Y') r).map (e.hom.app z) ≫
    (eqToHom (factor_order r t).symm).app _ = _
  dsimp only [e]
  rw [lastMate, Functor.map_id, Category.id_comp, eqToHom_app]
  rfl

/-- Reindex the last payload, with an arbitrary morphism in the exposed row. -/
theorem frameRow_output {a i : B} (x : X.obj ⟨a⟩) (y : Y.obj ⟨op i⟩)
    {p q : (row M a).obj ⟨i⟩} (g : p ⟶ q) :
    (frameRow X M Y' x i ((Second.part t i).obj y)).map g =
      (mapSecond (F := leftInner X M) t).map ((frameRow X M Y x i y).map g) := by
  let r := (insertion X (column M i) a).map (productMap (𝟙 x) g)
  change (Reverse.insertL X M Y' i).map (productMap r (𝟙 _)) =
    (mapSecond (F := leftInner X M) t).map ((insertion (leftInner X M) Y i).map (productMap r (𝟙 y)))
  rw [Second.on_native, Functor.map_id]
  rfl

end ContextualComposition.RelativeTensor.Iterated
