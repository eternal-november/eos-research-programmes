module
public import ContextualComposition.RelativeTensorFirstPayload
public import ContextualComposition.RelativeTensorCrossingPayload

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe vB uB vC uC vD uD vP uP vN uN
variable {B : Type uB} {C : Type uC} {D : Type uD}
variable [Category.{vB} B] [Category.{vC} C] [Category.{vD} D]
variable {P Q : LocallyDiscrete C ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vP,uP})} (s : P ⟶ Q)
variable (N : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vN,uN}))

/-- Apply a supplied first-module map along every input of the tensor's fixed-output column. -/
def tensorLeftColumn (d : LocallyDiscrete D) : (middleComposite P N).obj d ⟶ (middleComposite Q N).obj d :=
  mapPayload (N.obj d) (transposeModuleMap s)

private theorem interchangeBackward {F F' : LocallyDiscrete C ⥤ᵖ Cat.{vP,uP}}
    {G G' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vN,uN}} (u : F ⟶ F') (v : G ⟶ G') (z : Tensor F G) :
    (Parametric.interchange u v).inv.toNatTrans.app z = 𝟙 _ := by
  change (eqToHom (factor_order u v).symm).app z = _
  rw [eqToHom_app]; rfl

section Interchange
variable {A : Type*} [Category* A]
variable {R S : LocallyDiscrete A ⥤ᵖ (LocallyDiscrete C ⥤ᵖ Cat.{vP,uP})} (K : R ⟶ S)
variable {Y Y' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vN,uN}} (T : Y ⟶ Y')

/-- The input square of a map of rows is compatible with a simultaneous change of the final payload. -/
def payloadInterchange :
    Factorization.Endpoint.Indexed.reindex R (Parametric.vary T) ≫ mapPayload Y' K ≅
      mapPayload Y K ≫ Factorization.Endpoint.Indexed.reindex S (Parametric.vary T) :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (Parametric.interchange (K.app a) T).symm) (by
    intro a b u
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext z
    change (Parametric.interchange (K.app b) T).inv.toNatTrans.app _ ≫
      (𝟙 _ ≫ (mapSecond T).map ((payloadSquare Y K u).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
      (Parametric.interchange (S.map u) T).hom.toNatTrans.app _ ≫ 𝟙 _) =
      (𝟙 _ ≫ (mapFirst (K.app b)).map ((Parametric.interchange (R.map u) T).hom.toNatTrans.app z) ≫
        𝟙 _ ≫ (payloadSquare Y' K u).hom.toNatTrans.app ((mapSecond T).obj z) ≫ 𝟙 _) ≫
        (mapFirst (G := Y') (S.map u)).map ((Parametric.interchange (K.app a) T).inv.toNatTrans.app z)
    simp only [interchangeBackward,Parametric.interchange_app,Functor.map_id,Category.id_comp,Category.comp_id,payloadSquare_app]
    erw [Second.on_native T,Functor.map_id]
    rfl)

end Interchange

/-- The output square of the column family retains the input-endpoint comparison as an invertible modification. -/
def tensorLeftSquare {d e : LocallyDiscrete D} (f : d ⟶ e) :
    (middleComposite P N).map f ≫ tensorLeftColumn s N e ≅ tensorLeftColumn s N d ≫ (middleComposite Q N).map f :=
  payloadInterchange (transposeModuleMap s) (N.map f)

theorem tensorLeftSquare_app {d e : LocallyDiscrete D} (f : d ⟶ e) (a : LocallyDiscrete Bᵒᵖ)
    (z : Tensor (row P a.as.unop) (N.obj d)) :
    ((tensorLeftSquare s N f).hom.as.app a).toNatTrans.app z = 𝟙 _ :=
  interchangeBackward (rowMap s a.as.unop) (N.map f) z

end ContextualComposition.RelativeTensor.Iterated
