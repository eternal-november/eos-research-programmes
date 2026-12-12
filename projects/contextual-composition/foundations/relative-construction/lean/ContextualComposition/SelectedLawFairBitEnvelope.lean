module
public import ContextualComposition.SelectedLawDayFibres
public import ContextualComposition.SelectedLawRepresentables
public import ContextualComposition.SelectedLawShadow

/-! The exact selected-law shadow of augmented co-presheaves on the discrete
nonnegative reals and the obstruction for two represented fair bits. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.SelectedLawEnvelope
open CategoryTheory CategoryTheory.Limits FiniteProbabilityLaws SelectedLaw
universe u v

/-- Forget the selected coefficient elements and keep the raw addresses and their exact masses. -/
def shadow : Context.{u,v} ⥤ FinProb.{u} where
  obj A := FinProb.ofLaw A.carrier A.law
  map {A B} f := FinProb.hom (A := FinProb.ofLaw A.carrier A.law) (B := FinProb.ofLaw B.carrier B.law) f.addr (selected_image f)
  map_id _ := FinProb.hom_ext fun _ => rfl
  map_comp _ _ := FinProb.hom_ext fun _ => rfl

/-- Embed an original law by scalar representables, preserving its whole raw carrier. -/
def scalarEmbedding : FinProb.{u} ⥤ Context.{u,u} where
  obj A := scalarContext A.law
  map {A B} f := scalarMap (p := A.law) (q := B.law) (FinProb.run f) (FinProb.preserves f)
  map_id _ := scalarMap_unique rfl
  map_comp _ _ := scalarMap_unique rfl

/-- The shadow of an original represented law recovers the law and all its actual functions. -/
def shadowSection : scalarEmbedding.{u} ⋙ shadow ≅ 𝟭 FinProb.{u} :=
  NatIso.ofComponents (fun A =>
    { hom := FinProb.hom (A := shadow.obj (scalarEmbedding.obj A)) (B := A) id ((image_id _).trans (scalarContext_law A.law))
      inv := FinProb.hom (A := A) (B := shadow.obj (scalarEmbedding.obj A)) id ((image_id _).trans (scalarContext_law A.law).symm)
      hom_inv_id := FinProb.hom_ext fun _ => rfl
      inv_hom_id := FinProb.hom_ext fun _ => rfl })
    (fun _ => FinProb.hom_ext fun _ => rfl)

/-- Distinct original couplings exclude a weak product among all augmented contexts of the envelope. -/
theorem no_weak_product_of_couplings {A B : FinProb.{u}} (p q : FinProb.Coupling A B) (h : p ≠ q) :
    ¬HasWeakLimit (Limits.pair (scalarEmbedding.obj A) (scalarEmbedding.obj B)) :=
  SelectedLaw.no_weak_product scalarEmbedding shadow shadowSection p q h

/-- The entire represented co-presheaf envelope has no weak product of two embedded fair bits. -/
theorem no_fairBit_weak_product :
    ¬HasWeakLimit (Limits.pair (scalarEmbedding.obj fairBit) (scalarEmbedding.obj fairBit)) :=
  SelectedLaw.fairBit_no_weak_product scalarEmbedding shadow shadowSection

theorem no_fairBit_product : ¬HasBinaryProduct (scalarEmbedding.obj fairBit) (scalarEmbedding.obj fairBit) :=
  SelectedLaw.fairBit_no_product scalarEmbedding shadow shadowSection

end ContextualComposition.SelectedLawEnvelope
