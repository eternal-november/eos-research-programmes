module
public import ContextualComposition.RelativeTensorModuleTranspose
@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
universe v u vD uD vX uX vM uM
variable {B : Type u} [Category.{v} B] {D : Type uD} [Category.{vD} D]
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vX,uX})
variable {P Q : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete B ⥤ᵖ Cat.{vM,uM})} (s : P ⟶ Q)
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

abbrev applyToFirst (R : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete B ⥤ᵖ Cat.{vM,uM})) := R.comp (First.action Y)

/-- The square uses the two first-factor compositors and the supplied strong naturality isomorphism. -/
def payloadSquare {a b : LocallyDiscrete D} (u : a ⟶ b) :
    (applyToFirst Y P).map u ≫ (mapFirst (G := Y) (s.app b)).toCatHom ≅ (mapFirst (G := Y) (s.app a)).toCatHom ≫ (applyToFirst Y Q).map u :=
  (First.compositeIso Y (P.map u) (s.app b)).symm ≪≫ (First.action Y).map₂Iso (s.naturality u) ≪≫ First.compositeIso Y (s.app a) (Q.map u)

theorem payloadSquare_app {a b : LocallyDiscrete D} (u : a ⟶ b) (z : Tensor (P.obj a) Y) :
    (payloadSquare Y s u).hom.toNatTrans.app z = (insertion (Q.obj b) Y z.as.mid).map
      (productMap (((s.naturality u).hom.as.app ⟨z.as.mid⟩).toNatTrans.app z.as.first) (𝟙 z.as.second)) := by
  change (First.compositeIso Y (P.map u) (s.app b)).inv.toNatTrans.app z ≫
    (First.mapCell (G := Y) (s.naturality u).hom.as).app z ≫ (First.compositeIso Y (s.app a) (Q.map u)).hom.toNatTrans.app z = _
  rw [First.composite_inv_app,First.composite_hom_app,Category.id_comp]
  exact Category.comp_id _

private theorem one {R : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete B ⥤ᵖ Cat.{vM,uM})} (a : LocallyDiscrete D) (z : Tensor (R.obj a) Y) :
    ((applyToFirst Y R).mapId a).hom.toNatTrans.app z = (insertion (R.obj a) Y z.as.mid).map
      (productMap (((R.mapId a).hom.as.app ⟨z.as.mid⟩).toNatTrans.app z.as.first) (𝟙 z.as.second)) := by
  change (First.mapCell (G := Y) (R.mapId a).hom.as).app z ≫ (First.identityIso Y (R.obj a)).hom.toNatTrans.app z = _
  rw [First.identity_hom_app]
  exact Category.comp_id _

private theorem two {R : LocallyDiscrete D ⥤ᵖ (LocallyDiscrete B ⥤ᵖ Cat.{vM,uM})} {a b c : LocallyDiscrete D} (u : a ⟶ b) (v : b ⟶ c) (z : Tensor (R.obj a) Y) :
    ((applyToFirst Y R).mapComp u v).hom.toNatTrans.app z = (insertion (R.obj c) Y z.as.mid).map
      (productMap (((R.mapComp u v).hom.as.app ⟨z.as.mid⟩).toNatTrans.app z.as.first) (𝟙 z.as.second)) := by
  change (First.mapCell (G := Y) (R.mapComp u v).hom.as).app z ≫ (First.compositeIso Y (R.map u) (R.map v)).hom.toNatTrans.app z = _
  rw [First.composite_hom_app]
  exact Category.comp_id _

private abbrev coord {U V : LocallyDiscrete B ⥤ᵖ Cat.{vM,uM}} {h k : U ⟶ V} (a : h ⟶ k) {i : B} (y : U.obj ⟨i⟩) :=
  (a.as.app ⟨i⟩).toNatTrans.app y

private abbrev insertAt (F : LocallyDiscrete B ⥤ᵖ Cat.{vM,uM}) {b : B} (y : Y.obj ⟨op b⟩) :=
  CategoryTheory.Prod.sectL (F.obj ⟨b⟩) y ⋙ insertion F Y b

/-- Apply the first-factor tensor action to a supplied strong comparison of curried modules. -/
def mapPayload : applyToFirst Y P ⟶ applyToFirst Y Q where
  app a := (mapFirst (G := Y) (s.app a)).toCatHom
  naturality := payloadSquare Y s
  naturality_naturality {a b f g} n := by
    obtain rfl := LocallyDiscrete.eq_of_hom n
    obtain rfl := Subsingleton.elim n (𝟙 f)
    rw [PrelaxFunctor.map₂_id,PrelaxFunctor.map₂_id]
    simp
  naturality_id a := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext z
    change (payloadSquare Y s (𝟙 a)).hom.toNatTrans.app z ≫ ((applyToFirst Y Q).mapId a).hom.toNatTrans.app _ =
      (mapFirst (G := Y) (s.app a)).map (((applyToFirst Y P).mapId a).hom.toNatTrans.app z) ≫ 𝟙 _ ≫ 𝟙 _
    rw [payloadSquare_app,one,one,First.on_native,Category.id_comp,Category.comp_id]
    let J := insertAt Y (Q.obj a) z.as.second
    let y := z.as.first
    let Sa := First.part (s.app a) z.as.mid
    have h := congrArg (fun t => (t.as.app ⟨z.as.mid⟩).toNatTrans.app y) (s.naturality_id a)
    change coord (s.naturality (𝟙 a)).hom y ≫ coord (Q.mapId a).hom (Sa.obj y) = Sa.map (coord (P.mapId a).hom y) ≫ 𝟙 _ ≫ 𝟙 _ at h
    simp only [Category.comp_id] at h
    exact (J.map_comp _ _).symm.trans (congrArg J.map h)
  naturality_comp {a b c} f g := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext z
    change (payloadSquare Y s (f ≫ g)).hom.toNatTrans.app z ≫ ((applyToFirst Y Q).mapComp f g).hom.toNatTrans.app _ =
      (mapFirst (G := Y) (s.app c)).map (((applyToFirst Y P).mapComp f g).hom.toNatTrans.app z) ≫ 𝟙 _ ≫
      (payloadSquare Y s g).hom.toNatTrans.app _ ≫ 𝟙 _ ≫ (mapFirst (G := Y) (Q.map g)).map ((payloadSquare Y s f).hom.toNatTrans.app z) ≫ 𝟙 _
    simp only [payloadSquare_app,two,Category.id_comp,Category.comp_id]
    erw [First.on_native (G := Y) (s.app c),First.on_native (G := Y) (Q.map g)]
    let J := insertAt Y (Q.obj c) z.as.second
    let y := z.as.first
    let Sa := First.part (s.app a) z.as.mid
    let Sc := First.part (s.app c) z.as.mid
    let Pf := First.part (P.map f) z.as.mid
    let Qg := First.part (Q.map g) z.as.mid
    have h := congrArg (fun t => (t.as.app ⟨z.as.mid⟩).toNatTrans.app y) (s.naturality_comp f g)
    change coord (s.naturality (f ≫ g)).hom y ≫ coord (Q.mapComp f g).hom (Sa.obj y) =
      Sc.map (coord (P.mapComp f g).hom y) ≫ 𝟙 _ ≫ coord (s.naturality g).hom (Pf.obj y) ≫ 𝟙 _ ≫
        Qg.map (coord (s.naturality f).hom y) ≫ 𝟙 _ at h
    simp only [Category.id_comp,Category.comp_id] at h
    have m := congrArg J.map h
    simp only [Functor.map_comp] at m
    exact m
@[simp] theorem mapPayload_app (a : LocallyDiscrete D) :
    (mapPayload Y s).app a = (mapFirst (G := Y) (s.app a)).toCatHom := rfl

end ContextualComposition.RelativeTensor.Iterated
