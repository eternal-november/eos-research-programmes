module
public import ContextualComposition.RelativeTensorAbsorptionPasting
public import ContextualComposition.RelativeTensorMixedEndpointCompatibility
import all ContextualComposition.RelativeTensorMixedEndpointCompatibility

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 140000

section
universe v u vM uM vN uN vX uX vY uY
variable {B : Type u} [Category.{v} B]
variable {X X' : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX}} (t : X ⟶ X')
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vN,uN}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})

private theorem reverseTransport {A C A' C' : Type*} [Category* A] [Category* C] [Category* A'] [Category* C']
    (e : A ≌ C) (e' : A' ≌ C') (u : A ⥤ A') (v : C ⥤ C')
    (p : u ⋙ e'.functor = e.functor ⋙ v) (r : e.inverse ⋙ e.functor = 𝟭 C) (r' : e'.inverse ⋙ e'.functor = 𝟭 C')
    (cr : e.counitIso = eqToIso r) (cr' : e'.counitIso = eqToIso r')
    (x : C) (q : e'.inverse.obj (v.obj x) = u.obj (e.inverse.obj x)) :
    (reverseInputSquare e e' (eqToIso p)).hom.app x = eqToHom q := by
  apply e'.functor.map_injective
  apply (cancel_mono ((eqToIso p).hom.app (e.inverse.obj x) ≫ v.map (e.counitIso.hom.app x))).mp
  rw [reverseInputSquare_counit, cr, cr']
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]

private theorem reverseFirst_app (z : Right X M Y) :
    (reverseInputSquare (associator X M Y) (associator X' M Y) (eqToIso (first_naturality t M Y))).hom.app z = 𝟙 _ :=
  reverseTransport (associator X M Y) (associator X' M Y) (mapFirst (G := Y) (firstMap t M)) (mapFirst (G := rightInner M Y) t)
    (first_naturality t M Y) (roundtrip_right X M Y) (roundtrip_right X' M Y) rfl rfl z rfl

private theorem pasteTransport {A C D A' C' D' : Type*} [Category* A] [Category* C] [Category* D] [Category* A'] [Category* C'] [Category* D']
    {u : A ⥤ A'} {v : C ⥤ C'} {w : D ⥤ D'} {f : A ⥤ C} {f' : A' ⥤ C'} {g : C ⥤ D} {g' : C' ⥤ D'}
    {h : u ⋙ f' ≅ f ⋙ v} {k : v ⋙ g' ≅ g ⋙ w} (hh : ∃ p : _, h = eqToIso p) (hk : ∃ q : _, k = eqToIso q) :
    ∃ r : _, pasteInputSquare h k = eqToIso r := by
  obtain ⟨p,rfl⟩ := hh
  obtain ⟨q,rfl⟩ := hk
  refine ⟨(congrArg (· ⋙ g') p).trans (congrArg (f ⋙ ·) q), ?_⟩
  apply Iso.ext
  apply NatTrans.ext
  funext x
  change g'.map ((eqToHom p).app x) ≫ (eqToHom q).app (f.obj x) = (eqToHom ((congrArg (· ⋙ g') p).trans (congrArg (f ⋙ ·) q))).app x
  rw [eqToHom_app, eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans]

private theorem reverseFirst_transport :
    ∃ q : _, reverseInputSquare (associator X M Y) (associator X' M Y) (eqToIso (first_naturality t M Y)) = eqToIso q :=
  isoIsTransport _ (fun _ => rfl) (reverseFirst_app t M Y)

private theorem exposeInput_transport : ∃ q : _, exposeMiddleInput t M N Y = eqToIso q :=
  pasteTransport (reverseFirst_transport (firstMap t M) N Y) (firstPentagonInput_transport t M N Y)

/-- First-factor change commutes with exposing the middle pair by a componentwise identity, including the actual mate across the associator. -/
theorem exposeMiddleInput_app (z : opposedPairs X M N Y) :
    (exposeMiddleInput t M N Y).hom.app z = 𝟙 _ := by
  obtain ⟨p,h⟩ := exposeInput_transport t M N Y
  rw [h, eqToIso.hom, eqToHom_app]
  rfl

/-- The input action changes the outer payload and leaves the entire framed arrow intact. -/
theorem frameRow_first {a i : B} (x : X.obj ⟨a⟩) (y : Y.obj ⟨op i⟩) {p q : (row M a).obj ⟨i⟩} (h : p ⟶ q) :
    (mapFirst (G := Y) (firstMap t M)).map ((frameRow X M Y x i y).map h) =
      (frameRow X' M Y ((First.part t a).obj x) i y).map h := by
  change (mapFirst (G := Y) (firstMap t M)).map
    ((Reverse.insertL X M Y i).map (productMap ((insertion X (column M i) a).map (productMap (𝟙 x) h)) (𝟙 y))) = _
  rw [First.on_native]
  exact congrArg (fun k => (Reverse.insertL X' M Y i).map (productMap k (𝟙 y)))
    ((First.on_native t (𝟙 x) h).trans (by rw [Functor.map_id]; rfl))
end

end ContextualComposition.RelativeTensor.Iterated
