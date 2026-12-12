module
public import ContextualComposition.RelativeTensorLeftModification

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

section
variable {D D' E E' T T' : Type*} [Category* D] [Category* D'] [Category* E] [Category* E'] [Category* T] [Category* T']
variable (e : D ≌ E) (e' : D' ≌ E') {u : D ⥤ D'} {v : E ⥤ E'} {t : T ⥤ T'}
variable (σ : u ⋙ e'.functor ≅ e.functor ⋙ v)

private theorem mapDecoded {p : E} {w : D} (c : p ≅ e.functor.obj w) :
    e.functor.map (e.inverse.map c.hom ≫ e.unitIso.inv.app w) =
      e.counitIso.hom.app p ≫ c.hom := by
  rw [Functor.map_comp, ← e.counit_app_functor]
  exact e.counitIso.hom.naturality c.hom

/-- Compatibility of the inverse-equivalence mate with decoding a contact. -/
theorem reverseInputSquare_decode {p : E} {w : D}
    (c : p ≅ e.functor.obj w) (c' : v.obj p ≅ e'.functor.obj (u.obj w))
    (h : c'.hom ≫ σ.hom.app w = v.map c.hom) :
    e'.inverse.map c'.hom ≫ e'.unitIso.inv.app (u.obj w) =
      (reverseInputSquare e e' σ).hom.app p ≫ u.map (e.inverse.map c.hom ≫ e.unitIso.inv.app w) := by
  apply e'.functor.map_injective
  apply (cancel_mono (σ.hom.app w)).mp
  have hn : e'.functor.map (u.map (e.inverse.map c.hom ≫ e.unitIso.inv.app w)) ≫ σ.hom.app w =
      σ.hom.app (e.inverse.obj p) ≫ v.map (e.functor.map (e.inverse.map c.hom ≫ e.unitIso.inv.app w)) :=
    σ.hom.naturality _
  rw [mapDecoded, Category.assoc, h, Functor.map_comp, Category.assoc, hn,
    mapDecoded, v.map_comp, ← Category.assoc (σ.hom.app _), ← Category.assoc, reverseInputSquare_counit]

/-- Pasting the decoding and contraction squares for a change of the final endpoint. -/
theorem decodeAbsorption_output {q : D ⥤ T} {q' : D' ⥤ T'}
    (τ : u ⋙ q' ≅ q ⋙ t) {p : E} {w : D} {z : T}
    (c : p ≅ e.functor.obj w) (c' : v.obj p ≅ e'.functor.obj (u.obj w))
    (l : q.obj w ≅ z) (l' : q'.obj (u.obj w) ≅ t.obj z)
    (contact : c'.hom ≫ σ.hom.app w = v.map c.hom)
    (contract : l'.hom = τ.hom.app w ≫ t.map l.hom) :
    (decodeAbsorption e' q' c' l').hom =
      (pasteInputSquare (reverseInputSquare e e' σ) τ).hom.app p ≫ t.map (decodeAbsorption e q c l).hom := by
  let r := e.inverse.map c.hom ≫ e.unitIso.inv.app w
  have hn : q'.map (u.map r) ≫ τ.hom.app w = τ.hom.app (e.inverse.obj p) ≫ t.map (q.map r) := τ.hom.naturality r
  change q'.map (e'.inverse.map c'.hom ≫ e'.unitIso.inv.app (u.obj w)) ≫ l'.hom =
    (q'.map ((reverseInputSquare e e' σ).hom.app p) ≫ τ.hom.app (e.inverse.obj p)) ≫ t.map (q.map r ≫ l.hom)
  rw [reverseInputSquare_decode e e' σ c c' contact, contract, q'.map_comp, Category.assoc,
    ← Category.assoc (q'.map (u.map r)), hn, t.map_comp, Category.assoc, Category.assoc]
end

end ContextualComposition.RelativeTensor.Iterated
