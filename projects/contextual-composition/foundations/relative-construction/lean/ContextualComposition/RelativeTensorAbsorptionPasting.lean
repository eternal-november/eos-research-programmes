module
public import ContextualComposition.RelativeTensorAbsorptionBalance
public import ContextualComposition.RelativeTensorFourNative

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

section
variable {T D E : Type*} [Category* T] [Category* D] [Category* E]
variable (e : D ≌ E) (q : D ⥤ T)

/-- Decode an exposed contact through the given adjoint equivalence and then contract its two factors. -/
def decodeAbsorption {z : T} {w : D} {p : E} (c : p ≅ e.functor.obj w) (l : q.obj w ≅ z) :
    q.obj (e.inverse.obj p) ≅ z :=
  q.mapIso (e.inverse.mapIso c ≪≫ e.unitIso.symm.app w) ≪≫ l

/-- A square for the exposed crossing and a square for contraction paste across the actual unit of the change of bracketing. -/
theorem decodeAbsorption_naturality {z z' : T} {w w' : D} {p p' : E}
    (f : z ⟶ z') (g : w ⟶ w') (h : p ⟶ p') (c : p ≅ e.functor.obj w) (c' : p' ≅ e.functor.obj w')
    (l : q.obj w ≅ z) (l' : q.obj w' ≅ z')
    (cross : h ≫ c'.hom = c.hom ≫ e.functor.map g)
    (contract : q.map g ≫ l'.hom = l.hom ≫ f) :
    q.map (e.inverse.map h) ≫ (decodeAbsorption e q c' l').hom =
      (decodeAbsorption e q c l).hom ≫ f := by
  have unit : e.inverse.map (e.functor.map g) ≫ e.unitIso.inv.app w' = e.unitIso.inv.app w ≫ g :=
    e.unitIso.inv.naturality g
  have step : e.inverse.map h ≫ e.inverse.map c'.hom ≫ e.unitIso.inv.app w' =
      (e.inverse.map c.hom ≫ e.unitIso.inv.app w) ≫ g := by
    rw [← Category.assoc, ← Functor.map_comp, cross, Functor.map_comp, Category.assoc, unit, Category.assoc]
  change q.map (e.inverse.map h) ≫ q.map (e.inverse.map c'.hom ≫ e.unitIso.inv.app w') ≫ l'.hom =
    (q.map (e.inverse.map c.hom ≫ e.unitIso.inv.app w) ≫ l.hom) ≫ f
  rw [← Category.assoc, ← Functor.map_comp, step, Functor.map_comp, Category.assoc, contract, Category.assoc]
end

section
universe v u vX uX vM uM vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (P : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})
variable {a i j : B} (x : X.obj ⟨a⟩)

/-- Insert a row morphism with the two outer payloads fixed in the exposed bracketing. -/
def frameRow (i : B) (y : Y.obj ⟨op i⟩) : (row P a).obj ⟨i⟩ ⥤ Left X P Y :=
  CategoryTheory.Prod.sectR x _ ⋙ insertion X (column P i) a ⋙
    CategoryTheory.Prod.sectL _ y ⋙ Reverse.insertL X P Y i

abbrev frameSlide (u : i ⟶ j) (p : (row P a).obj ⟨i⟩) (y : Y.obj ⟨op j⟩) :=
  (balancing (leftInner X P) Y u ((insertion X (column P i) a).obj (x,p)) y).hom

theorem frameSlide_natural (u : i ⟶ j) {p q : (row P a).obj ⟨i⟩} (g : p ⟶ q) (y : Y.obj ⟨op j⟩) :
    (frameRow X P Y x i ((backward Y u).obj y)).map g ≫ frameSlide X P Y x u q y =
      frameSlide X P Y x u p y ≫ (frameRow X P Y x j y).map ((forward (row P a) u).map g) := by
  let r := (insertion X (column P i) a).map (productMap (𝟙 x) g)
  have h := (restrict (𝟭 (Left X P Y))).natural u r (𝟙 y)
  change (Reverse.insertL X P Y i).map (productMap r ((backward Y u).map (𝟙 y))) ≫ _ =
    _ ≫ (Reverse.insertL X P Y j).map (productMap ((forward (leftInner X P) u).map r) (𝟙 y)) at h
  dsimp only [r] at h
  rw [Functor.map_id,left_native] at h
  exact h

/-- A contact compatible with output transport gives a square in the exposed quotient. -/
theorem frameSlide_contact (u : i ⟶ j) (y : Y.obj ⟨op j⟩)
    {p q : (row P a).obj ⟨i⟩} {r s : (row P a).obj ⟨j⟩} (c : p ⟶ q) (c' : r ⟶ s)
    (g : (forward (row P a) u).obj p ⟶ r) (h : (forward (row P a) u).obj q ⟶ s)
    (compat : g ≫ c' = (forward (row P a) u).map c ≫ h) :
    (frameSlide X P Y x u p y ≫ (frameRow X P Y x j y).map g) ≫ (frameRow X P Y x j y).map c' =
      (frameRow X P Y x i ((backward Y u).obj y)).map c ≫ frameSlide X P Y x u q y ≫ (frameRow X P Y x j y).map h := by
  rw [Category.assoc, ← Functor.map_comp, compat, Functor.map_comp, ← Category.assoc,
    ← frameSlide_natural, Category.assoc]
end

end ContextualComposition.RelativeTensor.Iterated
