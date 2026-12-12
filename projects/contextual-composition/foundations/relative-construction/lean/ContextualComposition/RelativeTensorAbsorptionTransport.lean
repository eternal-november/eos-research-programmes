module
public import ContextualComposition.RelativeTensorLeftContractionSquare
public import ContextualComposition.RelativeTensorMixedOperations
public import ContextualComposition.RelativeTensorOuterRowArrow

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

section Transport
variable {C D E T : Type*} [Category* C] [Category* D] [Category* E] [Category* T]

/-- Transport an inserted product isomorphism when only the first component changes presentation. -/
theorem insertedAbsorption_transport (I : C × D ⥤ T) {x x' z : C} {y w : D}
    (e : x = x') (g : I.obj (x,y) = I.obj (x',y)) (l : x' ≅ z) (r : y ≅ w) :
    eqToIso g ≪≫ I.mapIso (l.prod r) = I.mapIso ((eqToIso e ≪≫ l).prod r) := by
  subst x'
  simp

/-- Reconcile the contact, the unit of the rebracketing equivalence and the one-sided absorptions at a vertex. -/
theorem decodeAbsorption_transport (e : D ≌ E) (Q : D ⥤ T) {z z' w : T} {p p' : E} {d : D}
    (before : z = Q.obj (e.inverse.obj p)) (contact : p ≅ p') (decode : e.functor.obj d = p')
    (contract : Q.obj d = w) (absorb : w ≅ z') (l : Q.obj d ≅ z') (hl : eqToIso contract ≪≫ absorb = l) :
    eqToIso before ≪≫ Q.mapIso (e.inverse.mapIso contact) ≪≫
      Q.mapIso (e.inverse.mapIso (eqToIso decode).symm ≪≫ e.unitIso.symm.app d) ≪≫
      eqToIso contract ≪≫ absorb ≪≫ eqToIso (rfl : z' = z') =
    eqToIso before ≪≫ decodeAbsorption e Q (contact ≪≫ (eqToIso decode).symm) l := by
  subst l
  apply Iso.ext
  simp [decodeAbsorption]

/-- An equality of arrows carrying both endpoints gives the transported naturality equation. -/
theorem absorption_transport_square {a b a' b' : T} (f : a ⟶ b) (g : a' ⟶ b') (p : a = a') (q : b = b')
    (h : OuterRow.pack f = OuterRow.pack g) :
    f ≫ (eqToIso q).hom = (eqToIso p).hom ≫ g := by
  subst a'; subst b'
  rw [OuterRow.pack_injective h]
  simp

theorem absorption_square_of_transport {a b a' b' c d : T} (f : a ⟶ b) (g : a' ⟶ b') (h : c ⟶ d)
    (p : a = a') (q : b = b') (l : a' ≅ c) (r : b' ≅ d)
    (hf : OuterRow.pack f = OuterRow.pack g) (square : g ≫ r.hom = l.hom ≫ h) :
    f ≫ (eqToIso q ≪≫ r).hom = (eqToIso p ≪≫ l).hom ≫ h := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, absorption_transport_square f g p q hf, Category.assoc, square, Category.assoc]
end Transport

section First
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (m : middleComposite M M ⟶ M)

private theorem transportedComponent {A : Type*} [Category* A] {P P' Q : LocallyDiscrete A ⥤ᵖ Cat}
    (e : P = P') (f : P ⟶ Q) (j : LocallyDiscrete A) :
    HEq ((Eq.mp (congrArg (fun F => F ⟶ Q) e) f).app j) (f.app j) := by subst P'; rfl

/-- Restricting the genuine multiplication to its transported row leaves its native component functor unchanged. -/
theorem rowMultiplication_at (a k : B) :
    (rowMultiplication.{max u v,u,max u v,max u v} M m a).app ⟨k⟩ = (m.app ⟨k⟩).app ⟨op a⟩ :=
  eq_of_heq (transportedComponent (middleRow M M a) (rowMap m a) ⟨k⟩)

theorem firstUnitPair_value {a k : B} (p : (row M a).obj ⟨k⟩) :
    (First.part (rowMultiplication.{max u v,u,max u v,max u v} M m a) k).obj (firstUnitPair.{v,u} M jM p) =
    ((m.app ⟨k⟩).app ⟨op a⟩).toFunctor.obj (firstUnitPair.{v,u} M jM p) :=
  congrArg (fun h => h.toFunctor.obj (firstUnitPair.{v,u} M jM p)) (rowMultiplication_at.{v,u} M m a k)
end First
end ContextualComposition.RelativeTensor.Iterated
