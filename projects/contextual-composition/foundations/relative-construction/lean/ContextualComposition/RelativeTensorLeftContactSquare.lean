module
public import ContextualComposition.RelativeTensorExposedAbsorption
public import ContextualComposition.RelativeTensorMixedUnitOutput

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u
variable {B : Type u} [Category.{max u v} B]
variable (M N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v}))
variable (jM : unitModule B ⟶ M) (jN : unitModule B ⟶ N)
variable {a d i j : B}

/-- The vertex above a native pair before the two one-sided contractions. -/
abbrev absorptionPair (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩) :=
  (insertion (leftInner (row M a) M) (rightInner N (column N d)) i).obj
    ((insertion (row M a) (column M i) a).obj (nativeUnitValue jM (𝟙 a),p),
      (insertM N (column N d) i i).obj (nativeUnitValue jN (𝟙 i),y))

/-- The second unit moves across the balance by its two original endpoint cells. -/
abbrev absorptionSlide (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩) :
    absorptionPair.{v,u} M N jM jN p ((backward (column N d) f).obj y) ⟶
      absorptionPair.{v,u} M N jM jN ((forward (row M a) f).obj p) y :=
  adjustedBalance (F' := leftInner (row M a) M) (G' := rightInner N (column N d)) f
    (p := (insertion (row M a) (column M i) a).obj (nativeUnitValue jM (𝟙 a),p))
    (q := (insertM N (column N d) j j).obj (nativeUnitValue jN (𝟙 j),y))
    (𝟙 _) (rightPayloadSlide N (column N d) f (mixedUnitOutputSecond N jN f).inv y)

variable (s : middleComposite N M ⟶ middleComposite M N)
abbrev beforeContact (p : (row M a).obj ⟨i⟩) :=
  ((s.app ⟨i⟩).app ⟨op a⟩).toFunctor.obj
    ((insertM N (column M i) a a).obj (nativeUnitValue jN (𝟙 a),p))
abbrev afterContact (p : (row M a).obj ⟨i⟩) :=
  (insertM M (column N i) a i).obj (p,nativeUnitValue jN (𝟙 i))

/-- The crossing's inverse output comparison evaluated on the original unit and the first payload. -/
abbrev contactTransition (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) :
    (forward (row (middleComposite M N) a) f).obj (beforeContact.{v,u} M N jN s p) ⟶
      beforeContact.{v,u} M N jN s ((forward (row M a) f).obj p) :=
  ((s.naturality f.toLoc).inv.as.app ⟨op a⟩).toNatTrans.app
    ((insertM N (column M i) a a).obj (nativeUnitValue jN (𝟙 a),p))

/-- The crossing contact commutes with a change of its output before either outer payload is inserted. -/
def ContactSquare (f : i ⟶ j) (p : (row M a).obj ⟨i⟩)
    (c : beforeContact.{v,u} M N jN s p ≅ afterContact.{v,u} M N jN p)
    (c' : beforeContact.{v,u} M N jN s ((forward (row M a) f).obj p) ≅
      afterContact.{v,u} M N jN ((forward (row M a) f).obj p)) : Prop :=
  contactTransition.{v,u} M N jN s f p ≫ c'.hom =
    (forward (row (middleComposite M N) a) f).map c.hom ≫
      middlePayloadSlide M N f p (mixedUnitOutputSecond N jN f).inv

abbrev framedContact (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩)
    (c : beforeContact.{v,u} M N jN s p ≅ afterContact.{v,u} M N jN p) :=
  (frameRow (row M a) (middleComposite M N) (column N d) (nativeUnitValue jM (𝟙 a)) i y).mapIso c

abbrev framedCrossing (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩) :=
  frameSlide (row M a) (middleComposite M N) (column N d) (nativeUnitValue jM (𝟙 a)) f
    (beforeContact.{v,u} M N jN s p) y ≫
  (frameRow (row M a) (middleComposite M N) (column N d) (nativeUnitValue jM (𝟙 a)) j y).map
    (contactTransition.{v,u} M N jN s f p)

/-- The contact law in the two middle modules gives the exposed fourfold comparison with the adjusted balance. -/
theorem framedContact_square (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)
    (c : beforeContact.{v,u} M N jN s p ≅ afterContact.{v,u} M N jN p)
    (c' : beforeContact.{v,u} M N jN s ((forward (row M a) f).obj p) ≅
      afterContact.{v,u} M N jN ((forward (row M a) f).obj p))
    (contact : ContactSquare.{v,u} M N jN s f p c c') :
    framedCrossing.{v,u} M N jM jN s f p y ≫ (framedContact.{v,u} M N jM jN s ((forward (row M a) f).obj p) y c').hom =
      (framedContact.{v,u} M N jM jN s p ((backward (column N d) f).obj y) c).hom ≫
        (exposeMiddle (row M a) M N (column N d)).functor.map (absorptionSlide.{v,u} M N jM jN f p y) := by
  have h := frameSlide_contact (row M a) (middleComposite M N) (column N d) (nativeUnitValue jM (𝟙 a))
    f y c.hom c'.hom (contactTransition.{v,u} M N jN s f p)
    (middlePayloadSlide M N f p (mixedUnitOutputSecond N jN f).inv) contact
  have k := exposeMiddle_adjustedBalance (row M a) M N (column N d) f (nativeUnitValue jM (𝟙 a)) p
    (mixedUnitOutputSecond N jN f).inv y
  exact h.trans (congrArg (fun z => (framedContact.{v,u} M N jM jN s p ((backward (column N d) f).obj y) c).hom ≫ z) k.symm)

end ContextualComposition.RelativeTensor.Iterated
