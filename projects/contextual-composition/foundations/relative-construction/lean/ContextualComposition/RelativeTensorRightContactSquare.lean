module
public import ContextualComposition.RelativeTensorExposedRightAbsorption
public import ContextualComposition.RelativeTensorMixedRightIdentity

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

abbrev rightAbsorptionPair (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩) :=
  (insertion (leftInner (row M a) M) (rightInner N (column N d)) i).obj
    ((rightNativeUnitPair.{v,u} M jM a i).obj p,(rightNativeUnitPair.{v,u} N jN i d).obj y)

abbrev rightAbsorptionSlide (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩) :
    rightAbsorptionPair.{v,u} M N jM jN p ((backward (column N d) f).obj y) ⟶
      rightAbsorptionPair.{v,u} M N jM jN ((forward (row M a) f).obj p) y :=
  adjustedBalance (F' := leftInner (row M a) M) (G' := rightInner N (column N d)) f
    (p := (rightNativeUnitPair.{v,u} M jM a i).obj p) (q := (rightNativeUnitPair.{v,u} N jN j d).obj y)
    (firstPairedSlide (row M a) M f p (mixedUnitOutputSecond M jM f).inv) (𝟙 _)

variable (s : middleComposite N M ⟶ middleComposite M N)

/-- The supplied crossing's strong input port on the original right-unit contact. -/
abbrev rightContactTransition (f : i ⟶ j) (y : (column N d).obj ⟨op j⟩) :
    (rightContactDomain.{v,u} M N jM s i d).obj ((backward (column N d) f).obj y) ⟶
      (backward (column (middleComposite M N) d) f).obj ((rightContactDomain.{v,u} M N jM s j d).obj y) :=
  (Second.port (s.app ⟨d⟩) f ((rightContactBefore.{v,u} M N jM j d).obj y)).hom

/-- Naturality of the right contact under a contravariant input change, tested in the two middle modules. -/
def RightContactSquare (f : i ⟶ j) (y : (column N d).obj ⟨op j⟩)
    (c : (rightContactDomain.{v,u} M N jM s i d).obj ((backward (column N d) f).obj y) ≅
      (rightContactCodomain.{v,u} M N jM i d).obj ((backward (column N d) f).obj y))
    (c' : (rightContactDomain.{v,u} M N jM s j d).obj y ≅ (rightContactCodomain.{v,u} M N jM j d).obj y) : Prop :=
  rightContactTransition.{v,u} M N jM s f y ≫ (backward (column (middleComposite M N) d) f).map c'.hom =
    c.hom ≫ rightPayloadSlide M (column N d) f (mixedUnitOutputSecond M jM f).inv y

abbrev rightFramedContact (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩)
    (c : (rightContactDomain.{v,u} M N jM s i d).obj y ≅ (rightContactCodomain.{v,u} M N jM i d).obj y) :=
  (frameRow (row M a) (middleComposite M N) (column N d) p d (nativeUnitValue jN (𝟙 d))).mapIso c

abbrev rightFramedCrossing (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩) :=
  crossedInnerBalance (row M a) (column N d) s f p ((rightContactBefore.{v,u} M N jM j d).obj y) (nativeUnitValue jN (𝟙 d))

/-- The lower contact equation gives the exposed comparison against the actual adjusted balance. -/
theorem rightFramedContact_square (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)
    (c : (rightContactDomain.{v,u} M N jM s i d).obj ((backward (column N d) f).obj y) ≅
      (rightContactCodomain.{v,u} M N jM i d).obj ((backward (column N d) f).obj y))
    (c' : (rightContactDomain.{v,u} M N jM s j d).obj y ≅ (rightContactCodomain.{v,u} M N jM j d).obj y)
    (contact : RightContactSquare.{v,u} M N jM s f y c c') :
    rightFramedCrossing.{v,u} M N jM jN s f p y ≫ (rightFramedContact.{v,u} M N jM jN s ((forward (row M a) f).obj p) y c').hom =
      (rightFramedContact.{v,u} M N jM jN s p ((backward (column N d) f).obj y) c).hom ≫
        (exposeMiddle (row M a) M N (column N d)).functor.map (rightAbsorptionSlide.{v,u} M N jM jN f p y) := by
  let y₀ := nativeUnitValue jN (𝟙 d)
  let K := Reverse.keep (row M a) (middleComposite M N) (column N d) y₀
  let port := rightContactTransition.{v,u} M N jM s f y
  let before := (rightContactDomain.{v,u} M N jM s j d).obj y
  let h := frameInner_contact (row M a) (middleComposite M N) (column N d) f p y₀ c.hom c'.hom port
    (rightPayloadSlide M (column N d) f (mixedUnitOutputSecond M jM f).inv y) contact
  let e := exposeMiddle_rightAdjustedBalance (row M a) M N (column N d) f p (mixedUnitOutputSecond M jM f).inv y y₀
  have factor := K.map_comp ((insertion (row M a) (column (middleComposite M N) d) i).map (productMap (𝟙 p) port))
    (balancing (row M a) (column (middleComposite M N) d) f p before).hom
  exact (congrArg (· ≫ (rightFramedContact.{v,u} M N jM jN s ((forward (row M a) f).obj p) y c').hom) factor).trans
    (h.trans (congrArg ((rightFramedContact.{v,u} M N jM jN s p ((backward (column N d) f).obj y) c).hom ≫ ·) e.symm))

end ContextualComposition.RelativeTensor.Iterated
