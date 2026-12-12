module
public import ContextualComposition.RelativeTensorRightContactSquare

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
variable (P : leftInner (row M a) M ⟶ row M a) (Q : rightInner N (column N d) ⟶ column N d)

/-- Output naturality for absorption of the moving right unit by the first multiplication. -/
def RightFirstAbsorptionSquare (f : i ⟶ j) (p : (row M a).obj ⟨i⟩)
    (l : (First.part P i).obj ((rightNativeUnitPair.{v,u} M jM a i).obj p) ≅ p)
    (k : (First.part P j).obj ((rightNativeUnitPair.{v,u} M jM a j).obj ((forward (row M a) f).obj p)) ≅ (forward (row M a) f).obj p) : Prop :=
  (First.port P f ((rightNativeUnitPair.{v,u} M jM a i).obj p)).hom ≫
    (First.part P j).map (firstPairedSlide (row M a) M f p (mixedUnitOutputSecond M jM f).inv) ≫ k.hom =
      (forward (row M a) f).map l.hom

/-- Input naturality for absorption by the second multiplication, whose right endpoint unit stays fixed. -/
def RightSecondAbsorptionSquare (f : i ⟶ j) (y : (column N d).obj ⟨op j⟩)
    (m : (Second.part Q i).obj ((rightNativeUnitPair.{v,u} N jN i d).obj ((backward (column N d) f).obj y)) ≅ (backward (column N d) f).obj y)
    (n : (Second.part Q j).obj ((rightNativeUnitPair.{v,u} N jN j d).obj y) ≅ y) : Prop :=
  (Second.port Q f ((rightNativeUnitPair.{v,u} N jN j d).obj y)).hom ≫ (backward (column N d) f).map n.hom = m.hom

variable (s : middleComposite N M ⟶ middleComposite M N)

/-- Right-unit comparison obtained by mapping the contact through inverse rebracketing and then applying the two one-sided absorptions. -/
noncomputable def rightAbsorbedVertex (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩)
    (c : (rightContactDomain.{v,u} M N jM s i d).obj y ≅ (rightContactCodomain.{v,u} M N jM i d).obj y)
    (l : (First.part P i).obj ((rightNativeUnitPair.{v,u} M jM a i).obj p) ≅ p)
    (r : (Second.part Q i).obj ((rightNativeUnitPair.{v,u} N jN i d).obj y) ≅ y) :=
  decodeAbsorption (exposeMiddle (row M a) M N (column N d)) (mapBoth P Q)
    (w := rightAbsorptionPair.{v,u} M N jM jN p y) (rightFramedContact.{v,u} M N jM jN s p y c)
    ((insertion (row M a) (column N d) i).mapIso (l.prod r))

/-- At an arbitrary middle transition, the actual exposed crossing admits the decoded right-unit square if its right contact and two one-sided absorptions satisfy their respective lower naturality equations. -/
theorem rightAbsorbedVertex_square (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)
    (c : (rightContactDomain.{v,u} M N jM s i d).obj ((backward (column N d) f).obj y) ≅
      (rightContactCodomain.{v,u} M N jM i d).obj ((backward (column N d) f).obj y))
    (c' : (rightContactDomain.{v,u} M N jM s j d).obj y ≅ (rightContactCodomain.{v,u} M N jM j d).obj y)
    (l : (First.part P i).obj ((rightNativeUnitPair.{v,u} M jM a i).obj p) ≅ p)
    (k : (First.part P j).obj ((rightNativeUnitPair.{v,u} M jM a j).obj ((forward (row M a) f).obj p)) ≅ (forward (row M a) f).obj p)
    (m : (Second.part Q i).obj ((rightNativeUnitPair.{v,u} N jN i d).obj ((backward (column N d) f).obj y)) ≅ (backward (column N d) f).obj y)
    (n : (Second.part Q j).obj ((rightNativeUnitPair.{v,u} N jN j d).obj y) ≅ y)
    (contact : RightContactSquare.{v,u} M N jM s f y c c')
    (first : RightFirstAbsorptionSquare.{v,u} M jM P f p l k)
    (second : RightSecondAbsorptionSquare.{v,u} N jN Q f y m n) :
    ((exposeMiddle (row M a) M N (column N d)).inverse ⋙ mapBoth P Q).map (rightFramedCrossing.{v,u} M N jM jN s f p y) ≫
        (rightAbsorbedVertex.{v,u} M N jM jN P Q s ((forward (row M a) f).obj p) y c' k n).hom =
      (rightAbsorbedVertex.{v,u} M N jM jN P Q s p ((backward (column N d) f).obj y) c l m).hom ≫ (balancing (row M a) (column N d) f p y).hom := by
  let z := (rightNativeUnitPair.{v,u} N jN j d).obj y
  have second' : (Second.part Q i).map (𝟙 ((backward (rightInner N (column N d)) f).obj z)) ≫
      (Second.port Q f z).hom ≫ (backward (column N d) f).map n.hom = m.hom := by
    erw [Functor.map_id,Category.id_comp]
    exact second
  have contract := contraction_balance P Q f (p := (rightNativeUnitPair.{v,u} M jM a i).obj p) (q := z)
    (firstPairedSlide (row M a) M f p (mixedUnitOutputSecond M jM f).inv) (𝟙 _) l.hom k.hom m.hom n.hom first second'
  exact decodeAbsorption_naturality (exposeMiddle (row M a) M N (column N d)) (mapBoth P Q)
    (balancing (row M a) (column N d) f p y).hom (rightAbsorptionSlide.{v,u} M N jM jN f p y)
    (rightFramedCrossing.{v,u} M N jM jN s f p y)
    (rightFramedContact.{v,u} M N jM jN s p ((backward (column N d) f).obj y) c)
    (rightFramedContact.{v,u} M N jM jN s ((forward (row M a) f).obj p) y c')
    ((insertion (row M a) (column N d) i).mapIso (l.prod m)) ((insertion (row M a) (column N d) j).mapIso (k.prod n))
    (rightFramedContact_square.{v,u} M N jM jN s f p y c c' contact) contract

end ContextualComposition.RelativeTensor.Iterated
