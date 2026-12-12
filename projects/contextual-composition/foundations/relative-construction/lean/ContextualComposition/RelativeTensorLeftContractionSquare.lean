module
public import ContextualComposition.RelativeTensorLeftContactSquare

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

abbrev firstUnitPair (p : (row M a).obj ⟨i⟩) :=
  (insertion (row M a) (column M i) a).obj (nativeUnitValue jM (𝟙 a),p)

abbrev secondUnitPair (y : (column N d).obj ⟨op i⟩) :=
  (insertM N (column N d) i i).obj (nativeUnitValue jN (𝟙 i),y)

/-- Output naturality of the left absorption for the first multiplication. -/
def FirstAbsorptionSquare (f : i ⟶ j) (p : (row M a).obj ⟨i⟩)
    (l : (First.part P i).obj (firstUnitPair.{v,u} M jM p) ≅ p)
    (k : (First.part P j).obj (firstUnitPair.{v,u} M jM ((forward (row M a) f).obj p)) ≅ (forward (row M a) f).obj p) : Prop :=
  (First.port P f (firstUnitPair.{v,u} M jM p)).hom ≫ k.hom = (forward (row M a) f).map l.hom

/-- Input naturality of the second left absorption, with its unit reindexed through the actual balance. -/
def SecondAbsorptionSquare (f : i ⟶ j) (y : (column N d).obj ⟨op j⟩)
    (m : (Second.part Q i).obj (secondUnitPair.{v,u} N jN ((backward (column N d) f).obj y)) ≅ (backward (column N d) f).obj y)
    (n : (Second.part Q j).obj (secondUnitPair.{v,u} N jN y) ≅ y) : Prop :=
  (Second.part Q i).map (rightPayloadSlide N (column N d) f (mixedUnitOutputSecond N jN f).inv y) ≫
    (Second.port Q f (secondUnitPair.{v,u} N jN y)).hom ≫ (backward (column N d) f).map n.hom = m.hom

variable (s : middleComposite N M ⟶ middleComposite M N)

/-- The crossing contact followed by decoding the original opposed pairs and applying both native absorptions. -/
noncomputable def absorbedVertex (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op i⟩)
    (c : beforeContact.{v,u} M N jN s p ≅ afterContact.{v,u} M N jN p)
    (l : (First.part P i).obj (firstUnitPair.{v,u} M jM p) ≅ p)
    (r : (Second.part Q i).obj (secondUnitPair.{v,u} N jN y) ≅ y) :=
  decodeAbsorption (exposeMiddle (row M a) M N (column N d)) (mapBoth P Q)
    (w := absorptionPair.{v,u} M N jM jN p y) (framedContact.{v,u} M N jM jN s p y c)
    ((insertion (row M a) (column N d) i).mapIso (l.prod r))

/-- The crossing contact and the two one-sided naturality squares imply the mixed square after the inverse change of bracketing and both contractions. -/
theorem absorbedVertex_square (f : i ⟶ j) (p : (row M a).obj ⟨i⟩) (y : (column N d).obj ⟨op j⟩)
    (c : beforeContact.{v,u} M N jN s p ≅ afterContact.{v,u} M N jN p)
    (c' : beforeContact.{v,u} M N jN s ((forward (row M a) f).obj p) ≅ afterContact.{v,u} M N jN ((forward (row M a) f).obj p))
    (l : (First.part P i).obj (firstUnitPair.{v,u} M jM p) ≅ p)
    (k : (First.part P j).obj (firstUnitPair.{v,u} M jM ((forward (row M a) f).obj p)) ≅ (forward (row M a) f).obj p)
    (m : (Second.part Q i).obj (secondUnitPair.{v,u} N jN ((backward (column N d) f).obj y)) ≅ (backward (column N d) f).obj y)
    (n : (Second.part Q j).obj (secondUnitPair.{v,u} N jN y) ≅ y)
    (contact : ContactSquare.{v,u} M N jN s f p c c')
    (left : FirstAbsorptionSquare.{v,u} M jM P f p l k)
    (right : SecondAbsorptionSquare.{v,u} N jN Q f y m n) :
    ((exposeMiddle (row M a) M N (column N d)).inverse ⋙ mapBoth P Q).map (framedCrossing.{v,u} M N jM jN s f p y) ≫
        (absorbedVertex.{v,u} M N jM jN P Q s ((forward (row M a) f).obj p) y c' k n).hom =
      (absorbedVertex.{v,u} M N jM jN P Q s p ((backward (column N d) f).obj y) c l m).hom ≫
        (balancing (row M a) (column N d) f p y).hom := by
  have left' : (First.port P f (firstUnitPair.{v,u} M jM p)).hom ≫
      (First.part P j).map (𝟙 ((forward (leftInner (row M a) M) f).obj (firstUnitPair.{v,u} M jM p))) ≫
      k.hom = (forward (row M a) f).map l.hom := by
    erw [Functor.map_id,Category.id_comp]
    exact left
  have contract := contraction_balance P Q f (p := firstUnitPair.{v,u} M jM p) (q := secondUnitPair.{v,u} N jN y)
    (𝟙 _) (rightPayloadSlide N (column N d) f (mixedUnitOutputSecond N jN f).inv y)
    l.hom k.hom m.hom n.hom left' right
  exact decodeAbsorption_naturality (exposeMiddle (row M a) M N (column N d)) (mapBoth P Q)
    (balancing (row M a) (column N d) f p y).hom (absorptionSlide.{v,u} M N jM jN f p y)
    (framedCrossing.{v,u} M N jM jN s f p y)
    (framedContact.{v,u} M N jM jN s p ((backward (column N d) f).obj y) c)
    (framedContact.{v,u} M N jM jN s ((forward (row M a) f).obj p) y c')
    ((insertion (row M a) (column N d) i).mapIso (l.prod m))
    ((insertion (row M a) (column N d) j).mapIso (k.prod n))
    (framedContact_square.{v,u} M N jM jN s f p y c c' contact) contract

end ContextualComposition.RelativeTensor.Iterated
