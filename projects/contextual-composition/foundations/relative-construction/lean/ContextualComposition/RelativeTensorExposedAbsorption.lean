module
public import ContextualComposition.RelativeTensorAbsorptionPasting
public import ContextualComposition.RelativeTensorExposedPairNative
public import ContextualComposition.RelativeTensorExposedPairBalance
public import ContextualComposition.RelativeTensorMixedLeftBalanceExposure

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe v u vX uX vM uM vN uN vY uY
variable {B : Type u} [Category.{v} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vN,uN}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})
variable {a i j : B} (u : i ⟶ j) (x : X.obj ⟨a⟩) (p : (row M a).obj ⟨i⟩)
variable {q : (row N i).obj ⟨i⟩} {r : (row N j).obj ⟨j⟩}
variable (t : (forward (row N i) u).obj q ⟶ (backward (column N j) u).obj r) (y : Y.obj ⟨op j⟩)

/-- Move the right payload past the junction, then adjust the middle label at its new endpoint. -/
abbrev rightPayloadSlide :=
  (balancing (row N i) Y u q y).hom ≫
    (insertM N Y i j).map (productMap t (𝟙 y))

/-- The same middle label adjustment in the exposed pair precedes its balance. -/
abbrev middlePayloadSlide :=
  (insertM M (column N j) a i).map (productMap (𝟙 p) t) ≫
    (balancing (row M a) (column N j) u p r).hom

private theorem pairNative_fixed :
    (exposeMiddle X M N Y).functor.map
      ((insertR (leftInner X M) N Y i).map (productMap
        (𝟙 ((insertion X (column M i) a).obj (x,p)))
        ((insertM N Y i j).map (productMap t (𝟙 y))))) =
      (frameRow X (middleComposite M N) Y x j y).map
        ((insertM M (column N j) a i).map (productMap (𝟙 p) t)) := by
  have h := exposeMiddle_pairNative X M N Y (𝟙 x) (𝟙 p) t (𝟙 y)
  have hId : productMap (𝟙 x) (𝟙 p) = 𝟙 (x,p) := rfl
  rw [hId,Functor.map_id] at h
  exact h

private theorem splitRight {A C D : Type*} [Category* A] [Category* C] [Category* D]
    (I : A × C ⥤ D) (z : A) {x y w : C} (f : x ⟶ y) (g : y ⟶ w) :
    I.map (productMap (𝟙 z) (f ≫ g)) = I.map (productMap (𝟙 z) f) ≫ I.map (productMap (𝟙 z) g) := by
  rw [← Functor.map_comp]
  exact congrArg I.map (Prod.ext (Category.id_comp _).symm rfl)

private theorem exposeThree {A C D R S : Type*} [Category* A] [Category* C] [Category* D] [Category* R] [Category* S]
    (I : A × C ⥤ D) (E : D ⥤ R) (J : S ⥤ R) (a : A) {b b' b'' : C}
    (f : b ⟶ b') (g : b' ⟶ b'') {z : D} (h : I.obj (a,b'') ⟶ z)
    {s t w : S} (k : E.obj (I.obj (a,b)) ⟶ J.obj s) (l : s ⟶ t) (m : t ⟶ w)
    (p : E.obj (I.obj (a,b')) = J.obj s) (p' : E.obj (I.obj (a,b'')) = J.obj t) (p'' : E.obj z = J.obj w)
    (hf : HEq (E.map (I.map (productMap (𝟙 a) f))) k)
    (hg : HEq (E.map (I.map (productMap (𝟙 a) g))) (J.map l))
    (hh : HEq (E.map h) (J.map m)) :
    HEq (E.map (I.map (productMap (𝟙 a) (f ≫ g)) ≫ h)) (k ≫ J.map (l ≫ m)) := by
  rw [splitRight, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
  have comp {a b c a' b' c' : R} {x : a ⟶ b} {y : b ⟶ c} {x' : a' ⟶ b'} {y' : b' ⟶ c'}
      (ha : a = a') (hb : b = b') (hc : c = c') (hx : HEq x x') (hy : HEq y y') : HEq (x ≫ y) (x' ≫ y') := by
    subst a'; subst b'; subst c'
    cases eq_of_heq hx; cases eq_of_heq hy
    rfl
  exact comp rfl p p'' hf (comp p p' p'' hg hh)

/-- Exposing two opposed pairs moves the adjusted right-hand slide to the outer balance followed by the middle slide. -/
theorem exposeMiddle_adjustedBalance :
    (exposeMiddle X M N Y).functor.map
      (adjustedBalance (F' := leftInner X M) (G' := rightInner N Y) u
        (p := (insertion X (column M i) a).obj (x,p)) (q := (insertM N Y j j).obj (r,y))
        (𝟙 _) (rightPayloadSlide N Y u t y)) =
      frameSlide X (middleComposite M N) Y x u ((insertM M (column N i) a i).obj (p,q)) y ≫
        (frameRow X (middleComposite M N) Y x j y).map (middlePayloadSlide M N u p t) := by
  let w := (insertion X (column M i) a).obj (x,p)
  unfold adjustedBalance rightPayloadSlide middlePayloadSlide
  have h₀ := exposeMiddle_rightBalance X M N Y u w q y
  have h₁ := pairNative_fixed X M N Y u x p t y
  have h₂ := exposeMiddle_pairBalance X M N Y u x p r y
  let I := insertion (leftInner X M) (rightInner N Y) i
  let J := frameRow X (middleComposite M N) Y x j y
  let E := (exposeMiddle X M N Y).functor
  let h := (balancing (leftInner X M) (rightInner N Y) u w ((insertM N Y j j).obj (r,y))).hom
  let k := frameSlide X (middleComposite M N) Y x u ((insertM M (column N i) a i).obj (p,q)) y
  let l := (insertM M (column N j) a i).map (productMap (𝟙 p) t)
  let m := (balancing (row M a) (column N j) u p r).hom
  have r₀ := exposeThree I E J w (balancing (row N i) Y u q y).hom
    ((insertM N Y i j).map (productMap t (𝟙 y))) h k l m rfl rfl rfl
    (heq_of_eq h₀) (heq_of_eq h₁) (heq_of_eq h₂)
  have last := (insertion (leftInner X M) (rightInner N Y) j).map_id
    ((forward (leftInner X M) u).obj w, (insertM N Y j j).obj (r,y))
  exact (congrArg (fun e => E.map (I.map (productMap (𝟙 w) (rightPayloadSlide N Y u t y)) ≫ h ≫ e)) last).trans
    ((congrArg (fun e => E.map (I.map (productMap (𝟙 w) (rightPayloadSlide N Y u t y)) ≫ e)) (Category.comp_id h)).trans
      (eq_of_heq r₀))

end ContextualComposition.RelativeTensor.Iterated
