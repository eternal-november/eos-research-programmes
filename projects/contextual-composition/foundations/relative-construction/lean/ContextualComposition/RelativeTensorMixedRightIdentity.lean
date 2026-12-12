module
public import ContextualComposition.RelativeTensorMixedLeftNativeNaturality
public import ContextualComposition.RelativeTensorExposedPairNative
import all ContextualComposition.RelativeTensorMixedLeftNativeNaturality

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
variable (s : middleComposite N M ⟶ middleComposite M N)
variable (m : middleComposite M M ⟶ M) (n : middleComposite N N ⟶ N)
variable {a k d : B}
local notation "MN" => middleComposite M N

/-- Fix the actual mixed unit on the right of a retained arrow. -/
def mixedRightIdentityInsertion (a d : B) : (column MN d).obj ⟨op a⟩ ⥤ (column (middleComposite MN MN) d).obj ⟨op a⟩ :=
  CategoryTheory.Prod.sectL ((column MN d).obj ⟨op a⟩) ((mixedUnitAt M N jM jN d d).obj (Discrete.mk (𝟙 d))) ⋙
    insertion (row MN a) (column MN d) d

/-- Multiply the retained arrow with the mixed unit at its output endpoint. -/
noncomputable def mixedRightIdentityComposite (a d : B) : Tensor (row M a) (column N d) ⥤ Tensor (row M a) (column N d) :=
  mixedRightIdentityInsertion.{v,u} M N jM jN a d ⋙ mixedMultiplicationAt.{max u v,u,max u v,max u v,max u v,max u v} M N s m n a d

/-- Pair the second payload with the right endpoint unit of the first module before crossing. -/
def rightContactBefore (k d : B) : (column N d).obj ⟨op k⟩ ⥤ Tensor (row N k) (column M d) :=
  CategoryTheory.Prod.sectL ((column N d).obj ⟨op k⟩) (nativeUnitValue jM (𝟙 d)) ⋙ insertion (row N k) (column M d) d

/-- The second payload followed by the first unit, after applying the given crossing. -/
def rightContactDomain (k d : B) : (column N d).obj ⟨op k⟩ ⥤ Tensor (row M k) (column N d) :=
  rightContactBefore.{v,u} M N jM k d ⋙ ((s.app ⟨d⟩).app ⟨op k⟩).toFunctor

/-- The first unit at the intermediate object followed by the second payload. -/
def rightContactCodomain (k d : B) : (column N d).obj ⟨op k⟩ ⥤ Tensor (row M k) (column N d) :=
  CategoryTheory.Prod.sectR (nativeUnitValue jM (𝟙 k)) ((column N d).obj ⟨op k⟩) ⋙ insertion (row M k) (column N d) k

/-- Native inputs to multiplication with the unit in the second factor. -/
def rightNativeUnitPair (a k : B) : (row M a).obj ⟨k⟩ ⥤ Tensor (row M a) (column M k) :=
  CategoryTheory.Prod.sectL ((row M a).obj ⟨k⟩) (nativeUnitValue jM (𝟙 k)) ⋙ insertion (row M a) (column M k) k

/-- Apply the native multiplication after placing the unit to the right of its input. -/
def rightNativeAbsorption (a k : B) : (row M a).obj ⟨k⟩ ⥤ (row M a).obj ⟨k⟩ :=
  rightNativeUnitPair.{v,u} M jM a k ⋙ ((m.app ⟨k⟩).app ⟨op a⟩).toFunctor

private def rightPayload (P Q : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{max u v,max u v})) (a k d : B) :
    ((row M a).obj ⟨k⟩ × Tensor (row P k) (column Q d)) ⥤ innerLeft (row M a) P Q (column N d) :=
  insertion (row M a) (column (middleComposite P Q) d) k ⋙
    CategoryTheory.Prod.sectL _ (nativeUnitValue jN (𝟙 d)) ⋙ Reverse.insertL (row M a) (middleComposite P Q) (column N d) d

private def rightSource (a k d : B) : ((row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩) ⥤ opposedPairs (row M a) N M (column N d) :=
  insertion (row M a) (column N d) k ⋙
    CategoryTheory.Prod.sectL (Tensor (row M a) (column N d))
      ((insertion (row M d) (column N d) d).obj (nativeUnitValue jM (𝟙 d),nativeUnitValue jN (𝟙 d))) ⋙
    insertion (leftInner (row M a) N) (rightInner M (column N d)) d

private def rightTarget (a k d : B) : ((row M a).obj ⟨k⟩ × (column N d).obj ⟨op k⟩) ⥤ opposedPairs (row M a) M N (column N d) :=
  ((rightNativeUnitPair.{v,u} M jM a k).prod (rightNativeUnitPair.{v,u} N jN k d)) ⋙
    insertion (leftInner (row M a) M) (rightInner N (column N d)) k

set_option maxHeartbeats 180000 in
private theorem rightRowInsertion :
    mixedRightIdentityInsertion.{v,u} M N jM jN a d ⋙ (identifyFirst (middleRow M N a) (column MN d)).functor =
      CategoryTheory.Prod.sectL (Tensor (row M a) (column N d)) ((mixedUnitAt M N jM jN d d).obj (Discrete.mk (𝟙 d))) ⋙
        insertion (leftInner (row M a) N) (column MN d) d := by
  unfold mixedRightIdentityInsertion
  rw [Functor.assoc,middleRow_insertion]
  rfl

private theorem rightRowSource :
    insertion (row M a) (column N d) k ⋙ (mixedRightIdentityInsertion.{v,u} M N jM jN a d ⋙
      (identifyFirst (middleRow M N a) (column MN d)).functor) = rightSource.{v,u} M N jM jN a k d := by
  rw [rightRowInsertion,mixedUnitAt_obj]
  rfl

set_option maxHeartbeats 240000 in
private theorem rightExposeSource :
    rightSource.{v,u} M N jM jN a k d ⋙ (exposeMiddle (row M a) N M (column N d)).functor =
      ((𝟭 ((row M a).obj ⟨k⟩)).prod (rightContactBefore.{v,u} M N jM k d)) ⋙ rightPayload.{v,u} M N jN N M a k d := by
  fapply Functor.ext
  · rintro ⟨x,y⟩; rfl
  · rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨f,g⟩
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    simp only [rightSource,rightContactBefore,rightPayload,Functor.prod_map,Functor.comp_map,CategoryTheory.Prod.sectL_map,Functor.id_map]
    have h := exposeMiddle_pairNative (row M a) N M (column N d) f g (𝟙 (nativeUnitValue jM (𝟙 d))) (𝟙 (nativeUnitValue jN (𝟙 d)))
    have hi : productMap (𝟙 (nativeUnitValue jM (𝟙 d))) (𝟙 (nativeUnitValue jN (𝟙 d))) = 𝟙 (nativeUnitValue jM (𝟙 d),nativeUnitValue jN (𝟙 d)) := rfl
    rw [hi,Functor.map_id] at h
    exact h

set_option maxHeartbeats 180000 in
private theorem rightCrossExpose :
    rightPayload.{v,u} M N jN N M a k d ⋙ mapFirst (G := column N d) (liftCrossing (row M a) M N s) =
      ((𝟭 ((row M a).obj ⟨k⟩)).prod (((s.app ⟨d⟩).app ⟨op k⟩).toFunctor)) ⋙ rightPayload.{v,u} M N jN M N a k d := by
  fapply Functor.ext
  · rintro ⟨x,y⟩; rfl
  · rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨f,g⟩
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    simp only [rightPayload,Functor.prod_map,Functor.comp_map,CategoryTheory.Prod.sectL_map,Functor.id_map]
    exact exposedCrossing_native (row M a) M N (column N d) s f g (𝟙 (nativeUnitValue jN (𝟙 d)))

set_option maxHeartbeats 240000 in
private theorem rightDecode :
    rightTarget.{v,u} M N jM jN a k d ⋙ (exposeMiddle (row M a) M N (column N d)).functor =
      ((𝟭 ((row M a).obj ⟨k⟩)).prod (rightContactCodomain.{v,u} M N jM k d)) ⋙ rightPayload.{v,u} M N jN M N a k d := by
  fapply Functor.ext
  · rintro ⟨x,y⟩; rfl
  · rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨f,g⟩
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    simp only [rightTarget,rightNativeUnitPair,rightContactCodomain,rightPayload,Functor.prod_map,Functor.comp_map,CategoryTheory.Prod.sectL_map,CategoryTheory.Prod.sectR_map,Functor.id_map]
    exact exposeMiddle_pairNative (row M a) M N (column N d) f (𝟙 (nativeUnitValue jM (𝟙 k))) g (𝟙 (nativeUnitValue jN (𝟙 d)))

set_option maxHeartbeats 180000 in
private theorem rightContract :
    rightTarget.{v,u} M N jM jN a k d ⋙ mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩) =
      ((rightNativeAbsorption.{v,u} M jM m a k).prod (rightNativeAbsorption.{v,u} N jN n k d)) ⋙ insertion (row M a) (column N d) k := by
  let L := rightNativeUnitPair.{v,u} M jM a k
  let R := rightNativeUnitPair.{v,u} N jN k d
  let J := insertion (leftInner (row M a) M) (rightInner N (column N d)) k
  let Q := mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)
  let F := ((m.app ⟨k⟩).app ⟨op a⟩).toFunctor
  let G := ((n.app ⟨d⟩).app ⟨op k⟩).toFunctor
  let I := insertion (row M a) (column N d) k
  have h := mixedLeft_contractionFunctor.{v,u} M N m n (a:=a) (k:=k) (d:=d)
  calc
    _ = (L.prod R) ⋙ J ⋙ Q := Functor.assoc _ _ _
    _ = (L.prod R) ⋙ (F.prod G) ⋙ I := congrArg ((L.prod R) ⋙ ·) h
    _ = ((L.prod R) ⋙ F.prod G) ⋙ I := (Functor.assoc _ _ _).symm
    _ = ((L ⋙ F).prod (R ⋙ G)) ⋙ I := congrArg (· ⋙ I) (NativeLeftContractBoundaryproductFunctorComp L R F G)
    _ = _ := rfl

set_option maxHeartbeats 300000 in
private theorem rightSourceBoundary :
    insertion (row M a) (column N d) k ⋙ mixedRightIdentityComposite.{v,u} M N jM jN s m n a d =
      ((𝟭 ((row M a).obj ⟨k⟩)).prod (rightContactDomain.{v,u} M N jM s k d)) ⋙
        rightPayload.{v,u} M N jN M N a k d ⋙ (exposeMiddle (row M a) M N (column N d)).inverse ⋙
        mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩) := by
  let I := insertion (row M a) (column N d) k
  let R := (identifyFirst (middleRow M N a) (column (middleComposite M N) d)).functor
  let U := mixedRightIdentityInsertion.{v,u} M N jM jN a d
  let T := (exposeMiddle (row M a) N M (column N d)).functor
  let Cx := mapFirst (G := column N d) (liftCrossing (row M a) M N s)
  let V := (exposeMiddle (row M a) M N (column N d)).inverse
  let Q := mapBoth (rowMultiplication.{max u v,u,max u v,max u v} M m a) (n.app ⟨d⟩)
  let W := rightSource.{v,u} M N jM jN a k d
  let X := (row M a).obj ⟨k⟩
  let Y := (column N d).obj ⟨op k⟩
  let G := (𝟭 X).prod (rightContactBefore.{v,u} M N jM k d)
  let V₀ := rightPayload.{v,u} M N jN N M a k d
  let V₁ := rightPayload.{v,u} M N jN M N a k d
  let S := (𝟭 X).prod (((s.app ⟨d⟩).app ⟨op k⟩).toFunctor)
  let G₁ := (𝟭 X).prod (rightContactDomain.{v,u} M N jM s k d)
  let F := mixedRightIdentityComposite.{v,u} M N jM jN s m n a d
  have hf : F = U ⋙ R ⋙ T ⋙ Cx ⋙ V ⋙ Q := exactSixAssoc U R T Cx V Q
  have hr := rightRowSource.{v,u} M N jM jN (a:=a) (k:=k) (d:=d)
  have he := rightExposeSource.{v,u} M N jM jN (a:=a) (k:=k) (d:=d)
  have hx := rightCrossExpose.{v,u} M N jN s (a:=a) (k:=k) (d:=d)
  have ht : G ⋙ S = G₁ :=
    (NativeLeftSourceBoundaryGenericproductFunctorComp (𝟭 X) (rightContactBefore.{v,u} M N jM k d) (𝟭 X) (((s.app ⟨d⟩).app ⟨op k⟩).toFunctor)).trans
      (congrArg (fun J => J.prod (rightContactDomain.{v,u} M N jM s k d)) (Functor.id_comp (𝟭 X)))
  exact pasteNativeSourceBoundary
    (A := X × Y) (B := Tensor (row M a) (column N d)) (C := Tensor (row (middleComposite M N) a) (column (middleComposite M N) d))
    (D := opposedPairs (row M a) N M (column N d)) (E := innerLeft (row M a) N M (column N d))
    (H := innerLeft (row M a) M N (column N d)) (J := opposedPairs (row M a) M N (column N d)) (K := Tensor (row M a) (column N d))
    (P := X × Tensor (row N k) (column M d)) (P' := X × Tensor (row M k) (column N d))
    I F U R T Cx V Q W G V₀ S V₁ G₁ hf hr he hx ht

end ContextualComposition.RelativeTensor.Iterated
