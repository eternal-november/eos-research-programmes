module
public import ContextualComposition.RelativeTensorMixedMultiplication
public import ContextualComposition.RelativeTensorFourNative

@[expose] public section
namespace ContextualComposition.RelativeTensor.Iterated
open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
universe vB uB vX uX vM uM vN uN vY uY
variable {B : Type uB}
variable [Category.{vB} B]
variable (X : LocallyDiscrete B ⥤ᵖ Cat.{vX,uX})
variable (M : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vM,uM}))
variable (N : LocallyDiscrete B ⥤ᵖ (LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vN,uN}))
variable (Y : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{vY,uY})
variable {b : B} {c : B} {d : B}
variable {x x' : X.obj ⟨b⟩} {m m' : (column M c).obj ⟨op b⟩}
variable {n n' : (column N d).obj ⟨op c⟩} {y y' : Y.obj ⟨op d⟩}

set_option maxHeartbeats 130000 in
/-- Exposing opposed native pairs preserves arbitrary simultaneous arrows in all four payloads. -/
theorem exposeMiddle_pairNative
    (f : x ⟶ x') (g : m ⟶ m') (h : n ⟶ n') (i : y ⟶ y') :
    (exposeMiddle X M N Y).functor.map
      ((insertR (leftInner X M) N Y c).map
       (productMap ((insertion X (column M c) b).map (productMap f g))
         ((insertM N Y c d).map (productMap h i)))) =
    (Reverse.insertL X (middleComposite M N) Y d).map
      (productMap ((insertion X (column (middleComposite M N) d) b).map
        (productMap f ((insertion (row M b) (column N d) c).map (productMap g h)))) i) := by
  have ha := associate_triple_native (leftInner X M) N Y
    ((insertion X (column M c) b).map (productMap f g)) h i
  have hz := restore_left_native (leftInner X M) N Y
    ((insertion X (column M c) b).map (productMap f g) |> fun k =>
      (insertion (leftInner X M) (column N d) c).map (productMap k h)) i
  dsimp only [exposeMiddle, CategoryTheory.Equivalence.trans, CategoryTheory.Equivalence.symm, Functor.comp_map]
  change (firstPentagonEdge X M N Y).map
    ((Reverse.unassociate (leftInner X M) N Y).map
      ((insertR (leftInner X M) N Y c).map
        (productMap ((insertion X (column M c) b).map (productMap f g))
          ((insertM N Y c d).map (productMap h i))))) = _
  erw [← ha, associate_native, hz]
  unfold firstPentagonEdge
  erw [First.on_native]
  change (Reverse.insertL X (middleComposite M N) Y d).map
    (productMap ((associate X M (column N d)).map _) i) = _
  erw [associate_triple_native X M (column N d)]
  rfl
end ContextualComposition.RelativeTensor.Iterated
