module
public import ContextualComposition.FiniteCoefficientWordComparison

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open NativeFinitePush NativeFinitePush.DependentFibre NativeFinitePush.DependentFibre.RigGridNativeAdapter CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]
variable (F : C ⥤ D) [F.Braided]
variable {X Y : Type} {n m l : ℕ}

/-- The structural isomorphism of a strong braided functor on an ordered word, including the empty word. -/
instance wordComparison_isIso (A : X → C) (xs : List X) : IsIso (wordComparison F A xs) := by
  induction xs with
  | nil =>
    rw [wordComparison]
    infer_instance
  | cons x xs ih =>
    rw [wordComparison]
    infer_instance

/-- The unit and tensorator comparison at the actual ordered fibre of a raw carrier map. -/
def pushComparison (f : Fin n → Fin m) (A : Fin n → C) (j : Fin m) :
    standardPushObj f (fun i => F.obj (A i)) j ⟶ F.obj (standardPushObj f A j) :=
  wordComparison F A (fibreList f j)

instance pushComparison_isIso (f : Fin n → Fin m) (A : Fin n → C) (j : Fin m) : IsIso (pushComparison F f A j) :=
  wordComparison_isIso F A (fibreList f j)

end ContextualComposition.FiniteCoefficientFamilies
