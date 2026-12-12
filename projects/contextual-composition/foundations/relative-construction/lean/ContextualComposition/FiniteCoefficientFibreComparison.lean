module
public import ContextualComposition.FiniteCoefficientCoproductLimits
public import ContextualComposition.FiniteCoefficientImage

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]
variable (c : CocartesianTensor C) (d : CocartesianTensor D) (F : C ⥤ D)
variable {n m : ℕ} (f : Fin n → Fin m) (A : Fin n → C)

/-- The canonical comparison from the sum of the images to the image of the sum at one fibre. -/
def fibreComparison (j : Fin m) :
    standardPushObj f (fun i => F.obj (A i)) j ⟶ F.obj (standardPushObj f A j) :=
  (fibreEquiv d f (fun i => F.obj (A i)) j _).symm (fun i e => F.map (injectAt c f A i j e))

theorem inject_comparison (i : Fin n) (j : Fin m) (e : f i = j) :
    injectAt d f (fun i => F.obj (A i)) i j e ≫ fibreComparison c d F f A j = F.map (injectAt c f A i j e) :=
  congrFun (congrFun ((fibreEquiv d f (fun i => F.obj (A i)) j (F.obj (standardPushObj f A j))).apply_symm_apply
    (fun i h => F.map (injectAt c f A i j h))) i) e

/-- The action on the native whole fibre is the original cell after canonical comparison. -/
theorem imageArrow_cell {P Q : Family C} (p : Hom (standardPush (C:=C)) P Q) (j : Fin Q.n) :
    (imageArrow (coproductComponents c) (coproductComponents d) F p).cell j =
      fibreComparison c d F p.addr P.val j ≫ F.map (p.cell j) := by
  apply (fibreEquiv d p.addr (fun i => F.obj (P.val i)) j (F.obj (Q.val j))).injective
  funext i e
  subst j
  let q := imageArrow (coproductComponents c) (coproductComponents d) F p
  change injectAt d p.addr (fun i => F.obj (P.val i)) i (p.addr i) rfl ≫ q.cell (p.addr i) =
    injectAt d p.addr (fun i => F.obj (P.val i)) i (p.addr i) rfl ≫ fibreComparison c d F p.addr P.val (p.addr i) ≫ F.map (p.cell (p.addr i))
  rw [← Category.assoc, inject_comparison, ← F.map_comp]
  exact imageSummand (coproductComponents c) (coproductComponents d) F p i

end ContextualComposition.FiniteCoefficientFamilies
