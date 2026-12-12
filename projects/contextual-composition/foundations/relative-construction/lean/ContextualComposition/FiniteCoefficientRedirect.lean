module
public import ContextualComposition.NativeDependentPairFunctoriality

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "ℙ" => standardPush (C:=C)
variable {I K : C} (e : I ≅ K) {A B : Family C}

/-- Change the receiving object of a global augmentation by the chosen unit comparison. -/
def redirect (p : Hom ℙ A (terminalShape I)) : Hom ℙ A (terminalShape K) :=
  ⟨p.addr, fun j => p.cell j ≫ e.hom⟩

theorem redirect_injective : Function.Injective (redirect (A:=A) e) := by
  have l : Function.LeftInverse (redirect (A:=A) e.symm) (redirect (A:=A) e) := by
    rintro ⟨f,p⟩
    refine congrArg (Hom.mk (S:=ℙ) (A:=A) (B:=terminalShape I) f) ?_
    funext j
    change (p j ≫ e.hom) ≫ e.inv = p j
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact l.injective

theorem redirect_comp (p : Hom ℙ A B) (q : Hom ℙ B (terminalShape I)) :
    p.comp (redirect e q) = redirect e (p.comp q) := by
  refine congrArg (Hom.mk (S:=ℙ) (A:=A) (B:=terminalShape K) (q.addr ∘ p.addr)) ?_
  funext j
  change standardPushSplit p.addr q.addr A.val j ≫ standardPushMap q.addr p.cell j ≫ q.cell j ≫ e.hom =
    (standardPushSplit p.addr q.addr A.val j ≫ standardPushMap q.addr p.cell j ≫ q.cell j) ≫ e.hom
  simp only [Category.assoc]

end ContextualComposition.FiniteCoefficientFamilies
