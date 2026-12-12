module
public import ContextualComposition.FiniteCoefficientTransport
public import ContextualComposition.FiniteCoefficientPushComparison

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter CoproductPush
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]
local notation "ℙ" => standardPush (C:=C)
local notation "ℚ₀" => standardPush (C:=D)
variable (F : C ⥤ D) [F.Braided]

theorem transport_ident (A : Family C) :
    transportArrow F (Hom.ident A) = Hom.ident (imageBase F A) := by
  refine congrArg (Hom.mk (S:=ℚ₀) (A:=imageBase F A) (B:=imageBase F A) id) ?_
  funext j
  exact pushComparison_single F A.val j

theorem transport_comp {A B G : Family C} (p : Hom ℙ A B) (q : Hom ℙ B G) :
    transportArrow F (p.comp q) = (transportArrow F p).comp (transportArrow F q) := by
  refine congrArg (Hom.mk (S:=ℚ₀) (A:=imageBase F A) (B:=imageBase F G) (q.addr ∘ p.addr)) ?_
  funext j
  change pushComparison F (q.addr ∘ p.addr) A.val j ≫
    F.map (standardPushSplit p.addr q.addr A.val j ≫ standardPushMap q.addr p.cell j ≫ q.cell j) =
    standardPushSplit p.addr q.addr (fun i => F.obj (A.val i)) j ≫
      standardPushMap q.addr (fun i => pushComparison F p.addr A.val i ≫ F.map (p.cell i)) j ≫
      pushComparison F q.addr B.val j ≫ F.map (q.cell j)
  rw [F.map_comp, F.map_comp, ← Category.assoc, pushComparison_split F, standardPushMap_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (standardPushMap q.addr (fun i => F.map (p.cell i)) j), pushComparison_map F, Category.assoc]
  rfl

end ContextualComposition.FiniteCoefficientFamilies
