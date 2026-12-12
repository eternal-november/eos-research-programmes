module
public import ContextualComposition.FiniteCoefficientFibreComparison

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open CoproductPush
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable (c : CocartesianTensor C)
local notation "𝓨" => Functor.rightOp (coyoneda (C:=C))
variable {n m : ℕ} (f : Fin n → Fin m) (A : Fin n → C) (j : Fin m)
variable {T : (C ⥤ Type v)ᵒᵖ}

/-- A map out of a represented fibre is evaluated by the original coproduct property at every test object. -/
def representedDesc (p : ∀ i, f i = j → ((𝓨).obj (A i) ⟶ T)) :
    (𝓨).obj (standardPushObj f A j) ⟶ T :=
  Quiver.Hom.op (show T.unop ⟶ coyoneda.obj (Opposite.op (standardPushObj f A j)) from
    { app := fun X => TypeCat.ofHom fun x => (fibreEquiv c f A j X).symm (fun i h => (p i h).unop.app X x)
      naturality := by
        intro X Z g
        apply ConcreteCategory.hom_ext
        intro x
        change (fibreEquiv c f A j Z).symm (fun i h => (p i h).unop.app Z (T.unop.map g x)) =
          (fibreEquiv c f A j X).symm (fun i h => (p i h).unop.app X x) ≫ g
        apply (fibreEquiv c f A j Z).injective
        rw [Equiv.apply_symm_apply]
        funext i h
        change _ = injectAt c f A i j h ≫ _ ≫ g
        rw [← Category.assoc]
        have e := congrFun (congrFun ((fibreEquiv c f A j X).apply_symm_apply (fun k e => (p k e).unop.app X x)) i) h
        change injectAt c f A i j h ≫ _ = _ at e
        rw [e]
        exact ConcreteCategory.congr_hom ((p i h).unop.naturality g) x })

theorem representedDesc_inject (p : ∀ i, f i = j → ((𝓨).obj (A i) ⟶ T)) (i : Fin n) (h : f i = j) :
    (𝓨).map (injectAt c f A i j h) ≫ representedDesc c f A j p = p i h := by
  apply Quiver.Hom.unop_inj
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  exact congrFun (congrFun ((fibreEquiv c f A j X).apply_symm_apply (fun k e => (p k e).unop.app X x)) i) h

theorem representedFibre_ext {p q : (𝓨).obj (standardPushObj f A j) ⟶ T}
    (h : ∀ i e, (𝓨).map (injectAt c f A i j e) ≫ p = (𝓨).map (injectAt c f A i j e) ≫ q) : p = q := by
  apply Quiver.Hom.unop_inj
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  apply (fibreEquiv c f A j X).injective
  funext i e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Quiver.Hom.unop (h i e)) X) x

variable [MonoidalCategory (C ⥤ Type v)ᵒᵖ] [SymmetricCategory (C ⥤ Type v)ᵒᵖ]
variable (d : CocartesianTensor (C ⥤ Type v)ᵒᵖ)

/-- Co-Yoneda transports the whole ordered sum, including the empty fibre. -/
def representedFibreIso :
    standardPushObj f (fun i => (𝓨).obj (A i)) j ≅ (𝓨).obj (standardPushObj f A j) where
  hom := fibreComparison c d 𝓨 f A j
  inv := representedDesc c f A j (fun i e => injectAt d f (fun k => (𝓨).obj (A k)) i j e)
  hom_inv_id := by
    apply (fibreEquiv d f (fun i => (𝓨).obj (A i)) j _).injective
    funext i h
    change injectAt d f _ i j h ≫ _ ≫ _ = _ ≫ 𝟙 _
    rw [← Category.assoc, inject_comparison, representedDesc_inject, Category.comp_id]
  inv_hom_id := by
    apply representedFibre_ext c
    intro i h
    rw [← Category.assoc, representedDesc_inject, inject_comparison, Category.comp_id]

end ContextualComposition.FiniteCoefficientFamilies
