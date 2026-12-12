module
public import ContextualComposition.FiniteCoefficientPushBase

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

/-- Invertible comparison on the entire ordered fibre, without a coproduct hypothesis. -/
def orderedFibreIso {n m : ℕ} (f : Fin n → Fin m) (A : Fin n → C) (j : Fin m) :
    standardPushObj f (fun i => F.obj (A i)) j ≅ F.obj (standardPushObj f A j) :=
  asIso (pushComparison F f A j)

variable {A B : Family C}

/-- Transport along the given monoidal functor without changing the native address map. -/
def transportArrow (p : Hom ℙ A B) : Hom ℚ₀ (imageBase F A) (imageBase F B) :=
  ⟨p.addr, fun j => (orderedFibreIso F p.addr A.val j).hom ≫ F.map (p.cell j)⟩

variable [F.Full] [F.Faithful]

def recoverArrow (p : Hom ℚ₀ (imageBase F A) (imageBase F B)) : Hom ℙ A B :=
  ⟨p.addr, fun j => F.preimage ((orderedFibreIso F p.addr A.val j).inv ≫ p.cell j)⟩

theorem recover_transport (p : Hom ℙ A B) : recoverArrow F (transportArrow F p) = p := by
  obtain ⟨f,h⟩ := p
  refine congrArg (Hom.mk f) ?_
  funext j
  change F.preimage ((orderedFibreIso F f A.val j).inv ≫ (orderedFibreIso F f A.val j).hom ≫ F.map (h j)) = h j
  rw [Iso.inv_hom_id_assoc, CategoryTheory.Functor.preimage_map]

omit [F.Faithful] in
theorem transport_recover (p : Hom ℚ₀ (imageBase F A) (imageBase F B)) : transportArrow F (recoverArrow F p) = p := by
  obtain ⟨f,h⟩ := p
  refine congrArg (Hom.mk f) ?_
  funext j
  change (orderedFibreIso F f A.val j).hom ≫ F.map (F.preimage ((orderedFibreIso F f A.val j).inv ≫ h j)) = h j
  rw [F.map_preimage, Iso.hom_inv_id_assoc]

def transportEquiv (A B : Family C) : Hom ℙ A B ≃ Hom ℚ₀ (imageBase F A) (imageBase F B) where
  toFun := transportArrow F
  invFun := recoverArrow F
  left_inv := recover_transport F
  right_inv := transport_recover F

end ContextualComposition.FiniteCoefficientFamilies
