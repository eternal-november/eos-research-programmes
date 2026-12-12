module
public import ContextualComposition.FiniteCoefficientTransportLaws
public import ContextualComposition.FiniteCoefficientRedirect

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

variable {I : C} {K : D} (e : F.obj I ≅ K)

/-- The receiving object may change by a specified unit isomorphism, independently of addition. -/
def transportAug (A : Aug ℙ I) : Aug ℚ₀ K :=
  ⟨imageBase F A.base, redirect e (transportArrow F A.ε)⟩

def transportAugHom {A B : Aug ℙ I} (p : AugHom ℙ A B) :
    AugHom ℚ₀ (transportAug F e A) (transportAug F e B) where
  native := transportArrow F p.native
  preserves := by
    change (transportArrow F p.native).comp (redirect e (transportArrow F B.ε)) = redirect e (transportArrow F A.ε)
    rw [redirect_comp, ← transport_comp, p.preserves]

def transportFunctor : Aug ℙ I ⥤ Aug ℚ₀ K where
  obj := transportAug F e
  map := transportAugHom F e
  map_id A := AugHom.ext (transport_ident F A.base)
  map_comp p q := AugHom.ext (transport_comp F p.native q.native)

theorem transportCarrier : transportFunctor F e ⋙ nativeCarrier K = nativeCarrier I := rfl

variable [F.Full] [F.Faithful]

def recoverAugHom {A B : Aug ℙ I} (p : AugHom ℚ₀ (transportAug F e A) (transportAug F e B)) : AugHom ℙ A B where
  native := recoverArrow F p.native
  preserves := by
    apply (transportEquiv F A.base (terminalShape I)).injective
    apply redirect_injective e
    change redirect e (transportArrow F ((recoverArrow F p.native).comp B.ε)) = redirect e (transportArrow F A.ε)
    rw [transport_comp, transport_recover, ← redirect_comp]
    exact p.preserves

def transportFullyFaithful : (transportFunctor F e).FullyFaithful where
  preimage := recoverAugHom F e
  map_preimage p := AugHom.ext (transport_recover F p.native)
  preimage_map p := AugHom.ext (recover_transport F p.native)

end ContextualComposition.FiniteCoefficientFamilies
