module
public import ContextualComposition.FiniteCoefficientSliceEquivalence
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
local notation "ℙ" => standardPush (C:=C)

universe w t
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]
local notation "ℚ₀" => standardPush (C:=D)
variable (k : Components C) (l : Components D) (F : C ⥤ D)

def imageBase (A : Family C) : Family D := ⟨A.n, fun i => F.obj (A.val i)⟩

/-- Apply the coefficient functor at each address and reassemble the entire target fibre. -/
def imageArrow {A B : Family C} (p : Hom ℙ A B) : Hom ℚ₀ (imageBase F A) (imageBase F B) :=
  assemble l p.addr (fun i => F.map (summand k p i))

theorem imageSummand {A B : Family C} (p : Hom ℙ A B) (i : Fin A.n) :
    summand l (imageArrow k l F p) i = F.map (summand k p i) :=
  summand_assemble l (X:=imageBase F A) (Y:=imageBase F B) p.addr (fun j => F.map (summand k p j)) i

theorem imageIdent (A : Family C) :
    imageArrow k l F (Hom.ident A) = Hom.ident (imageBase F A) := by
  refine Eq.trans ?_ (assemble_summand l _)
  refine congrArg (assemble l (X:=imageBase F A) (Y:=imageBase F A) id) ?_
  funext i
  exact (congrArg F.map (k.single A i)).trans ((F.map_id _).trans (l.single (imageBase F A) i).symm)

theorem imageComp {A B G : Family C} (p : Hom ℙ A B) (q : Hom ℙ B G) :
    imageArrow k l F (p.comp q) = (imageArrow k l F p).comp (imageArrow k l F q) := by
  refine Eq.trans ?_ (assemble_summand l _)
  refine congrArg (assemble l (X:=imageBase F A) (Y:=imageBase F G) (q.addr ∘ p.addr)) ?_
  funext i
  refine ((congrArg F.map (k.split p q i)).trans (F.map_comp _ _)).trans ?_
  refine Eq.trans ?_ (l.split (imageArrow k l F p) (imageArrow k l F q) i).symm
  exact congrArg₂ (fun f g => f ≫ g) (imageSummand k l F p i).symm (imageSummand k l F q (p.addr i)).symm

def imageAug {I : C} (A : Aug ℙ I) : Aug ℚ₀ (F.obj I) := ⟨imageBase F A.base, imageArrow k l F A.ε⟩

def imageAugHom {I : C} {A B : Aug ℙ I} (p : AugHom ℙ A B) : AugHom ℚ₀ (imageAug k l F A) (imageAug k l F B) :=
  ⟨imageArrow k l F p.native, (imageComp k l F p.native B.ε).symm.trans (congrArg (imageArrow k l F) p.preserves)⟩

def imageFunctor (I : C) : Aug ℙ I ⥤ Aug ℚ₀ (F.obj I) where
  obj := imageAug k l F
  map := imageAugHom k l F
  map_id A := AugHom.ext (imageIdent k l F A.base)
  map_comp p q := AugHom.ext (imageComp k l F p.native q.native)

theorem imageCarrier (I : C) : imageFunctor k l F I ⋙ nativeCarrier (F.obj I) = nativeCarrier I := rfl

end ContextualComposition.FiniteCoefficientFamilies
