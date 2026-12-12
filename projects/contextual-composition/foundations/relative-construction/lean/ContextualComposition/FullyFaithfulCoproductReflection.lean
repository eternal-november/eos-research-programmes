module
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! Reflection of the specified additive tensor and unit along a fully faithful functor.
Only the target coproduct of the two objects being tested is required. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.CoproductReflection
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory
universe u v w t
variable {C : Type u} {E : Type w} [Category.{v} C] [Category.{t} E]
variable (F : C ⥤ E) [F.Full]

/-- The old maps are the preimages of the given target injections under the comparison. -/
def liftedCofan {A B T : C} (c : BinaryCofan (F.obj A) (F.obj B)) (e : c.pt ≅ F.obj T) : BinaryCofan A B :=
  BinaryCofan.mk (F.preimage (c.inl ≫ e.hom)) (F.preimage (c.inr ≫ e.hom))

theorem liftedCofan_inl {A B T : C} (c : BinaryCofan (F.obj A) (F.obj B)) (e : c.pt ≅ F.obj T) :
    F.map (liftedCofan F c e).inl = c.inl ≫ e.hom := F.map_preimage _

theorem liftedCofan_inr {A B T : C} (c : BinaryCofan (F.obj A) (F.obj B)) (e : c.pt ≅ F.obj T) :
    F.map (liftedCofan F c e).inr = c.inr ≫ e.hom := F.map_preimage _

variable [F.Faithful]

/-- For maps into any old object, the transported binary cocone is universal. -/
def liftedIsColimit {A B T : C} (c : BinaryCofan (F.obj A) (F.obj B)) (e : c.pt ≅ F.obj T) (h : IsColimit c) :
    IsColimit (liftedCofan F c e) := by
  apply BinaryCofan.isColimitMk (fun s => F.preimage (e.inv ≫ BinaryCofan.IsColimit.desc h (F.map s.inl) (F.map s.inr)))
  · intro s
    apply F.map_injective
    simp [F.map_comp,Category.assoc]
  · intro s
    apply F.map_injective
    simp [F.map_comp,Category.assoc]
  · intro s m left right
    apply F.map_injective
    rw [F.map_preimage]
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply BinaryCofan.IsColimit.hom_ext h
    · have eq := congrArg (fun k => F.map k) left
      simpa [F.map_comp,Category.assoc] using eq
    · have eq := congrArg (fun k => F.map k) right
      simpa [F.map_comp,Category.assoc] using eq

/-- Full faithfulness and an objectwise comparison with an initial object suffice at arity zero. -/
def liftedInitial {I : C} {T : E} (z : IsInitial T) (e : T ≅ F.obj I) : IsInitial I :=
  IsInitial.ofUniqueHom (fun A => F.preimage (e.inv ≫ z.to (F.obj A))) (fun A m => by
    apply F.map_injective
    rw [F.map_preimage]
    apply (cancel_epi e.hom).mp
    exact z.hom_ext _ _)

variable [MonoidalCategory C] [MonoidalCategory E] [F.Monoidal]

/-- Reflect a supplied coproduct on the target tensor to the original specified tensor. -/
def tensorIsCoproduct (A B : C) (i : F.obj A ⟶ F.obj A ⊗ F.obj B) (j : F.obj B ⟶ F.obj A ⊗ F.obj B)
    (h : IsColimit (BinaryCofan.mk i j)) :
    IsColimit (liftedCofan F (BinaryCofan.mk i j) (Functor.Monoidal.μIso F A B)) :=
  liftedIsColimit F _ _ h

def tensorUnitIsInitial (z : IsInitial (𝟙_ E)) : IsInitial (𝟙_ C) :=
  liftedInitial F z (Functor.Monoidal.εIso F)

end ContextualComposition.CoproductReflection
