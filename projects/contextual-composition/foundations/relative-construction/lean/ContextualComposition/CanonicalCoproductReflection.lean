module
public import ContextualComposition.FullyFaithfulCoproductReflection
public import ContextualComposition.NativeCoproductTensor

/-! Full-faithful reflection for the canonical coprojections of the given additive
monoidal structure, in the form consumed by the native finite-sum push. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.CoproductReflection
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open NativeFinitePush.DependentFibre.RigGridNativeAdapter.CoproductPush
open scoped MonoidalCategory

universe u v w t
variable {C : Type u} {E : Type w} [Category.{v} C] [Category.{t} E]
variable [MonoidalCategory C] [MonoidalCategory E] (F : C ⥤ E) [F.Full] [F.Faithful] [F.Monoidal]

/-- The old canonical left injection maps to the given target canonical injection,
followed by the functor's original tensor comparison. -/
theorem mapCanonicalInl (z : IsInitial (𝟙_ E)) (A B : C) :
    F.map (inl (tensorUnitIsInitial F z) A B) =
      inl z (F.obj A) (F.obj B) ≫ Functor.LaxMonoidal.μ F A B := by
  let d := (tensorUnitIsInitial F z).to B
  have ze : z.to (F.obj B) = Functor.LaxMonoidal.ε F ≫ F.map d := z.hom_ext _ _
  unfold inl
  rw [F.map_comp, ze, MonoidalCategory.whiskerLeft_comp, ← Functor.LaxMonoidal.right_unitality_inv]
  simp only [Category.assoc,Functor.LaxMonoidal.μ_natural_right]
  rfl

theorem mapCanonicalInr (z : IsInitial (𝟙_ E)) (A B : C) :
    F.map (inr (tensorUnitIsInitial F z) A B) =
      inr z (F.obj A) (F.obj B) ≫ Functor.LaxMonoidal.μ F A B := by
  let d := (tensorUnitIsInitial F z).to A
  have ze : z.to (F.obj A) = Functor.LaxMonoidal.ε F ≫ F.map d := z.hom_ext _ _
  unfold inr
  rw [F.map_comp, ze, MonoidalCategory.comp_whiskerRight, ← Functor.LaxMonoidal.left_unitality_inv]
  simp only [Category.assoc,Functor.LaxMonoidal.μ_natural_left]
  rfl

/-- Reflect the coproduct property of the specified target tensor and its initial unit,
using exactly the canonical source unitors and initial arrows. -/
def reflectCocartesianTensor (c : CocartesianTensor E) : CocartesianTensor C where
  initial := tensorUnitIsInitial F c.initial
  binary A B := by
    let i := inl c.initial (F.obj A) (F.obj B)
    let j := inr c.initial (F.obj A) (F.obj B)
    have hl : F.preimage (i ≫ Functor.LaxMonoidal.μ F A B) = inl (tensorUnitIsInitial F c.initial) A B :=
      F.map_injective ((F.map_preimage _).trans (mapCanonicalInl F c.initial A B).symm)
    have hr : F.preimage (j ≫ Functor.LaxMonoidal.μ F A B) = inr (tensorUnitIsInitial F c.initial) A B :=
      F.map_injective ((F.map_preimage _).trans (mapCanonicalInr F c.initial A B).symm)
    have h := tensorIsCoproduct F A B i j (c.binary (F.obj A) (F.obj B))
    change IsColimit (BinaryCofan.mk (F.preimage (i ≫ Functor.LaxMonoidal.μ F A B)) (F.preimage (j ≫ Functor.LaxMonoidal.μ F A B))) at h
    rw [hl,hr] at h
    exact h

end ContextualComposition.CoproductReflection
