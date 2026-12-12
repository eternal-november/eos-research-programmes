module
public import ContextualComposition.FullyFaithfulCoproductReflection
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Nonneg.Ring
public import Mathlib.Tactic.NormNum

/-! The discrete nonnegative-real rig with its original addition cannot be embedded
fully and strongly into a coefficient category with coproduct addition. -/

@[expose] public section
noncomputable section
namespace ContextualComposition.CoproductReflection
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidalCategory

abbrev NonnegativeMass := {r : ℝ // 0 ≤ r}
/-- The multiplicative type tag uses the original addition as the categorical tensor. -/
abbrev DiscreteMass := Discrete (Multiplicative NonnegativeMass)
def unitMass : DiscreteMass := Discrete.mk (Multiplicative.ofAdd (1 : NonnegativeMass))

theorem noMassInjection : IsEmpty (unitMass ⟶ unitMass ⊗ unitMass) :=
  ⟨fun f => by
    have e : (1 : ℝ) = 1 + 1 :=
      congrArg (fun a : Multiplicative NonnegativeMass => a.toAdd.val) (Discrete.eq_of_hom f)
    norm_num at e⟩

theorem noMassCoproductLegs : ¬ ∃ (i j : unitMass ⟶ unitMass ⊗ unitMass),
    Nonempty (IsColimit (BinaryCofan.mk i j)) :=
  fun ⟨i,_,_⟩ => noMassInjection.false i

/-- At this particular pair, even fullness and a forward tensor comparison already
prevent the target tensor from receiving the left coprojection. -/
theorem noFullLaxMassInjection {E : Type*} [Category* E] [MonoidalCategory E]
    (F : DiscreteMass ⥤ E) [F.Full] [F.LaxMonoidal] :
    IsEmpty (F.obj unitMass ⟶ F.obj unitMass ⊗ F.obj unitMass) :=
  ⟨fun i => noMassInjection.false (F.preimage (i ≫ Functor.LaxMonoidal.μ F unitMass unitMass))⟩

end ContextualComposition.CoproductReflection
