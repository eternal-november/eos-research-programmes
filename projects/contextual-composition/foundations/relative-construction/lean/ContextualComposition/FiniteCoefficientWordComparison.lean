module
public import ContextualComposition.FiniteCoefficientFibreComparison
public import ContextualComposition.CanonicalCoproductReflection

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies
open CategoryTheory CategoryTheory.Limits NativeFinitePush NativeFinitePush.DependentFibre.RigGridNativeAdapter
open CoproductPush CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal CoproductReflection
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [SymmetricCategory D]
variable (c : CocartesianTensor C) (d : CocartesianTensor D) (F : C ⥤ D)

variable [F.Monoidal] [F.Full] [F.Faithful]

omit [SymmetricCategory C] [SymmetricCategory D] in
theorem tensorator_eq (A B : C) :
    μ F A B = copair d (F.map (inl c.initial A B)) (F.map (inr c.initial A B)) := by
  have h : c.initial = tensorUnitIsInitial F d.initial := Subsingleton.elim _ _
  rw [h, mapCanonicalInl, mapCanonicalInr]
  apply CoproductPush.hom_ext d
  · rw [inl_copair]
  · rw [inr_copair]

variable {X : Type} (A : X → C)

/-- Iterate the given monoidal functor's unit and tensorator in the order of the native push. -/
def wordComparison : (xs : List X) → (word (fun i => F.obj (A i)) xs ⟶ F.obj (word A xs))
  | [] => ε F
  | x::xs => (𝟙 _ ⊗ₘ wordComparison xs) ≫ μ F (A x) (word A xs)

theorem wordComparison_inject [DecidableEq X] (i : X) (xs : List X) (h : i ∈ xs) :
    wordInj d (fun i => F.obj (A i)) i xs h ≫ wordComparison F A xs = F.map (wordInj c A i xs h) := by
  induction xs with
  | nil => exact (List.not_mem_nil h).elim
  | cons x xs ih =>
    rw [wordComparison, tensorator_eq c d, tensor_copair]
    by_cases e : i = x
    · subst i
      simp [wordInj]
    · simp only [wordInj, dite_eq_right e, Category.assoc, inr_copair, F.map_comp]
      rw [← Category.assoc, ih]

/-- At every address, the canonical comparison is precisely the iterated structural comparison. -/
theorem fibreComparison_eq_word {n m : ℕ} (f : Fin n → Fin m) (V : Fin n → C) (j : Fin m) :
    fibreComparison c d F f V j = wordComparison F V (fibreList f j) := by
  apply (fibreEquiv d f (fun i => F.obj (V i)) j _).injective
  funext i h
  exact (inject_comparison c d F f V i j h).trans
    (wordComparison_inject c d F V i (fibreList f j) (mem_fibreList.mpr h)).symm

end ContextualComposition.FiniteCoefficientFamilies
