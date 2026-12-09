import Mathlib

namespace MarkedProblemFactorization

universe u v
variable {X : Type u} {B : Type v}

def PairRel (a b : X) (x y : X) : Prop :=
  x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem pairRel_equivalence (a b : X) : Equivalence (PairRel a b) := by
  constructor
  · intro x; exact Or.inl rfl
  · intro x y h
    rcases h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h₂,h₁⟩)
    · exact Or.inr (Or.inl ⟨h₂,h₁⟩)
  · intro x y z h k
    rcases h with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      rcases k with k | ⟨k₁,k₂⟩ | ⟨k₁,k₂⟩ <;>
      unfold PairRel <;> aesop

theorem pairRel_le {K : X → X → Prop} (hrefl : ∀ x, K x x)
    (hsymm : ∀ {x y}, K x y → K y x) {a b : X} (h : K a b) :
    ∀ x y, PairRel a b x y → K x y := by
  intro x y k
  rcases k with k | ⟨k₁,k₂⟩ | ⟨k₁,k₂⟩
  · subst y; exact hrefl x
  · subst x; subst y; exact h
  · subst x; subst y; exact hsymm h

theorem greatest_compatible_iff {K : X → X → Prop}
    (hrefl : ∀ x, K x x) (hsymm : ∀ {x y}, K x y → K y x) :
    (∃ R : X → X → Prop, Equivalence R ∧
      (∀ x y, R x y → K x y) ∧
      (∀ (T : X → X → Prop), Equivalence T →
        (∀ x y, T x y → K x y) → ∀ x y, T x y → R x y)) ↔
      (∀ {x y z}, K x y → K y z → K x z) := by
  constructor
  · rintro ⟨R,hR,hRK,hmax⟩ a b c hab hbc
    have h₁ : R a b := hmax (PairRel a b) (pairRel_equivalence a b)
      (pairRel_le hrefl hsymm hab) a b (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have h₂ : R b c := hmax (PairRel b c) (pairRel_equivalence b c)
      (pairRel_le hrefl hsymm hbc) b c (Or.inr (Or.inl ⟨rfl,rfl⟩))
    exact hRK a c (hR.trans h₁ h₂)
  · intro htrans
    exact ⟨K, ⟨hrefl,hsymm,htrans⟩, fun _ _ h => h, fun _ _ h => h⟩

theorem greatest_lawful_implies_pair_grade
    (A : (X → X → Prop) → Prop) (K : X → X → Prop)
    (valid_pair : ∀ x y, K x y → A (PairRel x y))
    (bounds_pair : ∀ R, A R → ∀ x y, R x y → K x y)
    (R : X → X → Prop) (valid : A R)
    (greatest : ∀ T, A T → ∀ x y, T x y → R x y) :
    ∀ x y, R x y ↔ K x y := by
  intro x y
  constructor
  · exact bounds_pair R valid x y
  · intro h
    exact greatest (PairRel x y) (valid_pair x y h) x y
      (Or.inr (Or.inl ⟨rfl,rfl⟩))

theorem exact_intermediate_bounds {Y Z : Type u}
    (q : X → Y) (m : Y → Z)
    (U : X → B → Prop) (V : Y → B → Prop) (W : Z → B → Prop) :
    ((∀ x b, U x b → V (q x) b) ∧
      (∀ y b, V y b → W (m y) b)) ↔
    ((∀ y b, (∃ x, q x = y ∧ U x b) → V y b) ∧
      (∀ y b, V y b → W (m y) b)) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,h₂⟩
    rintro y b ⟨x,rfl,hx⟩
    exact h₁ x b hx
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun x b hx => h₁ (q x) b ⟨x,rfl,hx⟩, h₂⟩

end MarkedProblemFactorization
