import Mathlib
open CategoryTheory
universe u v
namespace EvidenceReflection
variable {C : Type u} [Category.{v} C] {E V : C} (p : E ⟶ V)

theorem lifts_iff_split :
    (∀ (B : C) (h : B ⟶ V), ∃ k : B ⟶ E, k ≫ p = h) ↔
    ∃ s : V ⟶ E, s ≫ p = 𝟙 V := by
  constructor
  · intro H
    exact H V (𝟙 V)
  · rintro ⟨s, hs⟩ B h
    exact ⟨h ≫ s, by simp [Category.assoc, hs]⟩

theorem unique_lifts_iff_inverse :
    (∀ (B : C) (h : B ⟶ V), ∃! k : B ⟶ E, k ≫ p = h) ↔
    ∃ s : V ⟶ E, s ≫ p = 𝟙 V ∧ p ≫ s = 𝟙 E := by
  constructor
  · intro H
    obtain ⟨s, hs, _⟩ := H V (𝟙 V)
    obtain ⟨k, _, hk⟩ := H E p
    have a : (p ≫ s) ≫ p = p := by simp [Category.assoc, hs]
    exact ⟨s, hs, (hk _ a).trans (hk (𝟙 E) (by simp)).symm⟩
  · rintro ⟨s, hs, ht⟩ B h
    refine ⟨h ≫ s, ?_, ?_⟩
    · change (h ≫ s) ≫ p = h
      simp [Category.assoc, hs]
    · intro k hk
      change k ≫ p = h at hk
      rw [← hk, Category.assoc, ht, Category.comp_id]
#print axioms lifts_iff_split
#print axioms unique_lifts_iff_inverse
end EvidenceReflection
