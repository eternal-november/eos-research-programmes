import Mathlib

open CategoryTheory
universe u v w z

namespace PartialDeclarations
variable {C : Type u} [Category.{v} C]
def Accepts {A : Type w} (W : A → C) (X : C) : Prop :=
  ∃ a, Nonempty (W a ⟶ X)

theorem support_containment {A : Type w} {B : Type z} (W : A → C) (V : B → C) :
    (∀ X : C, Accepts W X → Accepts V X) ↔ ∀ a, ∃ b, Nonempty (V b ⟶ W a) := by
  constructor
  · intro h a
    exact h (W a) ⟨a, ⟨𝟙 _⟩⟩
  · rintro h X ⟨a, ⟨f⟩⟩
    obtain ⟨b, ⟨g⟩⟩ := h a
    exact ⟨b, ⟨g ≫ f⟩⟩

theorem restriction_support (L T : C) :
    (∀ X : C, Nonempty (L ⟶ X) → Nonempty (T ⟶ X)) ↔ Nonempty (T ⟶ L) := by
  constructor
  · intro h
    exact h L ⟨𝟙 _⟩
  · rintro ⟨s⟩ X ⟨f⟩
    exact ⟨s ≫ f⟩

theorem supplied_extension {L T : C} (p : L ⟶ T) :
    (∀ (X : C) (g : L ⟶ X), ∃ h : T ⟶ X, p ≫ h = g) ↔
    ∃ s : T ⟶ L, p ≫ s = 𝟙 L := by
  constructor
  · intro h
    exact h L (𝟙 L)
  · rintro ⟨s, hs⟩ X g
    refine ⟨s ≫ g, ?_⟩
    rw [← Category.assoc, hs, Category.id_comp]

theorem terminal_extension_iso {L T : C} (p : L ⟶ T) (t : Limits.IsTerminal T)
    (h : ∀ (X : C) (g : L ⟶ X), ∃ k : T ⟶ X, p ≫ k = g) : IsIso p := by
  obtain ⟨s, hs⟩ := (supplied_extension p).mp h
  exact ⟨⟨s, hs, t.hom_ext _ _⟩⟩

theorem finite_test_criterion {A : Type w} {B : Type z} (W : A → C) (V : B → C)
    (F : C → Prop) (Q : A → C → Prop)
    (isTest : ∀ a Y, Q a Y → F Y)
    (quot : ∀ a Y, Q a Y → Nonempty (W a ⟶ Y))
    (factors : ∀ a X, F X → (W a ⟶ X) → ∃ Y, Q a Y ∧ Nonempty (Y ⟶ X)) :
    (∀ X, F X → Accepts W X → Accepts V X) ↔
    ∀ a Y, Q a Y → Accepts V Y := by
  constructor
  · intro h a Y hY
    exact h Y (isTest a Y hY) ⟨a, quot a Y hY⟩
  · rintro h X hX ⟨a, ⟨f⟩⟩
    obtain ⟨Y, hY, ⟨g⟩⟩ := factors a X hX f
    obtain ⟨b, ⟨k⟩⟩ := h a Y hY
    exact ⟨b, ⟨k ≫ g⟩⟩

theorem common_bad_index {I : Type u} {B : Type v} [Nonempty I]
    (D : I → B → Prop)
    (refine : ∀ i j : I, ∃ k, ∀ b, D k b → D i b ∧ D j b)
    (s : Finset B) (h : ∀ b ∈ s, ∃ i, ¬ D i b) :
    ∃ i, ∀ b ∈ s, ¬ D i b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Classical.arbitrary _, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨i, hi⟩ := h b (Finset.mem_insert_self ..)
    obtain ⟨j, hj⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    obtain ⟨k, hk⟩ := refine i j
    refine ⟨k, ?_⟩
    intro a ha hka
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hi (hk _ hka).1
    · exact hj _ ha (hk _ hka).2

theorem finite_tags_no_escape {I : Type u} {B : Type v} [Nonempty I] [Fintype B]
    (D : I → B → Prop)
    (refine : ∀ i j : I, ∃ k, ∀ b, D k b → D i b ∧ D j b) :
    (∀ i, ∃ b, D i b) ↔ ∃ b, ∀ i, D i b := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨i, hi⟩ := common_bad_index D refine Finset.univ (fun b _ => hn b)
    obtain ⟨b, hb⟩ := h i
    exact hi b (Finset.mem_univ b) hb
  · rintro ⟨b, hb⟩ i
    exact ⟨b, hb i⟩
end PartialDeclarations
