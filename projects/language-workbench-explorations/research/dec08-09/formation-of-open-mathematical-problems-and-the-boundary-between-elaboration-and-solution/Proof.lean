import Mathlib

open CategoryTheory

universe u v w w'
namespace FormationSemantics

variable {C : Type u} [Category.{v} C] {Γ : C}

def Support {A : Type w} (E : A → C) (p : ∀ a, E a ⟶ Γ)
    {T : C} (x : T ⟶ Γ) : Prop :=
  ∃ a, ∃ t : T ⟶ E a, t ≫ p a = x

theorem support_inclusion {A : Type w} {B : Type w'} (E : A → C) (p : ∀ a, E a ⟶ Γ)
    (F : B → C) (q : ∀ b, F b ⟶ Γ) :
    (∀ (T : C) (x : T ⟶ Γ), Support E p x → Support F q x) ↔
    (∀ a, Support F q (p a)) := by
  constructor
  · intro h a
    exact h (E a) (p a) ⟨a, 𝟙 _, Category.id_comp _⟩
  · rintro h T x ⟨a,t,ht⟩
    obtain ⟨b,k,hk⟩ := h a
    exact ⟨b,t ≫ k, by rw [Category.assoc,hk,ht]⟩

theorem principal_support {A : Type w} (E : A → C) (p : ∀ a, E a ⟶ Γ)
    {M : C} (m : M ⟶ Γ) [Mono m] :
    (∀ (T : C) (x : T ⟶ Γ),
      Support E p x ↔ ∃ h : T ⟶ M, h ≫ m = x) ↔
      ((∀ a, ∃ h : E a ⟶ M, h ≫ m = p a) ∧ Support E p m) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a
      exact (h (E a) (p a)).mp ⟨a, 𝟙 _, Category.id_comp _⟩
    · exact (h M m).mpr ⟨𝟙 _,Category.id_comp _⟩
  · rintro ⟨hp,⟨a,s,hs⟩⟩ T x
    constructor
    · rintro ⟨b,f,hf⟩
      obtain ⟨g,hg⟩ := hp b
      exact ⟨f ≫ g, by rw [Category.assoc,hg,hf]⟩
    · rintro ⟨f,hf⟩
      exact ⟨a,f ≫ s, by rw [Category.assoc,hs,hf]⟩

theorem split_of_principal_witness {E M : C} (m : M ⟶ Γ) [Mono m]
    (e : E ⟶ M) (s : M ⟶ E) (h : s ≫ e ≫ m = m) :
    s ≫ e = 𝟙 M := by
  apply (cancel_mono m).mp
  simpa [Category.assoc] using h

theorem actual_solves_all_formation {F S : C} (q : S ⟶ F) :
    (∀ (T : C) (t : T ⟶ F), ∃ s : T ⟶ S, s ≫ q = t) ↔
    (∃ r : F ⟶ S, r ≫ q = 𝟙 F) := by
  constructor
  · intro h; exact h F (𝟙 F)
  · rintro ⟨r,hr⟩ T t
    exact ⟨t ≫ r,by rw [Category.assoc,hr,Category.comp_id]⟩

theorem solution_support {A : Type w} (E S : A → C)
    (p : ∀ a, E a ⟶ Γ) (q : ∀ a, S a ⟶ E a) :
    (∀ (T : C) (x : T ⟶ Γ),
      Support E p x ↔ Support S (fun b => q b ≫ p b) x) ↔
    (∀ a, ∃ b, ∃ t : E a ⟶ S b, t ≫ q b ≫ p b = p a) := by
  constructor
  · intro h a
    exact (h _ _).mp ⟨a,𝟙 _,Category.id_comp _⟩
  · intro h T x
    constructor
    · exact (support_inclusion E p S (fun b => q b ≫ p b)).mpr h T x
    · rintro ⟨a,t,ht⟩
      exact ⟨a,t ≫ q a,by simpa only [Category.assoc] using ht⟩

end FormationSemantics
