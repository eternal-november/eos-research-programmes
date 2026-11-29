import Mathlib
namespace RiskPort
open Finset

def bit (b : Bool) : ℚ := if b then 1 else 0

theorem point_score (old new : Bool) :
    bit (old || new) = bit old + bit (!old && new) := by
  cases old <;> cases new <;> norm_num [bit]

theorem exact_increment {X : Type*} (S : Finset X) (w : X → ℚ)
    (old added : X → Bool) :
    ∑ x ∈ S, w x * bit (old x || added x) =
      (∑ x ∈ S, w x * bit (old x)) +
      (∑ x ∈ S, w x * bit (!old x && added x)) := by
  simp_rw [point_score, mul_add, sum_add_distrib]

theorem containment_certificate {X : Type*} (S : Finset X) (w : X → ℚ)
    (old added : X → Bool)
    (covered : ∀ x ∈ S, added x = true → old x = true) :
    ∑ x ∈ S, w x * bit (old x || added x) = ∑ x ∈ S, w x * bit (old x) := by
  apply sum_congr rfl
  intro x hx
  cases h : added x
  · simp
  · simp [covered x hx h]

def feasible (m a b j : ℚ) :=
  0 ≤ j ∧ 0 ≤ a-j ∧ 0 ≤ b-j ∧ 0 ≤ m-a-b+j

theorem overlap_interval (m a b j : ℚ) :
    feasible m a b j ↔ max 0 (a+b-m) ≤ j ∧ j ≤ min a b := by
  simp only [feasible, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨h1,h4⟩,h2,h3⟩
    exact ⟨h1,by linarith,by linarith,by linarith⟩

theorem exact_marginal_upper (m a b : ℚ) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (ha : a ≤ m) (hb : b ≤ m) :
    (∀ j, feasible m a b j → a+b-j ≤ min m (a+b)) ∧
    ∃ j, feasible m a b j ∧ a+b-j = min m (a+b) := by
  constructor
  · intro j h
    have h' := (overlap_interval m a b j).mp h
    have h0 : 0 ≤ j := le_trans (le_max_left _ _) h'.1
    have hm : a+b-m ≤ j := le_trans (le_max_right _ _) h'.1
    exact le_min (by linarith) (by linarith)
  · refine ⟨max 0 (a+b-m), (overlap_interval m a b _).mpr ⟨le_rfl,?_⟩,?_⟩
    · exact le_min (max_le ha0 (by linarith)) (max_le hb0 (by linarith))
    · by_cases h : a+b ≤ m
      · rw [max_eq_left (by linarith),min_eq_right h]
        simp
      · have hm : m ≤ a+b := le_of_not_ge h
        rw [max_eq_right (by linarith),min_eq_left hm]
        ring

end RiskPort
