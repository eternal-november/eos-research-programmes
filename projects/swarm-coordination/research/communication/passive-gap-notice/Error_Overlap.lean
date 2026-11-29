import Mathlib
namespace PassiveGap

theorem common_view_iff_center_possible (E : Set ℝ) (d : ℝ)
    (sym : ∀ x ∈ E, -x ∈ E)
    (mid : ∀ x ∈ E, ∀ y ∈ E, (x+y)/2 ∈ E) :
    (∃ y, y-d ∈ E ∧ y+d ∈ E) ↔ d ∈ E := by
  constructor
  · rintro ⟨y,ha,hb⟩
    have h := mid (y+d) hb (-(y-d)) (sym (y-d) ha)
    convert h using 1; ring
  · intro hd
    refine ⟨0,?_,?_⟩
    · simpa using sym d hd
    · simpa using hd

theorem timely_pairs_have_opposite_slopes
    {a k dt e f : ℝ} (h : k < a) (dtp : 0 < dt)
    (drift : |f-e| ≤ k*dt) :
    0 < a*dt+f-e ∧ -a*dt+f-e < 0 := by
  have hb := (abs_le.mp drift)
  have hs : k*dt < a*dt := mul_lt_mul_of_pos_right h dtp
  constructor <;> linarith [hb.1,hb.2]

#print axioms common_view_iff_center_possible
#print axioms timely_pairs_have_opposite_slopes
end PassiveGap
