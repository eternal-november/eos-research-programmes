import Mathlib

def latest : List Nat → Nat
  | [] => 0
  | t :: ts => max t (latest ts)

theorem latest_spec (xs : List Nat) (a : Nat) (ha : 0 < a) :
    a ≤ latest xs ↔ ∃ t ∈ xs, a ≤ t := by
  induction xs with
  | nil => simp [latest]; omega
  | cons t ts ih =>
    simp only [latest, List.mem_cons]
    constructor
    · intro h
      by_cases h₁ : a ≤ t
      · exact ⟨t, Or.inl rfl, h₁⟩
      · have h₂ : a ≤ latest ts := by omega
        obtain ⟨j, hj, hj'⟩ := ih.mp h₂
        exact ⟨j, Or.inr hj, hj'⟩
    · rintro ⟨j, hj, hj'⟩
      rcases hj with rfl | hj
      · omega
      · have h₂ := ih.mpr ⟨j, hj, hj'⟩
        omega

theorem mark_latest (xs : List Nat) (t : Nat) : latest (t :: xs) = max t (latest xs) := rfl

theorem recent_visit_boundary (r j k w d : Nat)
    (_hj : 0 < j) (hp : j ≤ r) (hd : 0 < d) (hw : d < w) :
    (r - j < k ∧ d < min w (j + k + 1 - r)) ↔ r + d ≤ j + k := by omega

theorem future_query_reflection (xs ys : List Nat) (h : latest xs = latest ys)
    (a : Nat) (ha : 0 < a) :
    (∃ t ∈ xs, a ≤ t) ↔ ∃ t ∈ ys, a ≤ t := by
  rw [← latest_spec xs a ha, ← latest_spec ys a ha, h]
