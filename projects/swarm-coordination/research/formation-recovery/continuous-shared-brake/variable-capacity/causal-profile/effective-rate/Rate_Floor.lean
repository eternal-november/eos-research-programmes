import Mathlib
namespace RatedAuthority

theorem exact_floor {W : Type} (C : Set W) (cap : W → ℝ) (b u : ℝ)
    (low : ∀ w ∈ C, b ≤ cap w) (attain : ∃ w ∈ C, cap w = b) :
    (∀ w ∈ C, u ≤ cap w) ↔ u ≤ b := by
  constructor
  · intro rule
    obtain ⟨w,hw,eq⟩ := attain
    simpa [eq] using rule w hw
  · intro ub w hw
    exact le_trans ub (low w hw)

theorem floor_refines {W : Type} (C D : Set W) (cap : W → ℝ) (b q : ℝ)
    (sub : D ⊆ C) (lower : ∀ w ∈ C, b ≤ cap w)
    (attain : ∃ w ∈ D, cap w = q) : b ≤ q := by
    obtain ⟨w,hw,e⟩ := attain
    simpa [e] using lower w (sub hw)

-- Equal share of a bounded rate is physically feasible for both bodies when
-- neither balance has crossed zero. This does not establish a local permit.
theorem even_admitted (a c : ℝ) (lo : 0 ≤ a) (hi : a ≤ c) :
    0 ≤ a/2 ∧ a/2+a/2 ≤ c := by
    constructor <;> linarith

#print axioms exact_floor
#print axioms floor_refines
#print axioms even_admitted
end RatedAuthority
