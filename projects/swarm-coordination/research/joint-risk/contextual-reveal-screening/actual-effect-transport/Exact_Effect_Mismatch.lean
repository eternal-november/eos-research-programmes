import Mathlib

namespace ExactEffectMismatch
variable {W A : Type*} [Fintype W] [DecidableEq A]

def weight (q : W → ℚ) (effect : W → A) (test : W → A → Bool) : ℚ :=
  ∑ w, if test w (effect w) then q w else 0

def mismatch (q : W → ℚ) (a b : W → A) : ℚ :=
  ∑ w, if a w = b w then 0 else q w

/-- An exact bound for downstream observations that retain the old witness. -/
theorem event_gap (q : W → ℚ) (hq : ∀ w, 0 ≤ q w) (a b : W → A)
    (test : W → A → Bool) :
    weight q a test - weight q b test ≤ mismatch q a b := by
  simp only [weight, mismatch, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases same : a w = b w
  · simp [same]
  · simp only [same, ite_false]
    cases ha : test w (a w) <;> cases hb : test w (b w) <;> simp_all

theorem attained (q : W → ℚ) (a b : W → A) :
    ∃ test, weight q a test - weight q b test = mismatch q a b := by
  classical
  let test := fun w x => decide (a w ≠ b w ∧ x = a w)
  refine ⟨test, ?_⟩
  simp only [weight, mismatch, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases same : a w = b w
  · simp [test,same]
  · simp [test,same,Ne.symm same]

end ExactEffectMismatch
