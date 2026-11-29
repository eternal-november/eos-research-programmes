import Mathlib
namespace Admission

def profiles (s : Finset ℚ) (p q : ℚ) : Prop := q ∈ s ∧ p ≤ q

theorem exact_threshold_export_separates (S : Finset ℚ)
    (encode : ℚ → E) (decode : E → ℚ → Bool)
    (h : ∀ p ∈ S, ∀ q ∈ S, decode (encode p) q = decide (p ≤ q)) :
    Set.InjOn encode (↑S : Set ℚ) := by
  intro p hp q hq e
  have hp' : p ∈ S := hp
  have hq' : q ∈ S := hq
  have a := h p hp' p hp'
  have b := h q hq' p hp'
  have c := h q hq' q hq'
  have d := h p hp' q hq'
  rw [e] at a d
  have x : decide (q ≤ p) = true := by simpa using b.symm.trans a
  have y : decide (p ≤ q) = true := by simpa using d.symm.trans c
  exact le_antisymm (of_decide_eq_true y) (of_decide_eq_true x)

theorem odds_score_strict {lo hi a b : ℚ} (h : 0 < hi - lo)
    (ha : 0 ≤ a) (hab : a < b) :
    lo + (hi-lo)*(a/(1+a)) < lo + (hi-lo)*(b/(1+b)) := by
  have o : a/(1+a) < b/(1+b) := by
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  linarith [mul_lt_mul_of_pos_left o h]

#print axioms exact_threshold_export_separates
#print axioms odds_score_strict
end Admission
