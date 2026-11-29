import Mathlib
noncomputable section
namespace Dwell
def hi (T k : ℝ) := (T^2 + 2*T*k - k^2)/4
def lo (T k : ℝ) := (-T^2 + 2*T*k + k^2)/4
def cap (T t : ℝ) := Real.sqrt (T^2+3-2*t)-1
def selected (s T t : ℝ) := min s (cap T t)

theorem root_data (T t : ℝ) (ht : t ≤ 1) :
    0 ≤ cap T t ∧ (cap T t)^2 + 2*(cap T t) = T^2+2-2*t := by
  have cn : 0 ≤ T^2+3-2*t := by nlinarith [sq_nonneg T]
  have eq := Real.sq_sqrt cn
  have nn := Real.sqrt_nonneg (T^2+3-2*t)
  unfold cap
  constructor <;> nlinarith [sq_nonneg T]

theorem dominates (s T t k : ℝ)
    (sT : s ≤ T) (ht : t ≤ 1) (ks : k ≤ s)
    (lowHigh : lo T k + (k+t-1) ≤ hi T k) :
    hi s k + hi T k ≤ hi s (selected s T t) + hi T (selected s T t) := by
  have ⟨c0,ceq⟩ := root_data T t ht
  have bk : k ≤ cap T t := by
    by_contra! h
    have hh : 0 < (k - cap T t)*(k+cap T t+2) :=
      mul_pos (sub_pos.mpr h) (by linarith)
    unfold lo hi at lowHigh
    nlinarith
  have kq : k ≤ selected s T t := le_min ks bk
  have qs : selected s T t ≤ s := min_le_left _ _
  have hp : 0 ≤ (selected s T t-k)*(s+T-selected s T t-k) :=
    mul_nonneg (sub_nonneg.mpr kq) (by linarith)
  unfold hi
  nlinarith

theorem selected_fits (s T t : ℝ) (s0 : 0 ≤ s)
    (sT : s ≤ T) (ht : t ≤ 1) :
    lo T (selected s T t) + max 0 ((selected s T t)+t-1)
       ≤ hi T (selected s T t) := by
  have ⟨c0,ceq⟩ := root_data T t ht
  have q0 : 0 ≤ selected s T t := le_min s0 c0
  have qs : selected s T t ≤ s := min_le_left _ _
  have qc : selected s T t ≤ cap T t := min_le_right _ _
  have h1 : 0 ≤ (T-selected s T t)*(T+selected s T t) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (cap T t-selected s T t)*(cap T t+selected s T t+2) :=
    mul_nonneg (sub_nonneg.mpr qc) (by linarith)
  unfold lo hi
  by_cases h : 0 ≤ selected s T t+t-1
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
    nlinarith

#print axioms dominates
#print axioms selected_fits
end Dwell
