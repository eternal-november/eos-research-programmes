import Mathlib
noncomputable section
namespace Divisible
def lo (k : ℝ) := (-1 + 2*k + k^2)/4
def hi (k : ℝ) := (1 + 2*k - k^2)/4
def r : ℝ := Real.sqrt 2 - 1

theorem r_data : 0 ≤ r ∧ r ≤ 1 ∧ r^2 + 2*r = 1 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold r
  constructor
  · nlinarith
  · constructor <;> nlinarith

theorem common_upper (k a y : ℝ) (hk : k ≤ 1)
    (pre : a ≤ hi k) (early : y ≤ a + hi k)
    (late : a + lo k + k ≤ y) : y ≤ 2*r := by
  have ⟨hr0,hr1,hr⟩ := r_data
  have hkq : k^2 + 2*k ≤ 1 := by
    unfold hi at early
    unfold lo at late
    linarith
  have kr : k ≤ r := by
    by_contra! h
    have hprod : 0 < (k-r)*(k+r+2) :=
      mul_pos (sub_pos.mpr h) (by linarith)
    nlinarith
  have hp : 0 ≤ (r-k)*(2-r-k) :=
    mul_nonneg (sub_nonneg.mpr kr) (by linarith)
  unfold hi at pre early
  nlinarith

theorem common_boundary : 2*r = hi r + hi r ∧
    2*r = hi r + lo r + r := by
  have ⟨_,_,hr⟩ := r_data
  unfold hi lo
  constructor <;> nlinarith

-- Before disclosure a shared allocation cannot exceed the slower
-- initial speed on either physical body in the reflected histories.
theorem total_suffix_need (S a b1 b2 rest : ℝ)
    (first : b1 ≤ (S-a)/2) (second : b2 ≤ (S-a)/2)
    (total : S ≤ b1 + b2 + rest) : a ≤ rest := by linarith

def lateMin (t : ℝ) : ℝ :=
    (-t^2 + 2*t - 1/2) + (2*t - 1) + (t^2 - 1/2)

theorem terminal_notice (t : ℝ) : lateMin t ≤ 1 ↔ t ≤ 3/4 := by
  unfold lateMin
  constructor <;> intro h <;> nlinarith

#print axioms terminal_notice
#print axioms common_upper
#print axioms common_boundary
#print axioms total_suffix_need
end Divisible
