import Mathlib
noncomputable section
namespace BinaryBridge

theorem abs_pair_cost (x p q : ℝ) :
    |x-p|+|x-q| = max |2*x-p-q| |p-q| := by
  rcases le_total x p with xp|px <;> rcases le_total x q with xq|qx
  · have h : |p-q| ≤ -(2*x-p-q) := (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr xp),abs_of_nonpos (sub_nonpos.mpr xq),
        abs_of_nonpos (by linarith : 2*x-p-q ≤ 0),max_eq_left h]
    ring
  · have h : |2*x-p-q| ≤ p-q := (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr xp),abs_of_nonneg (sub_nonneg.mpr qx),
        abs_of_nonneg (by linarith : 0 ≤ p-q),max_eq_right h]
    ring
  · have h : |2*x-p-q| ≤ q-p := (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr px),abs_of_nonpos (sub_nonpos.mpr xq),
        abs_of_nonpos (by linarith : p-q ≤ 0)]
    rw [show -(p-q) = q-p by ring, max_eq_right h]
    ring
  · have h : |p-q| ≤ 2*x-p-q := (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr px),abs_of_nonneg (sub_nonneg.mpr qx),
        abs_of_nonneg (by linarith : 0 ≤ 2*x-p-q),max_eq_left h]
    ring

theorem windows (p q r s e f : ℝ) :
    (∃ x : ℝ, |x-p|+|x-q| ≤ e ∧ |x-r|+|x-s| ≤ f) ↔
    |p-q| ≤ e ∧ |r-s| ≤ f ∧ |p+q-r-s| ≤ e+f := by
  constructor
  · rintro ⟨x,h,j⟩
    rw [abs_pair_cost] at h j
    have ⟨h₁,h₂⟩ := max_le_iff.mp h
    have ⟨j₁,j₂⟩ := max_le_iff.mp j
    obtain ⟨ha,hb⟩ := abs_le.mp h₁
    obtain ⟨ja,jb⟩ := abs_le.mp j₁
    exact ⟨h₂,j₂,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h,j,hj⟩
    obtain ⟨ha,hb⟩ := abs_le.mp hj
    have ep : 0 ≤ e := (abs_nonneg _).trans h
    have fp : 0 ≤ f := (abs_nonneg _).trans j
    let z := max (p+q-e) (r+s-f)
    have zl := le_max_left (p+q-e) (r+s-f)
    have zr := le_max_right (p+q-e) (r+s-f)
    have zp : z ≤ p+q+e := max_le (by linarith) (by linarith)
    have zq : z ≤ r+s+f := max_le (by linarith) (by linarith)
    refine ⟨z/2,?_,?_⟩ <;> rw [abs_pair_cost,max_le_iff]
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,h⟩
    · exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,j⟩

#print axioms abs_pair_cost
#print axioms windows
end BinaryBridge
