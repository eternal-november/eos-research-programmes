import Mathlib
noncomputable section
namespace Joint

theorem equal_marginal_tv (p q a b : ℝ) :
    (|(1-a-b+p)-(1-a-b+q)| + |(b-p)-(b-q)| +
      |(a-p)-(a-q)| + |p-q|)/2 = 2*|p-q| := by
  rw [show (1-a-b+p)-(1-a-b+q) = p-q by ring,
      show (b-p)-(b-q) = -(p-q) by ring,
      show (a-p)-(a-q) = -(p-q) by ring, abs_neg]
  ring

theorem changed_membership_lower
    (joint diagonal other : ℝ) (mass : ℝ)
    (h : diagonal=mass) (j : other=mass) (hj : diagonal+other≤joint) :
    2*mass≤joint := by linarith

theorem certified_union (n a b c : ℕ)
    (q : c≤a+b) (q' : c≤n) : c ≤ min (a+b) n := by
  exact le_min q q'

theorem contract_cost {α : Type} [PseudoMetricSpace α] (a b c : α)
    (w : ℝ) (w0 : 0≤w) :
    w*dist a c ≤ w*dist a b+w*dist b c := by
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle a b c) w0

#print axioms equal_marginal_tv
#print axioms changed_membership_lower
#print axioms certified_union
#print axioms contract_cost
end Joint
