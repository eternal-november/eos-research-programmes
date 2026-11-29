import Mathlib

def endGap (gap delay sign : Int) := gap + 2*delay*sign

def supports (H : List (Int × Int)) (sign : Int) (lo hi : Int) :=
  ∀ row ∈ H, lo ≤ endGap row.1 row.2 sign ∧ endGap row.1 row.2 sign ≤ hi
def A : List (Int × Int) := [(-1,2),(1,1)]
def B : List (Int × Int) := [(-1,1),(1,2)]
theorem separate_marginals (g d : Int) :
    ((∃ q ∈ A, q.1 = g) ↔ ∃ q ∈ B, q.1 = g) ∧
    ((∃ q ∈ A, q.2 = d) ↔ ∃ q ∈ B, q.2 = d) := by
  simp [A,B, or_comm]

theorem opposite_actions :
    supports A 1 (-3) 3 ∧ ¬ supports A (-1) (-3) 3 ∧
    supports B (-1) (-3) 3 ∧ ¬ supports B 1 (-3) 3 := by
  simp [supports,A,B,endGap]

theorem unknown_joint_threshold (M : Int) :
    (supports (A ++ B) 1 (-M) M ∨ supports (A ++ B) (-1) (-M) M) ↔ 5 ≤ M := by
  simp [supports, A, B, endGap]
  omega

#print axioms separate_marginals
#print axioms opposite_actions
#print axioms unknown_joint_threshold
