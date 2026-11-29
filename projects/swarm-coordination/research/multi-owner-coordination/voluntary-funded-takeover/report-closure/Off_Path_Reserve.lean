import Mathlib
namespace OffPathReserve
theorem monotoneBinary (lo hi pL pH xH : Int)
    (h : lo < hi) (binary : xH = 0 ∨ xH = 1)
    (lIC : lo - pL ≥ lo*xH - pH)
    (hIC : hi*xH - pH ≥ hi - pL) : xH = 1 := by
  rcases binary with z | o
  · subst xH
    simp at lIC hIC
    omega
  · exact o

theorem deficitEvenOffPath (vL cH pLL pLH qLH qHH : Int)
    (lowCharge : pLL ≤ vL) (highFee : cH ≤ qHH)
    (bl : pLL ≤ pLH) (bh : pLH ≤ pLL)
    (sl : qLH ≤ qHH) (sh : qHH ≤ qLH) :
    cH-vL ≤ qLH-pLH := by omega

theorem otherCountPolicy (n k total : Nat) (hn : total ≤ n) :
    (if total ≤ k+1 then total else 0) ≤ min n (k+1) := by
  split_ifs with h
  · exact le_min hn h
  · exact Nat.zero_le _

#print axioms monotoneBinary
#print axioms deficitEvenOffPath
#print axioms otherCountPolicy
end OffPathReserve
