import Mathlib
namespace ReserveFrontier

theorem tiedBuyerPayments (a b : Int) (lowIC : a ≤ b) (highIC : b ≤ a) : a = b :=
  le_antisymm lowIC highIC

theorem sharpWitness (vl ch d pLL pLH qLH qHH R : Int)
    (bIC : pLL = pLH) (sIC : qLH = qHH)
    (bIR : pLL + d ≤ vl) (sIR : ch + d ≤ qHH)
    (budget : qLH - pLH ≤ R) :
    ch - vl + 2*d ≤ R := by omega

theorem reserveCoversAllThree (cl vl ch vh d : Int)
    (hc : cl ≤ ch) (hv : vl ≤ vh) :
    cl+d-(vl-d) ≤ ch-vl+2*d ∧
    ch+d-(vl-d) = ch-vl+2*d ∧
    ch+d-(vh-d) ≤ ch-vl+2*d := by omega

theorem highTypeMarginObstructions (cl vl ch vh d qLL pHH pLL : Int)
    (sIR : cl+d ≤ qLL) (sNoTrade : qLL ≤ ch)
    (bIR : pHH+d ≤ vh) (bNoTrade : vl ≤ pHH)
    (bIR' : pLL+d ≤ vl) (nonneg : 0 ≤ pLL) :
    d ≤ ch-cl ∧ d ≤ vh-vl ∧ d ≤ vl := by omega

#print axioms sharpWitness
#print axioms reserveCoversAllThree
#print axioms highTypeMarginObstructions
end ReserveFrontier
