import Mathlib

namespace ExtremePair

-- The two extreme candidates already meet their own non-shared guards.
-- This lemma is just the shared rolling debit comparison.
theorem orient (oldA oldB minA maxB span : ℤ)
    (unitsA unitsB oldDebit newDebit credit : ℕ)
    (low : minA ≤ oldA) (high : oldB ≤ maxB)
    (nonincrease : newDebit ≤ oldDebit)
    (oldWorks : span < oldB-oldA ∨ unitsA+unitsB+oldDebit ≤ credit) :
    span < maxB-minA ∨ unitsA+unitsB+newDebit ≤ credit := by
  rcases oldWorks with gap | budget
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ExtremePair
