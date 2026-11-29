import Mathlib
namespace ExceptionRead
variable {Y : Type} [DecidableEq Y]

def notice (predicted sampled : Y) : Bool := decide (sampled ≠ predicted)
def decode (normal erased : Y) (a : Bool) := if a then erased else normal

theorem validSample (normal erased sampled : Y)
    (src : sampled = normal ∨ sampled = erased) :
    decode normal erased (notice normal sampled) = sampled := by
  rcases src with h | h
  · subst sampled
    simp [notice, decode]
  · subst sampled
    by_cases same : erased = normal
    · simp [same, notice, decode]
    · simp [same, notice, decode]

omit [DecidableEq Y] in
theorem lostException (normal erased : Y) (dist : normal ≠ erased) :
    decode normal erased false ≠ erased := by simpa [decode] using dist

theorem noNoticeNeededWhenEqual (normal erased : Y) (h : normal = erased) :
    notice normal erased = false := by simp [notice, h]

#print axioms validSample
#print axioms lostException
#print axioms noNoticeNeededWhenEqual
end ExceptionRead
