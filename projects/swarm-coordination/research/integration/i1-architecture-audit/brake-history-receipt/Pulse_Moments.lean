import Mathlib

namespace BrakeHistory

def Invariant (t d g sum : Int) : Prop := g = (2*t-1)*d - 2*sum

theorem start : Invariant 0 0 0 0 := by norm_num [Invariant]

/-- A pulse of signed size s changes f-p by s and the doubled gap
by twice the previous speed difference plus s. -/
theorem advance (t d g sum s : Int) (h : Invariant t d g sum) :
    Invariant (t+1) (d+s) (g+2*d+s) (sum+t*s) := by
  unfold Invariant at *
  rw [h]
  ring

theorem read_at_stop (t gap sum : Int) (h : Invariant t 0 gap sum) :
    gap = -2*sum := by simpa [Invariant] using h

def change (plusNext minusNext : Int) : Option (Bool × Int) → Int
  | none => 0
  | some (true,t) => t - plusNext
  | some (false,t) => minusNext - t

def valid (plusNext minusNext : Int) : Option (Bool × Int) → Prop
  | none => True
  | some (true,t) => t < plusNext
  | some (false,t) => t < minusNext

/-- Equal final gap shifts distinguish every productive one-erasure cut
and its side; ineffective erasures belong to none. -/
theorem one_erasure (p f : Int) {a b : Option (Bool × Int)}
    (ha : valid p f a) (hb : valid p f b) (h : change p f a = change p f b) :
    a = b := by
  rcases a with _ | ⟨i,t⟩ <;> rcases b with _ | ⟨j,u⟩
  · rfl
  · cases j <;> simp [valid, change] at * <;> omega
  · cases i <;> simp [valid, change] at * <;> omega
  · cases i <;> cases j <;> simp [valid,change] at * <;> omega

end BrakeHistory
