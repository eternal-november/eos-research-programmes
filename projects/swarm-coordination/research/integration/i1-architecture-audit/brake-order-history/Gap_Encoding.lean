import Mathlib

namespace GapEncoding

def shift (p n : Int) (lost : Bool × Bool) : Int :=
  (if lost.2 then n else 0) - (if lost.1 then p else 0)

theorem injective_of_ne (p n : Int) (hp : 0 < p) (hn : 0 < n) (hne : p ≠ n) :
    Function.Injective (shift p n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  cases a <;> cases b <;> cases c <;> cases d <;> simp [shift] at * <;> omega

theorem alias_if_equal (p : Int) : shift p p (false,false) = shift p p (true,true) := by
  simp [shift]

theorem strict_decoding_margin (a b y ε : ℝ) (h : 2*ε < |a-b|)
    (ha : |a-y| ≤ ε) (hb : |b-y| ≤ ε) : False := by
  have h₁ := abs_add_le (a-y) (y-b)
  rw [show a - y + (y-b) = a-b by ring] at h₁
  have t : |y-b| ≤ ε := by simpa [abs_sub_comm] using hb
  linarith

end GapEncoding
