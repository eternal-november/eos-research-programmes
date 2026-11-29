import Mathlib

def legal (p f : Int) (a : Int) : Prop :=
  a = 0 ∨ (a = 1 ∧ 0 < p) ∨ (a = -1 ∧ 0 < f)
def delta (p f g a : Int) := g + 2*(f-p)+a
def gapOK (g : Int) : Prop := -1 ≤ g ∧ g ≤ 1

theorem first_pulse (a : Int) (l : legal 1 1 a)
    (s : gapOK (delta 1 1 (-1) a)) : a = 0 ∨ a = 1 := by
  unfold legal at l
  unfold gapOK delta at s
  omega

theorem second_pulse (a : Int) (l : legal 0 1 a)
    (s : gapOK (delta 0 1 0 a)) : a = -1 := by
  unfold legal at l
  unfold gapOK delta at s
  omega

theorem successful_pair :
    delta 1 1 (-1) 1 = 0 ∧ delta 0 1 0 (-1) = 1 := by decide

-- A certified adjacent pair must be available along every possible idle prefix.
-- No topology or observation model is assumed in the strategy theorem:
-- next is the entire set of setwise available starts at a prefix cell.
theorem earliest_pair {W : Type} (available : W → Nat → Prop)
    (certified : W → Nat → Prop) (H : Nat)
    (sound : ∀ w t, certified w t → available w t ∧ available w (t+1))
    (win : ∀ w, ∃ t, t+1 < H ∧ certified w t)
    (w : W) :
    ∃ t, t+1 < H ∧ certified w t ∧
      (∀ u, u < t → ¬certified w u) ∧
      available w t ∧ available w (t+1) := by
  classical
  let P := fun t => t+1 < H ∧ certified w t
  have ex : ∃ t, P t := win w
  have ar := Nat.find_spec ex
  refine ⟨Nat.find ex, ar.1, ar.2, ?_, (sound w _ ar.2).1, (sound w _ ar.2).2⟩
  intro u hu h
  exact (Nat.find_min ex hu) ⟨by omega, h⟩

-- i counts idle transitions since the first pulse. Before the second
-- pulse, the signed sampled gap is g + (2*i+1)*a.
theorem sampled_window (g lo hi a d i : Int)
    (signed : a = 1 ∨ a = -1) (bounds : lo ≤ g ∧ g ≤ hi)
    (initialToFinal : lo ≤ g + 2*d*a ∧ g + 2*d*a ≤ hi)
    (range : 0 ≤ i ∧ i < d) :
    lo ≤ g + (2*i+1)*a ∧ g + (2*i+1)*a ≤ hi := by
  rcases signed with h | h
  · subst a
    constructor <;> omega
  · subst a
    constructor <;> omega

theorem after_second (g a d : Int) :
    (g + (2*(d-1)+1)*a) + 2*a - a = g + 2*d*a := by ring

#print axioms sampled_window
#print axioms after_second
#print axioms first_pulse
#print axioms second_pulse
#print axioms successful_pair
#print axioms earliest_pair
