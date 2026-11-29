import Std
namespace TimedSelection

structure Window where
  lo : Nat
  hi : Nat
  valid : lo < hi

def active (r : Window) (t : Nat) : Bool := decide (r.lo ≤ t ∧ t < r.hi)

-- Winner's rank in a fixed list; none means unserved.
def winner : List Window → Nat → Option Nat
  | [], _ => none
  | r :: rs, t => if active r t then some 0 else (winner rs t).map Nat.succ

-- A certificate for the currently selected rank. None means no future cut
-- changes that rank in the supplied schedule.
def boundary : List Window → Nat → Option Nat
  | [], _ => none
  | r :: rs, t =>
      if active r t then some r.hi else if t < r.lo then
        some (min r.lo ((boundary rs t).getD r.lo))
      else boundary rs t

theorem certificate (rs : List Window) (t : Nat) :
    (∀ c, boundary rs t = some c →
      t < c ∧ winner rs c ≠ winner rs t ∧
        ∀ k, t ≤ k → k < c → winner rs k = winner rs t) ∧
    (boundary rs t = none → ∀ k, t ≤ k → winner rs k = winner rs t) := by
  induction rs with
  | nil => simp [boundary, winner]
  | cons r rs ih =>
    by_cases hr : active r t = true
    · have ht : r.lo ≤ t ∧ t < r.hi := of_decide_eq_true hr
      constructor
      · intro c hc
        have he : r.hi = c := by simpa [boundary, hr] using hc
        subst c
        refine ⟨ht.2, ?_, ?_⟩
        · have hw : active r r.hi = false := by simp [active]
          simp [winner, hw, hr]
        · intro k htk hkc
          have hk : active r k = true := decide_eq_true (by omega)
          simp [winner, hk, hr]
      · simp [boundary, hr]
    · have hrt : active r t = false := Bool.eq_false_iff.mpr hr
      by_cases hf : t < r.lo
      · constructor
        · intro c hc
          have hc' : min r.lo ((boundary rs t).getD r.lo) = c := by simpa [boundary, hrt, hf] using hc
          subst c
          cases he : boundary rs t with
          | none =>
            simp
            refine ⟨hf, ?_, ?_⟩
            · have hstart : active r r.lo = true := decide_eq_true ⟨Nat.le_refl _, r.valid⟩
              simp [winner, hrt, hstart]
              cases winner rs t <;> simp
            · intro k htk hkc
              have hnot : active r k = false := by simp [active]; omega
              rw [winner, winner]
              simp [hnot, hrt, ih.2 he k htk]
          | some a =>
            simp
            have hv := ih.1 a he
            refine ⟨by omega, ?_, ?_⟩
            · by_cases hle : r.lo ≤ a
              · have ha : min r.lo a = r.lo := Nat.min_eq_left hle
                rw [ha]
                have hstart : active r r.lo = true := decide_eq_true ⟨Nat.le_refl _, r.valid⟩
                simp [winner, hrt, hstart]
                cases winner rs t <;> simp
              · have ha : min r.lo a = a := Nat.min_eq_right (by omega)
                rw [ha]
                have hna : active r a = false := by simp [active]; omega
                simp only [winner, hrt, hna, Bool.false_eq_true, ite_false]
                intro hh
                exact hv.2.1 (Option.map_injective (f := Nat.succ) (fun {_ _} h => Nat.succ.inj h) hh)
            · intro k htk hkc
              have hk : active r k = false := by simp [active]; omega
              simp [winner, hk, hrt, hv.2.2 k htk (by omega)]
        · simp [boundary, hrt, hf]
      · have hx : r.hi ≤ t := by
          simp [active] at hrt
          omega
        have never (k : Nat) (hk : t ≤ k) : active r k = false := by simp [active]; omega
        constructor
        · intro c hc
          have he : boundary rs t = some c := by simpa [boundary, hrt, hf] using hc
          have hv := ih.1 c he
          refine ⟨hv.1, ?_, ?_⟩
          · simp only [winner, hrt, never c (by omega), Bool.false_eq_true, ite_false]
            intro hh
            exact hv.2.1 (Option.map_injective (f := Nat.succ) (fun {_ _} h => Nat.succ.inj h) hh)
          · intro k htk hkc
            simp [winner, never k htk, hrt, hv.2.2 k htk hkc]
        · intro h k htk
          have he : boundary rs t = none := by simpa [boundary, hrt, hf] using h
          simp [winner, never k htk, hrt, ih.2 he k htk]
theorem suffix_replacement (p a b : List Window) (t : Nat) (k : Nat)
    (h : winner p t = some k) : winner (p ++ a) t = winner (p ++ b) t := by
  induction p generalizing k with
  | nil => simp [winner] at h
  | cons r rs ih =>
    by_cases hr : active r t = true
    · simp [winner, hr]
    · have hx : active r t = false := Bool.eq_false_iff.mpr hr
      cases he : winner rs t with
      | none => simp [winner, hx, he] at h
      | some j =>
        simp only [List.cons_append, winner, hx, Bool.false_eq_true, ite_false]
        rw [ih j he]

-- Selected record and its own interval are literally unchanged, but a
-- prepublished better record becomes active at the next cut.
theorem record_lease_is_not_selector_lease :
    let high : Window := ⟨2, 5, by decide⟩
    let curr : Window := ⟨0, 5, by decide⟩
    active curr 1 = true ∧ active curr 2 = true ∧
      winner [high, curr] 1 = some 1 ∧ winner [high, curr] 2 = some 0 ∧
      boundary [high, curr] 1 = some 2 := by decide

#print axioms certificate
#print axioms suffix_replacement
#print axioms record_lease_is_not_selector_lease
end TimedSelection
