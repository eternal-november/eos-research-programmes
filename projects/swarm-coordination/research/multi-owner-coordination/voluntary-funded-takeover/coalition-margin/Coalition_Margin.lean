import Mathlib
namespace CoalitionMargin
def jointBetter (s b s' b' : Int) : Prop :=
  s ≤ s' ∧ b ≤ b' ∧ (s < s' ∨ b < b')

theorem equalReward (q q' b : Int)
    (forward : ¬ jointBetter q b q' b)
    (backward : ¬ jointBetter q' b q b) : q=q' := by
  simp [jointBetter] at forward backward
  omega

theorem zeroMarginRigid (v c p q : Int) (buyer : p≤v) (seller : c≤q)
    (g : ¬ jointBetter 0 0 (q-c) (v-p)) : p=v ∧ q=c := by
  by_contra h
  apply g
  constructor
  · omega
  constructor
  · omega
  · omega

theorem bothMarginGain (v c p q d : Int)
    (dpos : 0<d) (buyer : p+d≤v) (seller : c+d≤q) :
    0<q-c ∧ 0<v-p := by omega

theorem allPaidConsume (c v : Int) (h : v<c) : 0<c-v := by omega
#print axioms equalReward
#print axioms zeroMarginRigid
#print axioms bothMarginGain
#print axioms allPaidConsume
end CoalitionMargin
