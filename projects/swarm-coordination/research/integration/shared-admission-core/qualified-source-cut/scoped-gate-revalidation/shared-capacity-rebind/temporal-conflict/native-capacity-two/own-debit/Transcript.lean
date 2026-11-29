import Mathlib

namespace SwarmTranscript

/--
A transcript is all the new admissible evidence at the decision.
The transport contract says (i) a saturated cut yields the empty trace,
(ii) any nonempty trace costs at least one minimum frame,
and (iii) the recorded cost is still live when acting.
The last two are assumptions about the transport, not conclusions
about a scheduler or an unmodeled side channel.
-/
structure Cut (Payload : Type) where
  live : Nat
  spent : Nat
  output : List Payload

def admits (cap duty : Nat) (x : Cut Payload) : Prop :=
  x.live + x.spent + duty ≤ cap

theorem no_help_in_middle
    (cap duty minFrame : Nat)
    (positive : 0 < duty)
    (low high : Cut Payload)
    (saturated : high.live = cap)
    (censored : high.output = [])
    (frame : low.output ≠ [] → minFrame ≤ low.spent)
    (middle : cap < low.live + minFrame + duty)
    (selectMain : List Payload → Bool)
    (safeLow : selectMain low.output = true → admits cap duty low)
    (safeHigh : selectMain high.output = true → admits cap duty high) :
    selectMain low.output = false := by
  cases h : selectMain low.output with
  | false => rfl
  | true =>
    have ne : low.output ≠ [] := by
      intro z
      have z' : selectMain high.output = true := by simpa [censored,z] using h
      have bad := safeHigh z'
      simp [admits,saturated] at bad
      omega
    have a := frame ne
    have b := safeLow h
    simp [admits] at b
    omega

theorem no_help_if_low_can_be_silent
    (cap duty : Nat) (positive : 0 < duty)
    (lowDrop high : Cut Payload)
    (saturated : high.live = cap)
    (sameOutput : lowDrop.output = high.output)
    (selectMain : List Payload → Bool)
    (safeHigh : selectMain high.output = true → admits cap duty high) :
    selectMain lowDrop.output = false := by
  cases h : selectMain lowDrop.output with
  | false => rfl
  | true =>
    have b := safeHigh (by simpa [sameOutput] using h)
    simp [admits,saturated] at b
    omega

theorem minimum_frame_suffices_in_low
    (cap duty minFrame load : Nat)
    (h : load + minFrame + duty ≤ cap)
    (payload : Payload) :
    admits cap duty (Cut.mk load minFrame [payload]) := h

/-- A history before a bridge cut and one after it can have the
same exported callback but disagree even after all expected
message costs are already listed in the journal. -/
theorem stale_callback_must_refuse
    (cap d : Nat) (positive : 0 < d)
    (thenNow : Cut Payload) (other : Cut Payload)
    (high : other.live = cap)
    (eq : thenNow.output = other.output)
    (sel : List Payload → Bool)
    (requireHigh : sel other.output = true → admits cap d other) :
    sel thenNow.output = false :=
  no_help_if_low_can_be_silent cap d positive thenNow other high eq sel requireHigh

end SwarmTranscript
