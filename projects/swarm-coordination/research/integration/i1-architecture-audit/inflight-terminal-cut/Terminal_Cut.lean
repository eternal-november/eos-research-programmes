import Mathlib

/-- An ending observation must rule out both prior settlement and the
    future completion of that attempt; it need not retire the duty. -/
def ClosedAbsent {H : Type} (oldCommitted oldMayCommit : H → Prop)
    (compatible : H → Prop) : Prop :=
  ∀ h, compatible h → ¬ oldCommitted h ∧ ¬ oldMayCommit h

theorem absence_not_enough {H : Type}
    (oldCommitted oldMayCommit compatible : H → Prop)
    (h : H) (hist : compatible h) (later : oldMayCommit h) :
    ¬ ClosedAbsent oldCommitted oldMayCommit compatible := by
  intro cert
  exact (cert h hist).2 later

theorem fence_and_complete_bound_view {H Key : Type}
    (seen : H → Option Key) (paid possible compatible : H → Prop) (key : Key)
    (closed : ∀ h, compatible h → ¬ possible h)
    (reflection : ∀ h, compatible h → paid h → seen h = some key)
    (absent : ∀ h, compatible h → seen h ≠ some key) :
    ClosedAbsent paid possible compatible := by
  intro h c
  exact ⟨fun p => absent h c (reflection h c p), closed h c⟩

/-- One of the two paths pays the obligation, but an old result cannot
    be replaced by the new branch. The reusable premise is causal closure,
    not elapsed time or silence. -/
theorem compatible_repair {H : Type}
    (oldCommitted oldMayCommit qualifiedNow newPays compatible : H → Prop)
    (closed : ClosedAbsent oldCommitted oldMayCommit compatible)
    (granted : ∀ h, compatible h → qualifiedNow h)
    (guarantee : ∀ h, compatible h → qualifiedNow h → newPays h) :
    ∀ h, compatible h → newPays h ∧ ¬ oldCommitted h ∧ ¬ oldMayCommit h := by
  intro h c
  exact ⟨guarantee h c (granted h c), closed h c⟩

#print axioms absence_not_enough
#print axioms fence_and_complete_bound_view
#print axioms compatible_repair
