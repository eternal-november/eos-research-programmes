import Std
namespace RestartCut
inductive Query (K A R : Type) where
  | pure : R → Query K A R
  | read : K → (A → Query K A R) → Query K A R

def run (s : K → A) : Query K A R → R × List K
  | .pure r => (r, [])
  | .read k q => let y := run s (q (s k)); (y.1, k :: y.2)

theorem keep_result_and_future_watches (q : Query K A R) (a b : K → A)
    (h : ∀ k ∈ (run a q).2, a k = b k) : run a q = run b q := by
  induction q with
  | pure r => rfl
  | read k q ih =>
    have hk : a k = b k := h k (by simp [run])
    have hs : run a (q (a k)) = run b (q (a k)) :=
      ih (a k) (fun j hj => h j (by simp only [run, List.mem_cons]; exact Or.inr hj))
    simp only [run]
    rw [← hk, hs]

-- An exact last-revision index promises this implication at a certified
-- source cut. The proof consumes it; it does not assert all engines provide it.
theorem reuse_if_no_newer_revision (q : Query K A R) (a b : K → A)
    (version : K → Nat) (old : Nat)
    (coverage : ∀ k, version k ≤ old → a k = b k)
    (clean : ∀ k ∈ (run a q).2, version k ≤ old) :
    run a q = run b q :=
  keep_result_and_future_watches q a b (fun k hk => coverage k (clean k hk))

theorem common_epoch_without_removal_marker_insufficient :
    let old : Unit → Option Nat := fun _ => some 3
    let new : Unit → Option Nat := fun _ => none
    let query : Query Unit (Option Nat) (Option Nat) := .read () .pure
    let truncatedIndex : Unit → Nat := fun _ => 0
    (∀ k ∈ (run old query).2, truncatedIndex k ≤ 0) ∧
      (run old query).1 ≠ (run new query).1 := by
  decide

#print axioms keep_result_and_future_watches
#print axioms reuse_if_no_newer_revision
#print axioms common_epoch_without_removal_marker_insufficient
end RestartCut
