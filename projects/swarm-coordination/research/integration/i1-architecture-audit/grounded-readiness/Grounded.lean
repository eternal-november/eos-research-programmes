import Mathlib

namespace GroundedReadiness
structure Rule (α : Type) where
  input : Set α
  output : α
  opens : Nat
  lag : Nat

variable {α : Type}
inductive Grounded (D : Set (α × Nat)) (R : Set (Rule α)) : α → Nat → Prop
  | root {p t} : (p,t) ∈ D → Grounded D R p t
  | wait {p t u} : Grounded D R p t → t ≤ u → Grounded D R p u
  | step {r t} : r ∈ R → r.opens ≤ t →
      (∀ p ∈ r.input, Grounded D R p t) → Grounded D R r.output (t+r.lag)

def Closed (D : Set (α × Nat)) (R : Set (Rule α)) (X : α → Nat → Prop) :=
  (∀ p t, (p,t) ∈ D → X p t) ∧
  (∀ p t u, X p t → t ≤ u → X p u) ∧
  (∀ r t, r ∈ R → r.opens ≤ t → (∀ p ∈ r.input, X p t) → X r.output (t+r.lag))

theorem groundedClosed (D : Set (α × Nat)) (R : Set (Rule α)) :
    Closed D R (Grounded D R) := by
  exact ⟨fun _ _ h => .root h, fun _ _ _ h le => .wait h le,
    fun _ _ hr htime hp => .step hr htime hp⟩

theorem least {D : Set (α × Nat)} {R : Set (Rule α)} {p t}
    (h : Grounded D R p t) : ∀ X, Closed D R X → X p t := by
  intro X c
  induction h with
  | root hd => exact c.1 _ _ hd
  | wait _ le ih => exact c.2.1 _ _ _ ih le
  | step hr ht _ ih => exact c.2.2 _ _ hr ht ih

theorem iffAllClosed {D : Set (α × Nat)} {R : Set (Rule α)} {p t} :
    Grounded D R p t ↔ ∀ X, Closed D R X → X p t :=
  ⟨least, fun h => h _ (groundedClosed D R)⟩

def cyclic : Set (Rule Bool) :=
  {⟨{true}, false, 0, 0⟩, ⟨{false}, true, 0, 0⟩}

theorem assumedSolution : Closed (∅ : Set (Bool × Nat)) cyclic (fun _ _ => True) := by
  simp [Closed]

theorem ungroundedCycle (p : Bool) (t : Nat) :
    ¬ Grounded ∅ cyclic p t := by
  intro h
  apply least h (fun _ _ => False)
  refine ⟨by simp, by simp, ?_⟩
  intro r _ hr _ hp
  simp [cyclic] at hr
  rcases hr with h|h <;> subst r
  · exact hp true (by simp)
  · exact hp false (by simp)

#print axioms iffAllClosed
#print axioms assumedSolution
#print axioms ungroundedCycle
end GroundedReadiness
