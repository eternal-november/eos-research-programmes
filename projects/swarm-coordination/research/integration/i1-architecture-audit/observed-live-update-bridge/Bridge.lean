import Mathlib

namespace BoundedBridge

variable {S O A : Type}

def cells (input : S → O → S → Prop) (support : Set S) (o : O) : Set S :=
  { t | ∃ s ∈ support, input s o t }

def post (out : S → A → S → Prop) (support : Set S) (a : A) : Set S :=
  { t | ∃ s ∈ support, out s a t }

def responsive (input : S → O → S → Prop) (support : Set S) :=
  ∀ s ∈ support, ∃ o t, input s o t

def lawful (out : S → A → S → Prop) (safe : S → A → S → Prop)
    (support : Set S) (a : A) :=
  (∀ s ∈ support, ∃ t, out s a t) ∧
  (∀ s ∈ support, ∀ t, out s a t → safe s a t)

theorem cells_mono (input : S → O → S → Prop) {x y : Set S} (h : x ⊆ y) (o) :
    cells input x o ⊆ cells input y o := by
  rintro _ ⟨s,hs,step⟩
  exact ⟨s,h hs,step⟩

theorem post_mono (out : S → A → S → Prop) {x y : Set S} (h : x ⊆ y) (a) :
    post out x a ⊆ post out y a := by
  rintro _ ⟨s,hs,step⟩
  exact ⟨s,h hs,step⟩

theorem post_nonempty (out : S → A → S → Prop) {x : Set S} {a : A}
    (hne : x.Nonempty) (h : ∀ s ∈ x, ∃ t, out s a t) : (post out x a).Nonempty := by
  obtain ⟨s,hs⟩ := hne
  obtain ⟨t,ht⟩ := h s hs
  exact ⟨t,s,hs,ht⟩

def Win (input : S → O → S → Prop) (out safe : S → A → S → Prop)
    (done : S → Prop) : Nat → Set S → Prop
  | 0, x => x.Nonempty ∧ ∀ s ∈ x, done s
  | n+1, x =>
    x.Nonempty ∧ ((∀ s ∈ x, done s) ∨
      (responsive input x ∧
       ∀ o, (cells input x o).Nonempty →
        ∃ a, lawful out safe (cells input x o) a ∧
             Win input out safe done n (post out (cells input x o) a)))

/-- At the same clock, obligation, inputs and effect rules, restricting
    possible histories preserves a fixed strategy, not conversely. -/
theorem narrow (input : S → O → S → Prop) (out safe : S → A → S → Prop)
    (done : S → Prop) (n : Nat) {x y : Set S} (hx : x.Nonempty) (hxy : x ⊆ y)
    (w : Win input out safe done n y) : Win input out safe done n x := by
  induction n generalizing x y with
  | zero =>
    exact ⟨hx, fun s hs => w.2 s (hxy hs)⟩
  | succ n ih =>
    refine ⟨hx,?_⟩
    rcases w.2 with doneY | ⟨res,sufficesY⟩
    · exact Or.inl (fun s hs => doneY s (hxy hs))
    · refine Or.inr ⟨fun s hs => res s (hxy hs), ?_⟩
      intro o seen
      have hobs := cells_mono input hxy o
      obtain ⟨a,good,next⟩ := sufficesY o (seen.mono hobs)
      have goodX : lawful out safe (cells input x o) a :=
        ⟨fun s hs => good.1 s (hobs hs), fun s hs => good.2 s (hobs hs)⟩
      exact ⟨a,goodX,ih (post_nonempty out seen goodX.1) (post_mono out hobs a) next⟩

/-- A concrete stopped history cannot be dropped merely because another
    history in the cell still has an enabled environmental input. -/
theorem stopped_unpaid (input : S → O → S → Prop) (out safe : S → A → S → Prop)
    (done : S → Prop) (n : Nat) {x : Set S} {s : S}
    (hs : s ∈ x) (pending : ¬ done s) (stopped : ¬ ∃ o t, input s o t) :
    ¬ Win input out safe done (n+1) x := by
  intro h
  rcases h.2 with terminal | ⟨respond,_⟩
  · exact pending (terminal s hs)
  · exact stopped (respond s hs)

#print axioms narrow
#print axioms stopped_unpaid
end BoundedBridge
