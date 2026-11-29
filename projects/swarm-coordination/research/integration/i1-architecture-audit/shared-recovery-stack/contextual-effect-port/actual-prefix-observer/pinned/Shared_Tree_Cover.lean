namespace Recovery

/-- Combining certificates does not require a full source rescan when
all rows certify one and the same observation-indexed continuation.
Nonempty is required because a depth-over-budget plan may fail even
on empty initial support in this encoding. -/
theorem accept_from_cover (M : Semantics S A O) (n : Nat)
    (B : Set S) (p : Plan A O) (ne : B.Nonempty)
    (localOK : ∀ s ∈ B, ∃ D, s ∈ D ∧ Accept M n D p) :
    Accept M n B p := by
  induction n generalizing B p with
  | zero =>
    cases p with
    | done =>
      exact Accept.done (fun s hs => by
        obtain ⟨D, hD, w⟩ := localOK s hs
        cases w with
        | done h => exact h s hD)
    | act a p =>
      obtain ⟨s, hs⟩ := ne
      obtain ⟨D, hD, w⟩ := localOK s hs
      cases w
  | succ n ih =>
    cases p with
    | done =>
      exact Accept.done (fun s hs => by
        obtain ⟨D, hD, w⟩ := localOK s hs
        cases w with
        | done h => exact h s hD)
    | act a p =>
      have loc (s) (hs : s ∈ B) :
          ∃ D, s ∈ D ∧ M.safe s ∧ (∃ t, M.step s a t) ∧
          (∀ o, (next M D a o).Nonempty → Accept M n (next M D a o) (p o)) := by
        obtain ⟨D, hD, w⟩ := localOK s hs
        cases w with
        | act safe enabled cont => exact ⟨D,hD,safe s hD,enabled s hD,cont⟩
      refine Accept.act (fun s hs => (loc s hs).choose_spec.2.1)
        (fun s hs => (loc s hs).choose_spec.2.2.1) ?_
      intro o here
      apply ih _ _ here
      intro t ht
      obtain ⟨ho,s,hs,edge⟩ := ht
      obtain ⟨D,hD,_,_,cont⟩ := loc s hs
      have seen : t ∈ next M D a o := ⟨ho,s,hD,edge⟩
      exact ⟨_,seen,cont o ⟨t,seen⟩⟩

/-- The local certificates may be as small as singleton initial support,
but their future branches must use the entire same causal decision tree. -/
theorem same_tree_iff (M : Semantics S A O) (B : Set S) (n : Nat)
    (p : Plan A O) (ne : B.Nonempty) :
    Accept M n B p ↔ ∀ s ∈ B, Accept M n {s} p := by
  constructor
  · intro all s hs
    let I : Cover M M := ⟨id,fun _ => rfl,fun _ h => h,
      fun _ h => h,fun _ _ h => h,fun _ _ _ h => h⟩
    apply retain_plan M M I all
    intro x hx
    have eq : x = s := hx
    change x ∈ B
    simpa only [eq] using hs
  · intro witnesses
    exact accept_from_cover M n B p ne (fun s hs =>
      ⟨{s}, by simp, witnesses s hs⟩)

def eraseObs (M : Semantics S A O) (q : O → Q) : Semantics S A Q :=
  ⟨M.done,M.safe,M.step,q ∘ M.observe⟩

def liftTree (q : O → Q) : Plan A Q → Plan A O
  | .done => .done
  | .act a p => .act a (fun o => liftTree q (p (q o)))

/-- A coarse controller, if lawful and winning, is implementable in
the richer view by ignoring extra evidence. Different physical effects
or time costs are not represented by eraseObs. -/
theorem lift_coarse (M : Semantics S A O) (q : O → Q)
    {n : Nat} {B : Set S} {p : Plan A Q}
    (w : Accept (eraseObs M q) n B p) :
    ∀ D : Set S, D ⊆ B → Accept M n D (liftTree q p) := by
  induction w with
  | done h =>
    intro D sub
    exact .done fun s hs => h s (sub hs)
  | @act B a n p safe enabled cont ih =>
    intro D sub
    refine Accept.act (fun s hs => safe s (sub hs))
      (fun s hs => enabled s (sub hs)) ?_
    intro o seen
    have inside : next M D a o ⊆ next (eraseObs M q) B a (q o) := by
      intro t ht
      obtain ⟨eq,s,hs,edge⟩ := ht
      exact ⟨congrArg q eq,s,sub hs,edge⟩
    obtain ⟨t,ht⟩ := seen
    exact ih (q o) ⟨t,inside ht⟩ _ inside

end Recovery

#print axioms Recovery.accept_from_cover
#print axioms Recovery.same_tree_iff
#print axioms Recovery.lift_coarse
