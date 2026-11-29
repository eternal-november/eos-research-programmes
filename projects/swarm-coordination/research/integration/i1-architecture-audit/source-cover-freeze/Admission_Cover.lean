import Mathlib

namespace Recovery
structure Semantics (S A O : Type) where
  done : S → Prop
  safe : S → Prop
  step : S → A → S → Prop
  observe : S → O

def next (M : Semantics S A O) (B : Set S) (a : A) (o : O) : Set S :=
  {t | M.observe t = o ∧ ∃ s ∈ B, M.step s a t}

/-- A resident state cannot silently disappear; each nonempty observation
cell gets its own continuation, but there is one action before observation. -/
inductive Win (M : Semantics S A O) : Nat → Set S → Prop
  | done : (∀ s ∈ B, M.safe s ∧ M.done s) → Win M n B
  | act : (∀ s ∈ B, M.safe s) →
      (∀ s ∈ B, ∃ t, M.step s a t) →
      (∀ o, (next M B a o).Nonempty → Win M n (next M B a o)) →
      Win M (n + 1) B

structure Cover (C : Semantics X A O) (M : Semantics S A O) where
  project : X → S
  observations : ∀ x, C.observe x = M.observe (project x)
  safe_reflect : ∀ x, M.safe (project x) → C.safe x
  done_reflect : ∀ x, M.done (project x) → C.done x
  enabled : ∀ x a, (∃ t, M.step (project x) a t) → ∃ y, C.step x a y
  effects : ∀ x a y, C.step x a y → M.step (project x) a (project y)

theorem pullback_win (C : Semantics X A O) (M : Semantics S A O)
    (F : Cover C M) {n : Nat} {B : Set S} (w : Win M n B) :
    ∀ D : Set X, (∀ x ∈ D, F.project x ∈ B) → Win C n D := by
  induction w with
  | done h =>
    intro D hD
    exact .done fun x hx =>
      ⟨F.safe_reflect x (h _ (hD x hx)).1, F.done_reflect x (h _ (hD x hx)).2⟩
  | @act B a n hs he hc ih =>
    intro D hD
    refine Win.act (a := a) (fun x hx => F.safe_reflect x (hs _ (hD x hx)))
      (fun x hx => F.enabled x a (he _ (hD x hx))) ?_
    intro o H
    have liftCell : ∀ y ∈ next C D a o, F.project y ∈ next M B a o := by
      intro y hy
      rcases hy with ⟨ho, x, hx, hxy⟩
      exact ⟨(F.observations y).symm.trans ho, F.project x, hD x hx, F.effects x a y hxy⟩
    obtain ⟨y, hy⟩ := H
    exact ih o ⟨F.project y, liftCell y hy⟩ _ liftCell

end Recovery

namespace Recovery

inductive Plan (A O : Type)
  | done
  | act : A → (O → Plan A O) → Plan A O

inductive Accept (M : Semantics S A O) : Nat → Set S → Plan A O → Prop
  | done : (∀ s ∈ B, M.safe s ∧ M.done s) → Accept M n B .done
  | act : (∀ s ∈ B, M.safe s) →
      (∀ s ∈ B, ∃ t, M.step s a t) →
      (∀ o, (next M B a o).Nonempty → Accept M n (next M B a o) (p o)) →
      Accept M (n + 1) B (.act a p)

theorem retain_plan (C : Semantics X A O) (M : Semantics S A O)
    (F : Cover C M) {n : Nat} {B : Set S} {p : Plan A O} (w : Accept M n B p) :
    ∀ D : Set X, (∀ x ∈ D, F.project x ∈ B) → Accept C n D p := by
  induction w with
  | done h =>
    intro D hD
    exact .done fun x hx =>
      ⟨F.safe_reflect x (h _ (hD x hx)).1, F.done_reflect x (h _ (hD x hx)).2⟩
  | @act B a n p hs he hc ih =>
    intro D hD
    refine Accept.act (fun x hx => F.safe_reflect x (hs _ (hD x hx)))
      (fun x hx => F.enabled x a (he _ (hD x hx))) ?_
    intro o H
    have refineCell : ∀ y ∈ next C D a o, F.project y ∈ next M B a o := by
      intro y hy
      rcases hy with ⟨ho, x, hx, hxy⟩
      exact ⟨(F.observations y).symm.trans ho, F.project x, hD x hx, F.effects x a y hxy⟩
    obtain ⟨y, hy⟩ := H
    exact ih o ⟨F.project y, refineCell y hy⟩ _ refineCell

def compose (K : Cover C M) (J : Cover M N) : Cover C N where
  project := J.project ∘ K.project
  observations x := (K.observations x).trans (J.observations (K.project x))
  safe_reflect x h := K.safe_reflect x (J.safe_reflect (K.project x) h)
  done_reflect x h := K.done_reflect x (J.done_reflect (K.project x) h)
  enabled x a h := K.enabled x a (J.enabled (K.project x) a h)
  effects x a y h := J.effects (K.project x) a (K.project y) (K.effects x a y h)

def Toy (steps : Bool → Bool → Prop) : Semantics Bool Unit Unit where
  done := (· = true)
  safe := fun _ => True
  step := fun s _ t => steps s t
  observe := fun _ => ()

def Model := Toy (fun s t => s = false ∧ t = true)
def Idle := Toy (fun _ _ => False)
def Counted := Toy (fun s t => s = false ∧ t = false)
def initial : Set Bool := {false}
def once : Plan Unit Unit := .act () fun _ => .done

theorem abstract_once : Accept Model 1 initial once := by
  refine Accept.act (by simp [Model, Toy]) ?_ ?_
  · intro s hs
    exact ⟨true, by simpa [Model, Toy, initial] using hs⟩
  · intro o h
    refine Accept.done ?_
    intro s hs
    rcases hs with ⟨_, _, _, _, done⟩
    exact ⟨trivial, done⟩

theorem omitted_deadlock : ¬ Accept Idle 1 initial once := by
  intro h
  cases h with
  | act _ enabled _ =>
    obtain ⟨s, hs⟩ := enabled false (by simp [initial])
    exact hs

theorem omitted_refusal : ¬ Accept Counted 1 initial once := by
  intro h
  cases h with
  | act _ _ k =>
    have b : false ∈ next Counted initial () () :=
      ⟨rfl, false, by simp [initial], rfl, rfl⟩
    have hx := k () ⟨false,b⟩
    cases hx with
    | done hd =>
      obtain ⟨_, hfalse⟩ := hd false b
      cases hfalse

end Recovery

namespace Recovery

/-- A maximal play stops when the plan returns, or because its chosen
command has no successor. Infinite plays are excluded by a checked finite
Accept certificate; live physical stalling must be represented separately. -/
inductive Finish (M : Semantics S A O) : S → Plan A O → Bool → S → Nat → Prop
  | done : Finish M s .done true s 0
  | stuck : (¬ ∃ t, M.step s a t) → Finish M s (.act a p) false s 0
  | step : M.step s a t → Finish M t (p (M.observe t)) ok u n →
      Finish M s (.act a p) ok u (n + 1)

theorem finishes (M : Semantics S A O) {s u : S} {p : Plan A O}
    {okay : Bool} {k : Nat} (f : Finish M s p okay u k) :
    ∀ n (B : Set S), s ∈ B → Accept M n B p →
      okay = true ∧ M.safe u ∧ M.done u ∧ k ≤ n := by
  induction f with
  | done =>
    intro n B hB h
    cases h with
    | done h => exact ⟨rfl, (h _ hB).1, (h _ hB).2, Nat.zero_le _⟩
  | stuck none =>
    intro n B hB h
    cases h with
    | act _ enabled _ => exact (none (enabled _ hB)).elim
  | step edge tail ih =>
    intro n B hB h
    cases h with
    | act _ _ cont =>
      have memo : _ ∈ next M B _ (M.observe _) := ⟨rfl, _, hB, edge⟩
      obtain ⟨rfl, hs, hd, hn⟩ := ih _ _ memo (cont _ ⟨_, memo⟩)
      exact ⟨rfl, hs, hd, Nat.succ_le_succ hn⟩

theorem admitted_safe (M : Semantics S A O) {B : Set S} {n : Nat}
    {p : Plan A O} (h : Accept M n B p) :
    ∀ s ∈ B, M.safe s := by
  intro s hs
  cases h with
  | done valid => exact (valid s hs).1
  | act valid _ _ => exact valid s hs

end Recovery

namespace Recovery

/-- A callback can return the same observation whether the action
actually settled or only returned a counted refusal. -/
def Mixed := Toy (fun s _ => s = false)
theorem omitting_one_of_two_outcomes : ¬ Accept Mixed 1 initial once := by
  intro h
  cases h with
  | act _ _ k =>
    have b : false ∈ next Mixed initial () () :=
      ⟨rfl, false, by simp [initial], rfl⟩
    have hx := k () ⟨false,b⟩
    cases hx with
    | done hd =>
      obtain ⟨_, hfalse⟩ := hd false b
      cases hfalse

/-- Per-component progress witnesses do not imply a joint witness; the
two actual owners claim exclusive use of the same last cut. -/
theorem exclusive_slot_failure :
    (∃ x : Bool, x = true) ∧ (∃ x : Bool, x = false) ∧
    ¬ (∃ x : Bool, x = true ∧ x = false) := by
  refine ⟨⟨true,rfl⟩,⟨false,rfl⟩,?_⟩
  rintro ⟨x,rfl, h⟩
  cases h

end Recovery

namespace Recovery

theorem Win.compile (M : Semantics S A O) {n : Nat} {B : Set S}
    (h : Win M n B) : ∃ p, Accept M n B p := by
  classical
  induction h with
  | done h => exact ⟨.done, .done h⟩
  | @act B a n hs he hc ih =>
    let tail : O → Plan A O := fun o =>
      if h : (next M B a o).Nonempty then (ih o h).choose else .done
    refine ⟨.act a tail, Accept.act hs he ?_⟩
    intro o ho
    simpa [tail, ho] using (ih o ho).choose_spec

theorem Accept.forget (M : Semantics S A O) {n : Nat} {B : Set S} {p : Plan A O}
    (h : Accept M n B p) : Win M n B := by
  induction h with
  | done h => exact .done h
  | act hs he _ ih => exact .act hs he ih

end Recovery
