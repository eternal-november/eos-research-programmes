import Mathlib
namespace CausalReplay
abbrev Rel (X : Type*) := X → X → Prop
def post {X : Type*} (R : Rel X) (S : Set X) : Set X :=
  {y | ∃ x ∈ S, R x y}
def seq {X : Type*} (R T : Rel X) : Rel X :=
  fun x z => ∃ y, R x y ∧ T y z
def observed {X : Type*} (R : Rel X) (Q : Set X) : Rel X :=
  fun x y => R x y ∧ y ∈ Q

theorem consume_post {X : Type*} (R T : Rel X) (S : Set X) :
    post (seq R T) S = post T (post R S) := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hxy,hyz⟩
    exact ⟨y,⟨x,hx,hxy⟩,hyz⟩
  · rintro ⟨y,⟨x,hx,hxy⟩,hyz⟩
    exact ⟨x,hx,y,hxy,hyz⟩

theorem condition_post {X : Type*} (R : Rel X) (S Q : Set X) :
    post (observed R Q) S = post R S ∩ Q := by
  ext y
  constructor
  · rintro ⟨x,hx,hxy,hq⟩
    exact ⟨⟨x,hx,hxy⟩,hq⟩
  · rintro ⟨⟨x,hx,hxy⟩,hq⟩
    exact ⟨x,hx,hxy,hq⟩

def mark {X : Type*} (R : Rel X) (Bad : Set X) : Rel (X × Bool) :=
  fun x y => R x.1 y.1 ∧ (y.2 = true ↔ x.2 = true ∨ y.1 ∈ Bad)

theorem no_erasure {X : Type*} (events : List (Rel (X × Bool))) {S : Set (X × Bool)}
    (h : ∀ e ∈ events, ∀ x y, e x y → x.2 = true → y.2 = true)
    (hs : ∀ x ∈ S, x.2 = true) :
    ∀ y ∈ events.foldl (fun s r => post r s) S, y.2 = true := by
  induction events generalizing S with
  | nil => exact hs
  | cons E es ih =>
    intro y hy
    simp only [List.foldl_cons] at hy
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he))
      (by
        rintro z ⟨x,hx,hxz⟩
        exact h E List.mem_cons_self x z hxz (hs x hx)) y hy

theorem marked_step_preserves_incurred {X : Type*} (R : Rel X) (Bad : Set X)
    {x y : X × Bool} (h : mark R Bad x y) (hx : x.2 = true) :
    y.2 = true := h.2.mpr (.inl hx)

theorem one_step_records_violation {X : Type*} (R : Rel X) (Bad : Set X)
    {x y : X × Bool} (h : mark R Bad x y) (hy : y.1 ∈ Bad) :
    y.2 = true := h.2.mpr (.inr hy)

end CausalReplay
