import Mathlib
namespace LeaseInterface
inductive Effect where
  | nominal | left | right
  deriving DecidableEq
inductive Act where
  | idle | left | right
  deriving DecidableEq

def observe (readable : Bool) (h : Effect) : Option Bool :=
  if readable then some (h == .left) else none

def stops (h : Effect) (a : Act) : Bool :=
  match h, a with
  | .nominal, _ => true
  | .left, .left => true
  | .right, .right => true
  | _, _ => false

def permits (left right : Bool) (a : Act) : Bool :=
  match a with
  | .idle => true
  | .left => left
  | .right => right

def feasible (readable left right : Bool) : Prop :=
  ∃ choose : Option Bool → Act,
    ∀ h, permits left right (choose (observe readable h)) = true ∧
      stops h (choose (observe readable h)) = true

theorem exact_information_and_authority (readable left right : Bool) :
    feasible readable left right ↔ readable = true ∧ left = true ∧ right = true := by
  constructor
  · rintro ⟨choose, h⟩
    have hl := h .left
    have hr := h .right
    generalize ha : choose (observe readable .left) = a at hl
    generalize hb : choose (observe readable .right) = b at hr
    cases a <;> cases b <;> simp [stops, permits] at hl hr
    rcases readable with _ | _
    · simp [observe] at ha hb
      rw [ha] at hb
      contradiction
    · exact ⟨rfl, hl, hr⟩
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨fun b => if b = some true then .left else .right, ?_⟩
    intro h
    cases h <;> decide
end LeaseInterface
