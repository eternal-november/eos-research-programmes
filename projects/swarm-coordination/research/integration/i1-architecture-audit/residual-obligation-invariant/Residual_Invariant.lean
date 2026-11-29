import Mathlib

namespace Residual

structure Port (B E L : Type) where
  label : B → L
  step : B → E → Option B

def eval (P : Port B E L) (b : B) : List E → Option L
  | [] => some (P.label b)
  | e :: w => (P.step b e).bind (fun n => eval P n w)

def Equiv (P : Port B E L) (a b : B) : Prop :=
  ∀ w, eval P a w = eval P b w

inductive Pair (R : B → B → Prop) : Option B → Option B → Prop
  | none : Pair R none none
  | some : R a b → Pair R (some a) (some b)

def Stable (P : Port B E L) (R : B → B → Prop) : Prop :=
  ∀ a b, R a b → P.label a = P.label b ∧
    ∀ e, Pair R (P.step a e) (P.step b e)

theorem exact_successors (P : Port B E L) : Stable P (Equiv P) := by
  intro a b h
  refine ⟨Option.some.inj (h []), ?_⟩
  intro e
  cases ha : P.step a e <;> cases hb : P.step b e
  · exact .none
  · have H := h [e]
    simp [eval,ha,hb] at H
  · have H := h [e]
    simp [eval,ha,hb] at H
  · refine .some ?_
    intro w
    simpa [eval,ha,hb] using h (e::w)

theorem stable_sound (P : Port B E L) (R : B → B → Prop)
    (S : Stable P R) : ∀ a b, R a b → Equiv P a b := by
  intro a b h w
  induction w generalizing a b with
  | nil => exact congrArg some (S a b h).1
  | cons e w ih =>
    have H := (S a b h).2 e
    cases ha : P.step a e <;> cases hb : P.step b e <;> rw [ha,hb] at H
    · simp [eval,ha,hb]
    · cases H
    · cases H
    · cases H with
      | some h' => simpa [eval,ha,hb] using ih _ _ h'

def Faithful (P : Port B E L) (encode : B → Q) : Prop :=
  ∀ a b, encode a = encode b → Equiv P a b

def Decodes (P : Port B E L) (encode : B → Q) : Prop :=
  ∃ decoder : Q → List E → Option L,
    ∀ a w, decoder (encode a) w = eval P a w

theorem minimal (P : Port B E L) (encode : B → Q) :
    Decodes P encode ↔ Faithful P encode := by
  classical
  constructor
  · rintro ⟨d,hd⟩ a b h w
    rw [←hd a, ←hd b,h]
  · intro h
    let d : Q → List E → Option L := fun q w =>
      if ex : ∃ a, encode a = q then eval P ex.choose w else none
    refine ⟨d,?_⟩
    intro a w
    have ex : ∃ b, encode b = encode a := ⟨a,rfl⟩
    simpa [d,ex] using h ex.choose a ex.choose_spec w

theorem no_merge_of_distinguishing_test (P : Port B E L) (encode : B → Q)
    (h : Decodes P encode) {a b : B} {w : List E}
    (witness : eval P a w ≠ eval P b w) : encode a ≠ encode b := by
  intro eq
  exact witness ((minimal P encode).mp h a b eq w)

end Residual

namespace Residual

variable {H K O M : Type}

/-- Test K includes future legal context and evidence available when the
answer is actually consumed. A history may not support every test input. -/
def Conflict (required : H → K → Option O) (a b : H) : Prop :=
  ∃ k u v, required a k = some u ∧ required b k = some v ∧ u ≠ v

def ArchiveOK (required : H → K → Option O) (m : H → M) : Prop :=
  ∃ decoder : M → K → Option O, ∀ h k v,
    required h k = some v → decoder (m h) k = some v

theorem archive_iff_no_conflict (req : H → K → Option O) (m : H → M) :
    ArchiveOK req m ↔ ∀ a b, Conflict req a b → m a ≠ m b := by
  classical
  constructor
  · rintro ⟨d,hd⟩ a b ⟨k,u,v,hu,hv,hne⟩ he
    have H := hd a k u hu
    rw [he, hd b k v hv] at H
    exact hne (Option.some.inj H).symm
  · intro proper
    let decode : M → K → Option O := fun z k =>
      if e : ∃ x : H × O, m x.1 = z ∧ req x.1 k = some x.2
      then some e.choose.2 else none
    refine ⟨decode, ?_⟩
    intro h k v hv
    have e : ∃ x : H × O, m x.1 = m h ∧ req x.1 k = some x.2 :=
      ⟨(h,v), rfl, hv⟩
    have hv' : e.choose.2 = v := by
      by_contra ne
      exact proper e.choose.1 h ⟨k, e.choose.2, v, e.choose_spec.2, hv, ne⟩ e.choose_spec.1
    change (if w : ∃ x : H × O, m x.1 = m h ∧ req x.1 k = some x.2 then some w.choose.2 else none) = some v
    rw [dite_eq_left e, hv']

/-- Growing the declared family of future successful query inputs
cannot eliminate an established conflict. -/
theorem conflict_persists (old new : H → K → Option O)
    (extension : ∀ h k v, old h k = some v → new h k = some v)
    {a b : H} (h : Conflict old a b) : Conflict new a b := by
  rcases h with ⟨k,u,v,hu,hv,ne⟩
  exact ⟨k,u,v,extension a k u hu,extension b k v hv,ne⟩

end Residual

namespace Residual

/-- The side input carries declared regime and qualified terminal gap.
The returned bit decodes the first physical reply in this fixture. -/
def brakeReq (firstWorked : Bool) (input : Bool × Int) : Option Bool :=
  if input.1 then
    if firstWorked then
      if input.2 = 4 ∨ input.2 = 6 then some true else none
    else
      if input.2 = 2 ∨ input.2 = 4 then some false else none
  else if firstWorked then
    if input.2 = 2 ∨ input.2 = 4 then some true else none
  else
    if input.2 = -4 ∨ input.2 = -2 then some false else none

theorem open_order_no_archive :
    ArchiveOK (fun b g => brakeReq b (false,g)) (fun _ => ()) := by
  refine (archive_iff_no_conflict _ _).mpr ?_
  intro a b h
  rcases h with ⟨g,u,v,hu,hv,hne⟩
  cases a <;> cases b <;> simp [brakeReq] at *
  all_goals simp_all
  all_goals omega

theorem later_restriction_forces_archive {M : Type} (m : Bool → M)
    (ok : ArchiveOK brakeReq m) : m false ≠ m true := by
  apply (archive_iff_no_conflict _ _).mp ok
  exact ⟨(true,4),false,true,by simp [brakeReq],by simp [brakeReq],by decide⟩

def exampleReq (h : Fin 3) (k : Bool) : Option Bool :=
  if h = 0 ∧ k = false then some false else
  if h = 2 ∧ k = false then some true else
  if h = 1 ∧ k = true then some false else none

theorem no_common_input_is_not_equivalence :
    ¬ Conflict exampleReq 0 1 ∧ ¬ Conflict exampleReq 1 2 ∧ Conflict exampleReq 0 2 := by
  refine ⟨?_,?_,⟨false,false,true,by decide,by decide,by decide⟩⟩
  · rintro ⟨k,u,v,hu,hv,hn⟩
    cases k <;> simp [exampleReq] at *
  · rintro ⟨k,u,v,hu,hv,hn⟩
    cases k <;> simp [exampleReq] at *

end Residual
