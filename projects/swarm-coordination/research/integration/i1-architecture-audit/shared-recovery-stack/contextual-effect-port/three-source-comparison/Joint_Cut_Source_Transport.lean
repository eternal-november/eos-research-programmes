import Mathlib
namespace NativeJointCut
variable {I H : Type*}
variable {A : I → Type*} {T : Type*}

def actorTuple (read : ∀ i, H → A i) (h : H) : ∀ i, A i := fun i => read i h

def bound (read : ∀ i, H → A i) (B : Set H) (out : ∀ i, A i) : Prop :=
  ∃ h ∈ B, actorTuple read h = out

theorem chronologically_reused_fragment
    (read : ∀ i, H → A i) (old now : H) (takeOld : I → Prop)
    [DecidablePred takeOld] (facts : ∀ i, takeOld i → read i old = read i now) :
    (fun i => if takeOld i then read i old else read i now) = actorTuple read now := by
  funext i
  by_cases h : takeOld i
  · simpa [h,actorTuple] using facts i h
  · simp [h,actorTuple]

theorem admitted_and_unchanged
    (read : ∀ i, H → A i) (B : Set H) (old now : H) (takeOld : I → Prop)
    [DecidablePred takeOld] (hn : now ∈ B)
    (tests : ∀ i, takeOld i → read i old = read i now) (decide : (∀ i, A i) → T) :
    bound read B (fun i => if takeOld i then read i old else read i now) ∧
    decide (fun i => if takeOld i then read i old else read i now) =
      decide (actorTuple read now) := by
  have v:=chronologically_reused_fragment read old now takeOld tests
  exact ⟨⟨now,hn,v.symm⟩,congrArg decide v⟩

theorem possible_parts_not_joint :
    (∀ i : Bool, ∃ h : Bool, h = i) ∧ ¬ (∃ h : Bool, ∀ i : Bool, h = i) := by
  constructor
  · intro i; exact ⟨i,rfl⟩
  · rintro ⟨h,p⟩
    cases h
    · exact Bool.noConfusion (p true)
    · exact Bool.noConfusion (p false)

end NativeJointCut
