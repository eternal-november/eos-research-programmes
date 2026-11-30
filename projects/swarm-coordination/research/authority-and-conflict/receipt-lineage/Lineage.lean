import Mathlib
namespace R5.Lineage
variable {α : Type*}

def Fits (truth : α → Bool) (fault erased : Set α) (obs : α → Bool) : Prop :=
  ∀ a, a ∉ fault → a ∉ erased → obs a = truth a

def Diff (x y : α → Bool) : Set α := {a | x a ≠ y a}

theorem shared_obs_iff (x y : α → Bool) (f g e : Set α) :
    (∃ z, Fits x f e z ∧ Fits y g e z) ↔ Diff x y ⊆ (f ∪ g) ∪ e := by
  classical
  constructor
  · rintro ⟨z,hx,hy⟩ a h
    by_contra h'
    have he : a ∉ e := fun m => h' (Or.inr m)
    have hf : a ∉ f := fun m => h' (Or.inl (Or.inl m))
    have hg : a ∉ g := fun m => h' (Or.inl (Or.inr m))
    exact h ((hx a hf he).symm.trans (hy a hg he))
  · intro h
    refine ⟨fun a => if a ∈ f then y a else x a, ?_, ?_⟩
    · intro a ha _
      simp [ha]
    · intro a hg he
      by_cases hf : a ∈ f
      · simp [hf]
      · have same : x a = y a := by
          by_contra d
          rcases h d with (hf'|hg')|he'
          · exact hf hf'
          · exact hg hg'
          · exact he he'
        simp [hf,same]

def Worlds (truth : α → Bool) (fs : Set (Set α)) (erased : Set α) (z : α → Bool) : Prop :=
  ∃ f ∈ fs, Fits truth f erased z

theorem family_overlap (x y : α → Bool) (fs gs : Set (Set α)) (e : Set α) :
    (∃ z, Worlds x fs e z ∧ Worlds y gs e z) ↔
      ∃ f ∈ fs, ∃ g ∈ gs, Diff x y ⊆ (f ∪ g) ∪ e := by
  constructor
  · rintro ⟨z, ⟨f,hf,hzx⟩, g,hg,hzy⟩
    exact ⟨f,hf,g,hg,(shared_obs_iff x y f g e).mp ⟨z,hzx,hzy⟩⟩
  · rintro ⟨f,hf,g,hg,h⟩
    obtain ⟨z,hx,hy⟩ := (shared_obs_iff x y f g e).mpr h
    exact ⟨z,⟨f,hf,hx⟩,⟨g,hg,hy⟩⟩

#print axioms shared_obs_iff
#print axioms family_overlap
end R5.Lineage
