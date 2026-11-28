import Mathlib

namespace SampledCut

def occurred
    (samples : Set ℤ) (a h offset q : ℤ) : Prop :=
  ∃ s ∈ samples, s ≤ q ∧ a ≤ s ∧ h ≤ s + offset

theorem last_observation
    (samples : Set ℤ) (a h offset q last : ℤ)
    (mem : last ∈ samples) (bound : last ≤ q)
    (maximal : ∀ s ∈ samples, s ≤ q → s ≤ last) :
    occurred samples a h offset q ↔ a ≤ last ∧ h ≤ last + offset := by
  constructor
  · rintro ⟨s, hs, sq, armed, ready⟩
    have b := maximal s hs sq
    exact ⟨le_trans armed b, by omega⟩
  · rintro ⟨armed, ready⟩
    exact ⟨last, mem, bound, armed, ready⟩

theorem elapsed_before
    (samples : Set ℤ) (a h offset first : ℤ) :
    (∃ s ∈ samples, s < first ∧ a ≤ s ∧ h ≤ s + offset) ↔
      occurred samples a h offset (first-1) := by
  constructor <;> rintro ⟨s, mem, time, armed, ready⟩
  · exact ⟨s, mem, by omega, armed, ready⟩
  · exact ⟨s, mem, by omega, armed, ready⟩

end SampledCut
