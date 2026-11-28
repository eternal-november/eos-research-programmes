import Mathlib

namespace BandComplement

theorem one_history (h early late : ℤ) :
    (h ≤ early ∨ late < h) ↔ ¬ (early < h ∧ h ≤ late) := by omega

theorem all_histories {W : Type} (ordinary : W → Prop)
    (early late : W → ℤ) (h : ℤ) :
    (∀ w, ordinary w ∧ (h ≤ early w ∨ late w < h)) ↔
     (∀ w, ordinary w) ∧ ¬ ∃ w, early w < h ∧ h ≤ late w := by
  constructor
  · intro h0
    refine ⟨fun w => (h0 w).1, ?_⟩
    rintro ⟨w, hw⟩
    exact ((one_history h (early w) (late w)).mp (h0 w).2) hw
  · rintro ⟨left, right⟩ w
    refine ⟨left w, (one_history h (early w) (late w)).mpr ?_⟩
    intro bad
    exact right ⟨w,bad⟩

end BandComplement
