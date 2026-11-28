import Mathlib
namespace Cumulative

variable {W : Type} [DecidableEq W]

theorem no_new_world_at_tight (A D F : Finset W) :
    (A ∪ D ∪ F).card ≤ A.card ↔ D ⊆ A ∧ F ⊆ A := by
  constructor
  · intro h
    have hs : A ⊆ A ∪ D ∪ F := fun x hx =>
      Finset.mem_union_left F (Finset.mem_union_left D hx)
    have q : A = A ∪ D ∪ F := Finset.eq_of_subset_of_card_le hs h
    exact ⟨fun x hx => q ▸ Finset.mem_union_left F (Finset.mem_union_right A hx),
      fun x hx => q ▸ Finset.mem_union_right (A ∪ D) hx⟩
  · rintro ⟨hD,hF⟩
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset (fun _ h => h) hD) hF)

-- For the four-world example, deleting either of the two action worlds
-- yields the two binding risks for a passive policy mixing with weight p.
theorem passive_lower (p : ℚ) : (5/6 : ℚ) ≤ max ((2+p)/3) ((3-p)/3) := by
  have h₀ := le_max_left ((2+p)/3) ((3-p)/3)
  have h₁ := le_max_right ((2+p)/3) ((3-p)/3)
  linarith

theorem passive_exact : max (((2:ℚ)+(1/2))/3) (((3:ℚ)-(1/2))/3) = 5/6 := by norm_num

end Cumulative
