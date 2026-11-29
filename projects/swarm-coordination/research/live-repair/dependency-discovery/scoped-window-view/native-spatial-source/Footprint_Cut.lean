import Mathlib
open Finset
namespace FootprintCut

variable {C : Type*} [DecidableEq C]

theorem unseen_cell_transport (F O P : Finset C)
    (same : ∀ c ∈ F, (c ∈ O ↔ c ∈ P)) : F ∩ O = F ∩ P := by
  ext c
  simp only [mem_inter]
  exact and_congr_right (same c)

theorem new_layer_obstruction (f O : Finset C) (c : C)
    (clear : f ∩ O = ∅) (occ : c ∈ O) :
    f ∩ O = ∅ ∧ (insert c f) ∩ O ≠ ∅ := by
  refine ⟨clear, ?_⟩
  intro h
  have hc : c ∈ (insert c f) ∩ O := mem_inter.mpr ⟨mem_insert_self c f,occ⟩
  rw [h] at hc
  exact notMem_empty c hc

#print axioms unseen_cell_transport
#print axioms new_layer_obstruction
end FootprintCut
