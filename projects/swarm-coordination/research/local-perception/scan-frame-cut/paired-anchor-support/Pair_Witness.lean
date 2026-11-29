import Mathlib
open Set
namespace PlanarSupport
abbrev Plane := ℝ × ℝ

theorem pairWitness (S : Finset (Set Plane)) (H : Set Plane)
    (convS : ∀ A ∈ S, Convex ℝ A) (convH : Convex ℝ H)
    (supported : (⋂₀ (↑S : Set (Set Plane))).Nonempty)
    (safe : ¬ ((⋂₀ (↑S : Set (Set Plane))) ∩ H).Nonempty) :
    ∃ T : Finset (Set Plane), T ⊆ S ∧ T.card ≤ 2 ∧
      ¬ ((⋂₀ (↑T : Set (Set Plane))) ∩ H).Nonempty := by
  classical
  by_contra h
  have d : Module.finrank ℝ Plane = 2 := by simp [Plane, Module.finrank_prod]
  have whole : (⋂₀ (↑(insert H S) : Set (Set Plane))).Nonempty := by
    apply Convex.helly_theorem_set' (𝕜 := ℝ)
    · intro A ha
      rcases Finset.mem_insert.mp ha with e|m
      · simpa [e] using convH
      · exact convS A m
    · intro G hG size
      rw [d] at size
      by_cases hH : H ∈ G
      · let T := G.erase H
        have sub : T ⊆ S := by
          intro A ha
          have v := Finset.mem_erase.mp ha
          rcases Finset.mem_insert.mp (hG v.2) with e|m
          · exact False.elim (v.1 e)
          · exact m
        have card : T.card ≤ 2 := by
          have e := Finset.card_erase_add_one hH
          change (G.erase H).card ≤ 2
          omega
        have witness : ((⋂₀ (↑T : Set (Set Plane))) ∩ H).Nonempty := by
          by_contra hn
          exact h ⟨T,sub,card,hn⟩
        rcases witness with ⟨x,hx,hxh⟩
        refine ⟨x, Set.mem_sInter.mpr ?_⟩
        intro A ha
        by_cases e : A = H
        · simpa [e] using hxh
        · exact Set.mem_sInter.mp hx A (Finset.mem_erase.mpr ⟨e,ha⟩)
      · rcases supported with ⟨x,hx⟩
        refine ⟨x, Set.mem_sInter.mpr ?_⟩
        intro A ha
        have hs : A ∈ S := by
          rcases Finset.mem_insert.mp (hG ha) with e|m
          · exact False.elim (hH (e ▸ ha))
          · exact m
        exact Set.mem_sInter.mp hx A hs
  exact safe (by simpa [Finset.coe_insert, Set.sInter_insert, Set.inter_comm] using whole)

#print axioms pairWitness
end PlanarSupport
