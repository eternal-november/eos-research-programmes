import Mathlib
namespace R5
variable {A : Type*}

/-- The information state that retains exactly the permitted supersets;
    `Set.univ` from an empty family remains a distinguished convention. -/
def hull (allow : Set (Set A)) (needed : Set A) : Set A :=
  {x | ∀ retire, retire ∈ allow → needed ⊆ retire → x ∈ retire}

theorem needed_le_hull (allow : Set (Set A)) (needed : Set A) :
    needed ⊆ hull allow needed :=
  fun _ hx _ _ h => h hx

theorem exact_hull (allow : Set (Set A)) (needed retire : Set A)
    (hc : retire ∈ allow) :
    needed ⊆ retire ↔ hull allow needed ⊆ retire := by
  constructor
  · intro h x hx
    exact hx retire hc h
  · intro h
    exact (needed_le_hull allow needed).trans h

theorem coarsest_named_masks (allow : Set (Set A)) (a b : Set A) :
    hull allow a = hull allow b ↔
    ∀ d ∈ allow, (a ⊆ d ↔ b ⊆ d) := by
  constructor
  · intro e d hd
    rw [exact_hull allow a d hd, exact_hull allow b d hd, e]
  · intro h
    ext x
    change (∀ d ∈ allow, a ⊆ d → x ∈ d) ↔
      (∀ d ∈ allow, b ⊆ d → x ∈ d)
    exact ⟨fun ha d hd hb => ha d hd ((h d hd).mpr hb),
           fun hb d hd ha => hb d hd ((h d hd).mp ha)⟩

theorem idempotent_hull (allow : Set (Set A)) (a : Set A) :
    hull allow (hull allow a) = hull allow a := by
  apply (coarsest_named_masks allow (hull allow a) a).mpr
  intro d hd
  exact (exact_hull allow a d hd).symm

theorem refine_mask_family (lo hi : Set (Set A)) (sub : lo ⊆ hi) (a : Set A) :
    hull lo (hull hi a) = hull lo a := by
  apply (coarsest_named_masks lo (hull hi a) a).mpr
  intro d hd
  exact (exact_hull hi a d (sub hd)).symm

theorem hull_mono (allow : Set (Set A)) {a b : Set A} (h : a ⊆ b) :
    hull allow a ⊆ hull allow b :=
  fun _ hx _ hd hb => hx _ hd (h.trans hb)

theorem all_preimage (allow : Set (Set A)) (a d : Set A) :
    (∀ b, hull allow b = hull allow a → b ⊆ d) ↔ hull allow a ⊆ d := by
  constructor
  · intro h
    exact h _ (idempotent_hull allow a)
  · intro h b hb
    exact (needed_le_hull allow b).trans (hb.symm ▸ h)

theorem some_preimage (allow : Set (Set A)) (a d : Set A) :
    (∃ b, hull allow b = hull allow a ∧ b ⊆ d) ↔
        hull allow (hull allow a ∩ d) = hull allow a := by
  constructor
  · rintro ⟨b, hb, hd⟩
    have hsub : b ⊆ hull allow a ∩ d := fun x hx =>
      ⟨hb ▸ (needed_le_hull allow b hx), hd hx⟩
    apply Set.Subset.antisymm
    · exact (hull_mono allow Set.inter_subset_left).trans
        (Eq.subset (idempotent_hull allow a))
    · exact (Eq.subset hb.symm).trans (hull_mono allow hsub)
  · intro h
    exact ⟨_, h, Set.inter_subset_right⟩

#print axioms all_preimage
#print axioms some_preimage
#print axioms exact_hull
#print axioms coarsest_named_masks
#print axioms idempotent_hull
#print axioms refine_mask_family
end R5
