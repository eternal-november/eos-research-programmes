import Mathlib
open Finset
namespace SharedView
variable {J : Type*} [DecidableEq J]

def atMost (openSet : Finset J) (cut : J → ℕ) (t : ℕ) :=
  openSet.filter (fun j => cut j < t)
def inWindow (openSet : Finset J) (cut : J → ℕ) (lo hi : ℕ) :=
  openSet.filter (fun j => lo ≤ cut j ∧ cut j < hi)

theorem interval_filter (openSet : Finset J) (cut : J → ℕ)
    (lo hi : ℕ) :
    inWindow openSet cut lo hi = atMost openSet cut hi \ atMost openSet cut lo := by
  ext j
  simp only [inWindow, atMost, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨h, l, u⟩
    exact ⟨⟨h,u⟩,fun q => (not_lt_of_ge l) q.2⟩
  · rintro ⟨⟨h,u⟩,q⟩
    exact ⟨h,le_of_not_gt (fun f => q ⟨h,f⟩),u⟩

theorem interval_count (openSet : Finset J) (cut : J → ℕ)
    (lo hi : ℕ) (order : lo ≤ hi) :
    (inWindow openSet cut lo hi).card =
      (atMost openSet cut hi).card - (atMost openSet cut lo).card := by
  rw [interval_filter]
  apply card_sdiff_of_subset
  intro j h
  simp only [atMost, mem_filter] at h ⊢
  exact ⟨h.1,lt_of_lt_of_le h.2 order⟩

#print axioms interval_filter
#print axioms interval_count
end SharedView
