import Mathlib
namespace RobustCausalCut
variable {H I V : Type*} [Preorder V]
def admit (allowed : H → I → V → Prop)
    (pred : H → I → I → V → V) (h : H) (x : I → V) : Prop :=
  (∀ i, allowed h i (x i)) ∧ ∀ i j, pred h i j (x i) ≤ x j

-- Same fixed tuple, not a family of world-dependent choices.
theorem robust_reduce (allowed : H → I → V → Prop)
    (pred : H → I → I → V → V) (x : I → V) (B : Set H) :
    (∀ h ∈ B, admit allowed pred h x) ↔
    (∀ i h, h ∈ B → allowed h i (x i)) ∧
    (∀ i j h, h ∈ B → pred h i j (x i) ≤ x j) := by
  constructor
  · intro a
    exact ⟨fun i h hb => (a h hb).1 i,fun i j h hb => (a h hb).2 i j⟩
  · rintro ⟨p,q⟩ h hb
    exact ⟨fun i => p i h hb,fun i j => q i j h hb⟩

theorem certified_restriction (allowed : H → I → V → Prop)
    (pred : H → I → I → V → V) (x : I → V) {B B' : Set H}
    (h : ∀ w ∈ B, admit allowed pred w x) (inc : B' ⊆ B) :
    ∀ w ∈ B', admit allowed pred w x :=
  fun w hw => h w (inc hw)

theorem robust_greatest_restriction (allowed : H → I → V → Prop)
    (pred : H → I → I → V → V) (g : I → V) {B B' : Set H}
    (inc : B ⊆ B')
    (hg : ∀ x, (∀ w ∈ B, admit allowed pred w x) → x ≤ g) :
    ∀ x, (∀ w ∈ B', admit allowed pred w x) → x ≤ g :=
  fun x h => hg x (certified_restriction allowed pred x h inc)


theorem envelope_nat (B : Finset H)
    (allowed : H → I → ℕ → Prop)
    (pred : H → I → I → ℕ → ℕ) (x : I → ℕ) :
    (∀ h ∈ B, admit allowed pred h x) ↔
      (∀ i h, h ∈ B → allowed h i (x i)) ∧
      (∀ i j, B.sup (fun h => pred h i j (x i)) ≤ x j) := by
  constructor
  · intro p
    refine ⟨fun i h hh => (p h hh).1 i, fun i j => Finset.sup_le_iff.mpr ?_⟩
    intro h hh
    exact (p h hh).2 i j
  · rintro ⟨p,q⟩ h hh
    exact ⟨fun i => p i h hh, fun i j => le_trans (Finset.le_sup (f:=fun w=>pred w i j (x i)) hh) (q i j)⟩

theorem bounded_restart (allowed : H → I → V → Prop)
    (pred : H → I → I → V → V) {B B' : Set H} {g : I → V}
    (inc : B ⊆ B') (hg : ∀ x, (∀ w ∈ B, admit allowed pred w x) → x ≤ g) :
    {x | ∀ w ∈ B', admit allowed pred w x} =
      {x | x ≤ g ∧ ∀ w ∈ B', admit allowed pred w x} := by
  ext x
  constructor
  · intro h
    exact ⟨robust_greatest_restriction allowed pred g inc hg x h,h⟩
  · exact And.right
end RobustCausalCut
