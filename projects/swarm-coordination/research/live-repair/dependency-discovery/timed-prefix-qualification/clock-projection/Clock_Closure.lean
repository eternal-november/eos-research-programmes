import Mathlib
namespace Closure

variable {V : Type} 
variable (d : V → V → ℤ)
variable (triangle : ∀ i j k, d i k ≤ d i j + d j k)
variable (self : ∀ j, d j j = 0)

def Respects (q : V → ℤ) := ∀ i j, q j - q i ≤ d i j

def extend (p : Finset V) (hp : p.Nonempty) (v : V → ℤ) (k : V) : ℤ :=
  p.inf' hp (fun i => v i + d i k)

include triangle self in
theorem extend_exact (p : Finset V) (hp : p.Nonempty) (q : V → ℤ)
    (h : ∀ i ∈ p, ∀ j ∈ p, q j - q i ≤ d i j) :
    Respects d (extend d p hp q) ∧
    ∀ j ∈ p, extend d p hp q j = q j := by
  refine ⟨?_, ?_⟩
  · intro i j
    obtain ⟨m, hmp, hm⟩ := Finset.exists_mem_eq_inf' (s := p) hp (fun v => q v + d v i)
    have h1 : extend d p hp q i = q m + d m i := hm
    have h2 : extend d p hp q j ≤ q m + d m j :=
      Finset.inf'_le _ hmp
    have h3 : d m j ≤ d m i + d i j := triangle m i j
    omega
  · intro j hj
    apply le_antisymm
    · have h1 : extend d p hp q j ≤ q j + d j j := Finset.inf'_le _ hj
      simpa [self j] using h1
    · apply Finset.le_inf'
      intro i hi
      have h2 := h i hi j hj
      omega

include triangle self in
theorem project_exact (p : Finset V) (hp : p.Nonempty) (q : V → ℤ) :
    (∃ all : V → ℤ, Respects d all ∧ ∀ j ∈ p, all j = q j) ↔
    (∀ i ∈ p, ∀ j ∈ p, q j - q i ≤ d i j) := by
  constructor
  · rintro ⟨all,h,hagree⟩ i h_i j h_j
    rw [← hagree i h_i, ← hagree j h_j]
    exact h i j
  · intro h
    exact ⟨extend d p hp q, extend_exact d triangle self p hp q h⟩

include triangle self in
theorem comparison_extrema (i j : V) :
    (Respects d (fun k => d i k)) ∧
    (d i j - d i i = d i j) ∧
    (Respects d (fun k => d j k)) ∧
    (d j j - d j i = -d j i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c
    have h := triangle i a c
    change d i c - d i a ≤ d a c
    omega
  · rw [self i, sub_zero]
  · intro a c
    have h := triangle j a c
    change d j c - d j a ≤ d a c
    omega
  · rw [self j, zero_sub]

theorem survives_amendment_on_retained {A B : Type}
    (g : A → B → Prop) (amend : A → Prop) (a : A) :
    (∃ b, g a b ∧ amend a) ↔ (∃ b, g a b) ∧ amend a := by
  constructor
  · rintro ⟨b, g, h⟩
    exact ⟨⟨b, g⟩,h⟩
  · rintro ⟨⟨b, g⟩, h⟩
    exact ⟨b,g,h⟩

theorem retired_reference_can_split_equal_projections :
    (∀ a c : Int, (∃ b : Int, b = a) ↔ (∃ b : Int, b = c)) ∧
      ¬ (∃ b : Int, b = 0 ∧ b = 1) ∧
      (∃ b : Int, b = 1 ∧ b = 1) := by
  refine ⟨?_,?_,⟨1,rfl,rfl⟩⟩
  · intro a c
    exact iff_of_true ⟨a,rfl⟩ ⟨c,rfl⟩
  · rintro ⟨b, h, k⟩
    omega

#print axioms survives_amendment_on_retained
#print axioms retired_reference_can_split_equal_projections
#print axioms project_exact
#print axioms comparison_extrema
end Closure

