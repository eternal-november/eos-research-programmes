import Mathlib
namespace NativeDef
def Fits {T Q V : Type*} (ev : T → Q → V) (d : Q → V) (S : Set Q) (t : T) : Prop :=
  ∀ q ∈ S, ev t q = d q
theorem fits_mono {T Q V : Type*} (ev : T → Q → V) (d : Q → V) (S R : Set Q) (h : S ⊆ R) (t : T) :
    Fits ev d R t → Fits ev d S t := by
  intro hr q hq; exact hr q (h hq)
theorem fits_union {T Q V : Type*} (ev : T → Q → V) (d : Q → V) (S R : Set Q) (t : T) :
    Fits ev d (S ∪ R) t ↔ Fits ev d S t ∧ Fits ev d R t := by
  constructor
  · intro h; exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩
  · intro h q hq; rcases hq with hq|hq
    · exact h.1 q hq
    · exact h.2 q hq
theorem finite_terms_finite_obstruction {T Q V : Type*} [Fintype T] (ev : T → Q → V) (d : Q → V)
    (h : ¬ ∃ t, ∀ q, ev t q = d q) :
    ∃ S : Finset Q, ¬ ∃ t, ∀ q ∈ S, ev t q = d q := by
  classical
  have bad : ∀ t : T, ∃ q, ev t q ≠ d q := by
    intro t; by_contra hn
    push_neg at hn
    exact h ⟨t, hn⟩
  choose f hf using bad
  refine ⟨Finset.univ.image f, ?_⟩
  rintro ⟨t, ht⟩
  exact hf t (ht (f t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
theorem finite_terms_local_global {T Q V : Type*} [Fintype T] (ev : T → Q → V) (d : Q → V) :
    (∀ S : Finset Q, ∃ t, ∀ q ∈ S, ev t q = d q) ↔ ∃ t, ∀ q, ev t q = d q := by
  classical
  constructor
  · intro h; by_contra hn
    obtain ⟨S, hs⟩ := finite_terms_finite_obstruction ev d hn
    exact hs (h S)
  · rintro ⟨t,ht⟩ S; exact ⟨t, fun q _ => ht q⟩
theorem finite_observation_not_global :
    (∀ S : Finset ℕ, ∃ t : ℕ, ∀ q ∈ S, (if q ≤ t then true else false) = true) ∧
      ¬ ∃ t : ℕ, ∀ q : ℕ, (if q ≤ t then true else false) = true := by
  constructor
  · intro S
    refine ⟨S.sup id, ?_⟩
    intro q hq
    have hh : q ≤ S.sup id := Finset.le_sup (f := id) hq
    simp [hh]
  · rintro ⟨t,ht⟩
    have h := ht (t+1)
    simp at h
theorem generator_detection {T Q V A : Type*} (ev : T → Q → V) (d : Q → V)
    (gen : A → Q) (transport : Q → A × (V → V))
    (cover : ∀ q, d q = (transport q).2 (d (gen (transport q).1)))
    (natural : ∀ t q, ev t q = (transport q).2 (ev t (gen (transport q).1))) (t : T) :
    (∀ a, ev t (gen a) = d (gen a)) ↔ ∀ q, ev t q = d q := by
  constructor
  · intro h q
    rw [natural t q, cover q, h]
  · intro h a; exact h _
theorem generator_synthesis {T Q V A : Type*} (ev : T → Q → V) (d : Q → V)
    (gen : A → Q) (transport : Q → A × (V → V))
    (cover : ∀ q, d q = (transport q).2 (d (gen (transport q).1)))
    (natural : ∀ t q, ev t q = (transport q).2 (ev t (gen (transport q).1))) :
    (∃ t, ∀ a, ev t (gen a) = d (gen a)) ↔ ∃ t, ∀ q, ev t q = d q := by
  constructor
  · rintro ⟨t, h⟩; exact ⟨t, (generator_detection ev d gen transport cover natural t).1 h⟩
  · rintro ⟨t,h⟩; exact ⟨t, fun a => h _⟩
theorem transport_obstruction {T Q V : Type*} (ev : T → Q → V) (d : Q → V)
    (q r : Q) (f : V → V)
    (natural : ∀ t, ev t r = f (ev t q)) (fails : d r ≠ f (d q)) :
    ¬ ∃ t, ∀ p, ev t p = d p := by
  rintro ⟨t,h⟩
  exact fails (by rw [← h r, ← h q, natural])
theorem half_not_integral_multiple : ¬ ∃ n : ℤ, (n : ℚ) = (1 : ℚ) / 2 := by
  rintro ⟨n,h⟩
  have hh : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 : ℚ) * (n : ℚ) = 1 by linarith)
  omega
end NativeDef
