import Mathlib

namespace MeridianWidth
open scoped BigOperators

variable {I S T : Type*} {A : I → Type*}
variable (u : S → (i : I) → A i) (M : (i : I) → A i → T → Prop)

-- M i a t can compare a to the target reading, with prices and proof labels.
def Realizes (a : (i : I) → A i) (J : Finset I) : Prop :=
  ∃ t, ∀ i ∈ J, M i (a i) t

def Width (H : ℕ) : Prop :=
  ∀ a : (i : I) → A i,
    (∀ J : Finset I, J.card ≤ H → Realizes M a J) →
    ∃ t, ∀ i, M i (a i) t

def Transfers : Prop := ∀ s, ∃ t, ∀ i, M i (u s i) t

-- The source witness is shared across the entire prescription.
def LocalTest (H : ℕ) : Prop :=
  ∀ J : Finset I, J.card ≤ H → ∀ a : (i : I) → i ∈ J → A i,
    (∃ s, ∀ i (hi : i ∈ J), u s i = a i hi) →
    ∃ t, ∀ i (hi : i ∈ J), M i (a i hi) t

theorem transfer_iff {H : ℕ} (hw : Width M H) :
    Transfers u M ↔ LocalTest u M H := by
  constructor
  · rintro h J _ a ⟨s, hs⟩
    obtain ⟨t, ht⟩ := h s
    exact ⟨t, fun i hi => (hs i hi) ▸ ht i⟩
  · intro h s
    apply hw (u s)
    intro J hJ
    exact h J hJ (fun i _ => u s i) ⟨s, fun _ _ => rfl⟩

theorem obstruction {H : ℕ} (hw : Width M H) (a : (i : I) → A i)
    (fail : ¬ ∃ t, ∀ i, M i (a i) t) :
    ∃ J : Finset I, J.card ≤ H ∧ ¬ Realizes M a J := by
  by_contra! h
  exact fail (hw a h)

theorem finite_target [Fintype T] : Width M (Fintype.card T) := by
  classical
  intro a test
  by_contra! h
  choose i hi using h
  obtain ⟨t, ht⟩ := test (Finset.univ.image i) Finset.card_image_le
  exact hi t (ht (i t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))

def Avoid {L : Type*} (i : L) (_ : Unit) (t : L) : Prop := t ≠ i

theorem finite_sharp {L : Type*} [Fintype L] {H : ℕ}
    (hw : Width (@Avoid L) H) : Fintype.card L ≤ H := by
  classical
  by_contra! h
  have small : ∀ J : Finset L, J.card ≤ H →
      Realizes (@Avoid L) (fun _ => ()) J := by
    intro J size
    have exists_out : ∃ t : L, t ∉ J := by
      by_contra! allin
      have eq : J = Finset.univ := Finset.eq_univ_iff_forall.mpr allin
      rw [eq, Finset.card_univ] at size
      exact h.not_ge size
    obtain ⟨t, ht⟩ := exists_out
    exact ⟨t, fun i hi e => ht (e ▸ hi)⟩
  obtain ⟨t, ht⟩ := hw (fun _ => ()) small
  exact ht t rfl

theorem unique_transfer {H : ℕ} (hw : Width M H) (test : LocalTest u M H)
    (sep : ∀ s t t', (∀ i, M i (u s i) t) → (∀ i, M i (u s i) t') → t = t') :
    ∃! f : S → T, ∀ s i, M i (u s i) (f s) := by
  have all := (transfer_iff u M hw).mpr test
  unfold Transfers at all
  choose f hf using all
  refine ⟨f, hf, ?_⟩
  intro g hg
  funext s
  exact sep s _ _ (hg s) (hf s)

variable {K : Type*} [Fintype K] {V : K → Type*}
variable (R : (k : K) → (i : I) → A i → V k → Prop)

def Portfolio (i : I) (a : A i) (t : Sigma V) : Prop := R t.1 i a t.2

theorem portfolio_width (H : K → ℕ) (h : ∀ k, Width (R k) (H k)) :
    Width (Portfolio R) (∑ k, H k) := by
  classical
  intro a test
  by_contra fail
  have bad (k : K) : ¬ ∃ t, ∀ i, R k i (a i) t := by
    rintro ⟨t, ht⟩
    exact fail ⟨⟨k,t⟩, ht⟩
  choose J size reject using fun k => obstruction (R k) (h k) a (bad k)
  have bound : (Finset.univ.biUnion J).card ≤ ∑ k, H k :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun k _ => size k))
  obtain ⟨⟨k,t⟩, ht⟩ := test (Finset.univ.biUnion J) bound
  exact reject k ⟨t, fun i hi =>
    ht i (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable (D : Set E) (F : (i : I) → A i → Set E)

def Fits (i : I) (a : A i) (v : D) : Prop := v.val ∈ F i a

theorem convex_finite_test
    (cv : ∀ i a, Convex ℝ (D ∩ F i a)) (a : (i : I) → A i)
    (test : ∀ J : Finset I, J.card ≤ Module.finrank ℝ E + 1 →
      Realizes (Fits D F) a J) (Q : Finset I) :
    Realizes (Fits D F) a Q := by
  classical
  by_cases hq : Q.Nonempty
  · let sets := fun i => D ∩ F i (a i)
    have small : ∀ J ⊆ Q, J.card ≤ Module.finrank ℝ E + 1 →
        (⋂ i ∈ J, sets i).Nonempty := by
      intro J _ size
      obtain ⟨x, hx⟩ := test J size
      refine ⟨x.val, ?_⟩
      simp only [Set.mem_iInter]
      exact fun i hi => ⟨x.property, hx i hi⟩
    obtain ⟨x, hx⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := sets)
      (fun i _ => cv i (a i)) small
    simp only [Set.mem_iInter] at hx
    obtain ⟨j, hj⟩ := hq
    exact ⟨⟨x, (hx j hj).1⟩, fun i hi => (hx i hi).2⟩
  · have eq : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq
    exact test Q (by simp [eq])

theorem finite_convex [Fintype I] (cv : ∀ i a, Convex ℝ (D ∩ F i a)) :
    Width (Fits D F) (Module.finrank ℝ E + 1) := by
  intro a test
  obtain ⟨x, hx⟩ := convex_finite_test D F cv a test Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩

theorem compact_convex (cd : IsCompact D) (cl : ∀ i a, IsClosed (D ∩ F i a))
    (cv : ∀ i a, Convex ℝ (D ∩ F i a)) :
    Width (Fits D F) (Module.finrank ℝ E + 1) := by
  intro a test
  let sets := fun i => D ∩ F i (a i)
  have finite : ∀ J : Finset I, (D ∩ ⋂ i ∈ J, sets i).Nonempty := by
    intro J
    obtain ⟨x, hx⟩ := convex_finite_test D F cv a test J
    refine ⟨x.val, x.property, ?_⟩
    simp only [Set.mem_iInter]
    exact fun i hi => ⟨x.property, hx i hi⟩
  obtain ⟨x, xd, hx⟩ := cd.inter_iInter_nonempty sets (fun i => cl i (a i)) finite
  exact ⟨⟨x, xd⟩, fun i => (Set.mem_iInter.mp hx i).2⟩

end MeridianWidth
