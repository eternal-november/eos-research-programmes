import Mathlib

open scoped BigOperators

namespace MeridianRank

universe u v
variable {I : Type u} [Fintype I] {V : Type v} [AddCommGroup V] [Module ℝ V]

def NoPositiveBoundary (M : I → V) (h : I → ℝ) : Prop :=
  ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∃ i, w i = 0) →
    ∑ i, w i • M i = 0 → ∑ i, w i * h i ≤ 0

variable {M : I → V} {h : I → ℝ}

theorem entries_equal (hM : ∑ i, M i = 0) (hh : 0 < ∑ i, h i)
    (hb : NoPositiveBoundary M h) {w : I → ℝ} (hw : ∑ i, w i • M i = 0)
    (j k : I) : w j = w k := by
  have ne : (Finset.univ : Finset I).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ w ne
  obtain ⟨b, _, hb'⟩ := Finset.exists_max_image Finset.univ w ne
  have lo (i : I) : w a ≤ w i := ha i (Finset.mem_univ i)
  have hi (i : I) : w i ≤ w b := hb' i (Finset.mem_univ i)
  have hlo : ∑ i, (w i - w a) • M i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hw, hM, smul_zero, sub_self]
  have hhi : ∑ i, (w b - w i) • M i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hw, hM, smul_zero, sub_self]
  have low := hb (fun i => w i - w a) (fun i => sub_nonneg.mpr (lo i)) ⟨a, sub_self _⟩ hlo
  have high := hb (fun i => w b - w i) (fun i => sub_nonneg.mpr (hi i)) ⟨b, sub_self _⟩ hhi
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at low high
  have ba : w b ≤ w a := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [low, high]
  exact le_antisymm ((hi j).trans (ba.trans (lo k))) ((hi k).trans (ba.trans (lo j)))

theorem kernel (hM : ∑ i, M i = 0) (hh : 0 < ∑ i, h i)
    (hb : NoPositiveBoundary M h) :
    (Fintype.linearCombination ℝ M).ker = Submodule.span ℝ {(1 : I → ℝ)} := by
  obtain ⟨j, _⟩ := Finset.nonempty_of_sum_ne_zero (ne_of_gt hh)
  ext w
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Submodule.mem_span_singleton]
  constructor
  · intro hw
    refine ⟨w j, ?_⟩
    funext i
    simpa using entries_equal hM hh hb hw j i
  · rintro ⟨t, rfl⟩
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.smul_sum, hM, smul_zero]

theorem nullity (hM : ∑ i, M i = 0) (hh : 0 < ∑ i, h i)
    (hb : NoPositiveBoundary M h) :
    Module.finrank ℝ (Fintype.linearCombination ℝ M).ker = 1 := by
  obtain ⟨j, _⟩ := Finset.nonempty_of_sum_ne_zero (ne_of_gt hh)
  rw [kernel hM hh hb]
  apply finrank_span_singleton
  intro he
  exact one_ne_zero (congrFun he j : (1 : ℝ) = 0)

theorem rank (hM : ∑ i, M i = 0) (hh : 0 < ∑ i, h i)
    (hb : NoPositiveBoundary M h) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range M)) + 1 = Fintype.card I := by
  have hr := (Fintype.linearCombination ℝ M).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, nullity hM hh hb, Module.finrank_pi] at hr
  exact hr

theorem boundary_iff (hM : ∑ i, M i = 0) (hh : 0 < ∑ i, h i) :
    NoPositiveBoundary M h ↔
      ∀ w : I → ℝ, (∑ i, w i • M i = 0) → ∀ j k, w j = w k := by
  constructor
  · intro hb w hw j k
    exact entries_equal hM hh hb hw j k
  · intro hc w _ hz hw
    obtain ⟨j, hj⟩ := hz
    have h0 (i : I) : w i = 0 := (hc w hw i j).trans hj
    simp only [h0, zero_mul, Finset.sum_const_zero, le_refl]

theorem independent_on_proper (hM : ∑ i, M i = 0) (hh : 0 < ∑ i, h i)
    (hb : NoPositiveBoundary M h) (P : I → Prop) (j : I) (hj : ¬ P j) :
    LinearIndependent ℝ (fun i : {i // P i} => M i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let w : I → ℝ := fun k => if hp : P k then c ⟨k, hp⟩ else 0
  have ins (k : {k // P k}) : w k.val = c k := by simp [w, k.property]
  have outs (k : {k // ¬ P k}) : w k.val = 0 := by simp [w, k.property]
  have hw : ∑ k, w k • M k = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype P]
    simp only [ins, outs, zero_smul, Finset.sum_const_zero, add_zero, hc]
  have h0 : w j = 0 := by simp [w, hj]
  exact (ins i).symm.trans ((entries_equal hM hh hb hw i.val j).trans h0)

end MeridianRank
