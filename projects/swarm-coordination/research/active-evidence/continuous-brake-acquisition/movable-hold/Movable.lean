import Mathlib
noncomputable section
namespace Movable
def peak (s k : ℝ) := (s+k)/2
def best (s k V a : ℝ) := min V (min a (peak s k))

theorem pointwise_bound (s k V a σ v : ℝ)
    (vV : v ≤ V) (vσ : v ≤ σ) (σa : σ ≤ a) (vend : v ≤ k+s-σ) :
    v ≤ best s k V a := by
  unfold best peak
  exact le_min vV (le_min (le_trans vσ σa) (by linarith))

theorem bound_attained (s k V a : ℝ) (klo : -s ≤ k)
    (V0 : 0 ≤ V) (a0 : 0 ≤ a) (as_ : a ≤ s) :
    let σ := best s k V a
    0 ≤ σ ∧ σ ≤ a ∧ σ ≤ V ∧ σ ≤ s ∧ σ ≤ k+s-σ := by
  intro σ
  have pp : 0 ≤ peak s k := by unfold peak; linarith
  have hh : σ ≤ peak s k := le_trans (min_le_right _ _) (min_le_right _ _)
  have ha : σ ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hV : σ ≤ V := min_le_left _ _
  unfold peak at hh
  exact ⟨le_min V0 (le_min a0 pp), ha, hV, ha.trans as_, by linarith⟩

theorem gain_mono (s k l V a δ : ℝ) (hkl : k ≤ l) (hd : 0 ≤ δ) :
    δ * best s k V a ≤ δ * best s l V a := by
  apply mul_le_mul_of_nonneg_left _ hd
  apply min_le_min le_rfl
  apply min_le_min le_rfl
  unfold peak
  linarith

theorem threshold (V a : ℝ) :
    (37/40 : ℝ) ≤ 361/400 + (1/10) * best (2/5) (2/5) V a ↔
    (9/40 : ℝ) ≤ V ∧ (9/40 : ℝ) ≤ a := by
  have h : peak (2/5) (2/5) = (2/5 : ℝ) := by unfold peak; norm_num
  unfold best
  rw [h]
  constructor
  · intro z
    have b : (9/40 : ℝ) ≤ min V (min a (2/5)) := by linarith
    exact ⟨b.trans (min_le_left _ _), b.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  · rintro ⟨v,b⟩
    have z : (9/40 : ℝ) ≤ min V (min a (2/5)) := le_min v (le_min b (by norm_num))
    linarith

#print axioms pointwise_bound
#print axioms bound_attained
#print axioms gain_mono
#print axioms threshold
end Movable
