import Mathlib

namespace GaugePaths

inductive Walk {V : Type*} (Edge : V → V → ℝ → Prop) : V → V → ℝ → Prop where
  | nil (a : V) : Walk Edge a a 0
  | snoc {a b c : V} {w z : ℝ} :
      Walk Edge a b w → Edge b c z → Walk Edge a c (w + z)

theorem path_bound {V : Type*} {Edge : V → V → ℝ → Prop} (x : V → ℝ)
    (h : ∀ a b w, Edge a b w → x b - x a ≤ w)
    {a b : V} {w : ℝ} (p : Walk Edge a b w) : x b - x a ≤ w := by
  induction p with
  | nil => simp
  | @snoc b c w z _ e ih =>
    have q := h b c z e
    linarith

theorem sharp_bound {V : Type*} {Edge : V → V → ℝ → Prop}
    {a b : V} {w : ℝ} (p : Walk Edge a b w)
    (d : V → ℝ) (d0 : d a = 0) (db : d b = w)
    (h : ∀ i j u, Edge i j u → d j - d i ≤ u) :
    (∀ x : V → ℝ, (∀ i j u, Edge i j u → x j - x i ≤ u) → x b - x a ≤ w) ∧
    (∃ x : V → ℝ, (∀ i j u, Edge i j u → x j - x i ≤ u) ∧ x b - x a = w) := by
  exact ⟨fun x hx => path_bound x hx p, ⟨d, h, by simp [d0, db]⟩⟩

#print axioms path_bound
#print axioms sharp_bound
end GaugePaths
