import Mathlib

namespace MomentGradeIntegration

open Finset
open scoped BigOperators

section Rel
variable {I J K : Type*} [Fintype I]

def Matches (u v : I → ℝ) (g : J → I → ℝ) : Prop :=
  ∀ j, ∑ i, u i * g j i = ∑ i, v i * g j i

def Readout (u f : I → ℝ) : ℝ := ∑ i, u i * f i

theorem matches_refl (u : I → ℝ) (g : J → I → ℝ) : Matches u u g :=
  fun _ => rfl

theorem matches_symm (u v : I → ℝ) (g : J → I → ℝ) (h : Matches u v g) :
    Matches v u g := fun j => (h j).symm

theorem matches_trans (u v w : I → ℝ) (g : J → I → ℝ)
    (h : Matches u v g) (h' : Matches v w g) : Matches u w g :=
  fun j => (h j).trans (h' j)

theorem readout_add (u f h : I → ℝ) :
    Readout u (fun i => f i + h i) = Readout u f + Readout u h := by
  simp only [Readout, mul_add, Finset.sum_add_distrib]

theorem readout_scale (u f : I → ℝ) (c : ℝ) :
    Readout u (fun i => c * f i) = c * Readout u f := by
  simp only [Readout, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem readout_linear_combination [Fintype J] (u : I → ℝ) (g : J → I → ℝ) (c : J → ℝ) :
    Readout u (fun i => ∑ j, c j * g j i) = ∑ j, c j * Readout u (g j) := by
  simp only [Readout, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _; ring

theorem matches_readout [Fintype J] (u v : I → ℝ) (g : J → I → ℝ) (c : J → ℝ)
    (h : Matches u v g) :
    Readout u (fun i => ∑ j, c j * g j i) =
    Readout v (fun i => ∑ j, c j * g j i) := by
  rw [readout_linear_combination, readout_linear_combination]
  apply Finset.sum_congr rfl
  intro j _
  change c j * (∑ i, u i * g j i) = c j * (∑ i, v i * g j i)
  rw [h j]

theorem matches_matrix_transport [Fintype J] (u v : I → ℝ) (g : J → I → ℝ)
    (g' : K → I → ℝ) (M : K → J → ℝ)
    (hM : ∀ k i, g' k i = ∑ j, M k j * g j i) (h : Matches u v g) :
    Matches u v g' := by
  intro k
  have eq : g' k = (fun i => ∑ j, M k j * g j i) := funext (hM k)
  change Readout u (g' k) = Readout v (g' k)
  rw [eq]
  exact matches_readout u v g (M k) h

def Probability (u : I → ℝ) : Prop := (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1

theorem readout_const (u : I → ℝ) (e : ℝ) (h : Probability u) :
    Readout u (fun _ => e) = e := by
  unfold Readout
  rw [← Finset.sum_mul, h.2, one_mul]

theorem readout_mono (u f h : I → ℝ) (hu : Probability u) (hf : ∀ i, f i ≤ h i) :
    Readout u f ≤ Readout u h := by
  unfold Readout
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hu.1 i)

theorem readout_error (u f h : I → ℝ) (e : ℝ) (hu : Probability u)
    (he : ∀ i, |f i - h i| ≤ e) : |Readout u f - Readout u h| ≤ e := by
  apply abs_le.mpr
  have hle := readout_mono u f (fun i => h i + e) hu (fun i => by
    have a := (abs_le.mp (he i)).2; linarith)
  rw [readout_add, readout_const u e hu] at hle
  have hge := readout_mono u h (fun i => f i + e) hu (fun i => by
    have a := (abs_le.mp (he i)).1; linarith)
  rw [readout_add, readout_const u e hu] at hge
  exact ⟨by linarith, by linarith⟩

theorem dual_radius (u v f h : I → ℝ) (e : ℝ)
    (hu : Probability u) (hv : Probability v)
    (he : ∀ i, |f i - h i| ≤ e) (hm : Readout u h = Readout v h) :
    |Readout u f - Readout v f| ≤ 2 * e := by
  have h1 := readout_error u f h e hu he
  have h2 := readout_error v f h e hv he
  apply abs_le.mpr
  have p := abs_le.mp h1
  have q := abs_le.mp h2
  exact ⟨by linarith [p.1,q.2], by linarith [p.2,q.1]⟩

theorem finite_dual_radius [Fintype J] (u v f : I → ℝ) (g : J → I → ℝ) (c : J → ℝ)
    (e : ℝ) (hu : Probability u) (hv : Probability v)
    (h : Matches u v g)
    (he : ∀ i, |f i - (∑ j, c j * g j i)| ≤ e) :
    |Readout u f - Readout v f| ≤ 2 * e :=
  dual_radius u v f _ e hu hv he (matches_readout u v g c h)

theorem matching_feature_equal_on_fiber [Fintype J] (u v : I → ℝ) (g : J → I → ℝ)
    (z : I → K) (z0 : K) (hz : ∀ i, z i = z0) (a : J → K → ℝ)
    (h : Matches u v g) :
    Readout u (fun i => ∑ j, a j (z i) * g j i) =
    Readout v (fun i => ∑ j, a j (z i) * g j i) := by
  simp only [hz]
  exact matches_readout u v g (fun j => a j z0) h

theorem probability_mix (u v : I → ℝ) (t : ℝ) (hu : Probability u)
    (hv : Probability v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Probability (fun i => (1-t) * u i + t * v i) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (by linarith) (hu.1 i)) (mul_nonneg ht (hv.1 i))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.2, hv.2]
    ring

theorem readout_mix (u v f : I → ℝ) (t : ℝ) :
    Readout (fun i => (1-t)*u i+t*v i) f =
    (1-t)*Readout u f+t*Readout v f := by
  unfold Readout
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem shared_record_mix (u v w q : I → ℝ) (g : J → I → ℝ) (t : ℝ)
    (h : ∀ j, (1-t)*(Readout u (g j)-Readout v (g j)) =
       t*(Readout q (g j)-Readout w (g j))) :
    Matches (fun i => (1-t)*u i+t*w i) (fun i => (1-t)*v i+t*q i) g := by
  intro j
  change Readout (fun i => (1-t)*u i+t*w i) (g j) =
    Readout (fun i => (1-t)*v i+t*q i) (g j)
  rw [readout_mix, readout_mix]
  linarith [h j]

end Rel

section Geometry
theorem correction_weight_nonneg (d r : ℝ) (hd : 0 ≤ d) (hr : 0 < r) :
    0 ≤ d/(d+2*r) := by positivity

theorem correction_weight_lt_one (d r : ℝ) (hd : 0 ≤ d) (hr : 0 < r) :
    d/(d+2*r) < 1 := by
  apply (div_lt_one (by linarith : 0 < d+2*r)).2
  linarith

theorem correction_balance (d r : ℝ) (hd : 0 ≤ d) (hr : 0 < r) :
    (1-d/(d+2*r))*d = (d/(d+2*r))*(2*r) := by
  have hn : d+2*r ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem correction_weight_bound (d r : ℝ) (hd : 0 ≤ d) (hr : 0 < r) :
    d/(d+2*r) ≤ d/(2*r) := by
  apply div_le_div_of_nonneg_left hd (by positivity)
  linarith

theorem correction_matches_coordinates (a b c j d r : ℝ) (hd : 0 < d) (hr : 0 < r)
    (h : a-b = d*j) :
    (1-d/(d+2*r))*a+(d/(d+2*r))*(c-r*j) =
    (1-d/(d+2*r))*b+(d/(d+2*r))*(c+r*j) := by
  have hb := correction_balance d r (le_of_lt hd) hr
  have hc := congrArg (fun x : ℝ => x*j) hb
  have hdj := congrArg (fun x : ℝ => (1-d/(d+2*r))*x) h
  dsimp at hc hdj
  nlinarith

theorem correction_cost (a b c d m M t : ℝ)
    (ha : a ≤ M) (hb : m ≤ b) (hc : m ≤ c) (hd : d ≤ M)
    (ht : 0 ≤ t) :
    (1-t)*(a-b) + t*(c-d) ≥ (a-b) - 2*t*(M-m) := by
  nlinarith [mul_nonneg ht (show 0 ≤ M-a by linarith),
    mul_nonneg ht (show 0 ≤ b-m by linarith),
    mul_nonneg ht (show 0 ≤ c-m by linarith),
    mul_nonneg ht (show 0 ≤ M-d by linarith)]

theorem correction_error_bound (outer a b c d m M t eta trueVal : ℝ)
    (ha : a ≤ M) (hb : m ≤ b) (hc : m ≤ c) (hd : d ≤ M)
    (ht : 0 ≤ t)
    (happrox : outer ≤ (a-b)/2+eta)
    (htrue : ((1-t)*(a-b) + t*(c-d))/2 ≤ trueVal) :
    outer ≤ trueVal+eta+t*(M-m) := by
  have h := correction_cost a b c d m M t ha hb hc hd ht
  linarith

theorem pair_cross_bound (a b a' b' e l s t : ℝ)
    (h1 : |a-a'| ≤ l*s) (h2 : |b-b'| ≤ l*t) (h3 : |a'-b'| ≤ 2*e) :
    |a-b| ≤ 2*e+l*(s+t) := by
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  apply abs_le.mpr
  constructor <;> nlinarith

theorem pair_cross_to_decoder (f g e L d : ℝ) (h : |f-g| ≤ 2*e+L*d) :
    f-e-L*d ≤ g+e := by
  linarith [(abs_le.mp h).2]

theorem decoder_window (f g e : ℝ) (h1 : f-e ≤ g) (h2 : g ≤ f+e) :
    |f-g| ≤ e := abs_le.mpr ⟨by linarith,by linarith⟩

theorem exact_radius_lower (f g a b e : ℝ) (he : |f-a|≤e) (hf : |g-b|≤e) (h : a=b) :
    |f-g|/2 ≤ e := by
  subst b
  have p:=abs_le.mp he
  have q:=abs_le.mp hf
  have r : |f-g| ≤ 2*e := abs_le.mpr ⟨by linarith [p.1,q.2],by linarith [p.2,q.1]⟩
  linarith

theorem correction_displacement (d r R : ℝ) (hd : 0 ≤ d) (hr : 0 < r)
    (hR : 0 ≤ R) : 2*(d/(d+2*r))*R + (1-d/(d+2*r))*d ≤ d*(1+R/r) := by
  have h1 := correction_weight_bound d r hd hr
  have h2 := correction_weight_nonneg d r hd hr
  have h3 := mul_le_mul_of_nonneg_right h1 hR
  have h4 := mul_nonneg h2 hd
  have eq : 2 * (d / (2*r)) * R = d * (R/r) := by
    field_simp
  nlinarith [eq]

theorem quadratic_line_upper (x z : ℝ) (hz : 0 < z) (hx : 0 ≤ x) (h'x : x ≤ z) :
    |x^2/z-(x-z/8)| ≤ z/8 := by
  have hmul := mul_nonneg hx (show 0 ≤ z-x by linarith)
  have hsq := sq_nonneg (x-z/2)
  apply abs_le.mpr
  constructor
  · have h : x-z/4 ≤ x^2/z := (le_div_iff₀ hz).2 (by nlinarith)
    linarith
  · have h : x^2/z ≤ x := (div_le_iff₀ hz).2 (by nlinarith)
    linarith


theorem quadratic_line_lower (a b e : ℝ)
    (h0 : |0-a| ≤ e) (hhalf : |1/4-(a+b/2)| ≤ e)
    (h1 : |1-(a+b)| ≤ e) : 1/8 ≤ e := by
  have x := (abs_le.mp h0).2
  have y := (abs_le.mp h1).2
  have z := (abs_le.mp hhalf).1
  linarith

theorem affine_nonlinearity_gap (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    |x*x-(x-1/8)| ≤ 1/8 := by
  have h := quadratic_line_upper x 1 (by norm_num) hx hy
  norm_num at h ⊢
  simpa [pow_two] using h

theorem exact_error_strict_impossibility (e E ε : ℝ) (h : e ≤ E) (h' : ε < e) :
    ¬ E ≤ ε := by linarith

theorem exact_error_limit_threshold (e E δ ε : ℝ) (h : E ≤ e+δ) (h' : δ < ε-e) :
    E < ε := by linarith

end Geometry
end MomentGradeIntegration
