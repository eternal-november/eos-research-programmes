import Mathlib

namespace NativeStability
open scoped BigOperators
universe u v w

section Source
variable {E : Type u} {S : Type v} [Fintype E] [Fintype S] [DecidableEq S]
variable (p : E → S)

def Push (z : E → ℝ) (s : S) : ℝ :=
  ∑ e, if p e = s then z e else 0

def Size₁ {X : Type w} [Fintype X] (z : X → ℝ) : ℝ := ∑ x, |z x|

def Pair {X : Type w} [Fintype X] (z f : X → ℝ) : ℝ := ∑ x, z x * f x

theorem push_pairing (z : E → ℝ) (c : S → ℝ) :
    Pair (Push p z) c = Pair z (c ∘ p) := by
  classical
  simp only [Pair,Push,Finset.sum_mul,Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_eq_single (p e)]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

theorem size_nonneg {X : Type w} [Fintype X] (z : X → ℝ) :
    0 ≤ Size₁ z := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem push_norm_le (z : E → ℝ) :
    Size₁ (Push p z) ≤ Size₁ z := by
  classical
  unfold Size₁ Push
  calc
    ∑ s, |∑ e, if p e = s then z e else 0| ≤
        ∑ s, ∑ e, |if p e = s then z e else 0| :=
      Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e, |z e| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_eq_single (p e)]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · simp

theorem pair_add {X : Type w} [Fintype X] (z f g : X → ℝ) :
    Pair z (fun x => f x + g x) = Pair z f + Pair z g := by
  simp [Pair,mul_add,Finset.sum_add_distrib]

theorem pair_shift_upper {X : Type w} [Fintype X] (z b : X → ℝ) (r : ℝ)
    (hb : ∀ x, |b x| ≤ r) :
    Pair z b ≤ r * Size₁ z := by
  unfold Pair Size₁
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    z x * b x ≤ |z x * b x| := le_abs_self _
    _ = |z x| * |b x| := abs_mul _ _
    _ ≤ |z x| * r := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
    _ = r * |z x| := mul_comm _ _

noncomputable def WorstShift {X : Type w} (z : X → ℝ) (r : ℝ) : X → ℝ :=
  fun x => if 0 ≤ z x then r else -r

theorem worst_shift_bound {X : Type w} (z : X → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ∀ x, |WorstShift z r x| ≤ r := by
  intro x
  by_cases h : 0 ≤ z x <;> simp [WorstShift,h,abs_of_nonneg hr]

theorem worst_shift_pair {X : Type w} [Fintype X] (z : X → ℝ) (r : ℝ) :
    Pair z (WorstShift z r) = r * Size₁ z := by
  unfold Pair Size₁
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 0 ≤ z x
  · simp [WorstShift,h,abs_of_nonneg h,mul_comm]
  · have hh : z x ≤ 0 := le_of_lt (lt_of_not_ge h)
    simp [WorstShift,h,abs_of_nonpos hh,mul_comm]

def DualAccept (P : (E → ℝ) → ℝ) (c : S → ℝ) : Prop :=
  ∀ z, Pair (Push p z) c ≤ P z

def Robust (P : (E → ℝ) → ℝ) (c : S → ℝ) (r : ℝ) : Prop :=
  ∀ b : S → ℝ, (∀ s, |b s| ≤ r) → DualAccept p P (fun s => c s + b s)

theorem robust_exact_iff (P : (E → ℝ) → ℝ) (c : S → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    Robust p P c r ↔
      ∀ z, Pair (Push p z) c + r * Size₁ (Push p z) ≤ P z := by
  constructor
  · intro H z
    have hh := H (WorstShift (Push p z) r) (worst_shift_bound _ _ hr) z
    rw [pair_add,worst_shift_pair] at hh
    exact hh
  · intro H b hb z
    rw [pair_add]
    linarith [pair_shift_upper (Push p z) b r hb, H z]

theorem robust_radius_test (P : (E → ℝ) → ℝ) (c : S → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (H : DualAccept p P c) :
    Robust p P c r ↔
      ∀ z, 0 < Size₁ (Push p z) →
      r ≤ (P z - Pair (Push p z) c) / Size₁ (Push p z) := by
  rw [robust_exact_iff p P c r hr]
  constructor
  · intro h z hz
    apply (le_div_iff₀ hz).2
    linarith [h z]
  · intro h z
    by_cases hz : 0 < Size₁ (Push p z)
    · have hh := (le_div_iff₀ hz).1 (h z hz)
      linarith
    · have hzero : Size₁ (Push p z) = 0 := le_antisymm (le_of_not_gt hz) (size_nonneg _)
      rw [hzero,mul_zero,add_zero]
      exact H z

theorem repair_necessary (P : (E → ℝ) → ℝ) (c b : S → ℝ) (r : ℝ)
    (hb : ∀ s, |b s| ≤ r)
    (H : DualAccept p P (fun s => c s + b s)) :
    ∀ z, Pair (Push p z) c ≤ P z + r * Size₁ (Push p z) := by
  intro z
  have h := H z
  rw [pair_add] at h
  have hn := pair_shift_upper (Push p z) (fun s => -b s) r (fun s => by simpa using hb s)
  have he : Pair (Push p z) (fun s => -b s) = -Pair (Push p z) b := by
    simp [Pair,Finset.sum_neg_distrib]
  rw [he] at hn
  linarith

theorem robust_mono (P : (E → ℝ) → ℝ) (c : S → ℝ) (r t : ℝ)
    (H : Robust p P c r) (ht : t ≤ r) : Robust p P c t := by
  intro b hb
  exact H b (fun s => (hb s).trans ht)

end Source

section Compare
variable {E : Type u} {D : Type v} {I : Type w}
variable [Fintype I]

theorem sum_abs_difference (a b : I → ℝ) (d : I → ℝ)
    (H : ∀ i, |a i - b i| ≤ d i) :
    |(∑ i, a i) - (∑ i, b i)| ≤ ∑ i, d i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => H i))

theorem residual_compare (x y : ℝ) (a b : I → ℝ) (d : I → ℝ) (e : ℝ)
    (h : |x-y| ≤ e) (H : ∀ i, |a i-b i| ≤ d i) :
    |(x - ∑ i, a i) - (y - ∑ i, b i)| ≤ e + ∑ i, d i := by
  have he : (x - ∑ i, a i) - (y - ∑ i, b i) =
      (x-y)-((∑ i,a i)-(∑ i,b i)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add h (sum_abs_difference a b d H))

theorem corresponding_residual_bound (a : E → ℝ) (b : D → ℝ)
    (f : D → E) (eta eps : ℝ)
    (H : ∀ x, |b x - a (f x)| ≤ eta) (h : ∀ y, |a y| ≤ eps) :
    ∀ x, |b x| ≤ eps + eta := by
  intro x
  have he : b x = (b x - a (f x)) + a (f x) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith [H x,h (f x)])

theorem pair_grade_separation (dist : E → E → ℝ) (f g : D → E)
    (d : ℝ) (H : ∀ x, d ≤ dist (f x) (g x)) (hd : 0 < d) :
    ∀ x, 0 < dist (f x) (g x) := fun x => hd.trans_le (H x)

end Compare

section Grammar
variable {I : Type u} [Preorder I]

def IsDown (H : Set I) : Prop := ∀ ⦃x y⦄, x ≤ y → y ∈ H → x ∈ H

def Avoid (u : I) : Set I := {x | ¬ u ≤ x}

theorem avoid_down (u : I) : IsDown (Avoid u) := by
  intro x y hxy hy hx
  exact hy (hx.trans hxy)

theorem avoid_missing (u : I) : u ∉ Avoid u := fun h => h le_rfl

theorem down_missing_subset_avoid (K : Set I) (hK : IsDown K) (u : I)
    (hu : u ∉ K) : K ⊆ Avoid u := by
  intro x hx hux
  exact hu (hK hux hx)

def LeastAccepted (A : Set I → Prop) (H : Set I) : Prop :=
  IsDown H ∧ A H ∧ ∀ K, IsDown K → A K → H ⊆ K

theorem least_iff_avoid (A : Set I → Prop)
    (monoA : ∀ H K, H ⊆ K → A H → A K)
    (H : Set I) :
    LeastAccepted A H ↔ IsDown H ∧ A H ∧ ∀ u ∈ H, ¬ A (Avoid u) := by
  constructor
  · rintro ⟨hd,hA,hle⟩
    refine ⟨hd,hA,?_⟩
    intro u hu hn
    exact avoid_missing u (hle _ (avoid_down u) hn hu)
  · rintro ⟨hd,hA,havoid⟩
    refine ⟨hd,hA,?_⟩
    intro K hk hka u hu
    by_contra h
    exact havoid u hu (monoA K (Avoid u) (down_missing_subset_avoid K hk u h) hka)

theorem robust_least_iff {T : Type v} (A : T → Set I → Prop) (H : Set I)
    (P : T → Prop)
    (monoA : ∀ t J K, J ⊆ K → A t J → A t K) :
    (∀ t, P t → LeastAccepted (A t) H) ↔
      (∀ t, P t → IsDown H ∧ A t H) ∧
        (∀ u ∈ H, ∀ t, P t → ¬ A t (Avoid u)) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro t ht
      exact ⟨(h t ht).1,(h t ht).2.1⟩
    · intro u hu t ht
      exact (least_iff_avoid (A t) (monoA t) H).1 (h t ht) |>.2.2 u hu
  · rintro ⟨h,h'⟩ t ht
    exact (least_iff_avoid (A t) (monoA t) H).2
      ⟨(h t ht).1,(h t ht).2,fun u hu => h' u hu t ht⟩

end Grammar

section Concrete

theorem rectangle_defect (a₀ a₁ a₂ b₀ b₁ eps L t : ℝ)
    (h0 : |a₀+b₀| ≤ eps) (h1 : |a₀+b₁| ≤ eps)
    (h2 : |a₁+b₀| ≤ eps) (h3 : |1-(a₂+b₁)| ≤ eps)
    (hl : |a₂-a₁| ≤ L*t) :
    1 ≤ 4*eps + L*t := by
  have h0' := (abs_le.mp h0).1
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  have h3' := (abs_le.mp h3).2
  have hl' := (abs_le.mp hl).2
  linarith

theorem rectangle_exact_lip_blowup (a₀ a₁ a₂ b₀ b₁ L t : ℝ)
    (h0 : a₀+b₀=0) (h1 : a₀+b₁=0) (h2 : a₁+b₀=0)
    (h3 : a₂+b₁=1) (hl : |a₂-a₁| ≤ L*t) (ht : 0 < t) :
    1/t ≤ L := by
  apply (div_le_iff₀ ht).2
  have hh : a₂-a₁=1 := by linarith
  rw [hh,abs_one] at hl
  exact hl

theorem rectangle_lower_error (a₀ a₁ a₂ b₀ b₁ eps L t : ℝ)
    (h0 : |a₀+b₀| ≤ eps) (h1 : |a₀+b₁| ≤ eps)
    (h2 : |a₁+b₀| ≤ eps) (h3 : |1-(a₂+b₁)| ≤ eps)
    (hl : |a₂-a₁| ≤ L*t) :
    (1-L*t)/4 ≤ eps := by linarith [rectangle_defect a₀ a₁ a₂ b₀ b₁ eps L t h0 h1 h2 h3 hl]

theorem rectangle_matching_values (eps D : ℝ) (he : 0 ≤ eps)
    (h : 4*eps + D = 1) :
    |0 + (-eps)| ≤ eps ∧ |0 + eps| ≤ eps ∧ |2*eps + (-eps)| ≤ eps ∧
      |1-(2*eps+D+eps)| ≤ eps := by
  have h1 : 2*eps + -eps = eps := by ring
  have h2 : 1-(2*eps+D+eps) = eps := by linarith
  rw [h1,h2]
  simp [abs_of_nonneg he]

theorem source_equal_cost_repair (x r : ℝ)
    (h0 : |x| ≤ r) (h1 : |x-1| ≤ r) : 1/2 ≤ r := by
  linarith [(abs_le.mp h0).2,(abs_le.mp h1).1]

theorem source_equal_cost_repair_attained :
    |(1/2 : ℝ)| ≤ 1/2 ∧ |(1/2 : ℝ)-1| ≤ 1/2 := by norm_num

theorem separation_after_matching (oldDist newDist a b delta : ℝ)
    (h : oldDist ≤ a + newDist + b) (ha : a ≤ delta) (hb : b ≤ delta) :
    oldDist - 2*delta ≤ newDist := by linarith
theorem positive_separation_after_matching (oldDist newDist a b delta : ℝ)
    (h : oldDist ≤ a + newDist + b) (ha : a ≤ delta) (hb : b ≤ delta)
    (hs : 2*delta < oldDist) : 0 < newDist := by linarith

end Concrete
end NativeStability
