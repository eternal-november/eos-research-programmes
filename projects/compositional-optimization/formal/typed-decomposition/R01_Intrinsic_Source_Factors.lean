import Mathlib

namespace IntrinsicBlock

variable {R : Type*} [Ring R]

def Idem (e : R) : Prop := e*e=e
def Central (e : R) : Prop := ∀ r : R, e*r=r*e

theorem complement_right {e : R} (h : Idem e) : e*(1-e)=0 := by
  rw [mul_sub, mul_one, h, sub_self]

theorem complement_left {e : R} (h : Idem e) : (1-e)*e=0 := by
  rw [sub_mul, one_mul, h, sub_self]

theorem left_corner {e : R} (h : Idem e) (r : R) :
    e*(e*r*(1-e))=e*r*(1-e) := by
  calc
    _ = (e*e)*r*(1-e) := by noncomm_ring
    _ = _ := by rw [h]

theorem right_corner {e : R} (h : Idem e) (r : R) :
    (e*r*(1-e))*e=0 := by
  calc
    _ = e*r*((1-e)*e) := by noncomm_ring
    _ = 0 := by rw [complement_left h, mul_zero]

theorem upper_square {e : R} (h : Idem e) (r : R) :
    (e*r*(1-e))*(e*r*(1-e))=0 := by
  calc
    _ = (((e*r*(1-e))*e)*r)*(1-e) := by noncomm_ring
    _ = 0 := by rw [right_corner h, zero_mul, zero_mul]

theorem upper_shear {e : R} (h : Idem e) (r : R) : Idem (e + e*r*(1-e)) := by
  unfold Idem
  rw [add_mul, mul_add, mul_add, h, left_corner h, right_corner h, upper_square h, zero_add, add_zero]

theorem upper_vanish {e : R} (h : Idem e)
    (test : ∀ f : R, Idem f → e*f=f*e) (r : R) : e*r*(1-e)=0 := by
  have z := test _ (upper_shear h r)
  rw [mul_add, add_mul, left_corner h, right_corner h] at z
  exact add_left_cancel z

theorem complement_idem {e : R} (h : Idem e) : Idem (1-e) := by
  unfold Idem
  rw [mul_sub, mul_one, complement_left h, sub_zero]

theorem complement_test {e : R}
    (test : ∀ f : R, Idem f → e*f=f*e) : ∀ f : R, Idem f → (1-e)*f=f*(1-e) := by
  intro f hf
  rw [sub_mul, mul_sub, one_mul, mul_one, test _ hf]

theorem lower_vanish {e : R} (h : Idem e)
    (test : ∀ f : R, Idem f → e*f=f*e) (r : R) : (1-e)*r*e=0 := by
  have z := upper_vanish (complement_idem h) (complement_test test) r
  simpa only [sub_sub_cancel] using z

theorem central_iff_tests {e : R} (h : Idem e) :
    Central e ↔ ∀ f : R, Idem f → e*f=f*e := by
  constructor
  · intro z f _
    exact z f
  · intro test r
    have u := upper_vanish h test r
    have l := lower_vanish h test r
    calc
      e*r = e*r*e + e*r*(1-e) := by noncomm_ring
      _ = e*r*e := by rw [u, add_zero]
      _ = e*r*e + (1-e)*r*e := by rw [l, add_zero]
      _ = r*e := by noncomm_ring

theorem shear_witness {e r : R} (h : Idem e) (hn : e*r*(1-e)≠0) :
    ∃ f : R, Idem f ∧ e*f≠f*e := by
  refine ⟨_, upper_shear h r, ?_⟩
  intro hc
  rw [mul_add, add_mul, left_corner h, right_corner h] at hc
  exact hn (add_left_cancel hc)

section Incidence
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Orth (p : I → R) : Prop := ∀ i j, p i * p j = if i=j then p i else 0

omit [Fintype I] in
theorem row_mask (p : I → R) (h : Orth p) (s : Finset I) (i : I) :
    p i * (∑ a ∈ s, p a) = if i∈s then p i else 0 := by
  classical
  rw [Finset.mul_sum]
  unfold Orth at h
  simp_rw [h]
  simp

omit [Fintype I] in
theorem col_mask (p : I → R) (h : Orth p) (s : Finset I) (i : I) :
    (∑ a ∈ s, p a)*p i = if i∈s then p i else 0 := by
  classical
  rw [Finset.sum_mul]
  unfold Orth at h
  simp_rw [h]
  simp

omit [DecidableEq I] [DecidableEq J] in
theorem matrix_total (p : I → R) (q : J → R) (hp : ∑ i, p i = 1)
    (hq : ∑ j, q j = 1) (x : R) : ∑ i, ∑ j, p i*x*q j = x := by
  calc
    _ = ∑ i, p i*x*(∑ j, q j) := by simp_rw [Finset.mul_sum]
    _ = (∑ i, p i)*x := by rw [hq, Finset.sum_mul]; simp
    _ = _ := by rw [hp, one_mul]

theorem mask_cut_iff (p : I → R) (q : J → R) (op : Orth p) (oq : Orth q)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) (s : Finset I) (t : Finset J) :
    (∑ i ∈ s, p i) = (∑ j ∈ t, q j) ↔
      ∀ i j, p i*q j ≠ 0 → (i∈s ↔ j∈t) := by
  classical
  constructor
  · intro he i j hn
    have hc := congrArg (fun x : R => p i*x*q j) he
    change (p i*(∑ a ∈ s, p a))*q j = p i*(∑ b ∈ t, q b)*q j at hc
    rw [row_mask p op, mul_assoc, col_mask q oq] at hc
    by_cases hi : i∈s <;> by_cases hj : j∈t <;> simp_all
  · intro h
    rw [← matrix_total p q hp hq (∑ a ∈ s, p a),
        ← matrix_total p q hp hq (∑ b ∈ t, q b)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [row_mask p op, mul_assoc, col_mask q oq]
    by_cases hz : p i*q j = 0
    · by_cases hi : i∈s <;> by_cases hj : j∈t <;> simp_all
    · have htest := h i j hz
      by_cases hi : i∈s <;> by_cases hj : j∈t <;> simp_all

theorem cut_central_iff (p : I → R) (op : Orth p) (hp : ∑ i, p i = 1) (s : Finset I) :
    Central (∑ i ∈ s, p i) ↔
      ∀ i j r, p i*r*p j ≠ 0 → (i∈s ↔ j∈s) := by
  classical
  constructor
  · intro he i j r hn
    have hc := congrArg (fun x : R => p i*x*p j) (he r)
    change p i*((∑ a ∈ s, p a)*r)*p j = p i*(r*(∑ a ∈ s, p a))*p j at hc
    rw [← mul_assoc (p i), row_mask p op] at hc
    have hright : p i*(r*(∑ a ∈ s, p a))*p j = (p i*r)*((∑ a ∈ s, p a)*p j) :=
      by noncomm_ring
    rw [hright, col_mask p op] at hc
    by_cases hi : i∈s <;> by_cases hj : j∈s <;> simp_all
  · intro h r
    let z := ∑ a ∈ s, p a
    change z*r = r*z
    rw [← matrix_total p p hp hp (z*r), ← matrix_total p p hp hp (r*z)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hl : p i*(z*r)*p j = (p i*z)*r*p j := by noncomm_ring
    have hr : p i*(r*z)*p j = (p i*r)*(z*p j) := by noncomm_ring
    rw [hl, hr]
    dsimp only [z]
    rw [row_mask p op, col_mask p op]
    by_cases hz : p i*r*p j = 0
    · by_cases hi : i∈s <;> by_cases hj : j∈s <;> simp_all
    · have hh := h i j r hz
      by_cases hi : i∈s <;> by_cases hj : j∈s <;> simp_all

theorem component_corner {c e : R} (hc : Idem c) (hz : Central c) (he : Idem e) :
    Idem (c*e) ∧ e*(c*e)=c*e ∧ (c*e)*e=c*e := by
  have hr : (c*e)*e=c*e := by rw [mul_assoc, he]
  have hl : e*(c*e)=c*e := by rw [← mul_assoc, ← hz e, hr]
  refine ⟨?_, hl, hr⟩
  change c*e*(c*e)=c*e
  calc
    _ = c*(e*(c*e)) := by rw [mul_assoc]
    _ = c*(c*e) := by rw [hl]
    _ = _ := by rw [← mul_assoc, hc]

theorem central_mask_exists (p : I → R) (op : Orth p) (hp : ∑ i, p i = 1)
    (atom : ∀ i x, Idem x → p i*x=x → x*p i=x → x=0 ∨ x=p i)
    (c : R) (hc : Idem c) (hz : Central c) :
    ∃ s : Finset I, c = ∑ i ∈ s, p i := by
  classical
  let s := Finset.univ.filter (fun i => c*p i=p i)
  refine ⟨s, ?_⟩
  calc
    c = c*(∑ i, p i) := by rw [hp, mul_one]
    _ = ∑ i, c*p i := by rw [Finset.mul_sum]
    _ = ∑ i, (if c*p i=p i then p i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      have hh : Idem (p i) := by simpa [Idem] using op i i
      obtain ⟨h1,h2,h3⟩ := component_corner hc hz hh
      rcases atom i (c*p i) h1 h2 h3 with h0|hpi
      · rw [h0]; split_ifs with h <;> simp_all
      · rw [if_pos hpi, hpi]
    _ = _ := by simp [s, Finset.sum_filter]

end Incidence
end IntrinsicBlock
