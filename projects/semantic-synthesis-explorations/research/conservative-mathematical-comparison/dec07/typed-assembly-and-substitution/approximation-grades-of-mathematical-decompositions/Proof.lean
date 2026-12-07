import Mathlib
namespace ApproximateHierarchy
open scoped BigOperators

section Corner
def Mix (a b c d : ℝ) : ℝ := a+d-b-c

theorem additive_corner_zero (x x' y y' : ℝ) :
    Mix (x+y) (x+y') (x'+y) (x'+y')=0 := by unfold Mix; ring

theorem four_error_bound (a b c d a' b' c' d' e : ℝ)
    (ha : |a-a'| ≤ e) (hb : |b-b'| ≤ e) (hc : |c-c'| ≤ e) (hd : |d-d'| ≤ e) :
    |Mix a b c d - Mix a' b' c' d'| ≤ 4*e := by
  unfold Mix
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2,
    (abs_le.mp hd).1,(abs_le.mp hd).2]

theorem approximate_additive_corner (a b c d x x' y y' e : ℝ)
    (ha : |a-(x+y)| ≤ e) (hb : |b-(x+y')| ≤ e)
    (hc : |c-(x'+y)| ≤ e) (hd : |d-(x'+y')| ≤ e) : |Mix a b c d| ≤ 4*e := by
  have h := four_error_bound a b c d (x+y) (x+y') (x'+y) (x'+y') e ha hb hc hd
  rw [additive_corner_zero,sub_zero] at h
  exact h

theorem lattice_near_zero (l e : ℝ) (z : ℤ) (hl : 0<l)
    (he : 4*e<l) (h : |l*(z:ℝ)| ≤ 4*e) : z=0 := by
  rw [abs_mul,abs_of_pos hl] at h
  have hlt : |(z:ℝ)| < 1 := by
    by_contra hn
    have hn' : 1  ≤  |(z:ℝ)| := le_of_not_gt hn
    have hm : l*1  ≤  l*|(z:ℝ)| := mul_le_mul_of_nonneg_left hn' hl.le
    linarith
  by_contra hn
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hz : z  ≤  -1 := by omega
    have hz' : (z:ℝ)  ≤  -1 := by exact_mod_cast hz
    linarith [(abs_lt.mp hlt).1]
  · have hz : 1  ≤  z := by omega
    have hz' : (1:ℝ)  ≤  (z:ℝ) := by exact_mod_cast hz
    linarith [(abs_lt.mp hlt).2]

theorem lattice_corner (b l e : ℝ) (a c d f : ℤ)
    (hl : 0<l) (he : 4*e<l)
    (h : |Mix (b+l*(a:ℝ)) (b+l*(c:ℝ)) (b+l*(d:ℝ)) (b+l*(f:ℝ))| ≤ 4*e) :
    Mix (b+l*(a:ℝ)) (b+l*(c:ℝ)) (b+l*(d:ℝ)) (b+l*(f:ℝ))=0 := by
  have hm : Mix (b+l*(a:ℝ)) (b+l*(c:ℝ)) (b+l*(d:ℝ)) (b+l*(f:ℝ)) =
      l*((a+f-c-d : ℤ):ℝ) := by
    unfold Mix
    push_cast
    ring
  rw [hm] at h ⊢
  have hz:=lattice_near_zero l e (a+f-c-d) hl he h
  rw [hz,Int.cast_zero,mul_zero]

theorem sharp_boolean_corner (l : ℝ) (hl : 0 ≤ l) :
    |0-(l*((0:ℝ)/2-1/4))|  ≤  l/4 ∧
    |0-(l*((1:ℝ)/2-1/4))|  ≤  l/4 ∧
    |l-(l*((2:ℝ)/2-1/4))|  ≤  l/4 := by
  constructor
  · apply abs_le.mpr
    constructor <;> linarith
  constructor
  · apply abs_le.mpr
    constructor <;> linarith
  · apply abs_le.mpr
    constructor <;> linarith

end Corner

section MinMarginal
variable {B : Type*}

theorem min_difference_between (f g : B → ℝ) (a b : B) (p q lo hi : ℝ)
    (hfa : f a=p) (hgb : g b=q)
    (hf : ∀ x, p ≤ f x) (hg : ∀ x, q ≤ g x)
    (hh : ∀ x, lo ≤ f x-g x ∧ f x-g x ≤ hi) :
    lo ≤ p-q ∧ p-q ≤ hi := by
  constructor
  · linarith [(hh a).1,hg a,hfa]
  · linarith [(hh b).2,hf b,hgb]

theorem interval_same_difference (x y lo hi d : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (h : hi-lo ≤ d) :
    |x-y| ≤ d := by
  apply abs_le.mpr
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem attained_max_difference {A : Type*} (f g : A → ℝ) (p q d : ℝ)
    (a b : A) (ha : f a=p) (hb : g b=q)
    (hf : ∀ x, f x ≤ p) (hg : ∀ x, g x ≤ q) (h : ∀ x, |f x-g x| ≤ d) :
    |p-q| ≤ d := by
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (h b)).1,hf b,hb]
  · linarith [(abs_le.mp (h a)).2,hg a,ha]

theorem marginal_telescope_two (F Mw Mz lv lw lz ez ew : ℝ) :
    (F-lv-(Mw-ew)-(Mz-ez))+(Mw-lw)+(Mz-lz) =
       F-(lv+lw+lz)+(ew+ez) := by ring

theorem marginal_nonnegative (row sep : ℝ) (h : sep ≤ row) :
    0 ≤ row-sep := sub_nonneg.mpr h

theorem bounded_marginal_code (row sep M : ℝ) (h : sep ≤ row)
    (hr : |row| ≤ M) (hs : |sep| ≤ M) :
    0 ≤ row-sep ∧ row-sep ≤ 2*M := by
  constructor
  · linarith
  · linarith [(abs_le.mp hr).2,(abs_le.mp hs).1]

end MinMarginal

section Cycle
variable {Q : Type*} [Fintype Q]

theorem difference_constraint_from_residual (a b v v' u e : ℝ)
    (ha : |a-u-v| ≤ e) (hb : |b-u-v'| ≤ e) :
    v'-v ≤ b-a+2*e := by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

theorem cycle_inequality (p : Q ≃ Q) (v w : Q → ℝ) (e : ℝ)
    (H : ∀ x, v (p x)-v x ≤ w x+2*e) :
    0  ≤  (∑ x, w x)+2*e*Fintype.card Q := by
  have h := Finset.sum_le_sum (fun x (_ : x∈(Finset.univ : Finset Q)) => H x)
  have he : (∑ x, v (p x)) = ∑ x, v x := by
    exact Equiv.sum_comp p v
  rw [Finset.sum_sub_distrib,he,sub_self,Finset.sum_add_distrib] at h
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

theorem three_cycle_joint_gap (u v w e : ℝ)
    (h1 : v-u ≤ -1+2*e) (h2 : w-v ≤ -1+2*e)
    (h3 : u-w ≤ 2*e) : (1:ℝ)/3 ≤ e := by linarith

theorem cycle_mean_gap (d k e : ℝ) (hk : 0<k)
    (h : d ≤ 2*k*e) : d/(2*k) ≤ e := by
  apply (div_le_iff₀ (by positivity : 0<2*k)).mpr
  nlinarith

theorem cycle_error_lower (p n : Q → ℝ) (e : ℝ)
    (hp : ∀ i, |p i| ≤ e) (hn : ∀ i, |n i| ≤ e)
    (h : (∑ i, p i)-(∑ i,n i)=1) :
    1  ≤  2*Fintype.card Q*e := by
  have h1 : (∑ i, p i)  ≤  ∑ _ : Q, e :=
    Finset.sum_le_sum (fun i _ => (abs_le.mp (hp i)).2)
  have h2 : (∑ _ : Q, -e)  ≤  ∑ i, n i :=
    Finset.sum_le_sum (fun i _ => (abs_le.mp (hn i)).1)
  simp at h1 h2
  nlinarith

end Cycle

section Trade
variable {E : Type*} [Fintype E]
def Pair (mu F : E → ℝ) : ℝ := ∑ x, mu x*F x
def TV (mu : E → ℝ) : ℝ := ∑ x, |mu x|

theorem pair_residual (mu F u : E → ℝ) :
    Pair mu (fun x=>F x-u x)=Pair mu F-Pair mu u := by
  simp [Pair,mul_sub,Finset.sum_sub_distrib]

theorem all_lift_dual_necessary (mu F u : E → ℝ) (e : ℝ)
    (hb : Pair mu u=0) (H : ∀ x, |F x-u x| ≤ e) :
    |Pair mu F| ≤ e*TV mu := by
  have h0 : Pair mu F = Pair mu (fun x=>F x-u x) := by
    rw [pair_residual,hb,sub_zero]
  rw [h0]
  unfold Pair TV
  rw [Finset.mul_sum]
  calc
    _  ≤  ∑ x, |mu x*(F x-u x)| := Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ x, e*|mu x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul,mul_comm e]
      exact mul_le_mul_of_nonneg_left (H x) (abs_nonneg _)

theorem selected_lift_dual_necessary (mu F u : E → ℝ) (e : ℝ)
    (hb : Pair mu u=0) (Hlow : ∀ x, F x-e ≤ u x)
    (Hup : ∀ x, mu x<0 → u x ≤ F x+e) :
    Pair mu F  ≤  e*TV mu := by
  have h0 : Pair mu F = Pair mu (fun x=>F x-u x) := by
    rw [pair_residual,hb,sub_zero]
  rw [h0]
  unfold Pair TV
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hm : 0 ≤ mu x
  · rw [abs_of_nonneg hm,mul_comm e]
    exact mul_le_mul_of_nonneg_left (by linarith [Hlow x]) hm
  · have hn : mu x<0 := lt_of_not_ge hm
    rw [abs_of_neg hn]
    have hh : -e ≤ F x-u x := by linarith [Hup x hn]
    have hh' := mul_le_mul_of_nonpos_left hh hn.le
    linarith

theorem balanced_translation (mu F : E → ℝ) (b : ℝ)
    (h : ∑ x, mu x=0) :
    Pair mu (fun x=>F x+b)=Pair mu F := by
  unfold Pair
  simp [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h]

omit [Fintype E] in
theorem all_lift_implies_selected (F u : E → ℝ) (e : ℝ)
    (H : ∀ x, |F x-u x| ≤ e) :
    (∀ x,F x-e ≤ u x) ∧ (∀ x,u x ≤ F x+e) := by
  constructor
  · intro x
    linarith [(abs_le.mp (H x)).2]
  · intro x
    linarith [(abs_le.mp (H x)).1]

omit [Fintype E] in
theorem witnessed_projection_bounds {R : Type*} (pi : E → R)
    (F : R → ℝ) (u : E → ℝ) (e : ℝ)
    (Hlow : ∀ x, F (pi x)-e ≤ u x)
    (Hwit : ∀ s, ∃ x, pi x=s ∧ u x ≤ F s+e) :
    ∀ s, (∀ x, pi x=s → F s-e ≤ u x) ∧
             (∃ x, pi x=s ∧ u x ≤ F s+e) := by
  intro s
  refine ⟨?_,Hwit s⟩
  intro x hx
  simpa [hx] using Hlow x

end Trade

section Capacity
variable {R L : Type*} [Fintype R] [Fintype L] [DecidableEq R]

theorem row_cover_bound (P : L → Finset R) (h : ∀ x : R, ∃ l, x∈P l) :
    Fintype.card R  ≤  ∑ l,(P l).card := by
  classical
  have hsub : (Finset.univ : Finset R) ⊆ (Finset.univ : Finset L).biUnion P := by
    intro x _
    obtain ⟨l,hl⟩:=h x
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hl⟩
  have h1:=Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  exact h1.trans Finset.card_biUnion_le

theorem row_cover_uniform (P : L → Finset R) (b : ℕ)
    (h : ∀ x : R, ∃ l, x∈P l) (hb : ∀ l,(P l).card ≤ b) :
    Fintype.card R  ≤  Fintype.card L*b := by
  calc
    _  ≤  ∑ l,(P l).card := row_cover_bound P h
    _  ≤  ∑ _ : L,b := Finset.sum_le_sum (fun l _ => hb l)
    _ = _ := by simp

theorem product_capacity_log (a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*b ≤ K) :
    (min a b)^2 ≤ K := by
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab]
    nlinarith [mul_le_mul_of_nonneg_left hab ha]
  · rw [min_eq_right hab]
    nlinarith [mul_le_mul_of_nonneg_right hab hb]

theorem binary_cross_identity (a a' b b' : ZMod 2) :
    a*b+a'*b'-a*b'-a'*b = (a-a')*(b-b') := by ring

theorem bilinear_cross_sum {J : Type*} [Fintype J]
    (a a' b b' g : J → ZMod 2) :
    (∑ j,g j*a j*b j)+(∑ j,g j*a' j*b' j)-
       (∑ j,g j*a j*b' j)-(∑ j,g j*a' j*b j)
       = ∑ j,g j*(a j-a' j)*(b j-b' j) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Capacity

section Window
def Window (h k : ℕ) (A : Finset ℕ) : Finset ℕ :=
    A.filter (fun i=>h + 1 ≤ i + k)

theorem window_nested (A : Finset ℕ) (h H k : ℕ) (hh : h ≤ H) :
    Window H k (Window h k A) = Window H k A := by
  ext i
  simp only [Window,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hA,_⟩,hH⟩
    exact ⟨hA,hH⟩
  · rintro ⟨hA,hH⟩
    exact ⟨⟨hA,by omega⟩,hH⟩

theorem window_union_merge (A B : Finset ℕ) (a b H k : ℕ)
    (ha : a ≤ H) (hb : b ≤ H) :
    Window H k (Window a k A ∪ Window b k B) = Window H k (A∪B) := by
  ext i
  simp only [Window,Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨h|h,hH⟩
    · exact ⟨Or.inl h.1,hH⟩
    · exact ⟨Or.inr h.1,hH⟩
  · rintro ⟨h|h,hH⟩
    · exact ⟨Or.inl ⟨h,by omega⟩,hH⟩
    · exact ⟨Or.inr ⟨h,by omega⟩,hH⟩

theorem window_keeps_top (A : Finset ℕ) (h k : ℕ)
    (hh : h∈A) (hk : 0<k) : h∈Window h k A := by
  simp only [Window,Finset.mem_filter]
  exact ⟨hh,by omega⟩

theorem window_output_function {A B C : Type*} (f : A → B → C)
    (a a' : A) (b b' : B) (ha : a=a') (hb : b=b') :
    f a b=f a' b' := by rw [ha,hb]

theorem log_loss_bound (s s' r : ℝ) (hs : 0 ≤ s') (h : s' ≤ s)
    (hr : s-s' ≤ r*(1+s')) :
    Real.log (1+s)-Real.log (1+s') ≤ r := by
  have h1 : 0 < 1+s := by linarith
  have h2 : 0 < 1+s' := by linarith
  have hd : 0 < (1+s)/(1+s') := div_pos h1 h2
  have hh := Real.log_le_sub_one_of_pos hd
  rw [Real.log_div h1.ne' h2.ne'] at hh
  have ht : (1+s)/(1+s')-1 ≤ r := by
    have ht' : (1+s)/(1+s') ≤ r+1 := by
      apply (div_le_iff₀ h2).mpr
      nlinarith
    linarith
  exact hh.trans ht

theorem tangent_nonnegative_gap (r : ℝ) :
    0 ≤ Real.exp r-1-r := by
  linarith [Real.add_one_le_exp r]

theorem affine_midpoint (a b x y : ℝ) :
    a*((x+y)/2)+b=((a*x+b)+(a*y+b))/2 := by ring

theorem affine_good_midpoint_gap (a b x y fx fy fm e : ℝ)
    (hx : a*x+b ≤ fx+e) (hy : a*y+b ≤ fy+e)
    (hm : fm-e ≤ a*((x+y)/2)+b) :
    fm-(fx+fy)/2 ≤ 2*e := by
  rw [affine_midpoint] at hm
  linarith

theorem interval_cover_charge (sumLen B d R : ℝ)
    (h : R ≤ sumLen) (h' : sumLen ≤ B*d) (hd : 0<d) :
    R/d ≤ B := by
  apply (div_le_iff₀ hd).mpr
  exact h.trans h'

end Window

end ApproximateHierarchy
