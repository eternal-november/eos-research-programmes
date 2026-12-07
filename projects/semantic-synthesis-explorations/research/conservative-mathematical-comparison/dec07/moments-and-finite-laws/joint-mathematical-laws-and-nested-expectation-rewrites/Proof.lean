import Mathlib

namespace JointLawGrade
open scoped BigOperators

variable {X Y I J G : Type*}

def ActiveEq (p : X → ℝ) (f g : X → ℝ) : Prop :=
  ∀ x, p x ≠ 0 → f x = g x

def SupportMap (p : X → ℝ) (q : Y → ℝ) (φ : Y → X) : Prop :=
  ∀ y, q y ≠ 0 → p (φ y) ≠ 0

theorem support_map_sufficient (p : X → ℝ) (q : Y → ℝ) (φ : Y → X)
    (h : SupportMap p q φ) (f g : X → ℝ) (he : ActiveEq p f g) :
    ActiveEq q (f ∘ φ) (g ∘ φ) := by
  intro y hy
  exact he (φ y) (h y hy)

theorem support_map_iff_all_pullbacks (p : X → ℝ) (q : Y → ℝ) (φ : Y → X) :
    SupportMap p q φ ↔
      ∀ f g : X → ℝ, ActiveEq p f g → ActiveEq q (f ∘ φ) (g ∘ φ) := by
  constructor
  · exact fun h f g he => support_map_sufficient p q φ h f g he
  · intro h y hy
    by_contra hzero
    classical
    let f : X → ℝ := fun _ => 0
    let g : X → ℝ := fun x => if x = φ y then 1 else 0
    have hh : ActiveEq p f g := by
      intro x hx
      have hne : x ≠ φ y := by
        intro he
        exact hx (he.symm ▸ hzero)
      simp [f,g,hne]
    have hbad := h f g hh y hy
    simp [f,g] at hbad

theorem supports_compose (p : X → ℝ) (q : Y → ℝ) (r : I → ℝ)
    (φ : Y → X) (ψ : I → Y) (h : SupportMap p q φ) (h' : SupportMap q r ψ) :
    SupportMap p r (φ ∘ ψ) := by
  intro i hi
  exact h (ψ i) (h' i hi)

inductive Expr (I X : Type*) where
  | var : I → Expr I X
  | const : ℝ → Expr I X
  | add : Expr I X → Expr I X → Expr I X
  | mul : Expr I X → Expr I X → Expr I X
  | mean : (X → X → Bool) → Expr I X → Expr I X

noncomputable def Eval [Fintype X] (p : X → ℝ) (env : I → X → ℝ) :
    Expr I X → X → ℝ
  | .var i, x => env i x
  | .const c, _ => c
  | .add a b, x => Eval p env a x + Eval p env b x
  | .mul a b, x => Eval p env a x * Eval p env b x
  | .mean r a, x =>
    (∑ y, if r x y then p y * Eval p env a y else 0) /
      (∑ y, if r x y then p y else 0)

theorem nested_active_congruence [Fintype X] (p : X → ℝ)
    (env env' : I → X → ℝ) (he : ∀ i, ActiveEq p (env i) (env' i))
    (a : Expr I X) : ActiveEq p (Eval p env a) (Eval p env' a) := by
  intro x hx
  induction a generalizing x with
  | var i =>
    exact he i x hx
  | const c => rfl
  | add a b ha hb =>
    simp only [Eval]
    rw [ha x hx, hb x hx]
  | mul a b ha hb =>
    simp only [Eval]
    rw [ha x hx, hb x hx]
  | mean r a ih =>
    simp only [Eval]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases hz : p y = 0
    · simp [hz]
    · rw [ih y hz]

theorem weighted_active_congruence [Fintype X] (p : X → ℝ) (f g : X → ℝ)
    (h : ActiveEq p f g) : (∑ x,p x*f x) = ∑ x,p x*g x := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hz : p x=0
  · simp [hz]
  · rw [h x hz]

theorem nested_scalar_congruence [Fintype X] (p : X → ℝ)
    (env env' : I → X → ℝ) (he : ∀ i, ActiveEq p (env i) (env' i))
    (a : Expr I X) :
    (∑ x,p x*Eval p env a x) = ∑ x,p x*Eval p env' a x := by
  exact weighted_active_congruence _ _ _ (nested_active_congruence p env env' he a)

theorem full_expectation_separates [Fintype X] (p q : X → ℝ) :
    (∀ f : X → ℝ, (∑ x,p x*f x) = ∑ x,q x*f x) ↔ p=q := by
  constructor
  · intro h
    classical
    funext i
    specialize h (fun x => if x=i then 1 else 0)
    simpa using h
  · intro h f
    rw [h]

noncomputable def RowMass [Fintype J] (q : I → J → ℝ) (i : I) : ℝ :=
  ∑ j,q i j

noncomputable def CondRow [Fintype J] (q : I → J → ℝ) (i : I) (j : J) : ℝ :=
  q i j / RowMass q i

theorem zero_row_forces_zero [Fintype J] (q : I → J → ℝ)
    (hn : ∀ i j, 0≤q i j) {i : I} (hz : RowMass q i=0) (j : J) :
    q i j=0 := by
  classical
  have hu : q i j ≤ ∑ k,q i k :=
    Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)
  change (∑ k,q i k)=0 at hz
  linarith [hn i j]

theorem reconstruct_joint_from_conditionals [Fintype J] (q : I → J → ℝ)
    (hn : ∀ i j, 0≤q i j) (i : I) (j : J) :
    RowMass q i * CondRow q i j = q i j := by
  by_cases hz : RowMass q i=0
  · rw [hz,zero_mul,zero_row_forces_zero q hn hz j]
  · unfold CondRow
    field_simp

theorem joint_signature_necessary [Fintype J] (p q : I → J → ℝ)
    (hp : ∀ i j, 0≤p i j) (hq : ∀ i j, 0≤q i j)
    (hm : ∀ i, RowMass p i=RowMass q i)
    (hc : ∀ i j, RowMass p i≠0 → CondRow p i j=CondRow q i j) :
    p=q := by
  funext i j
  by_cases hz : RowMass p i=0
  · rw [zero_row_forces_zero p hp hz j,
      zero_row_forces_zero q hq ((hm i).symm.trans hz) j]
  · rw [← reconstruct_joint_from_conditionals p hp i j,
      ← reconstruct_joint_from_conditionals q hq i j, hc i j hz, hm i]

noncomputable def CondMean [Fintype J] (q : I → J → ℝ) (f : J → ℝ) (i : I) : ℝ :=
  ∑ j, CondRow q i j * f j

theorem conditional_mean_tower [Fintype I] [Fintype J]
    (q : I → J → ℝ) (hn : ∀ i j,0≤q i j) (f : J → ℝ) :
    (∑ i, RowMass q i*CondMean q f i) = ∑ i, ∑ j, q i j*f j := by
  apply Finset.sum_congr rfl
  intro i _
  unfold CondMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,reconstruct_joint_from_conditionals q hn i j]

theorem conditional_indicator_recovers_cell [Fintype J] (q : I → J → ℝ)
    (i : I) (j : J) [DecidableEq J] :
    CondMean q (fun k=>if k=j then 1 else 0) i=CondRow q i j := by
  simp [CondMean,mul_ite]

theorem zero_conditional_cell_obstruction (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : c=0) :
    c*d≠a*b := by
  rw [hc,zero_mul]
  exact ne_of_lt (mul_pos ha hb)

theorem normalized_mixture_scalar (t m n a b : ℝ)
    (h : t*m+(1-t)*n≠0) :
    (t*m*a+(1-t)*n*b)/(t*m+(1-t)*n) =
    (t*m/(t*m+(1-t)*n))*a+
      (1-t*m/(t*m+(1-t)*n))*b := by
  field_simp
  ring

theorem realize_any_normalized_weight (m n r : ℝ)
    (hm : 0 < m) (hn : 0 < n) (hr : 0≤r) (hr' : r≤1) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (t*m+(1-t)*n) > 0 ∧
       t*m/(t*m+(1-t)*n)=r := by
  let d := (1-r)*m+r*n
  have hdp : 0 < d := by
    dsimp [d]
    rcases eq_or_lt_of_le hr with h0 | hpos
    · rw [← h0]; simp [hm]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr') hm.le)
        (mul_pos hpos hn)
  let t := r*n/d
  have ht : 0≤t := div_nonneg (mul_nonneg hr hn.le) hdp.le
  have ht' : t≤1 := by
    dsimp [t]
    apply (div_le_iff₀ hdp).2
    dsimp [d]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') hm.le]
  have h1 : t*m+(1-t)*n > 0 := by
    rcases eq_or_lt_of_le ht with hz | hpos
    · rw [← hz]; simp [hn]
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos hm) (mul_nonneg (sub_nonneg.mpr ht') hn.le)
  refine ⟨t,ht,ht',h1,?_⟩
  have htden : t*d=r*n := div_mul_cancel₀ _ (ne_of_gt hdp)
  have he : t*m = r*(t*m+(1-t)*n) := by
    dsimp [d] at htden
    nlinarith
  exact (div_eq_iff (ne_of_gt h1)).2 he

theorem mixture_product_difference (t a b c d : ℝ) :
    t*a*b+(1-t)*c*d-(t*a+(1-t)*c)*(t*b+(1-t)*d)
        =t*(1-t)*(a-c)*(b-d) := by ring

theorem mixture_product_rigidity (t : ℝ) (a c : I → ℝ) (b d : J → ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (h : ∀ i j, t*a i*b j+(1-t)*c i*d j =
      (t*a i+(1-t)*c i)*(t*b j+(1-t)*d j)) :
    a=c ∨ b=d := by
  classical
  by_cases hac : a=c
  · exact Or.inl hac
  · right
    have hex : ∃ i, a i≠c i := by
      by_contra hn
      apply hac
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    obtain ⟨i,hi⟩ := hex
    funext j
    have hzero : t*(1-t)*(a i-c i)*(b j-d j)=0 := by
      rw [← mixture_product_difference,h i j,sub_self]
    have ht0 : t≠0 := ne_of_gt ht
    have ht1 : 1-t≠0 := ne_of_gt (sub_pos.mpr ht')
    have hneq := mul_ne_zero (mul_ne_zero ht0 ht1) (sub_ne_zero.mpr hi)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hneq)

theorem mixture_product_if_common_factor (t : ℝ)
    (a c : I → ℝ) (b d : J → ℝ) (h : a=c ∨ b=d) :
    ∀ i j, t*a i*b j+(1-t)*c i*d j =
      (t*a i+(1-t)*c i)*(t*b j+(1-t)*d j) := by
  intro i j
  rcases h with h|h
  · rw [h]; ring
  · rw [h]; ring

theorem pairwise_single_change_global (F : X → I → G)
    (h : ∀ a b j k, j≠k → F a j≠F b j → F a k=F b k)
    {a b : X} {j : I} (hab : F a j≠F b j) :
    ∀ c k, k≠j → F c k=F a k := by
  intro c k hk
  classical
  by_cases hc : F c j=F a j
  · have hcb : F c j≠F b j := by rwa [hc]
    exact (h c b j k (Ne.symm hk) hcb).trans (h a b j k (Ne.symm hk) hab).symm
  · exact h c a j k (Ne.symm hk) hc

theorem mixture_tv_product [Fintype I] [Fintype J]
    (t : ℝ) (a c : I → ℝ) (b d : J → ℝ) (ht : 0≤t) (ht' : t≤1) :
    (∑ i, ∑ j, |t*a i*b j+(1-t)*c i*d j-
      (t*a i+(1-t)*c i)*(t*b j+(1-t)*d j)|)/2 =
    2*t*(1-t)*((∑ i,|a i-c i|)/2)*((∑ j,|b j-d j|)/2) := by
  simp only [mixture_product_difference,abs_mul,abs_of_nonneg ht,
    abs_of_nonneg (sub_nonneg.mpr ht')]
  simp_rw [← Finset.mul_sum]
  rw [show (∑ i, t*(1-t)*|a i-c i| *(∑ j, |b j-d j|)) =
    t*(1-t)*(∑ i,|a i-c i|)*(∑ j,|b j-d j|) by
      rw [← Finset.sum_mul, ← Finset.mul_sum]]
  ring

theorem absolute_overlap_identity (a b : ℝ) :
    |a-b|=a+b-2*min a b := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring

theorem tv_overlap [Fintype I] (p q : I → ℝ)
    (hp : (∑ i,p i)=1) (hq : (∑ i,q i)=1) :
    (∑ i,|p i-q i|)/2=1-∑ i,min (p i) (q i) := by
  simp only [absolute_overlap_identity,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,hp,hq]
  ring

theorem min_uniform_lower (v cmax w : ℝ) (hv : 0 ≤ v) (hm : 0 ≤ w)
    (hcap : v ≤ cmax) (hmc : w ≤ 1) :
    v*w ≤ min v (cmax*w) := by
  apply le_min
  · nlinarith [mul_nonneg hv (sub_nonneg.mpr hmc)]
  · exact mul_le_mul_of_nonneg_right hcap hm

theorem min_product_lower (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hd : 0≤d) :
    min a b * min c d ≤ min (a*c) (b*d) := by
  have h1 : 0 ≤ min a b := le_min ha hb
  have h2 : 0 ≤ min c d := le_min hc hd
  exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) h2 ha)
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) h2 hb)

noncomputable def DiagLaw [DecidableEq I] (p : I → ℝ) (i j : I) :=
  if i=j then p i else 0

theorem diagonal_product_overlap [Fintype I] [DecidableEq I]
    (p : I → ℝ) (h0 : ∀ i,0≤p i) (h1 : ∀ i,p i≤1) :
    (∑ i,∑ j,min (DiagLaw p i j) (p i*p j))=∑ i,p i^2 := by
  apply Finset.sum_congr rfl
  intro i _
  have he : ∀ j, min (DiagLaw p i j) (p i*p j) =
      if j=i then p i^2 else 0 := by
    intro j
    by_cases h : j=i
    · subst j
      simp only [DiagLaw,ite_true]
      rw [min_eq_right (by nlinarith [mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))])]
      ring
    · simp [DiagLaw,h,Ne.symm h,min_eq_left (mul_nonneg (h0 i) (h0 j))]
  simp_rw [he]
  simp

theorem diagonal_is_normalized [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : (∑ i,p i)=1) : (∑ i,∑ j,DiagLaw p i j)=1 := by
  simp [DiagLaw,hp]

theorem product_is_normalized [Fintype I] (p : I → ℝ) (hp : (∑ i,p i)=1) :
    (∑ i,∑ j,p i*p j)=1 := by
  simp_rw [← Finset.mul_sum]
  simp [hp]

theorem cubic_peak_exact (s t : ℝ) (hs' : s≤1/2)
    (hc : 6*s^2-10*s+3=0) (ht' : t≤1/2) :
    3*t-5*t^2+2*t^3 ≤ 3*s-5*s^2+2*s^3 := by
  have he : (3*s-5*s^2+2*s^3)-(3*t-5*t^2+2*t^3)
      = (t-s)^2*(5-4*s-2*t) := by
    linear_combination -(t-s)*hc
  have hp : 0≤(t-s)^2*(5-4*s-2*t) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem normalized_peak_root :
    0≤(5-Real.sqrt 7)/6 ∧ (5-Real.sqrt 7)/6≤(1:ℝ)/2 ∧
      6*((5-Real.sqrt 7)/6)^2-10*((5-Real.sqrt 7)/6)+3=0 := by
  have hs := Real.sq_sqrt (show 0≤(7:ℝ) by norm_num)
  have hp := Real.sqrt_nonneg (7:ℝ)
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem conditional_variance_identity [Fintype I] (a q : I → ℝ) (b : ℝ)
    (ha : (∑ i,a i)=1) (hb : (∑ i,a i*q i)=b) :
    (∑ i,a i*(q i-b)^2)=(∑ i,a i*(q i)^2)-b^2 := by
  have he : ∀ i, a i*(q i-b)^2 =
      a i*(q i)^2 - (2*b)*(a i*q i) + b^2*a i := by intro i; ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hb,ha]
  ring

theorem conditional_variance_nonneg [Fintype I] (a q : I → ℝ) (b : ℝ)
    (ha : ∀ i,0≤a i) :
    0 ≤ ∑ i,a i*(q i-b)^2 := by
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (ha i) (sq_nonneg _))

theorem conditional_variance_zero_of_independent [Fintype I] (a q : I → ℝ) (b : ℝ)
    (h : ∀ i,a i≠0→q i=b) :
    (∑ i,a i*(q i-b)^2)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hz:a i=0
  · simp [hz]
  · simp [h i hz]

theorem conditional_variance_zero_implies [Fintype I] (a q : I → ℝ) (b : ℝ)
    (ha : ∀ i,0≤a i) (he : (∑ i,a i*(q i-b)^2)=0)
    (i : I) (hi : 0 < a i) : q i=b := by
  classical
  have hh : a i*(q i-b)^2≤∑ k,a k*(q k-b)^2 :=
    Finset.single_le_sum (fun k _=>mul_nonneg (ha k) (sq_nonneg (q k-b))) (Finset.mem_univ i)
  rw [he] at hh
  by_contra hn
  have hq : 0 < (q i-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  exact not_lt_of_ge hh (mul_pos hi hq)

theorem weighted_quadratic_point (a b t d : ℝ) (ha : a≠0) :
    (a*b+t*d)^2/a = a*b^2+2*t*b*d+t^2*d^2/a := by
  field_simp
  ring

theorem weighted_quadratic_chord [Fintype I] (a b d : I → ℝ) (t : ℝ)
    (ha : ∀ i,a i≠0) (hb : (∑ i,b i*d i)=0) :
    (∑ i,(a i*b i+t*d i)^2/a i) =
     (∑ i,a i*(b i)^2)+t^2*(∑ i,(d i)^2/a i) := by
  have he : ∀ i,(a i*b i+t*d i)^2/a i =
      a i*(b i)^2+(2*t)*(b i*d i)+t^2*((d i)^2/a i) := by
    intro i
    rw [weighted_quadratic_point _ _ _ _ (ha i)]
    ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,hb]
  ring

theorem positive_weighted_squares [Fintype I] (a d : I → ℝ)
    (ha : ∀ i,0 < a i) (hex : ∃ i,d i≠0) :
    0 < ∑ i,(d i)^2/a i := by
  classical
  obtain ⟨i,hi⟩ := hex
  have hpos : 0 < (d i)^2/a i := div_pos (sq_pos_of_ne_zero hi) (ha i)
  have hu : (d i)^2/a i ≤ ∑ j,(d j)^2/a j :=
    Finset.single_le_sum (fun j _=>div_nonneg (sq_nonneg _) (ha j).le) (Finset.mem_univ i)
  exact lt_of_lt_of_le hpos hu

theorem strict_weighted_quadratic_chord [Fintype I] (a b d : I → ℝ) (t : ℝ)
    (ha : ∀ i,0 < a i) (hb : (∑ i,b i*d i)=0)
    (hd : ∃ i,d i≠0) (ht : t≠0) :
    (∑ i,a i*(b i)^2) < ∑ i,(a i*b i+t*d i)^2/a i := by
  rw [weighted_quadratic_chord a b d t (fun i=>ne_of_gt (ha i)) hb]
  exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero ht) (positive_weighted_squares a d ha hd))

theorem cross_product_exact (a b c d : ℝ) (hb : b≠0) (hd : d≠0) :
    a/b=c/d ↔ a*d=c*b := by
  exact div_eq_div_iff hb hd

theorem finite_rank_relative_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : Submodule ℝ V) :
    Module.finrank ℝ (V ⧸ N)+Module.finrank ℝ N=Module.finrank ℝ V := by
  exact Submodule.finrank_quotient_add_finrank N


theorem positive_part_identity (a : ℝ) : max a 0 = (|a|+a)/2 := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

theorem tv_positive_part [Fintype I] (p q : I → ℝ)
    (hp : (∑ i,p i)=1) (hq : (∑ i,q i)=1) :
    (∑ i,max (p i-q i) 0)=(∑ i,|p i-q i|)/2 := by
  simp only [positive_part_identity, div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,hp,hq]
  ring

theorem bounded_test_difference [Fintype I] (p q f : I → ℝ)
    (hp : (∑ i,p i)=1) (hq : (∑ i,q i)=1)
    (hf : ∀ i,0 ≤ f i ∧ f i ≤ 1) :
    (∑ i,(p i-q i)*f i)≤(∑ i,|p i-q i|)/2 := by
  rw [← tv_positive_part p q hp hq]
  apply Finset.sum_le_sum
  intro i _
  rcases le_total (p i-q i) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hf i).1).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right h (hf i).2).trans (le_max_left _ _)

theorem indicator_attains_tv [Fintype I] (p q : I → ℝ)
    (hp : (∑ i,p i)=1) (hq : (∑ i,q i)=1) :
    ∃ f : I → ℝ, (∀ i,f i=0 ∨ f i=1) ∧
      (∑ i,(p i-q i)*f i)=(∑ i,|p i-q i|)/2 := by
  classical
  let f : I→ℝ:=fun i=> if q i<p i then 1 else 0
  have hf : ∀ i,f i=0 ∨ f i=1 := by
    intro i
    by_cases h:q i<p i
    · exact Or.inr (by simp [f,h])
    · exact Or.inl (by simp [f,h])
  refine ⟨f,hf,?_⟩
  rw [← tv_positive_part p q hp hq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:q i<p i
  · simp [f,h,max_eq_left (sub_nonneg.mpr h.le)]
  · simp [f,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem simplex_dirac_overlap [Fintype I] [DecidableEq I] (p : I→ℝ)
    (hp : ∀ i,0 ≤ p i ∧ p i ≤ 1) (j : I) :
    (∑ i,min (p i) (if i=j then 1 else 0))=p j := by
  have he : ∀ i,min (p i) (if i=j then 1 else 0)=if i=j then p j else 0 := by
    intro i
    by_cases h:i=j
    · subst i
      simp [min_eq_left (hp j).2]
    · simp [h,min_eq_right (hp i).1]
  simp_rw [he]
  simp

theorem nonuniform_crossing_exceeds_uniform : 
    3*((2:ℝ)/5)-5*((2:ℝ)/5)^2+2*((2:ℝ)/5)^3 >
      3*((1:ℝ)/2)-5*((1:ℝ)/2)^2+2*((1:ℝ)/2)^3 := by
  norm_num

end JointLawGrade
