import Mathlib
open Set BigOperators
namespace SymbolicCertificateComposition

section AlgebraicCertificates
variable {I X : Type*} [Fintype I]

theorem equation_refutation_sound (f h : I→X→ℝ) (s : X→ℝ)
    (hs : ∀ x,0≤s x) (he : ∀ x, (-1:ℝ)=s x+∑ i,h i x*f i x) :
    ¬ ∃ x,∀ i,f i x=0 := by
  rintro ⟨x,hx⟩
  have hh := he x
  simp [hx] at hh
  linarith [hs x]

theorem sos_refutation_sound {J : Type*} [Fintype J] (f h : I→X→ℝ) (g : J→X→ℝ)
    (he : ∀ x,(-1:ℝ)=(∑ j,(g j x)^2)+∑ i,h i x*f i x) :
    ¬ ∃ x,∀ i,f i x=0 := by
  apply equation_refutation_sound f h (fun x => ∑ j,(g j x)^2)
  · intro x
    exact Finset.sum_nonneg (fun j _=>sq_nonneg _)
  · exact he

theorem nonnegative_slack (a : ℝ) : 0≤a ↔ ∃ s : ℝ,a=s^2 := by
  constructor
  · intro h
    exact ⟨Real.sqrt a,(Real.sq_sqrt h).symm⟩
  · rintro ⟨s,rfl⟩
    exact sq_nonneg s

theorem positive_slack (a : ℝ) : 0<a ↔ ∃ s : ℝ,a*s^2=1 := by
  constructor
  · intro h
    refine ⟨Real.sqrt (1/a),?_⟩
    rw [Real.sq_sqrt (one_div_nonneg.mpr h.le)]
    field_simp
  · rintro ⟨s,hs⟩
    by_contra hn
    have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sq_nonneg s)
    linarith

theorem negative_slack (a : ℝ) : a<0 ↔ ∃ s : ℝ,(-a)*s^2=1 := by
  simpa using positive_slack (-a)

theorem nonzero_inverse_slack (a : ℝ) : a≠0 ↔ ∃ s : ℝ,a*s=1 := by
  constructor
  · intro h
    exact ⟨a⁻¹,mul_inv_cancel₀ h⟩
  · rintro ⟨s,hs⟩ h
    simp [h] at hs

theorem strict_competitor_slack (f t : ℝ) :
    f<t ↔ ∃ s : ℝ,(t-f)*s^2=1 := by
  simpa using positive_slack (t-f)

end AlgebraicCertificates

section Composition
variable {I B : Type*} [Fintype I] [DecidableEq I]
variable (X C : I→Type*)
variable (W : (i : I)→B→X i→Prop) (cost : (i : I)→B→X i→ℝ)
variable (glue : B→Prop)

def LOpt (i : I) (b : B) (x : X i) : Prop :=
  W i b x ∧ ∀ y : X i,W i b y→cost i b x≤cost i b y

def JointFeasible (b : B) (x : (i : I)→X i) : Prop :=
  glue b ∧ ∀ i,W i b (x i)

def JointCost (b : B) (x : (i : I)→X i) : ℝ := ∑ i,cost i b (x i)

def JOpt (b : B) (x : (i : I)→X i) : Prop :=
  JointFeasible X W glue b x ∧
    ∀ b' x',JointFeasible X W glue b' x'→JointCost X cost b x≤JointCost X cost b' x'

def NoRival (t : ℝ) : Prop :=
  ¬ ∃ b x,JointFeasible X W glue b x ∧ JointCost X cost b x<t

def LocalCerts (cert : (i : I)→B→X i→C i→Prop) (b : B) (x : (i : I)→X i)
    (c : (i : I)→C i) : Prop := ∀ i,cert i b (x i) (c i)

def CertifiedRival (cert : (i : I)→B→X i→C i→Prop) (t : ℝ) : Prop :=
  ∃ b x c,glue b ∧ LocalCerts X C cert b x c ∧ JointCost X cost b x<t

theorem local_opt_feasible (i : I) (b : B) (x : X i)
    (h : LOpt X W cost i b x) : W i b x := h.1

theorem local_opt_same_value (i : I) (b : B) (x y : X i)
    (hx : LOpt X W cost i b x) (hy : LOpt X W cost i b y) :
    cost i b x=cost i b y := by
  exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

theorem joint_opt_feasible (b : B) (x : (i : I)→X i)
    (h : JOpt X W cost glue b x) : JointFeasible X W glue b x := h.1

theorem joint_opt_no_rival (b : B) (x : (i : I)→X i)
    (h : JOpt X W cost glue b x) : NoRival X W cost glue (JointCost X cost b x) := by
  rintro ⟨b',x',hf,hl⟩
  exact (not_lt_of_ge (h.2 b' x' hf)) hl

theorem feasible_no_rival_opt (b : B) (x : (i : I)→X i)
    (hf : JointFeasible X W glue b x)
    (hn : NoRival X W cost glue (JointCost X cost b x)) :
    JOpt X W cost glue b x := by
  refine ⟨hf,?_⟩
  intro b' x' h'
  by_contra hh
  exact hn ⟨b',x',h',lt_of_not_ge hh⟩

theorem update_joint_feasible (b : B) (x : (i : I)→X i) (i : I) (y : X i)
    (hf : JointFeasible X W glue b x) (hy : W i b y) :
    JointFeasible X W glue b (Function.update x i y) := by
  refine ⟨hf.1,?_⟩
  intro j
  by_cases h : j=i
  · subst j
    simpa using hy
  · simpa [Function.update_of_ne h] using hf.2 j

theorem update_joint_cost (b : B) (x : (i : I)→X i) (i : I) (y : X i) :
    JointCost X cost b (Function.update x i y) =
      JointCost X cost b x - cost i b (x i) + cost i b y := by
  classical
  unfold JointCost
  have he : ∀ j,cost j b (Function.update x i y j) =
      cost j b (x j) + (if j=i then cost i b y-cost i b (x i) else 0) := by
    intro j
    by_cases h : j=i
    · subst j
      simp
    · simp [h]
  simp only [he,Finset.sum_add_distrib]
  simp
  ring

theorem joint_opt_local_opt (b : B) (x : (i : I)→X i)
    (h : JOpt X W cost glue b x) (i : I) : LOpt X W cost i b (x i) := by
  refine ⟨h.1.2 i,?_⟩
  intro y hy
  have hh := h.2 b (Function.update x i y)
    (update_joint_feasible X W glue b x i y h.1 hy)
  rw [update_joint_cost] at hh
  linarith

theorem local_cert_tuple_feasible (cert : (i : I)→B→X i→C i→Prop)
    (hs : ∀ i b x c,cert i b x c→LOpt X W cost i b x)
    (b : B) (x : (i : I)→X i) (c : (i : I)→C i)
    (hb : glue b) (hc : LocalCerts X C cert b x c) :
    JointFeasible X W glue b x := by
  exact ⟨hb,fun i=>(hs i b (x i) (c i) (hc i)).1⟩

theorem certified_rival_is_actual (cert : (i : I)→B→X i→C i→Prop)
    (hs : ∀ i b x c,cert i b x c→LOpt X W cost i b x) (t : ℝ)
    (h : CertifiedRival X C cost glue cert t) : ¬ NoRival X W cost glue t := by
  rintro hn
  obtain ⟨b,x,c,hb,hc,ht⟩ := h
  exact hn ⟨b,x,local_cert_tuple_feasible X C W cost glue cert hs b x c hb hc,ht⟩

theorem attained_local_improvement (b : B) (x : (i : I)→X i)
    (hfeas : ∀ i,W i b (x i))
    (hatt : ∀ i b,(∃ y,W i b y)→∃ z,LOpt X W cost i b z) :
    ∃ z : (i : I)→X i, (∀ i,LOpt X W cost i b (z i)) ∧
      JointCost X cost b z≤JointCost X cost b x := by
  classical
  have h : ∀i,∃ z,LOpt X W cost i b z := fun i=>hatt i b ⟨x i,hfeas i⟩
  choose z hz using h
  refine ⟨z,hz,?_⟩
  exact Finset.sum_le_sum (fun i _=>(hz i).2 (x i) (hfeas i))

theorem actual_rival_has_certified_rival (cert : (i : I)→B→X i→C i→Prop)
    (hc : ∀ i b x,LOpt X W cost i b x→∃ c,cert i b x c)
    (hatt : ∀ i b,(∃ y,W i b y)→∃ z,LOpt X W cost i b z)
    (t : ℝ) (h : ∃ b x,JointFeasible X W glue b x ∧ JointCost X cost b x<t) :
    CertifiedRival X C cost glue cert t := by
  classical
  obtain ⟨b,x,hf,ht⟩ := h
  obtain ⟨z,hz,hcost⟩ := attained_local_improvement X W cost b x hf.2 hatt
  have hh : ∀ i,∃ c,cert i b (z i) c := fun i=>hc i b (z i) (hz i)
  choose c hcc using hh
  exact ⟨b,z,c,hf.1,hcc,hcost.trans_lt ht⟩

theorem exact_boundary_rival_iff (cert : (i : I)→B→X i→C i→Prop)
    (hs : ∀ i b x c,cert i b x c→LOpt X W cost i b x)
    (hc : ∀ i b x,LOpt X W cost i b x→∃ c,cert i b x c)
    (hatt : ∀ i b,(∃ y,W i b y)→∃ z,LOpt X W cost i b z)
    (t : ℝ) : (¬ CertifiedRival X C cost glue cert t) ↔ NoRival X W cost glue t := by
  constructor
  · intro h hr
    exact h (actual_rival_has_certified_rival X C W cost glue cert hc hatt t hr)
  · intro h hr
    exact (certified_rival_is_actual X C W cost glue cert hs t hr) h

def HierProof {D : Type*} (cert : (i : I)→B→X i→C i→Prop)
    (boundaryCert : ℝ→D→Prop) (b : B) (x : (i : I)→X i)
    (c : (i : I)→C i) (d : D) : Prop :=
  glue b ∧ LocalCerts X C cert b x c ∧ boundaryCert (JointCost X cost b x) d

theorem hierarchical_sound {D : Type*} (cert : (i : I)→B→X i→C i→Prop)
    (boundaryCert : ℝ→D→Prop)
    (hs : ∀ i b x c,cert i b x c→LOpt X W cost i b x)
    (hc : ∀ i b x,LOpt X W cost i b x→∃ c,cert i b x c)
    (hatt : ∀ i b,(∃ y,W i b y)→∃ z,LOpt X W cost i b z)
    (hb : ∀ t d,boundaryCert t d→¬CertifiedRival X C cost glue cert t)
    (b : B) (x : (i : I)→X i) (c : (i : I)→C i) (d : D)
    (h : HierProof X C cost glue cert boundaryCert b x c d) :
    JOpt X W cost glue b x := by
  apply feasible_no_rival_opt X W cost glue
  · exact local_cert_tuple_feasible X C W cost glue cert hs b x c h.1 h.2.1
  · exact (exact_boundary_rival_iff X C W cost glue cert hs hc hatt _).mp (hb _ d h.2.2)

theorem hierarchical_all_local_records_extend {D : Type*}
    (cert : (i : I)→B→X i→C i→Prop) (boundaryCert : ℝ→D→Prop)
    (hs : ∀ i b x c,cert i b x c→LOpt X W cost i b x)
    (hbc : ∀ t,(¬CertifiedRival X C cost glue cert t)→∃ d,boundaryCert t d)
    (b : B) (x : (i : I)→X i) (c : (i : I)→C i)
    (ho : JOpt X W cost glue b x) (hcc : LocalCerts X C cert b x c) :
    ∃ d,HierProof X C cost glue cert boundaryCert b x c d := by
  have hn := joint_opt_no_rival X W cost glue b x ho
  obtain ⟨d,hd⟩ := hbc (JointCost X cost b x)
    (fun hr => certified_rival_is_actual X C W cost glue cert hs _ hr hn)
  exact ⟨d,ho.1.1,hcc,hd⟩

theorem hierarchical_complete {D : Type*} (cert : (i : I)→B→X i→C i→Prop)
    (boundaryCert : ℝ→D→Prop)
    (hs : ∀ i b x c,cert i b x c→LOpt X W cost i b x)
    (hc : ∀ i b x,LOpt X W cost i b x→∃ c,cert i b x c)
    (hbc : ∀ t,(¬CertifiedRival X C cost glue cert t)→∃ d,boundaryCert t d)
    (b : B) (x : (i : I)→X i) (ho : JOpt X W cost glue b x) :
    ∃ c d,HierProof X C cost glue cert boundaryCert b x c d := by
  classical
  have hh : ∀ i,∃ c,cert i b (x i) c := fun i=>hc i b (x i) (joint_opt_local_opt X W cost glue b x ho i)
  choose c hcc using hh
  obtain ⟨d,hd⟩ := hierarchical_all_local_records_extend X C W cost glue cert boundaryCert hs hbc b x c ho hcc
  exact ⟨c,d,hd⟩

theorem hierarchical_exact_original_optimizers {D : Type*}
    (cert : (i : I)→B→X i→C i→Prop) (boundaryCert : ℝ→D→Prop)
    (hs : ∀ i b x c,cert i b x c→LOpt X W cost i b x)
    (hc : ∀ i b x,LOpt X W cost i b x→∃ c,cert i b x c)
    (hatt : ∀ i b,(∃ y,W i b y)→∃ z,LOpt X W cost i b z)
    (hb : ∀ t d,boundaryCert t d→¬CertifiedRival X C cost glue cert t)
    (hbc : ∀ t,(¬CertifiedRival X C cost glue cert t)→∃ d,boundaryCert t d)
    (b : B) (x : (i : I)→X i) :
    JOpt X W cost glue b x ↔ ∃ c d,HierProof X C cost glue cert boundaryCert b x c d := by
  constructor
  · exact hierarchical_complete X C W cost glue cert boundaryCert hs hc hbc b x
  · rintro ⟨c,d,h⟩
    exact hierarchical_sound X C W cost glue cert boundaryCert hs hc hatt hb b x c d h

theorem hierarchical_certificate_fibre_product {D : Type*}
    (cert : (i : I)→B→X i→C i→Prop) (boundaryCert : ℝ→D→Prop)
    (b : B) (x : (i : I)→X i) (h : glue b) :
    {p : ((i : I)→C i)×D | HierProof X C cost glue cert boundaryCert b x p.1 p.2} =
      {c | LocalCerts X C cert b x c} ×ˢ {d | boundaryCert (JointCost X cost b x) d} := by
  ext p
  simp [HierProof,h]

end Composition

section Monotone
variable {I : Type*}

theorem monotone_scalarizer_min (H : (I→ℝ)→ℝ) (hm : Monotone H)
    (v : I→ℝ) (R : Set (I→ℝ)) (hv : v∈R) (h : ∀ z∈R,v≤z) :
    IsMinOn H R v := by
  intro z hz
  exact hm (h z hz)

theorem exact_tie_grade_iff_no_plateau (H : (I→ℝ)→ℝ) (hm : Monotone H)
    (v : I→ℝ) (R : Set (I→ℝ)) (hv : v∈R) (h : ∀ z∈R,v≤z) :
    {z∈R | IsMinOn H R z}={v} ↔ ∀ z∈R,H z=H v→z=v := by
  constructor
  · intro he z hz hval
    have hmz : IsMinOn H R z := by
      intro y hy
      rw [hval]
      exact hm (h y hy)
    have hh : z∈{z∈R | IsMinOn H R z} := ⟨hz,hmz⟩
    rw [he] at hh
    exact hh
  · intro he
    ext z
    constructor
    · rintro ⟨hz,hmz⟩
      exact he z hz (le_antisymm (hmz hv) (hm (h z hz)))
    · intro hz
      have hh : z=v := hz
      subst z
      exact ⟨hv,monotone_scalarizer_min H hm v R hv h⟩

theorem strict_scalarizer_no_plateau (H : (I→ℝ)→ℝ)
    (hstrict : ∀ x y, x≤y → x≠y → H x<H y)
    (v : I→ℝ) (R : Set (I→ℝ)) (h : ∀ z∈R,v≤z) :
    ∀ z∈R,H z=H v→z=v := by
  intro z hz he
  by_contra hn
  have hh := hstrict v z (h z hz) (Ne.symm hn)
  linarith

end Monotone

section Padding
variable {R : Type*} [CommRing R]

theorem padding_refutation_identity (x r : R) :
    (-1:R)=x^2+((x^2+1)*r)^2+(-1-(x^2+1)*r^2)*(x^2+1) := by ring

theorem padding_differs_by_square (e r : R) :
    (-1-e*r^2)-(-1:R)=-e*r^2 := by ring

end Padding

theorem square_equal_sign {R : Type*} [CommRing R] [IsDomain R]
    (r s : R) (h : r^2=s^2) : r=s ∨ r=-s := by
  have he : (r-s)*(r+s)=0 := by
    calc
      (r-s)*(r+s)=r^2-s^2 := by ring
      _=0 := by rw [h,sub_self]
  rcases mul_eq_zero.mp he with h1|h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

section PolynomialIdentities
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]

theorem finite_sum_natDegree_bound {I : Type*} (s : Finset I) (p : I→R[X]) (D : ℕ)
    (h : ∀ i∈s,(p i).natDegree≤D) : (∑ i∈s,p i).natDegree≤D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (natDegree_add_le _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))))

theorem top_term_nonzero_when_large_degree (f : R[X]) (r : ℕ→R[X]) (D m : ℕ)
    (hf : D<f.natDegree)
    (hr : ∀ j < m,(r j).natDegree≤D) (hm : r m≠0) :
    (∑ j∈Finset.range (m+1), r j*f^j)≠0 := by
  classical
  have hf0 : f≠0 := ne_zero_of_natDegree_gt hf
  cases m with
  | zero => simpa using hm
  | succ m =>
    rw [Finset.sum_range_succ]
    have hlo : (∑ j∈Finset.range (m+1),r j*f^j).natDegree≤D+m*f.natDegree := by
      apply finite_sum_natDegree_bound
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have ht := natDegree_mul_le (p:=r j) (q:=f^j)
      rw [natDegree_pow] at ht
      exact ht.trans (Nat.add_le_add (hr j hj') (Nat.mul_le_mul_right _ (by omega)))
    have hhi : (m+1)*f.natDegree≤(r (m+1)*f^(m+1)).natDegree := by
      rw [natDegree_mul hm (pow_ne_zero _ hf0),natDegree_pow]
      omega
    have hstrict : D+m*f.natDegree<(m+1)*f.natDegree := by
      rw [Nat.add_mul,one_mul]
      omega
    have hh := natDegree_add_eq_right_of_natDegree_lt ((hlo.trans_lt hstrict).trans_le hhi)
    apply ne_zero_of_natDegree_gt (n:=0)
    rw [hh]
    exact (Nat.zero_lt_of_lt hstrict).trans_le hhi

theorem algebraic_relation_bounds_polynomial_degree (f : R[X]) (r : ℕ→R[X]) (D m : ℕ)
    (hr : ∀ j < m,(r j).natDegree≤D) (hm : r m≠0)
    (hs : (∑ j∈Finset.range (m+1),r j*f^j)=0) : f.natDegree≤D := by
  by_contra hn
  exact top_term_nonzero_when_large_degree f r D m (lt_of_not_ge hn) hr hm hs

theorem bounded_polynomial_evaluation_injective (p q : R[X]) (S : Finset R) (D : ℕ)
    (hp : p.natDegree≤D) (hq : q.natDegree≤D) (hcard : D<S.card)
    (h : ∀ x∈S,p.eval x=q.eval x) : p=q := by
  classical
  by_contra hn
  have hpq : p-q≠0 := sub_ne_zero.mpr hn
  have hs : S⊆(p-q).roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hpq).mpr
    unfold Polynomial.IsRoot
    rw [Polynomial.eval_sub,h x hx,sub_self]
  have h1 := Finset.card_le_card hs
  have h2 := Multiset.toFinset_card_le (p-q).roots
  have h3 := Polynomial.card_roots hpq
  have h4 : (p-q).natDegree≤D := (natDegree_sub_le p q).trans (max_le hp hq)
  have h5 : (p-q).roots.card ≤ (p-q).natDegree := by
    exact WithBot.coe_le_coe.mp (h3.trans degree_le_natDegree)
  omega

theorem padding_multiplier_degree (e r : R[X]) (he : e≠0) (hr : 0<r.natDegree) :
    (-1-e*r^2).natDegree=e.natDegree+2*r.natDegree := by
  have hr0 := ne_zero_of_natDegree_gt hr
  have hd : (e*r^2).natDegree=e.natDegree+2*r.natDegree := by
    rw [natDegree_mul he (pow_ne_zero _ hr0),natDegree_pow]
  rw [natDegree_sub_eq_right_of_natDegree_lt]
  · exact hd
  · simp [hd]
    omega

theorem padding_multipliers_unbounded (e : R[X]) (he : e≠0) :
    ∀ D : ℕ,∃ r : R[X], D<(-1-e*r^2).natDegree := by
  intro D
  refine ⟨Polynomial.X^(D+1),?_⟩
  rw [padding_multiplier_degree e _ he,Polynomial.natDegree_X_pow]
  · omega
  · simp [Polynomial.natDegree_X_pow]

theorem padding_multiplier_injective_positive (e r s : ℝ[X]) (he : e≠0)
    (hr : 0<r.eval 0) (hs : 0<s.eval 0)
    (h : -1-e*r^2=-1-e*s^2) : r=s := by
  have hh : e*r^2=e*s^2 := by linear_combination -h
  have hsq := mul_left_cancel₀ he hh
  rcases square_equal_sign r s hsq with h1|h2
  · exact h1
  · have h3 := congrArg (fun p : ℝ[X] => p.eval 0) h2
    simp only [Polynomial.eval_neg] at h3
    linarith
end PolynomialIdentities

end SymbolicCertificateComposition
