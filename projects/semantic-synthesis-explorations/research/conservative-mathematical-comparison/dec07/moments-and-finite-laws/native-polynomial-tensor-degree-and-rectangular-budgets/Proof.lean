import Mathlib

namespace TensorDegree

open scoped BigOperators
open Polynomial Set

variable {X V W E : Type*}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup E] [Module ℝ E]

def Representable (φ : X → V) (f : X → ℝ) : Prop :=
  ∃ L : V →ₗ[ℝ] ℝ, ∀ x, L (φ x)=f x

theorem linear_factor_iff (F : E →ₗ[ℝ] V) (G : E →ₗ[ℝ] W) :
    F.ker  ≤  G.ker  ↔  ∃ L : V →ₗ[ℝ] W, L.comp F=G := by
  constructor
  · intro h
    let Q := F.quotKerEquivRange
    let H : F.range →ₗ[ℝ] W := (F.ker.liftQ G h).comp Q.symm.toLinearMap
    obtain ⟨L,hL⟩ := H.exists_extend
    refine ⟨L,LinearMap.ext fun x => ?_⟩
    have e := congrArg (fun T : F.range →ₗ[ℝ] W => T (Q (Submodule.Quotient.mk x))) hL
    simpa [H,Q,LinearMap.comp_apply,LinearMap.quotKerEquivRange_apply_mk,
      Submodule.liftQ_apply] using e
  · rintro ⟨L,rfl⟩
    exact LinearMap.ker_le_ker_comp _ _

theorem representable_iff_combination_kernel (φ : X → V) (f : X → ℝ) :
    Representable φ f  ↔ 
    (Finsupp.linearCombination ℝ φ).ker  ≤  (Finsupp.linearCombination ℝ f).ker := by
  rw [linear_factor_iff]
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L,Finsupp.lhom_ext fun a b => ?_⟩
    simp [LinearMap.comp_apply,Finsupp.linearCombination_single,hL]
  · rintro ⟨L,hL⟩
    refine ⟨L,fun x => ?_⟩
    have he := congrArg (fun T : (X →₀ ℝ) →ₗ[ℝ] ℝ => T (Finsupp.single x 1)) hL
    simpa [LinearMap.comp_apply,Finsupp.linearCombination_single] using he

theorem representable_iff_relations (φ : X → V) (f : X → ℝ) :
    Representable φ f  ↔  ∀ a : X →₀ ℝ,
      Finsupp.linearCombination ℝ φ a=0 → Finsupp.linearCombination ℝ f a=0 := by
  rw [representable_iff_combination_kernel]
  constructor
  · intro h a ha
    exact LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr ha))
  · intro h a ha
    exact LinearMap.mem_ker.mpr (h a (LinearMap.mem_ker.mp ha))

theorem nonrepresentable_iff_obstruction (φ : X → V) (f : X → ℝ) :
    ¬Representable φ f  ↔  ∃ a : X →₀ ℝ,
      Finsupp.linearCombination ℝ φ a=0 ∧ Finsupp.linearCombination ℝ f a ≠ 0 := by
  rw [representable_iff_relations]
  push_neg
  rfl

theorem representable_const_on_equal_features {φ : X → V} {f : X → ℝ}
    (h : Representable φ f) {x y : X} (he : φ x=φ y) : f x=f y := by
  obtain ⟨L,hL⟩ := h
  rw [← hL x,← hL y,he]

theorem representable_add {φ : X → V} {f g : X → ℝ}
    (hf : Representable φ f) (hg : Representable φ g) :
    Representable φ (f+g) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg
  exact ⟨L+M,fun x => by simp [hL,hM]⟩

theorem representable_smul {φ : X → V} {f : X → ℝ}
    (hf : Representable φ f) (c : ℝ) :
    Representable φ (c • f) := by
  obtain ⟨L,hL⟩ := hf
  exact ⟨c • L,fun x => by simp [hL]⟩

theorem representable_pullback (φ : X → V) (K : V →ₗ[ℝ] W) (f : X → ℝ)
    (hf : Representable (fun x => K (φ x)) f) : Representable φ f := by
  obtain ⟨L,hL⟩ := hf
  exact ⟨L.comp K,hL⟩

theorem representable_combination {φ : X → V} {f : X → ℝ}
    {I : Type*} [Fintype I] (x : I → X) (a : I → ℝ)
    (hf : Representable φ f) (h : ∑ i, a i • φ (x i)=0) :
    ∑ i, a i*f (x i)=0 := by
  obtain ⟨L,hL⟩ := hf
  have he := congrArg L h
  simpa [map_sum,map_smul,hL,smul_eq_mul] using he

theorem representable_equal_mixtures {φ : X → V} {f : X → ℝ}
    {I : Type*} [Fintype I] (x y : I → X) (a b : I → ℝ)
    (hf : Representable φ f) (h : ∑ i, a i • φ (x i)=∑ i, b i • φ (y i)) :
    ∑ i, a i*f (x i)=∑ i, b i*f (y i) := by
  obtain ⟨L,hL⟩ := hf
  have he := congrArg L h
  simpa [map_sum,map_smul,hL,smul_eq_mul] using he

theorem constant_record_forces_zero_mass {φ : X → V}
    (L : V →ₗ[ℝ] ℝ) (hL : ∀ x, L (φ x)=1)
    {I : Type*} [Fintype I] (x : I → X) (a : I → ℝ)
    (h : ∑ i, a i • φ (x i)=0) : ∑ i, a i=0 := by
  simpa using representable_combination x a (f:=fun _ => 1) ⟨L,hL⟩ h

theorem signed_bound {I : Type*} [Fintype I] (a f g : I → ℝ) (ε : ℝ)
    (h : ∀ i, |f i-g i| ≤ ε) (h0 : ∑ i, a i*g i=0) :
    |∑ i, a i*f i| ≤ ε*(∑ i, |a i|) := by
  have he : (∑ i, a i*f i) = ∑ i, a i*(f i-g i) := by
    simp [mul_sub,Finset.sum_sub_distrib,h0]
  rw [he]
  calc
    _  ≤  ∑ i, |a i*(f i-g i)| := Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ i, |a i| *ε := Finset.sum_le_sum fun i _ =>
      by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = ε*(∑ i, |a i|) := by rw [← Finset.sum_mul,mul_comm]

theorem positive_negative_split (a b : ℝ) :
    max (a-b) 0 - max (b-a) 0=a-b := by
  rcases le_total a b with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

theorem signed_mass_equal {I : Type*} [Fintype I] (a : I → ℝ)
    (h : ∑ i, a i=0) :
    ∑ i, max (a i) 0 = ∑ i, max (-a i) 0 := by
  have he : ∑ i, (max (a i) 0-max (-a i) 0)=0 := by
    have hp : ∀ i, max (a i) 0-max (-a i) 0=a i := fun i => by
      simpa only [sub_zero,zero_sub] using positive_negative_split (a i) 0
    simpa only [hp] using h
  rw [Finset.sum_sub_distrib] at he
  linarith

def HasBudget {D : Type*} (F : D → Submodule ℝ (X → ℝ)) (f : X → ℝ) :
    Set D := {n | f  ∈  F n}

theorem budget_monotone {D : Type*} [Preorder D] {F : D → Submodule ℝ (X → ℝ)}
    (h : Monotone F) {f : X → ℝ} {n m : D} (hn : n  ∈  HasBudget F f)
    (hm : n ≤ m) : m  ∈  HasBudget F f := h hm hn

theorem budget_add {D : Type*} {F : D → Submodule ℝ (X → ℝ)}
    {f g : X → ℝ} {n : D} (hf : n  ∈  HasBudget F f) (hg : n  ∈  HasBudget F g) :
    n  ∈  HasBudget F (f+g) := (F n).add_mem hf hg

theorem budget_scale {D : Type*} {F : D → Submodule ℝ (X → ℝ)}
    {f : X → ℝ} {n : D} (hf : n  ∈  HasBudget F f) (a : ℝ) :
    n  ∈  HasBudget F (a • f) := (F n).smul_mem a hf

theorem budget_zero {D : Type*} (F : D → Submodule ℝ (X → ℝ)) (n : D) :
    n  ∈  HasBudget F (0 : X → ℝ) := (F n).zero_mem

theorem joint_budget_intersection {D : Type*} (F : D → Submodule ℝ (X → ℝ))
    (f g : X → ℝ) :
    {n | f ∈ F n ∧ g ∈ F n} = HasBudget F f ∩ HasBudget F g := rfl

theorem budget_mul {D : Type*} [Add D] (F : D → Submodule ℝ (X → ℝ))
    (h : ∀ n m f g, f  ∈  F n → g  ∈  F m → f*g  ∈  F (n+m))
    {n m : D} {f g : X → ℝ} (hf : n  ∈  HasBudget F f) (hg : m  ∈  HasBudget F g) :
    n+m  ∈  HasBudget F (f*g) := h _ _ _ _ hf hg

theorem budget_coarsen {D : Type*} {F G : D → Submodule ℝ (X → ℝ)}
    (h : ∀ n, F n ≤ G n) (f : X → ℝ) :
    HasBudget F f  ⊆  HasBudget G f := fun _ hn => h _ hn

theorem monomial_padding {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∑ i, p i=1) (a d n : ℕ) (_h : d ≤ n) (t : ℝ) :
    t ^ d * (∑ i, p i) ^ (n-d) * (a:ℝ) = t^d*(a:ℝ) := by
  rw [hp,one_pow,mul_one]

theorem exact_power_on_interval (P : ℝ[X]) (d : ℕ)
    (h : ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval t=t^d) :
    P=(Polynomial.X)^d := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (show (0:ℝ)<1 by norm_num)).mono
  intro t ht
  simpa using h t ht

theorem power_degree_lower (P : ℝ[X]) (d n : ℕ)
    (hd : P.natDegree  ≤  n) (h : ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval t=t^d) :
    d ≤ n := by
  rw [exact_power_on_interval P d h,Polynomial.natDegree_X_pow] at hd
  exact hd

theorem power_degree_attained (d : ℕ) :
    ∃ P : ℝ[X], P.natDegree=d ∧ ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval t=t^d := by
  exact ⟨Polynomial.X^d,Polynomial.natDegree_X_pow d,fun _ _ => by simp⟩

theorem monomial_observed_degree (P : ℝ[X]) (a b : ℕ)
    (h : ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval (t^a)=t^b) :
    P.natDegree*a=b := by
  have he : (P.comp (Polynomial.X^a))=(Polynomial.X)^b :=
    exact_power_on_interval _ _ (fun t ht => by simpa [Polynomial.eval_comp] using h t ht)
  have e := congrArg Polynomial.natDegree he
  simpa [Polynomial.natDegree_comp,Polynomial.natDegree_X_pow] using e

theorem monomial_observed_divisibility (P : ℝ[X]) (a b : ℕ)
    (h : ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval (t^a)=t^b) : a ∣ b := by
  exact ⟨P.natDegree,(monomial_observed_degree P a b h).symm.trans (Nat.mul_comm _ _)⟩

theorem monomial_observed_exists_iff (a b : ℕ) :
    (∃ P : ℝ[X], ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval (t^a)=t^b)  ↔  a ∣ b := by
  constructor
  · rintro ⟨P,hP⟩
    exact monomial_observed_divisibility P a b hP
  · rintro ⟨k,rfl⟩
    exact ⟨Polynomial.X^k,fun _ _ => by simp [pow_mul]⟩

theorem square_observation_no_linear_power :
    ¬∃ P : ℝ[X], ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval (t^2)=t := by
  intro h
  have hd := (monomial_observed_exists_iff 2 1).mp (by simpa using h)
  norm_num at hd

theorem chain_power (c : ℕ → ℝ) (t : ℝ) (h0 : c 0=t)
    (hstep : ∀ i, c (i+1)=(c i)^2) (k : ℕ) : c k=t^(2^k) := by
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [hstep,ih,pow_succ 2 k,pow_mul]

theorem scaled_chain_power (c : ℝ) (p : ℕ → ℝ) (t : ℝ) (hc : c  ≠  0)
    (h0 : p 0=c*t) (hstep : ∀ i, c*p (i+1)=(p i)^2) (k : ℕ) :
    p k = c*t^(2^k) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    apply mul_left_cancel₀ hc
    rw [hstep,ih,pow_succ 2 k,pow_mul]
    ring

theorem chain_degree (c : ℝ) (P : ℝ[X]) (k : ℕ) (hc : c ≠ 0)
    (h : ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval t=c*t^(2^k)) :
    P.natDegree=2^k := by
  have he : P=Polynomial.C c * Polynomial.X^(2^k) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (show (0:ℝ)<1 by norm_num)).mono
    intro t ht
    simpa using h t ht
  rw [he,Polynomial.natDegree_C_mul hc,Polynomial.natDegree_X_pow]

theorem sum_degree_bounds (P Q : ℝ[X]) (m n : ℕ)
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) :
    (P+Q).natDegree ≤ max m n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [Polynomial.coeff_add,
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hm) j (lt_of_le_of_lt (le_max_left _ _) hj),
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hn) j (lt_of_le_of_lt (le_max_right _ _) hj)]
  simp

theorem mul_degree_bounds (P Q : ℝ[X]) (m n : ℕ)
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) :
    (P*Q).natDegree ≤ m+n := by
  by_cases hP : P=0
  · simp [hP]
  by_cases hQ : Q=0
  · simp [hQ]
  rw [Polynomial.natDegree_mul hP hQ]
  omega

theorem two_factor_power_bound (P Q : ℝ[X]) (m n d : ℕ)
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n)
    (h : ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval t*Q.eval t=t^d) :
    d ≤ m+n := by
  exact power_degree_lower (P*Q) d (m+n) (mul_degree_bounds P Q m n hm hn)
    (fun t ht => by simpa using h t ht)

theorem two_factor_power_attains (m n d : ℕ) (h : d ≤ m+n) :
    ∃ P Q : ℝ[X], P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧
      ∀ t  ∈  Set.Icc (0:ℝ) 1, P.eval t*Q.eval t=t^d := by
  let a:=min d m
  let b:=d-a
  have ha : a ≤ m := min_le_right _ _
  have had : a ≤ d := min_le_left _ _
  have hb : b ≤ n := by dsimp [b,a]; omega
  refine ⟨Polynomial.X^a,Polynomial.X^b,?_,?_,fun t ht => ?_⟩
  · simpa using ha
  · simpa using hb
  simp [← pow_add,show a+b=d by dsimp [b]; omega]

theorem nonnegative_coeff_interior_zero {I : Type*} [Fintype I]
    (c v : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hv : ∀ i, 0<v i)
    (h : ∑ i, c i*v i=0) : ∀ i, c i=0 := by
  intro i
  have hn : ∀ j  ∈  Finset.univ, 0 ≤ c j*v j := fun j _ => mul_nonneg (hc j) (le_of_lt (hv j))
  have hi : c i*v i ≤ ∑ j, c j*v j := Finset.single_le_sum hn (Finset.mem_univ i)
  rw [h] at hi
  have hz := le_antisymm hi (mul_nonneg (hc i) (le_of_lt (hv i)))
  exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt (hv i))

theorem nonnegative_zero_all_values {I : Type*} [Fintype I]
    (c v w : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hv : ∀ i, 0<v i)
    (h : ∑ i, c i*v i=0) : ∑ i, c i*w i=0 := by
  simp [nonnegative_coeff_interior_zero c v hc hv h]

theorem affine_scaling_power_degree (P : ℝ[X]) (a c : ℝ) (d : ℕ)
    (ha : a ≠ 0) (hc : c ≠ 0)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, P.eval (a*t)=c*t^d) :
    P.natDegree=d := by
  have he : P.comp (Polynomial.C a * Polynomial.X) = Polynomial.C c * Polynomial.X^d := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (show (0:ℝ)<1 by norm_num)).mono
    intro t ht
    simpa [Polynomial.eval_comp] using h t ht
  have hdeg := congrArg Polynomial.natDegree he
  simpa only [Polynomial.natDegree_comp,Polynomial.natDegree_C_mul ha,
    Polynomial.natDegree_C_mul hc,Polynomial.natDegree_X,Polynomial.natDegree_X_pow,
    mul_one] using hdeg

theorem monomial_sum_requires_exponent {I : Type*} [Fintype I] (e : I → ℕ)
    (c : I → ℝ) (d : ℕ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, c i*t^(e i))=t^d) :
    ∃ i, e i=d := by
  classical
  let P : ℝ[X] := ∑ i, Polynomial.C (c i) * Polynomial.X^(e i)
  have he : P=Polynomial.X^d := exact_power_on_interval P d (fun t ht => by
    simpa [P,Polynomial.eval_finset_sum] using h t ht)
  have hc := congrArg (fun q : ℝ[X] => q.coeff d) he
  by_contra! hn
  simp [P,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    fun i => Ne.symm (hn i)] at hc

theorem monomial_sum_exponent_iff {I : Type*} [Fintype I] (e : I → ℕ) (d : ℕ) :
    (∃ c : I → ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, c i*t^(e i))=t^d) ↔
      ∃ i, e i=d := by
  constructor
  · rintro ⟨c,hc⟩
    exact monomial_sum_requires_exponent e c d hc
  · rintro ⟨i,hi⟩
    classical
    refine ⟨fun j => if j=i then 1 else 0, fun t _ => ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hb
      simp [hb]
    · simp

noncomputable def Lag {I : Type*} [Fintype I] (s : I → ℝ) (i : I) : ℝ[X] := by
  classical
  exact ∏ j ∈ Finset.univ.erase i,
    (Polynomial.X - Polynomial.C (s j)) * Polynomial.C ((s i-s j)⁻¹)

theorem lag_at_self {I : Type*} [Fintype I] (s : I → ℝ) (hs : Function.Injective s)
    (i : I) : (Lag s i).eval (s i)=1 := by
  classical
  unfold Lag
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro j hj
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  have hsub : s i-s j ≠ 0 := sub_ne_zero.mpr (fun he => hne (hs he.symm))
  simp [hsub]

theorem lag_at_other {I : Type*} [Fintype I] (s : I → ℝ)
    {i j : I} (h : j ≠ i) : (Lag s i).eval (s j)=0 := by
  classical
  unfold Lag
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (i:=j) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
  simp

theorem lag_degree_bound {I : Type*} [Fintype I] (s : I → ℝ) (i : I) :
    (Lag s i).natDegree ≤ Fintype.card I-1 := by
  classical
  unfold Lag
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (1:ℕ) :=
      Finset.sum_le_sum (fun j _ => (Polynomial.natDegree_mul_C_le _ _).trans
        (le_of_eq (Polynomial.natDegree_X_sub_C (s j))))
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem interpolate_finite {I : Type*} [Fintype I] (s f : I → ℝ)
    (hs : Function.Injective s) :
    ∃ P : ℝ[X], (∀ i, P.eval (s i)=f i) ∧ P.natDegree ≤ Fintype.card I-1 := by
  classical
  let P : ℝ[X] := ∑ i, Polynomial.C (f i) * Lag s i
  refine ⟨P,fun i => ?_,?_⟩
  · simp only [P,Polynomial.eval_finset_sum,Polynomial.eval_C_mul]
    rw [Finset.sum_eq_single i]
    · simp [lag_at_self s hs]
    · intro b _ hb
      simp [lag_at_other s (Ne.symm hb)]
    · simp
  · apply (Polynomial.natDegree_sum_le _ _).trans
    rw [Finset.fold_max_le]
    refine ⟨by omega,?_⟩
    intro i _
    exact (Polynomial.natDegree_mul_le (p:=Polynomial.C (f i)) (q:=Lag s i)).trans
      (by simpa using lag_degree_bound s i)

theorem delta_interpolation_degree_lower {I : Type*} [Fintype I]
    (s : I → ℝ) (hs : Function.Injective s) (i : I) (P : ℝ[X])
    (hi : P.eval (s i)=1) (hj : ∀ j, j ≠ i → P.eval (s j)=0) :
    Fintype.card I-1 ≤ P.natDegree := by
  classical
  have hn : P ≠ 0 := fun he => by simp [he] at hi
  have hsub : (Finset.univ.erase i).image s ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨j,hjmem,rfl⟩ := Finset.mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    exact (Polynomial.mem_roots hn).mpr (hj j (Finset.ne_of_mem_erase hjmem))
  have he := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  rwa [Finset.card_image_of_injective _ hs,Finset.card_erase_of_mem (Finset.mem_univ i)] at he

theorem tensor_coordinate_positive {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0<p i) (a : I → ℕ) :
    0 < ∏ i, (p i)^(a i) := Finset.prod_pos (fun i _ => pow_pos (hp i) _)

theorem tensor_positive_coeff_zero {I A : Type*} [Fintype I] [Fintype A]
    (p : I → ℝ) (hp : ∀ i, 0<p i) (exp : A → I → ℕ) (c : A → ℝ)
    (hc : ∀ a, 0 ≤ c a)
    (h : ∑ a, c a*(∏ i, (p i)^(exp a i))=0) :
    ∀ a, c a=0 := nonnegative_coeff_interior_zero c _ hc
      (fun a => tensor_coordinate_positive p hp (exp a)) h

def DivSep {M : Type*} [CommMonoid M] (a b : M) : Prop :=
  ∀ c, a ∣ b*c → a ∣ c

theorem divSep_mul {M : Type*} [CommMonoid M] {a b c : M}
    (hb : DivSep a b) (hc : DivSep a c) : DivSep a (b*c) := by
  intro w h
  apply hc
  apply hb
  simpa [mul_assoc] using h

theorem divSep_list {M : Type*} [CommMonoid M] (a : M) (B : List M)
    (h : ∀ b ∈ B, DivSep a b) : DivSep a B.prod := by
  induction B with
  | nil => intro w hw; simpa using hw
  | cons b B ih =>
    rw [List.forall_mem_cons] at h
    simpa only [List.prod_cons] using divSep_mul h.1 (ih h.2)

theorem disjoint_products_divSep {M : Type*} [CommMonoid M] (A B : List M)
    (sep : ∀ a ∈ A, ∀ b ∈ B, DivSep a b)
    (reg : ∀ a ∈ A, ∀ x y, a*x=a*y → x=y) :
    DivSep A.prod B.prod := by
  induction A with
  | nil => intro w _; simp
  | cons a A ih =>
    have hsep : ∀ b ∈ B, DivSep a b := sep a (by simp)
    have hreg : ∀ x y, a*x=a*y → x=y := reg a (by simp)
    have ht : ∀ a' ∈ A, ∀ b ∈ B, DivSep a' b := fun a' ha' => sep a' (by simp [ha'])
    have hrt : ∀ a' ∈ A, ∀ x y, a'*x=a'*y → x=y :=
      fun a' ha' => reg a' (by simp [ha'])
    intro w hw
    rw [List.prod_cons] at hw ⊢
    have haw : a ∣ B.prod*w := dvd_trans (dvd_mul_right a A.prod) hw
    obtain ⟨v,hv⟩ := divSep_list a B hsep w haw
    obtain ⟨z,hz⟩ := hw
    have hz' : a*(B.prod*v)=a*(A.prod*z) := by
      calc
        _ = B.prod*(a*v) := by ac_rfl
        _ = B.prod*w := by rw [hv]
        _ = (a*A.prod)*z := hz
        _ = _ := by ac_rfl
    have hz'' : A.prod ∣ B.prod*v := ⟨z,hreg _ _ hz'⟩
    obtain ⟨q,hq⟩ := ih ht hrt v hz''
    exact ⟨q,by rw [hv,hq,mul_assoc]⟩

theorem divSep_intersection {M : Type*} [CommMonoid M] {a b w : M}
    (h : DivSep a b) (ha : a ∣ w) (hb : b ∣ w) : a*b ∣ w := by
  obtain ⟨z,hz⟩ := hb
  have he : a ∣ b*z := hz ▸ ha
  obtain ⟨q,hq⟩ := h z he
  exact ⟨q,by rw [hz,hq]; ac_rfl⟩

theorem different_cylinders_meet {B : Type*} {I : B → Type*}
    [∀ i, Nonempty (I i)] {i j : B} (h : i ≠ j) (a : I i) (b : I j) :
    ∃ ω : ∀ k, I k, ω i=a ∧ ω j=b := by
  classical
  let w : ∀ k, I k := fun k => Classical.choice (inferInstance : Nonempty (I k))
  exact ⟨Function.update (Function.update w i a) j b,by simp [Function.update_of_ne h]⟩

theorem disjoint_cylinders_one_branch {B : Type*} {I : B → Type*}
    [∀ i, Nonempty (I i)] (S : Set (Sigma I))
    (h : ∀ (w : ∀ k, I k) (a b : Sigma I),
      a ∈ S → b ∈ S → w a.1=a.2 → w b.1=b.2 → a=b)
    {a b : Sigma I} (ha : a ∈ S) (hb : b ∈ S) : a.1=b.1 := by
  by_contra he
  obtain ⟨w,hw1,hw2⟩ := different_cylinders_meet he a.2 b.2
  exact he (congrArg Sigma.fst (h w a b ha hb hw1 hw2))

theorem exact_cylinders_full_branch {B : Type*} {I : B → Type*}
    [∀ i, Nonempty (I i)] (S : Set (Sigma I))
    (disj : ∀ (w : ∀ k, I k) (a b : Sigma I),
      a ∈ S → b ∈ S → w a.1=a.2 → w b.1=b.2 → a=b)
    (cover : ∀ w : ∀ k, I k, ∃ a : Sigma I, a ∈ S ∧ w a.1=a.2) :
    ∃ i : B, S={a | a.1=i} := by
  classical
  let w : ∀ k, I k := fun k => Classical.choice (inferInstance : Nonempty (I k))
  obtain ⟨a,ha,_⟩ := cover w
  refine ⟨a.1,Set.ext fun z => ?_⟩
  constructor
  · intro hz
    exact disjoint_cylinders_one_branch S disj hz ha
  · intro hz
    change z.1=a.1 at hz
    let w' := Function.update w z.1 z.2
    obtain ⟨b,hb,hwb⟩ := cover w'
    have eb : b.1=z.1 := (disjoint_cylinders_one_branch S disj hb ha).trans hz.symm
    have hmain : b=z := by
      rcases b with ⟨j,b⟩
      rcases z with ⟨k,z⟩
      change j=k at eb
      subst j
      change w' k=b at hwb
      have hwz : w' k=z := Function.update_self _ _ _
      exact congrArg (Sigma.mk k) (hwb.symm.trans hwz)
    exact hmain ▸ hb

end TensorDegree
