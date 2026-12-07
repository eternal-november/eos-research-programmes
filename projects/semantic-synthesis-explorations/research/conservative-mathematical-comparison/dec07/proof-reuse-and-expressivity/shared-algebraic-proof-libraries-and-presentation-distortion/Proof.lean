import Mathlib

namespace NativeCertificateReuse

open scoped BigOperators
open Polynomial

section Modules
variable {R : Type*} [CommRing R]
variable {U V W F G : Type*}
variable [AddCommGroup U] [Module R U]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup W] [Module R W]
variable [AddCommGroup F] [Module R F]
variable [AddCommGroup G] [Module R G]

def Cert (A : V →ₗ[R] U) (x : U) : Set V := {a | A a=x}

theorem cert_nonempty_iff (A : V →ₗ[R] U) (x : U) :
    (Cert A x).Nonempty ↔ x ∈ A.range := by
  rw [LinearMap.mem_range]
  rfl

theorem cert_add {A : V →ₗ[R] U} {x y : U} {a b : V}
    (ha : a ∈ Cert A x) (hb : b ∈ Cert A y) : a+b ∈ Cert A (x+y) := by
  change A a=x at ha
  change A b=y at hb
  change A (a+b)=x+y
  simp [ha,hb]

theorem cert_smul {A : V →ₗ[R] U} {x : U} {a : V} (ha : a ∈ Cert A x)
    (r : R) : r • a ∈ Cert A (r • x) := by
  change A a=x at ha
  change A (r • a)=r • x
  simp [ha]

theorem cert_difference_kernel {A : V →ₗ[R] U} {x : U} {a b : V}
    (ha : a ∈ Cert A x) (hb : b ∈ Cert A x) : a-b ∈ A.ker := by
  change A a=x at ha
  change A b=x at hb
  rw [LinearMap.mem_ker,map_sub,ha,hb,sub_self]

theorem cert_kernel_variation {A : V →ₗ[R] U} {x : U} {a z : V}
    (ha : a ∈ Cert A x) (hz : z ∈ A.ker) : a+z ∈ Cert A x := by
  change A a=x at ha
  rw [LinearMap.mem_ker] at hz
  change A (a+z)=x
  simp [ha,hz]

theorem cert_affine_iff {A : V →ₗ[R] U} {x : U} {a b : V}
    (ha : a ∈ Cert A x) :
    b ∈ Cert A x ↔ b-a ∈ A.ker := by
  constructor
  · intro hb
    exact cert_difference_kernel hb ha
  · intro hb
    rw [LinearMap.mem_ker,map_sub] at hb
    change A a=x at ha
    exact (sub_eq_zero.mp hb).trans ha

theorem common_fibre_iff_ranges {I : Type*} {C : I → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (A : ∀ i, C i →ₗ[R] U) (x : U) :
    (∃ c : ∀ i, C i, ∀ i, A i (c i)=x) ↔ ∀ i, x ∈ (A i).range := by
  constructor
  · rintro ⟨c,hc⟩ i
    exact LinearMap.mem_range.mpr ⟨c i,hc i⟩
  · intro h
    classical
    choose c hc using fun i => LinearMap.mem_range.mp (h i)
    exact ⟨c,hc⟩

theorem common_fibre_difference {I : Type*} {C : I → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (A : ∀ i, C i →ₗ[R] U) (x : U) (c d : ∀ i, C i)
    (hc : ∀ i, A i (c i)=x) (hd : ∀ i, A i (d i)=x) :
    ∀ i, c i-d i ∈ (A i).ker := fun i =>
  cert_difference_kernel (hc i) (hd i)

theorem common_fibre_all_variations {I : Type*} {C : I → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (A : ∀ i, C i →ₗ[R] U) (x : U) (c : ∀ i, C i)
    (hc : ∀ i, A i (c i)=x) :
    ∀ d : ∀ i, C i, (∀ i, A i (d i)=x) ↔ (∀ i, d i-c i ∈ (A i).ker) :=
  fun d => forall_congr' fun i => cert_affine_iff (b:=d i) (hc i)

theorem translator_range_necessary (A : V →ₗ[R] U) (B : W →ₗ[R] U)
    (L : V →ₗ[R] W) (h : B.comp L=A) : A.range ≤ B.range := by
  intro x hx
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp hx
  exact LinearMap.mem_range.mpr ⟨L a,by
    have he := congrArg (fun T : V →ₗ[R] U => T a) h
    exact he.trans ha⟩

theorem free_translator_iff {I : Type*} (a : I → U) (B : W →ₗ[R] U) :
    (Finsupp.linearCombination R a).range ≤ B.range ↔
    ∃ L : (I →₀ R) →ₗ[R] W,
      B.comp L=Finsupp.linearCombination R a := by
  constructor
  · intro h
    have hr : ∀ i, a i ∈ B.range := by
      intro i
      apply h
      exact LinearMap.mem_range.mpr ⟨Finsupp.single i 1,by
        simp [Finsupp.linearCombination_single]⟩
    classical
    choose w hw using fun i => LinearMap.mem_range.mp (hr i)
    refine ⟨Finsupp.linearCombination R w,Finsupp.lhom_ext fun i r => ?_⟩
    simp [LinearMap.comp_apply,Finsupp.linearCombination_single,hw]
  · rintro ⟨L,hL⟩
    exact translator_range_necessary _ _ L hL

theorem translators_compose (A : V →ₗ[R] U) (B : W →ₗ[R] U)
    (C : F →ₗ[R] U) (L : V →ₗ[R] W) (M : W →ₗ[R] F)
    (hL : B.comp L=A) (hM : C.comp M=B) :
    C.comp (M.comp L)=A := by rw [← LinearMap.comp_assoc,hM,hL]

theorem two_lifts_difference_in_kernel (A : W →ₗ[R] U)
    (L M : V →ₗ[R] W) (h : A.comp L=A.comp M)
    (v : V) : L v-M v ∈ A.ker := by
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun F : V →ₗ[R] U => F v) h

theorem adjust_lift_equation_law (A : W →ₗ[R] U)
    (L M : V →ₗ[R] W) (h : ∀ v, M v ∈ A.ker) :
    A.comp (L+M)=A.comp L := by
  ext v
  change A (L v+M v)=A (L v)
  rw [map_add,LinearMap.mem_ker.mp (h v),add_zero]

theorem translator_roundtrip_kernel (A : V →ₗ[R] U) (B : W →ₗ[R] U)
    (L : V →ₗ[R] W) (M : W →ₗ[R] V)
    (hL : B.comp L=A) (hM : A.comp M=B) (v : V) :
    M (L v)-v ∈ A.ker := by
  have h : A.comp (M.comp L)=A := translators_compose A B A L M hL hM
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun T : V →ₗ[R] U => T v) h

def stabForward (L : V →ₗ[R] W) (M : W →ₗ[R] V) (p : V×W) : V×W :=
  (p.1-M p.2,p.2+L (p.1-M p.2))

def stabBackward (L : V →ₗ[R] W) (M : W →ₗ[R] V) (p : V×W) : V×W :=
  (p.1+M (p.2-L p.1),p.2-L p.1)

theorem stab_inverse_left (L : V →ₗ[R] W) (M : W →ₗ[R] V) (p : V×W) :
    stabBackward L M (stabForward L M p)=p := by
  rcases p with ⟨a,b⟩
  simp [stabBackward,stabForward]

theorem stab_inverse_right (L : V →ₗ[R] W) (M : W →ₗ[R] V) (p : V×W) :
    stabForward L M (stabBackward L M p)=p := by
  rcases p with ⟨a,b⟩
  simp [stabBackward,stabForward]

theorem stab_bijective (L : V →ₗ[R] W) (M : W →ₗ[R] V) :
    Function.Bijective (stabForward L M) := by
  constructor
  · intro p q h
    have he := congrArg (stabBackward L M) h
    simpa [stab_inverse_left] using he
  · intro p
    exact ⟨stabBackward L M p,stab_inverse_right L M p⟩

theorem stab_preserves_actual_conclusion (A : V →ₗ[R] U) (B : W →ₗ[R] U)
    (L : V →ₗ[R] W) (M : W →ₗ[R] V)
    (hL : B.comp L=A) (hM : A.comp M=B) (p : V×W) :
    B (stabForward L M p).2=A p.1 := by
  have hL' (x : V) : B (L x)=A x := congrArg (fun T : V →ₗ[R] U => T x) hL
  have hM' (x : W) : A (M x)=B x := congrArg (fun T : W →ₗ[R] U => T x) hM
  simp [stabForward,hL',hM']

theorem stab_preserves_reverse_conclusion (A : V →ₗ[R] U) (B : W →ₗ[R] U)
    (L : V →ₗ[R] W) (M : W →ₗ[R] V)
    (hL : B.comp L=A) (hM : A.comp M=B) (p : V×W) :
    A (stabBackward L M p).1=B p.2 := by
  have hh := stab_preserves_actual_conclusion A B L M hL hM (stabBackward L M p)
  simpa [stab_inverse_right] using hh.symm

theorem stab_source_mark (L : V →ₗ[R] W) (M : W →ₗ[R] V) (p : V) :
    stabForward L M (p,0)=(p,L p) := by simp [stabForward]

theorem stab_target_mark (L : V →ₗ[R] W) (M : W →ₗ[R] V) (q : W) :
    stabBackward L M (0,q)=(M q,q) := by simp [stabBackward]

theorem descends_iff_defect (K : Submodule R V) (N : Submodule R W)
    (L : V →ₗ[R] W) :
    (∃ D : V ⧸ K →ₗ[R] W ⧸ N, D.comp K.mkQ=N.mkQ.comp L) ↔
    K.map L ≤ N := by
  constructor
  · rintro ⟨D,hD⟩ z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    have eq := congrArg (fun T : V →ₗ[R] W ⧸ N => T x) hD
    change D (Submodule.Quotient.mk x)=Submodule.Quotient.mk (L x) at eq
    rw [(Submodule.Quotient.mk_eq_zero K).mpr hx,map_zero] at eq
    exact (Submodule.Quotient.mk_eq_zero N).mp eq.symm
  · intro h
    have hk : K ≤ (N.mkQ.comp L).ker := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      exact (Submodule.Quotient.mk_eq_zero N).mpr (h (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
    exact ⟨K.liftQ (N.mkQ.comp L) hk,LinearMap.ext fun x =>
      by simpa only [LinearMap.comp_apply] using
        (Submodule.liftQ_apply K (N.mkQ.comp L) (h:=hk) x)⟩

theorem exact_defect_minimum (K : Submodule R V) (L : V →ₗ[R] W) :
    ∃ D : V ⧸ K →ₗ[R] W ⧸ K.map L,
       D.comp K.mkQ=(K.map L).mkQ.comp L :=
  (descends_iff_defect K (K.map L) L).mpr le_rfl

theorem protected_quotient_iff (N P : Submodule R V) :
    (∀ x y : V, x ∈ P → y ∈ P →
      (Submodule.Quotient.mk x : V ⧸ N)=Submodule.Quotient.mk y → x=y) ↔
       N ⊓ P=⊥ := by
  constructor
  · intro h
    apply le_antisymm
    · intro x hx
      have he := h x 0 hx.2 P.zero_mem
        ((Submodule.Quotient.mk_eq_zero N).mpr hx.1)
      simpa using he
    · exact bot_le
  · intro h x y hx hy he
    have hd : x-y ∈ N ⊓ P :=
      ⟨(Submodule.Quotient.eq N).mp he,P.sub_mem hx hy⟩
    rw [h] at hd
    exact sub_eq_zero.mp (by simpa using hd)

theorem necessary_range_of_defect (A : W →ₗ[R] U) (L : V →ₗ[R] W)
    (K : Submodule R V) (h : K ≤ (A.comp L).ker) :
    K.map L ≤ A.ker := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
  exact h hx

theorem defect_change_law (K : Submodule R V) (L M : V →ₗ[R] W)
    (N : Submodule R W) :
    K.map (L+M) ≤ N ↔ ∀ x ∈ K, L x+M x ∈ N := by
  constructor
  · intro h x hx
    apply h
    exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    exact h x hx

end Modules

section Costs
variable {I J : Type*}

def HasWeightedBudget (w : I → ℕ) (d : I → ℕ) (b : ℕ) : Prop :=
  ∀ i, w i+d i ≤ b

theorem weighted_budget_mono (w d : I→ℕ) {b c : ℕ}
    (h : HasWeightedBudget w d b) (hc : b ≤ c) : HasWeightedBudget w d c :=
  fun i => (h i).trans hc

theorem grade_shift_product (a b u v d δ : ℕ)
    (h : a+u ≤ d) (h' : b+v ≤ u+δ) : a+b+v ≤ d+δ := by omega

theorem grade_shift_matrix_bound (w : I → ℕ) (v : J → ℕ)
    (a : I → ℕ) (b : J → I → ℕ) (d δ : ℕ)
    (ha : HasWeightedBudget w a d)
    (hb : ∀ j i, v j+b j i ≤ w i+δ) :
    ∀ j i, v j+a i+b j i ≤ d+δ := by
  intro j i
  have h1 := ha i
  have h2 := hb j i
  omega

theorem grade_shift_chain (w a b c δ ε : ℕ)
    (h1 : a+w ≤ b+δ) (h2 : c+b ≤ a+w+ε) : c ≤ δ+ε := by omega

theorem common_cost_iff {I W : Type*} (C : I → ℕ → Set W) (w : I → ℕ)
    (δ : ℕ) (x : W) :
    x ∈ (⋂ i, C i (w i+δ)) ↔ ∀ i, x ∈ C i (w i+δ) := by simp

theorem common_cost_mono {I W : Type*} (C : I → ℕ → Set W)
    (h : ∀ i, Monotone (C i)) (b c : I→ℕ) (hc : ∀ i, b i ≤ c i)
    (x : W) (hx : ∀ i, x ∈ C i (b i)) : ∀ i, x ∈ C i (c i) :=
  fun i => h i (hc i) (hx i)

end Costs

section Algebra
variable {R : Type*} [CommRing R]

theorem geom_inverse_identity (r : R) (D : ℕ) :
    (1-r)*(∑ j ∈ Finset.range D, r^j)+r^D=1 := by
  rw [mul_comm (1-r),geom_sum_mul_neg]
  ring

theorem nilpotent_geometric_inverse (r : R) (D : ℕ) (h : r^D=0) :
    (1-r)*(∑ j ∈ Finset.range D, r^j)=1 := by
  have he := geom_inverse_identity r D
  simpa [h] using he

theorem geom_double (r : R) (k : ℕ) :
    (∑ j ∈ Finset.range (2*k), r^j) =
      (∑ j ∈ Finset.range k, r^j)*(1+r^k) := by
  rw [two_mul,Finset.sum_range_add]
  simp only [pow_add]
  rw [← Finset.mul_sum]
  ring

theorem square_difference_recurrence (u v w : R) :
    u^2-w=(u+v)*(u-v)+(v^2-w) := by ring

def ChainCircuit (x : ℕ → R) (u : R) (e : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => (u^(2^n)+x n)*ChainCircuit x u e n+e n

theorem chain_circuit_substitute (x : ℕ→R) (u : R) (h : x 0=u) (n : ℕ) :
    ChainCircuit x u (fun i => (x i)^2-x (i+1)) n=u^(2^n)-x n := by
  induction n with
  | zero => simp [ChainCircuit,h]
  | succ n ih =>
    rw [ChainCircuit,ih,pow_succ 2 n,pow_mul]
    ring

theorem chain_circuit_zero (x : ℕ→R) (u : R) (n : ℕ) :
    ChainCircuit x u (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ChainCircuit,ih]

theorem certificate_chain_identity (x : ℕ→R) (u y z : R) (h : x 0=u) (k : ℕ) :
    z*(∑ j ∈ Finset.range (2^k), (u*y)^j)*(1-u*y)
      + y^(2^k)*(z*x k)
      + z*y^(2^k)*ChainCircuit x u (fun i => (x i)^2-x (i+1)) k = z := by
  rw [chain_circuit_substitute x u h, mul_assoc z, geom_sum_mul_neg, mul_pow]
  ring

def ProofCircuit (x : ℕ→R) (u y z a b : R) (e : ℕ→R) (k : ℕ) : R :=
  z*(∑ j ∈ Finset.range (2^k), (u*y)^j)*a+
    y^(2^k)*b+z*y^(2^k)*ChainCircuit x u e k

theorem proof_circuit_zero (x : ℕ→R) (u y z : R) (k : ℕ) :
    ProofCircuit x u y z 0 0 (fun _ => 0) k=0 := by
  simp [ProofCircuit,chain_circuit_zero]

theorem proof_circuit_correct (x : ℕ→R) (u y z : R) (h : x 0=u) (k : ℕ) :
    ProofCircuit x u y z (1-u*y) (z*x k)
      (fun i => (x i)^2-x (i+1)) k=z := certificate_chain_identity x u y z h k

theorem power_inverse_transport (u v : R) (n : ℕ) (h : u*v=1) :
    u^n*v^n=1 := by rw [← mul_pow,h,one_pow]

theorem inverse_square_defect (u v a b : R) :
    a*b-1=(a-u^2)*b+u^2*(b-v^2)+(u*v-1)*(u*v+1) := by ring

theorem nilpotent_inverse_coeff (x : R) (A : R[X])
    (h : A*(1-Polynomial.C x*Polynomial.X)=1) (j : ℕ) :
    A.coeff j=x^j := by
  have he : A=1+Polynomial.C x*(Polynomial.X*A) := by
    calc
      A = A*(1-Polynomial.C x*Polynomial.X)+Polynomial.C x*(Polynomial.X*A) := by ring
      _ = _ := by rw [h]
  induction j with
  | zero =>
    have hh := congrArg (fun P : R[X] => P.coeff 0) he
    simpa [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero] using hh
  | succ j ih =>
    have hh := congrArg (fun P : R[X] => P.coeff (j+1)) he
    simp only [Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Nat.succ_ne_zero, if_false, zero_add,ih] at hh
    simpa [pow_succ,mul_comm] using hh

theorem inverse_polynomial_support_lower (x : R) (A : R[X]) (D : ℕ)
    (h : A*(1-Polynomial.C x*Polynomial.X)=1)
    (hn : ∀ j<D, x^j ≠ 0) : D ≤ A.support.card := by
  have hsub : Finset.range D ⊆ A.support := by
    intro j hj
    exact Polynomial.mem_support_iff.mpr (by
      rw [nilpotent_inverse_coeff x A h j]
      exact hn j (Finset.mem_range.mp hj))
  simpa using Finset.card_le_card hsub

theorem inverse_polynomial_degree_lower (x : R) (A : R[X]) (D : ℕ)
    (h : A*(1-Polynomial.C x*Polynomial.X)=1)
    (hn : x^(D-1) ≠ 0) : D-1 ≤ A.natDegree := by
  exact Polynomial.le_natDegree_of_ne_zero (by rw [nilpotent_inverse_coeff x A h];exact hn)

theorem inverse_requires_certificate_degree {S : Type*} [CommRing S]
    (f : R →+* S) (x : S) (A : R[X]) (D : ℕ)
    (h : A.map f*(1-Polynomial.C x*Polynomial.X)=1)
    (hn : x^(D-1) ≠ 0) : D-1 ≤ A.natDegree :=
  (inverse_polynomial_degree_lower x (A.map f) D h hn).trans Polynomial.natDegree_map_le

theorem inverse_requires_many_coefficient_terms {S : Type*} [CommRing S]
    (f : R →+* S) (x : S) (A : R[X]) (D : ℕ)
    (h : A.map f*(1-Polynomial.C x*Polynomial.X)=1)
    (hn : ∀ j<D, x^j ≠ 0) : D ≤ A.support.card :=
  (inverse_polynomial_support_lower x (A.map f) D h hn).trans
    (Finset.card_le_card (Polynomial.support_map_subset f A))

end Algebra

end NativeCertificateReuse
