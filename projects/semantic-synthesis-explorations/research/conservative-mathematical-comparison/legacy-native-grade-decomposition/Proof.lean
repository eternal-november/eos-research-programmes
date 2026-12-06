import Mathlib
set_option linter.unusedSectionVars false

namespace NativeGradeDecomposition
open scoped BigOperators Classical

section Averaging
variable {k V G : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Group G] [Fintype G]

theorem rep_mul_apply (ρ : G →* Module.End k V) (g h : G) (v : V) :
    ρ (g*h) v = ρ g (ρ h v) := by
  rw [map_mul, Module.End.mul_apply]

theorem rep_inv_apply (ρ : G →* Module.End k V) (g : G) (v : V) :
    ρ g (ρ g⁻¹ v) = v := by
  rw [← rep_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]

noncomputable def averaged (ρ : G →* Module.End k V) (P : V →ₗ[k] V) :
    V →ₗ[k] V :=
  (Fintype.card G : k)⁻¹ • ∑ g, (ρ g).comp (P.comp (ρ g⁻¹))

theorem averaged_apply (ρ : G →* Module.End k V) (P : V →ₗ[k] V) (v : V) :
    averaged ρ P v =
      (Fintype.card G : k)⁻¹ • ∑ g, ρ g (P (ρ g⁻¹ v)) := by
  simp [averaged,LinearMap.smul_apply,LinearMap.sum_apply]

theorem averaged_range (ρ : G →* Module.End k V) (P : V →ₗ[k] V)
    (E : Submodule k V)
    (hstable : ∀ g v, v ∈ E → ρ g v ∈ E)
    (hP : ∀ v, P v ∈ E) (v : V) :
    averaged ρ P v ∈ E := by
  rw [averaged_apply]
  exact E.smul_mem _ (E.sum_mem fun g _ => hstable g _ (hP _))

theorem averaged_fixes (ρ : G →* Module.End k V) (P : V →ₗ[k] V)
    (E : Submodule k V)
    (hstable : ∀ g v, v ∈ E → ρ g v ∈ E)
    (hP : ∀ v ∈ E, P v = v)
    (hcard : (Fintype.card G : k) ≠ 0) (v : V) (hv : v ∈ E) :
    averaged ρ P v = v := by
  rw [averaged_apply]
  have H : ∀ g : G, ρ g (P (ρ g⁻¹ v)) = v := by
    intro g
    rw [hP _ (hstable g⁻¹ v hv),rep_inv_apply]
  simp only [H,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hcard]

theorem averaged_equivariant (ρ : G →* Module.End k V) (P : V →ₗ[k] V)
    (h : G) (v : V) :
    averaged ρ P (ρ h v) = ρ h (averaged ρ P v) := by
  rw [averaged_apply,averaged_apply,map_smul]
  congr 1
  calc
    (∑ g, ρ g (P (ρ g⁻¹ (ρ h v)))) =
        ∑ a, ρ (h*a) (P (ρ (h*a)⁻¹ (ρ h v))) := by
          exact (Equiv.sum_comp (Equiv.mulLeft h)
            (fun g => ρ g (P (ρ g⁻¹ (ρ h v))))).symm
    _ = ∑ a, ρ h (ρ a (P (ρ a⁻¹ v))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← rep_mul_apply ρ (h*a)⁻¹ h]
      have he : (h*a)⁻¹*h = a⁻¹ := by group
      rw [he,rep_mul_apply]
    _ = ρ h (∑ a, ρ a (P (ρ a⁻¹ v))) := (map_sum _ _ _).symm

theorem linear_projection_exists (E : Submodule k V) :
    ∃ P : V →ₗ[k] V, (∀ v, P v ∈ E) ∧ (∀ v ∈ E, P v = v) := by
  obtain ⟨p,hp⟩ := (LinearMap.id : E →ₗ[k] E).exists_extend
  refine ⟨E.subtype.comp p, ?_, ?_⟩
  · intro v
    exact (p v).property
  · intro v hv
    have H := LinearMap.congr_fun hp (⟨v,hv⟩ : E)
    exact congrArg Subtype.val H

theorem finite_group_grade_retraction (ρ : G →* Module.End k V)
    (E : Submodule k V) (hstable : ∀ g v, v ∈ E → ρ g v ∈ E)
    (hcard : (Fintype.card G : k) ≠ 0) :
    ∃ Q : V →ₗ[k] V, (∀ v, Q v ∈ E) ∧
        (∀ v ∈ E, Q v = v) ∧ (∀ h v, Q (ρ h v) = ρ h (Q v)) := by
  obtain ⟨P,hP,hfix⟩ := linear_projection_exists E
  exact ⟨averaged ρ P, averaged_range ρ P E hstable hP,
    averaged_fixes ρ P E hstable hfix hcard, averaged_equivariant ρ P⟩

def FixedBy (ρ : G →* Module.End k V) (H : Set G) (v : V) : Prop :=
  ∀ h ∈ H, ρ h v = v

theorem equivariant_map_fixed (ρ : G →* Module.End k V)
    (Q : V →ₗ[k] V) (hQ : ∀ g v, Q (ρ g v) = ρ g (Q v))
    (H : Set G) (v : V) (hv : FixedBy ρ H v) :
    FixedBy ρ H (Q v) := by
  intro g hg
  rw [← hQ, hv g hg]

theorem finite_group_grade_sum_recovery {I : Type*} [Fintype I]
    (ρ : G →* Module.End k V) (E : Submodule k V)
    (hstable : ∀ g v, v ∈ E → ρ g v ∈ E) (hcard : (Fintype.card G : k) ≠ 0)
    (H : I → Set G) (J : V) (hJ : J ∈ E) :
    (∃ u : I → V, (∀ i, FixedBy ρ (H i) (u i)) ∧ ∑ i, u i = J) ↔
    (∃ u : I → V, (∀ i, u i ∈ E ∧ FixedBy ρ (H i) (u i)) ∧ ∑ i, u i = J) := by
  constructor
  · rintro ⟨u,hu,hsum⟩
    obtain ⟨Q,hR,hfix,hEq⟩ := finite_group_grade_retraction ρ E hstable hcard
    refine ⟨fun i => Q (u i), ?_, ?_⟩
    · intro i
      exact ⟨hR _,equivariant_map_fixed ρ Q hEq _ _ (hu i)⟩
    · rw [← map_sum,hsum,hfix _ hJ]
  · rintro ⟨u,hu,hsum⟩
    exact ⟨u,fun i => (hu i).2,hsum⟩

theorem finite_group_grade_injective_transport
    (ρ : G →* Module.End k V) (E : Submodule k V)
    (hstable : ∀ g v, v ∈ E → ρ g v ∈ E) (hcard : (Fintype.card G : k) ≠ 0) :
    ∃ Q : V →ₗ[k] V, (∀ v, Q (Q v) = Q v) ∧
        (∀ v, Q v = v ↔ v ∈ E) ∧ (∀ h v, Q (ρ h v) = ρ h (Q v)) := by
  obtain ⟨Q,hR,hfix,hEq⟩ := finite_group_grade_retraction ρ E hstable hcard
  refine ⟨Q,fun v => hfix _ (hR v),?_,hEq⟩
  intro v
  exact ⟨fun h => h ▸ hR v, hfix v⟩

end Averaging


section OrbitReadouts
variable {G W k : Type*} [Group G] [Fintype G] [MulAction G W] [Field k]

def pullbackRep : G →* Module.End k (W → k) where
  toFun g := {
    toFun := fun f w => f (g⁻¹ • w)
    map_add' := by intro f h; rfl
    map_smul' := by intro c f; rfl }
  map_one' := by
    ext f w
    simp
  map_mul' := by
    intro g h
    ext f w
    change f ((g*h)⁻¹ • w) = f (h⁻¹ • (g⁻¹ • w))
    simp [mul_smul]

theorem pullbackRep_eval (g : G) (f : W → k) (w : W) :
    pullbackRep g f w = f (g⁻¹ • w) := rfl

def readoutPull {Y : Type*} (p : W → Y) (u : Set.range p → k) : W → k :=
  fun w => u ⟨p w,⟨w,rfl⟩⟩

theorem fixed_iff_actual_orbit_readout {Y : Type*}
    (p : W → Y) (H : Set G)
    (hOrbit : ∀ w w', p w=p w' ↔ ∃ g ∈ H, w'=g⁻¹ • w)
    (f : W → k) :
    FixedBy pullbackRep H f ↔ ∃ u : Set.range p → k, readoutPull p u=f := by
  classical
  constructor
  · intro hf
    let u : Set.range p → k := fun y => f (Classical.choose y.property)
    refine ⟨u,?_⟩
    funext w
    let hm : ∃ a : W, p a = p w := ⟨w,rfl⟩
    have H : p (Classical.choose hm) = p w := Classical.choose_spec hm
    obtain ⟨g,hg,he⟩ := (hOrbit _ _).1 H
    have HH := congrFun (hf g hg) (Classical.choose hm)
    change f (g⁻¹ • Classical.choose hm) = f (Classical.choose hm) at HH
    change f (Classical.choose hm) = f w
    exact HH.symm.trans (congrArg f he.symm)
  · rintro ⟨u,rfl⟩ g hg
    funext w
    change u ⟨p (g⁻¹ • w),⟨g⁻¹ • w,rfl⟩⟩ = u ⟨p w,⟨w,rfl⟩⟩
    apply congrArg u
    apply Subtype.ext
    exact ((hOrbit w (g⁻¹ • w)).2 ⟨g,hg,rfl⟩).symm

theorem actual_orbit_grade_recovery {I : Type*} [Fintype I] {Y : I → Type*}
    (p : (i : I) → W → Y i) (H : I → Set G)
    (hOrbit : ∀ i w w', p i w=p i w' ↔ ∃ g∈H i, w'=g⁻¹ • w)
    (E : Submodule k (W → k))
    (hstable : ∀ (g : G) v, v ∈ E → pullbackRep g v ∈ E)
    (hcard : (Fintype.card G : k)≠0) (J : W→k) (hJ : J∈E) :
    (∃ u : (i : I) → Set.range (p i) → k,
        ∑ i, readoutPull (p i) (u i) = J) ↔
    (∃ u : (i : I) → Set.range (p i) → k,
        (∀ i, readoutPull (p i) (u i) ∈ E) ∧
        ∑ i, readoutPull (p i) (u i) = J) := by
  constructor
  · rintro ⟨u,hs⟩
    have hv : ∀ i, FixedBy pullbackRep (H i) (readoutPull (p i) (u i)) := by
      intro i
      exact (fixed_iff_actual_orbit_readout (p i) (H i) (hOrbit i) _).2
        ⟨u i,rfl⟩
    obtain ⟨v,hv,he⟩ :=
      (finite_group_grade_sum_recovery pullbackRep E hstable hcard H J hJ).1
        ⟨fun i => readoutPull (p i) (u i),hv,hs⟩
    have hL : ∀ i, ∃ u : Set.range (p i) → k, readoutPull (p i) u=v i := by
      intro i
      exact (fixed_iff_actual_orbit_readout (p i) (H i) (hOrbit i) _).1 (hv i).2
    choose u' hu' using hL
    refine ⟨u', ?_, ?_⟩
    · intro i
      rw [hu' i]
      exact (hv i).1
    · simp only [hu',he]
  · rintro ⟨u,_,h⟩
    exact ⟨u,h⟩

end OrbitReadouts

section AlgebraicObstructions
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem anti_functional_annihilates_fixed (l : V →ₗ[k] k) (s : V → V)
    (hanti : ∀ v, l (s v) = -l v) (h2 : (2:k) ≠ 0)
    (v : V) (hv : s v = v) : l v = 0 := by
  have h := hanti v
  rw [hv] at h
  have H : (2:k) * l v = 0 := by linear_combination h
  exact (mul_eq_zero.mp H).resolve_left h2

theorem two_fixed_sum_obstruction (l : V →ₗ[k] k) (s t : V → V)
    (hs : ∀ v, l (s v) = -l v) (ht : ∀ v, l (t v) = -l v)
    (h2 : (2:k) ≠ 0) (J : V) (hj : l J ≠ 0) :
    ¬ ∃ u v : V, s u = u ∧ t v = v ∧ u+v=J := by
  rintro ⟨u,v,hu,hv,h⟩
  apply hj
  rw [← h,map_add,anti_functional_annihilates_fixed l s hs h2 u hu,
    anti_functional_annihilates_fixed l t ht h2 v hv,add_zero]

theorem arbitrary_finite_fixed_sum_obstruction {I : Type*} [Fintype I]
    (l : V →ₗ[k] k) (s : I → V → V)
    (hs : ∀ i v, l (s i v) = -l v)
    (h2 : (2:k) ≠ 0) (J : V) (hj : l J ≠ 0) :
    ¬ ∃ u : I → V, (∀ i, s i (u i) = u i) ∧ ∑ i, u i = J := by
  rintro ⟨u,hu,he⟩
  apply hj
  rw [← he,map_sum]
  exact Finset.sum_eq_zero (fun i _ =>
    anti_functional_annihilates_fixed l (s i) (hs i) h2 _ (hu i))

end AlgebraicObstructions

section InfiniteOrbits
variable {k W : Type*} [Field k]

theorem double_anti_invariant (s t : W → W) (μ : W → k)
    (hs : ∀ w, μ (s w) = - μ w) (ht : ∀ w, μ (t w) = - μ w) :
    ∀ w, μ (s (t w)) = μ w := by
  intro w
  rw [hs,ht,neg_neg]

theorem iterate_invariant (g : W → W) (μ : W → k) (hg : ∀ w, μ (g w) = μ w) :
    ∀ n w, μ (g^[n] w) = μ w := by
  intro n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    rw [Function.iterate_succ_apply',hg,ih]

theorem finite_supported_no_infinite_orbit (g : W → W) (μ : W →₀ k)
    (hInf : ∀ w, Function.Injective (fun n : ℕ => g^[n] w))
    (hg : ∀ w, μ (g w) = μ w) : μ = 0 := by
  classical
  ext w
  by_contra hne
  have H : Set.range (fun n : ℕ => g^[n] w) ⊆ (μ.support : Set W) := by
    rintro x ⟨n,rfl⟩
    apply Finsupp.mem_support_iff.mpr
    rw [iterate_invariant g μ hg n w]
    exact hne
  have hf : (Set.range (fun n : ℕ => g^[n] w)).Finite :=
    (Finset.finite_toSet μ.support).subset H
  exact (Set.infinite_range_of_injective (hInf w)) hf

theorem no_finite_double_anti_marginals (s t : W → W) (μ : W →₀ k)
    (hInf : ∀ w, Function.Injective (fun n : ℕ => (s ∘ t)^[n] w))
    (hs : ∀ w, μ (s w) = -μ w) (ht : ∀ w, μ (t w) = -μ w) :
    μ = 0 := by
  apply finite_supported_no_infinite_orbit (s ∘ t) μ hInf
  exact double_anti_invariant s t μ hs ht

end InfiniteOrbits

section Modular
abbrev Bit := ZMod 2
abbrev Pt := Bit × Bit × Bit

def modS (w : Pt) : Pt := (w.1+1,w.2.1,w.2.2)
def modT (w : Pt) : Pt := (w.1+w.2.1,w.2.1,w.2.2+1)
def modJ (w : Pt) : Bit := w.1
def modU (w : Pt) : Bit := w.2.1*w.2.2
def modV (w : Pt) : Bit := w.1+w.2.1*w.2.2

def modAffine (a b c d : Bit) (w : Pt) : Bit :=
  a*w.1+b*w.2.1+c*w.2.2+d

theorem modS_involutive : ∀ w, modS (modS w) = w := by decide
theorem modT_involutive : ∀ w, modT (modT w) = w := by decide
theorem modST_commute : ∀ w, modS (modT w) = modT (modS w) := by decide
theorem modS_free : ∀ w, modS w ≠ w := by decide
theorem modT_free : ∀ w, modT w ≠ w := by decide
theorem modU_invariant : ∀ w, modU (modS w) = modU w := by decide
theorem modV_invariant : ∀ w, modV (modT w) = modV w := by decide
theorem modJ_sum : ∀ w, modU w+modV w=modJ w := by decide

theorem modS_affine_invariant_coeff :
    ∀ a b c d, (∀ w, modAffine a b c d (modS w) = modAffine a b c d w) → a=0 := by
  decide

theorem modT_affine_invariant_coeff :
    ∀ a b c d, (∀ w, modAffine a b c d (modT w) = modAffine a b c d w) → a=0 ∧ c=0 := by
  decide

theorem no_modular_degree_one_recovery :
    ¬ ∃ (a b c d e f g h : Bit),
      (∀ w, modAffine a b c d (modS w) = modAffine a b c d w) ∧
      (∀ w, modAffine e f g h (modT w) = modAffine e f g h w) ∧
      (∀ w, modAffine a b c d w + modAffine e f g h w = modJ w) := by
  rintro ⟨a,b,c,d,e,f,g,h,hs,ht,he⟩
  have ha := modS_affine_invariant_coeff a b c d hs
  have hh := modT_affine_invariant_coeff e f g h ht
  subst a
  rw [hh.1] at he
  have h0 := he (0,0,0)
  have h1 := he (1,0,0)
  simp [modAffine,modJ] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

def modReadS (w : Pt) : Bit × Bit := (w.2.1,w.2.2)
def modReadT (w : Pt) : Bit × Bit := (w.2.1,w.1+w.2.1*w.2.2)

theorem modReadS_exact_orbit :
    ∀ w w', modReadS w = modReadS w' ↔ w'=w ∨ w'=modS w := by decide
theorem modReadT_exact_orbit :
    ∀ w w', modReadT w = modReadT w' ↔ w'=w ∨ w'=modT w := by decide

end Modular

section ActualInfiniteScaling
abbrev HPt := ℝˣ × Bool

noncomputable def fourU : ℝˣ := Units.mk0 4 (by norm_num)

def hS (w : HPt) : HPt := (w.1⁻¹, !w.2)
noncomputable def hT (w : HPt) : HPt := (fourU⁻¹*w.1⁻¹,!w.2)

theorem hS_involutive (w : HPt) : hS (hS w) = w := by
  simp [hS]

theorem hT_involutive (w : HPt) : hT (hT w) = w := by
  apply Prod.ext
  · change fourU⁻¹*(fourU⁻¹*w.1⁻¹)⁻¹ = w.1
    simp [mul_comm, mul_assoc]
  · simp [hT]

theorem hS_free (w : HPt) : hS w ≠ w := by
  intro e
  have h := congrArg Prod.snd e
  change (!w.2)=w.2 at h
  cases w.2 <;> simp_all

theorem hT_free (w : HPt) : hT w ≠ w := by
  intro e
  have h := congrArg Prod.snd e
  change (!w.2)=w.2 at h
  cases w.2 <;> simp_all

theorem hST_scaling (w : HPt) : hS (hT w) = (fourU*w.1,w.2) := by
  apply Prod.ext
  · change (fourU⁻¹*w.1⁻¹)⁻¹ = fourU*w.1
    simp [mul_comm]
  · simp [hS,hT]

theorem hST_iterate (n : ℕ) (w : HPt) :
    (hS ∘ hT)^[n] w = (fourU^n*w.1,w.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change hS (hT (fourU^n*w.1,w.2)) = _
    rw [hST_scaling]
    simp only [pow_succ]
    congr 1
    group

theorem hST_infinite_orbit (w : HPt) :
    Function.Injective (fun n : ℕ => (hS ∘ hT)^[n] w) := by
  intro n m h
  change (hS ∘ hT)^[n] w = (hS ∘ hT)^[m] w at h
  rw [hST_iterate,hST_iterate] at h
  have he : fourU^n=fourU^m := mul_right_cancel (congrArg Prod.fst h)
  have hf : (4:ℝ)^n=(4:ℝ)^m := by
    simpa [Units.val_pow_eq_pow_val,fourU] using congrArg (fun u : ℝˣ => (u:ℝ)) he
  exact (pow_right_strictMono₀ (show (1:ℝ)<4 by norm_num)).injective hf

theorem hST_finite_marginal_obstruction_absent (μ : HPt →₀ ℝ)
    (hs : ∀ w, μ (hS w) = -μ w) (ht : ∀ w, μ (hT w) = -μ w) :
    μ = 0 :=
  no_finite_double_anti_marginals hS hT μ hST_infinite_orbit hs ht

abbrev LaurentCoefficients := ℤ → ℝ × ℝ

def coeffS (p : LaurentCoefficients) : LaurentCoefficients :=
  fun n => ((p (-n)).1,-(p (-n)).2)

noncomputable def coeffT (p : LaurentCoefficients) : LaurentCoefficients :=
  fun n => ((4:ℝ)^n*(p (-n)).1,-((4:ℝ)^n*(p (-n)).2))

noncomputable def oddConstant : LaurentCoefficients →ₗ[ℝ] ℝ where
  toFun p := (p 0).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coeffJ : LaurentCoefficients := fun n =>
  if n=0 then (1,1) else (0,0)

theorem coeffS_anti (p : LaurentCoefficients) :
    oddConstant (coeffS p) = -oddConstant p := by
  simp [oddConstant,coeffS]

theorem coeffT_anti (p : LaurentCoefficients) :
    oddConstant (coeffT p) = -oddConstant p := by
  simp [oddConstant,coeffT]

theorem coeffJ_nonzero : oddConstant coeffJ ≠ 0 := by
  norm_num [oddConstant,coeffJ]

theorem laurent_coefficient_sum_impossible :
    ¬ ∃ u v : LaurentCoefficients,
        coeffS u = u ∧ coeffT v = v ∧ u+v=coeffJ :=
  two_fixed_sum_obstruction oddConstant coeffS coeffT coeffS_anti coeffT_anti
    (by norm_num) coeffJ coeffJ_nonzero

end ActualInfiniteScaling

section ConvexQuadratic
structure EdgeQuadratic where
  a : ℝ
  b : ℝ
  c : ℝ

def EdgeQuadratic.eval (q : EdgeQuadratic) (x y : ℝ) : ℝ :=
  q.a*x^2+2*q.b*x*y+q.c*y^2

def EdgeQuadratic.Positive (q : EdgeQuadratic) : Prop :=
  ∀ x y, 0 ≤ q.eval x y

theorem edge_trace_ge_pos (q : EdgeQuadratic) (hq : q.Positive) :
    2*q.b ≤ q.a+q.c := by
  have h := hq 1 (-1)
  norm_num [EdgeQuadratic.eval] at h
  linarith

theorem edge_trace_ge_neg (q : EdgeQuadratic) (hq : q.Positive) :
    -2*q.b ≤ q.a+q.c := by
  have h := hq 1 1
  norm_num [EdgeQuadratic.eval] at h
  linarith

theorem edge_trace_ge_abs (q : EdgeQuadratic) (hq : q.Positive) :
    2*|q.b| ≤ q.a+q.c := by
  by_cases h : 0 ≤ q.b
  · rw [abs_of_nonneg h]
    exact edge_trace_ge_pos q hq
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith [edge_trace_ge_neg q hq]

noncomputable def cycleQ (x y z w : ℝ) : ℝ :=
  (3/2)*(x^2+y^2+z^2+w^2)+2*(x*y+y*z+z*w-w*x)

theorem cycleQ_square_certificate (x y z w : ℝ) :
    cycleQ x y z w =
      (1/3)*((y-w+(3/2)*x)^2+(x+z+(3/2)*y)^2+
        (y+w+(3/2)*z)^2+(z-x+(3/2)*w)^2)+
      (1/12)*(x^2+y^2+z^2+w^2) := by
  unfold cycleQ
  ring

theorem cycleQ_positive_lower (x y z w : ℝ) :
    (1/12)*(x^2+y^2+z^2+w^2) ≤ cycleQ x y z w := by
  rw [cycleQ_square_certificate]
  have h : 0 ≤ (1/3:ℝ)*((y-w+(3/2)*x)^2+(x+z+(3/2)*y)^2+
        (y+w+(3/2)*z)^2+(z-x+(3/2)*w)^2) := by positivity
  linarith

theorem cycleQ_nonnegative (x y z w : ℝ) : 0 ≤ cycleQ x y z w := by
  have hl : 0 ≤ (1/12:ℝ)*(x^2+y^2+z^2+w^2) := by positivity
  exact hl.trans (cycleQ_positive_lower x y z w)

theorem cycleQ_strict_x (x y z w : ℝ) (hx : x≠0) :
    0 < cycleQ x y z w := by
  have H : 0 < x^2 := sq_pos_of_ne_zero hx
  have h : 0 < (1/12:ℝ)*(x^2+y^2+z^2+w^2) := by positivity
  exact h.trans_le (cycleQ_positive_lower x y z w)

def edgeSum (q0 q1 q2 q3 : EdgeQuadratic) (x y z w : ℝ) : ℝ :=
  q0.eval x y+q1.eval y z+q2.eval z w+q3.eval w x

theorem cycleQ_has_unrestricted_edge_sum (x y z w : ℝ) :
    cycleQ x y z w =
      edgeSum ⟨3/2,1,0⟩ ⟨3/2,1,0⟩ ⟨3/2,1,0⟩ ⟨3/2,-1,0⟩ x y z w := by
  unfold cycleQ edgeSum EdgeQuadratic.eval
  ring

theorem cycleQ_edge_coefficients (q0 q1 q2 q3 : EdgeQuadratic)
    (h : ∀ x y z w, edgeSum q0 q1 q2 q3 x y z w=cycleQ x y z w) :
    q0.b=1 ∧ q1.b=1 ∧ q2.b=1 ∧ q3.b= -1 ∧
      (q0.a+q0.c)+(q1.a+q1.c)+(q2.a+q2.c)+(q3.a+q3.c)=6 := by
  have h0 := h 1 0 0 0
  have h1 := h 0 1 0 0
  have h2 := h 0 0 1 0
  have h3 := h 0 0 0 1
  have h01 := h 1 1 0 0
  have h12 := h 0 1 1 0
  have h23 := h 0 0 1 1
  have h30 := h 1 0 0 1
  norm_num [edgeSum,EdgeQuadratic.eval,cycleQ] at h0 h1 h2 h3 h01 h12 h23 h30
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem cycleQ_no_positive_edge_sum (q0 q1 q2 q3 : EdgeQuadratic)
    (h0 : q0.Positive) (h1 : q1.Positive) (h2 : q2.Positive) (h3 : q3.Positive) :
    ¬ (∀ x y z w, edgeSum q0 q1 q2 q3 x y z w=cycleQ x y z w) := by
  intro h
  obtain ⟨b0,b1,b2,b3,tr⟩ := cycleQ_edge_coefficients q0 q1 q2 q3 h
  have t0 := edge_trace_ge_pos q0 h0
  have t1 := edge_trace_ge_pos q1 h1
  have t2 := edge_trace_ge_pos q2 h2
  have t3 := edge_trace_ge_neg q3 h3
  rw [b0] at t0
  rw [b1] at t1
  rw [b2] at t2
  rw [b3] at t3
  linarith


abbrev EdgeFunction := ℝ → ℝ → ℝ

def edgeFnSum (f0 f1 f2 f3 : EdgeFunction) (x y z w : ℝ) : ℝ :=
  f0 x y+f1 y z+f2 z w+f3 w x

def EvenNonnegative (f : EdgeFunction) : Prop :=
  f 0 0 = 0 ∧ (∀ x y, f (-x) (-y)=f x y) ∧ (∀ x y, 0 ≤ f x y)

theorem even_axis_left (f : EdgeFunction) (h : EvenNonnegative f) :
    f (-1) 0 = f 1 0 := by simpa using h.2.1 1 0

theorem even_axis_right (f : EdgeFunction) (h : EvenNonnegative f) :
    f 0 (-1) = f 0 1 := by simpa using h.2.1 0 1

theorem cycleQ_no_even_nonnegative_edges (f0 f1 f2 f3 : EdgeFunction)
    (h0 : EvenNonnegative f0) (h1 : EvenNonnegative f1)
    (h2 : EvenNonnegative f2) (h3 : EvenNonnegative f3) :
    ¬ ∀ x y z w, edgeFnSum f0 f1 f2 f3 x y z w=cycleQ x y z w := by
  intro he
  have a0 := he 1 0 0 0
  have a1 := he 0 1 0 0
  have a2 := he 0 0 1 0
  have a3 := he 0 0 0 1
  have b0 := he 1 (-1) 0 0
  have b1 := he 0 1 (-1) 0
  have b2 := he 0 0 1 (-1)
  have b3 := he 1 0 0 1
  norm_num [edgeFnSum,cycleQ,h0.1,h1.1,h2.1,h3.1,
    even_axis_left f1 h1,even_axis_left f2 h2,even_axis_left f3 h3,
    even_axis_right f0 h0,even_axis_right f1 h1,
    even_axis_right f2 h2,even_axis_right f3 h3]
    at a0 a1 a2 a3 b0 b1 b2 b3
  have q0 := h0.2.2 1 (-1)
  have q1 := h1.2.2 1 (-1)
  have q2 := h2.2.2 1 (-1)
  have q3 := h3.2.2 1 1
  linarith

def MidpointAtZero (f : EdgeFunction) : Prop :=
  ∀ x y, 2*f 0 0 ≤ f x y+f (-x) (-y)

noncomputable def symmetricPart (f : EdgeFunction) : EdgeFunction :=
  fun x y => (f x y + f (-x) (-y) - 2*f 0 0)/2

theorem symmetricPart_even_nonnegative (f : EdgeFunction) (hf : MidpointAtZero f) :
    EvenNonnegative (symmetricPart f) := by
  refine ⟨?_,?_,?_⟩
  · simp [symmetricPart]
    ring
  · intro x y
    simp only [symmetricPart,neg_neg]
    ring
  · intro x y
    have h := hf x y
    unfold symmetricPart
    linarith

theorem cycleQ_even (x y z w : ℝ) :
    cycleQ (-x) (-y) (-z) (-w)=cycleQ x y z w := by
  unfold cycleQ
  ring

theorem symmetricPart_preserves_cycleQ (f0 f1 f2 f3 : EdgeFunction)
    (he : ∀ x y z w, edgeFnSum f0 f1 f2 f3 x y z w=cycleQ x y z w) :
    ∀ x y z w,
      edgeFnSum (symmetricPart f0) (symmetricPart f1)
        (symmetricPart f2) (symmetricPart f3) x y z w=cycleQ x y z w := by
  intro x y z w
  have h := he x y z w
  have hh := he (-x) (-y) (-z) (-w)
  rw [cycleQ_even] at hh
  have h0 := he 0 0 0 0
  norm_num [cycleQ,edgeFnSum] at h0
  unfold edgeFnSum at h hh ⊢
  unfold symmetricPart
  linarith

theorem cycleQ_no_midpoint_convex_edge_functions (f0 f1 f2 f3 : EdgeFunction)
    (h0 : MidpointAtZero f0) (h1 : MidpointAtZero f1)
    (h2 : MidpointAtZero f2) (h3 : MidpointAtZero f3) :
    ¬ ∀ x y z w, edgeFnSum f0 f1 f2 f3 x y z w=cycleQ x y z w := by
  intro he
  exact cycleQ_no_even_nonnegative_edges _ _ _ _
    (symmetricPart_even_nonnegative f0 h0) (symmetricPart_even_nonnegative f1 h1)
    (symmetricPart_even_nonnegative f2 h2) (symmetricPart_even_nonnegative f3 h3)
    (symmetricPart_preserves_cycleQ f0 f1 f2 f3 he)

end ConvexQuadratic

end NativeGradeDecomposition
