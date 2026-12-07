import Mathlib
open scoped BigOperators
namespace MomentFibre

section Fibre
variable {P M N T:Type*}
def SameFibre (S:Set P)(a:P → M)(g:P → T):Prop :=
  ∀ ⦃p q⦄,p  ∈  S → q  ∈  S → a p=a q → g p=g q
def Compatible (S:Set P)(a:P → M)(C:Set M):Set P:={p  ∈  S | a p  ∈  C}
def TargetRegion (S:Set P)(a:P → M)(g:P → T)(C:Set M):Set T:=g '' Compatible S a C

theorem compatible_mono (S:Set P)(a:P → M){C D:Set M}(h:C ⊆ D):
    Compatible S a C ⊆ Compatible S a D := by
  intro p hp;exact ⟨hp.1,h hp.2⟩
theorem target_region_mono (S:Set P)(a:P → M)(g:P → T){C D:Set M}(h:C ⊆ D):
    TargetRegion S a g C ⊆ TargetRegion S a g D :=
  Set.image_mono (compatible_mono S a h)
theorem target_region_exact (S:Set P)(a:P → M)(g:P → T)(C:Set M)(t:T):
    t  ∈  TargetRegion S a g C  ↔  ∃p,p  ∈  S ∧ a p  ∈  C ∧ g p=t := by
  constructor
  · rintro ⟨p,⟨hp,hc⟩,rfl⟩;exact ⟨p,hp,hc,rfl⟩
  · rintro ⟨p,hp,hc,rfl⟩;exact ⟨p,⟨hp,hc⟩,rfl⟩
theorem old_fibre_covered (S:Set P)(a:P → M)(g:P → T){m:M}{C:Set M}(hm:m  ∈  C):
    TargetRegion S a g {m} ⊆ TargetRegion S a g C :=
  target_region_mono S a g (by simpa)
theorem target_fibre_union (S:Set P)(a:P → M)(g:P → T)(C:Set M):
    TargetRegion S a g C = ⋃ m  ∈  C, TargetRegion S a g {m} := by
  ext t
  simp only [Set.mem_iUnion,target_region_exact,Set.mem_singleton_iff]
  constructor
  · rintro ⟨p,hp,hc,rfl⟩;exact ⟨a p,hc,p,hp,rfl,rfl⟩
  · rintro ⟨m,hm,p,hp,hap,rfl⟩;exact ⟨p,hp,hap ▸ hm,rfl⟩

theorem refines_identification (S:Set P)(a:P → M)(b:P → N)(g:P → T)
    (h:SameFibre S a g):
    SameFibre S (fun p=>(a p,b p)) g := by
  intro p q hp hq he;exact h hp hq (congrArg Prod.fst he)

theorem refinement_fibre_subset (S:Set P)(a:P → M)(b:P → N)(m:M)(n:N):
    Compatible S (fun p=>(a p,b p)) {(m,n)} ⊆ Compatible S a {m} := by
  intro p hp
  exact ⟨hp.1,congrArg Prod.fst hp.2⟩
theorem identification_equiv_factor (S:Set P)(a:P → M)(g:P → T)[Nonempty T]:
    SameFibre S a g  ↔  ∃h:M → T,∀p  ∈  S,h (a p)=g p := by
  constructor
  · intro h
    classical
    let k:M → T:=fun m=>if he:∃p  ∈  S,a p=m then g (Classical.choose he) else Classical.choice inferInstance
    refine ⟨k,?_⟩
    intro p hp
    have he:∃q  ∈  S,a q=a p:=⟨p,hp,rfl⟩
    dsimp [k]
    rw [dif_pos he]
    exact h (Classical.choose_spec he).1 hp (Classical.choose_spec he).2
  · rintro ⟨h,hh⟩ p q hp hq ha
    rw [←hh p hp,←hh q hq,ha]

theorem identification_on_attained_unique (S:Set P)(a:P → M)(g:P → T)
    (h k:M → T)(hh:∀p  ∈  S,h (a p)=g p)(hk:∀p  ∈  S,k (a p)=g p):
    ∀m  ∈  a '' S,h m = k m := by
  rintro m ⟨p,hp,rfl⟩;exact (hh p hp).trans (hk p hp).symm
end Fibre

section IntrinsicDirections
variable {E M N T:Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
def Invisible (S:Set E)(g:E → T)(v:E):Prop :=
  ∀p  ∈  S,∀t:ℝ,p+t • v  ∈  S → g (p+t • v)=g p

theorem invisible_zero (S:Set E)(g:E → T):Invisible S g (0:E) := by
  intro p hp t h; simp
theorem invisible_smul (S:Set E)(g:E → T){v:E}(h:Invisible S g v)(t:ℝ):
    Invisible S g (t • v) := by
  intro p hp s hs
  simpa [smul_smul] using h p hp (s*t) (by simpa [smul_smul] using hs)
theorem exact_additional_moments (S:Set E)(a:E →ₗ[ℝ] M)(b:E →ₗ[ℝ] N)(g:E → T) :
    SameFibre S (fun p=>(a p,b p)) g  ↔ 
      ∀v:E,a v=0 → b v=0 → Invisible S g v := by
  constructor
  · intro h v ha hb p hp t hpt
    apply h hpt hp
    apply Prod.ext
    · simp [ha]
    · simp [hb]
  · intro h p q hp hq he
    let v:=q-p
    have hv:a v=0:=by
      change a (q-p)=0
      rw [map_sub]
      exact sub_eq_zero.mpr ((congrArg Prod.fst he).symm)
    have hv':b v=0:=by
      change b (q-p)=0
      rw [map_sub]
      exact sub_eq_zero.mpr ((congrArg Prod.snd he).symm)
    have hh:p+(1:ℝ) • v=q:=by simp [v]
    have ht: p+(1:ℝ) • v  ∈  S:=by rw [hh];exact hq
    have hg:=h v hv hv' p hp 1 ht
    rw [hh] at hg
    exact hg.symm

theorem target_identifies_iff_moment_invisible (S:Set E)(a:E →ₗ[ℝ] M)(g:E → T):
    SameFibre S a g  ↔ ∀v:E,a v=0 → Invisible S g v := by
  constructor
  · intro h v ha p hp t ht
    apply h ht hp
    simp [ha]
  · intro h p q hp hq ha
    have hv:a (q-p)=0:=by rw [map_sub,ha,sub_self]
    have hh:p+(1:ℝ) • (q-p)=q:=by simp
    have hx:p+(1:ℝ) • (q-p)  ∈  S:=by rw [hh];exact hq
    have hhg:=h (q-p) hv p hp 1 hx
    rw [hh] at hhg
    exact hhg.symm

theorem restricted_moment_impossibility (S:Set E)(a:E →ₗ[ℝ] M)(b:E →ₗ[ℝ] N)
    (g:E → T)(v:E)(ha:a v=0)(hb:b v=0)(h:¬Invisible S g v):
    ¬SameFibre S (fun p=>(a p,b p)) g :=
  fun he=>h ((exact_additional_moments S a b g).1 he v ha hb)
end IntrinsicDirections

section Width
theorem width_split (l u L U:ℝ):
    U-L=(u-l)+(U-u)+(l-L) := by ring
theorem width_not_below (l u L U:ℝ)(hl:L   ≤   l)(hu:u   ≤   U):u-l   ≤   U-L := by linarith
theorem width_excess_bound (l u L U w:ℝ)(hl:l-L   ≤   w)(hu:U-u   ≤   w):
    U-L   ≤   u-l+2*w := by linarith
theorem midpoint_minimax (l u x:ℝ):
    (u-l)/2   ≤   max (|x-l|) (|x-u|) := by
  have hl : x-l   ≤   max |x-l| |x-u|:=le_trans (le_abs_self _) (le_max_left _ _)
  have hu : u-x   ≤   max |x-l| |x-u|:=by
    have he : u-x=-(x-u):=by ring
    rw [he];exact le_trans (neg_le_abs _) (le_max_right _ _)
  linarith
theorem midpoint_attains (l u:ℝ)(h:l   ≤   u):
    max (|(l+u)/2-l|) (|(l+u)/2-u|)=(u-l)/2 := by
  rw [abs_of_nonneg (by linarith : 0   ≤   (l+u)/2-l),abs_of_nonpos (by linarith : (l+u)/2-u   ≤   0)]
  have h1:(l+u)/2-l=(u-l)/2:=by ring
  have h2:-((l+u)/2-u)=(u-l)/2:=by ring
  rw [h1,h2,max_self]
theorem square_target_fibre_no_linear_dual (p:ℝ)(hp:p=1/2):p^2=1/4 := by rw [hp];norm_num
theorem square_mixture_overestimate:
    ((0:ℝ)^2+1^2)/2=1/2 ∧ (1/2:ℝ)^2<1/2 := by norm_num
theorem secant_majorant (p:ℝ)(h0:0   ≤   p)(h1:p   ≤   1):p^2   ≤   p := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
theorem two_marginal_collision_range (t:ℝ)(h0:0   ≤   t)(h1:t   ≤   1/2):
    1/4   ≤   2*t^2+2*(1/2-t)^2 ∧ 2*t^2+2*(1/2-t)^2   ≤   1/2 := by
  constructor
  · nlinarith [sq_nonneg (t-1/4)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
theorem two_marginal_collision_attained:
    2*(1/4:ℝ)^2+2*(1/2-1/4)^2=1/4 ∧ 2*(0:ℝ)^2+2*(1/2-0)^2=1/2 := by norm_num
theorem joint_interval_shape (p q:ℝ)(h:p+q=1/2):p+q   ≤   1/2 := h.le
theorem independent_box_strict:
    (0:ℝ)   ≤   1/2 ∧ (1/2:ℝ)+(1/2)>1/2 := by norm_num
theorem indistinguishability_lower_bound (pa pb pab alpha:ℝ)
    (ha:1-alpha   ≤   pa)(hb:1-alpha   ≤   pb)(hu:pa+pb-pab   ≤   1):
    1-2*alpha   ≤   pab := by linarith
theorem overlapping_laws_lower_bound (pa pb pab alpha tv:ℝ)
    (ha:1-alpha   ≤   pa)(hb:1-alpha-tv   ≤   pb)(hu:pa+pb-pab   ≤   1):
    1-2*alpha-tv   ≤   pab := by linarith
end Width

section OrthogonalVariance
variable {I:Type*} [Fintype I]
theorem variance_expand (w z t:I → ℝ)(h:∑i,w i*z i*t i=0)(a:ℝ):
    ∑i,w i*(z i+a*t i)^2 =
      (∑i,w i*(z i)^2)+a^2*(∑i,w i*(t i)^2) := by
  have h₁: ∑i,w i*(z i+a*t i)^2 =
       ∑i,(w i*(z i)^2+2*a*(w i*z i*t i)+a^2*(w i*(t i)^2)) := by
    apply Finset.sum_congr rfl
    intro i hi;ring
  rw [h₁,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,h]
  ring
theorem variance_conditioned_le (w z t:I → ℝ)(h:∑i,w i*z i*t i=0)
    (hw:∀i,0   ≤   w i)(a:ℝ)(ha:0   ≤   a)(hb:a   ≤   1):
    ∑i,w i*(z i+a*t i)^2    ≤    ∑i,w i*(z i-t i)^2 := by
  have hs:0   ≤   ∑i,w i*(t i)^2:=Finset.sum_nonneg fun i _=>mul_nonneg (hw i) (sq_nonneg _)
  have ha2:a^2   ≤   1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0   ≤   1+a by linarith)]
  have hmul: a^2*(∑i,w i*(t i)^2)   ≤   1*(∑i,w i*(t i)^2):=mul_le_mul_of_nonneg_right ha2 hs
  rw [variance_expand w z t h a]
  have hneg: ∑i,w i*(z i-t i)^2 =
      ∑i,w i*(z i+(-1:ℝ)*t i)^2 := by
    apply Finset.sum_congr rfl;intro i hi;ring
  rw [hneg,variance_expand w z t h (-1)]
  nlinarith
theorem complement_prod_le_one (xs:List ℝ)(h:∀x ∈ xs,0  ≤  x ∧ x  ≤  1):
    (xs.map (fun x=>1-x)).prod  ≤  1 := by
  induction xs with
  | nil=>simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have hs:∀y ∈ xs,0  ≤  y ∧ y  ≤  1:=fun y hy=>h y (by simp [hy])
    have hp:0  ≤  (xs.map (fun x=>1-x)).prod:=by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ha
      exact sub_nonneg.mpr (hs y hy).2
    simp only [List.map_cons,List.prod_cons]
    exact le_trans (mul_le_mul_of_nonneg_right (show 1-x  ≤  1 by linarith) hp)
      (by simpa using ih hs)
theorem collision_union (xs:List ℝ)(h:∀x  ∈  xs,0   ≤   x ∧ x   ≤   1):
    1-(xs.map (fun x=>1-x)).prod   ≤   xs.sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih =>
    have hxx : 0   ≤   x ∧ x   ≤   1:=h x (by simp)
    have ht : ∀y  ∈  xs,0   ≤   y ∧ y   ≤   1:=fun y hy=>h y (by simp [hy])
    have hprod : 0   ≤   (xs.map (fun x=>1-x)).prod := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ha
      exact sub_nonneg.mpr (ht y hy).2
    have hprodle : (xs.map (fun x=>1-x)).prod   ≤   1 := complement_prod_le_one xs ht
    have hmul:x*(xs.map (fun x=>1-x)).prod   ≤   x*1:=mul_le_mul_of_nonneg_left hprodle hxx.1
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    linarith [ih ht]
theorem balanced_count_gap (N:ℝ)(hN:1<N):
    N/(2*(N-1))=1/2+1/(2*(N-1)) := by
  have h:N-1 ≠ 0:=ne_of_gt (sub_pos.mpr hN)
  field_simp [h]
  ring
end OrthogonalVariance

section Geometry
variable {E F:Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem actual_normal_for_projection (v q z:E)(h:inner ℝ v (z-q)  ≤  0):
    ‖v‖  ≤  ‖q+v-z‖ := by
  have h1:q+v-z=v-(z-q):=by abel
  rw [h1]
  have hs:=norm_sub_sq_real v (z-q)
  nlinarith [norm_nonneg v,norm_nonneg (v-(z-q)),sq_nonneg ‖z-q‖]

theorem normal_support_witness (v q z:E)(h:inner ℝ v (z-q)  ≤  0):
    inner ℝ v z  ≤  inner ℝ v q := by
  rw [inner_sub_right] at h
  linarith

theorem normal_advance_value (v q:E):
    inner ℝ v (q+v)-inner ℝ v q=‖v‖^2 := by
  rw [inner_add_right,real_inner_self_eq_norm_sq]
  ring

theorem actual_face_excludes_kernel (v n w:E)(hv:v=n+w)
    (hn:inner ℝ n v  ≤  0)(hw:inner ℝ w v=0):v=0 := by
  have hi:inner ℝ v v  ≤  0:=by
    nth_rw 1 [hv]
    rw [inner_add_left,hw,add_zero]
    exact hn
  rw [real_inner_self_eq_norm_sq] at hi
  have hz:‖v‖=0:=by nlinarith [sq_nonneg ‖v‖]
  exact norm_eq_zero.mp hz

theorem normal_homogeneous_bound (v n w:E)(a b:F)(hv:v=n+w)
    (hn:inner ℝ n v  ≤  0)(hw:inner ℝ w v=inner ℝ a b)(K:ℝ)(hK:‖a‖ ≤ K*‖v‖):
    ‖v‖^2  ≤  K*‖v‖*‖b‖ := by
  have h1:inner ℝ v v  ≤  inner ℝ a b:=by
    nth_rw 1 [hv];rw [inner_add_left,hw];linarith
  rw [real_inner_self_eq_norm_sq] at h1
  exact le_trans (le_trans h1 (real_inner_le_norm a b)) (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

theorem normal_divide_bound (v n w:E)(a b:F)(hv:v=n+w)
    (hn:inner ℝ n v  ≤  0)(hw:inner ℝ w v=inner ℝ a b)(K:ℝ)
    (hK:‖a‖ ≤ K*‖v‖)(hK0:0 ≤ K):
    ‖v‖  ≤  K*‖b‖ := by
  by_cases hz:‖v‖=0
  · rw [hz];exact mul_nonneg hK0 (norm_nonneg _)
  · have hp:0<‖v‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hh:=normal_homogeneous_bound v n w a b hv hn hw K hK
    have hr:‖v‖*‖v‖ ≤ (K*‖b‖)*‖v‖:=by
      nlinarith only [hh]
    exact (mul_le_mul_iff_of_pos_right hp).mp hr
end Geometry

section MinimalRank
variable {K V W:Type*} [DivisionRing K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup W] [Module K W]
theorem minimal_remaining_rank (N:Submodule K V)(b:V →ₗ[K] W)(h:b.ker ≤ N):
    Module.finrank K V-Module.finrank K N ≤ Module.finrank K b.range := by
  have h1:=LinearMap.finrank_range_add_finrank_ker b
  have h2:=Submodule.finrank_mono h
  omega
theorem quotient_moment_attains_rank (N:Submodule K V):
    Module.finrank K N.mkQ.range=Module.finrank K V-Module.finrank K N := by
  have h:=LinearMap.finrank_range_add_finrank_ker N.mkQ
  rw [Submodule.ker_mkQ] at h
  omega
omit [FiniteDimensional K V] in
theorem quotient_moment_exact_kernel (N:Submodule K V):N.mkQ.ker=N:=Submodule.ker_mkQ N
theorem minimal_rank_forces_same_kernel (N:Submodule K V)(b:V →ₗ[K] W)(h:b.ker ≤ N)
    (hr:Module.finrank K b.range=Module.finrank K V-Module.finrank K N):
    b.ker=N := by
  have h1:=LinearMap.finrank_range_add_finrank_ker b
  have h2:Module.finrank K N ≤ Module.finrank K V:=Submodule.finrank_le N
  have h3:Module.finrank K b.ker=Module.finrank K N:=by omega
  exact Submodule.eq_of_le_of_finrank_le h (by rw [h3])
end MinimalRank
end MomentFibre
