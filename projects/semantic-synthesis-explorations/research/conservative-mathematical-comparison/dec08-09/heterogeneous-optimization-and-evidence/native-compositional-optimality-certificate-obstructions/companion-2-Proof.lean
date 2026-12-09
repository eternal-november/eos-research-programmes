import Mathlib
open Set
open scoped BigOperators

namespace OptimalityCertificate
section CertificateCone
variable {J V : Type*} [AddCommGroup V] [Module ℝ V]

def NativeCert (u:J→V) (L:Submodule ℝ V) (g:V) : Prop :=
  ∃b∈L,∃a:J→₀ℝ,(∀j,0≤a j)∧g=b+(Finsupp.linearCombination ℝ u) a

theorem zero_certificate (u:J→V) (L:Submodule ℝ V) :
    NativeCert u L 0 := by
  refine ⟨0,L.zero_mem,0,fun _=>le_rfl,?_⟩
  simp

theorem balance_certificate (u:J→V) (L:Submodule ℝ V) (b:V) (hb:b∈L) :
    NativeCert u L b := by
  exact ⟨b,hb,0,fun _=>le_rfl,by simp⟩

theorem generator_certificate (u:J→V) (L:Submodule ℝ V) (j:J) :
    NativeCert u L (u j) := by
  classical
  refine ⟨0,L.zero_mem,Finsupp.single j 1,?_,?_⟩
  · intro z
    by_cases h:j=z <;> simp [h]
  · simp [Finsupp.linearCombination_single]

theorem certificate_add (u:J→V) (L:Submodule ℝ V) (g h:V)
    (hg:NativeCert u L g) (hh:NativeCert u L h) :
    NativeCert u L (g+h) := by
  obtain ⟨b,hb,a,ha,rfl⟩:=hg
  obtain ⟨d,hd,c,hc,rfl⟩:=hh
  refine ⟨b+d,L.add_mem hb hd,a+c,fun j=>add_nonneg (ha j) (hc j),?_⟩
  rw [map_add]
  abel

theorem certificate_smul (u:J→V) (L:Submodule ℝ V) (g:V) (t:ℝ)
    (ht:0≤t) (hg:NativeCert u L g) : NativeCert u L (t•g) := by
  obtain ⟨b,hb,a,ha,rfl⟩:=hg
  refine ⟨t•b,L.smul_mem t hb,t•a,fun j=>mul_nonneg ht (ha j),?_⟩
  rw [smul_add,map_smul]

def certCone (u:J→V) (L:Submodule ℝ V) : ConvexCone ℝ V where
  carrier:={x|NativeCert u L x}
  add_mem':=by intro x hx y hy; exact certificate_add u L x y hx hy
  smul_mem':=fun _ ht _ hg=>certificate_smul u L _ _ ht.le hg

theorem dual_nonnegative_certificate (u:J→V) (L:Submodule ℝ V) (g:V)
    (ell:V→ₗ[ℝ]ℝ) (hu:∀j,0≤ell (u j)) (hL:∀b∈L,ell b=0)
    (hg:NativeCert u L g) : 0≤ell g := by
  obtain ⟨b,hb,a,ha,rfl⟩:=hg
  rw [map_add,hL b hb,zero_add,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  exact Finset.sum_nonneg (fun i _=>by
    rw [map_smul]
    exact mul_nonneg (ha i) (hu i))

theorem separating_dual_forbids_exact_certificate
    (u:J→V) (L:Submodule ℝ V) (g:V) (ell:V→ₗ[ℝ]ℝ)
    (hu:∀j,0≤ell (u j)) (hL:∀b∈L,ell b=0) (hn:ell g<0) :
    ¬NativeCert u L g :=
  fun h=>not_lt_of_ge (dual_nonnegative_certificate u L g ell hu hL h) hn

end CertificateCone

section ActualRivals
variable {J X : Type*}

def evalAt (x:X) : (X→ℝ)→ₗ[ℝ]ℝ where
  toFun f:=f x
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem actual_gap_certificate_sound (u:J→X→ℝ) (L:Submodule ℝ (X→ℝ))
    (A:Set X) (g:X→ℝ) (hu:∀j,∀x∈A,0≤u j x)
    (hL:∀b∈L,∀x∈A,b x=0) (hg:NativeCert u L g) :
    ∀x∈A,0≤g x := by
  intro x hx
  exact dual_nonnegative_certificate u L g (evalAt x)
    (fun j=>hu j x hx) (fun b hb=>hL b hb x hx) hg

theorem certified_candidate_minimal (u:J→X→ℝ) (L:Submodule ℝ (X→ℝ))
    (A:Set X) (f:X→ℝ) (x0:X) (hx0:x0∈A)
    (hu:∀j,∀x∈A,0≤u j x) (hL:∀b∈L,∀x∈A,b x=0)
    (hg:NativeCert u L (fun x=>f x-f x0)) :
    IsLeast (f '' A) (f x0) := by
  refine ⟨⟨x0,hx0,rfl⟩,?_⟩
  rintro y ⟨x,hx,rfl⟩
  exact sub_nonneg.mp (actual_gap_certificate_sound u L A _ hu hL hg x hx)

end ActualRivals
end OptimalityCertificate
namespace OptimalityCertificate
open Set
section ClosedDual
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem closed_cone_dual_exact (C:ConvexCone ℝ V) (hC:IsClosed (C:Set V)) (hz:(0:V)∈C) (g:V) :
    g∈C ↔ ∀ell:V→L[ℝ]ℝ,(∀u∈C,0≤ell u)→0≤ell g := by
  constructor
  · intro hg ell he
    exact he g hg
  · intro h
    by_contra hn
    obtain ⟨ell,r,hgr,hall⟩:=geometric_hahn_banach_point_closed C.convex hC hn
    have hr:r<0 := by simpa using hall 0 hz
    have he:∀u∈C,0≤ell u := by
      intro u hu
      by_contra! hneg
      let t:ℝ:=(r-1)/ell u
      have ht:0<t:=div_pos_of_neg_of_neg (by linarith) hneg
      have htC:t•u∈C:=C.smul_mem ht hu
      have ht' : t*ell u=r-1 := by
        dsimp [t]
        field_simp [ne_of_lt hneg]
      have hh:=hall (t•u) htC
      rw [map_smul,smul_eq_mul,ht'] at hh
      linarith
    exact (not_lt_of_ge (h ell he)) (hgr.trans hr)

theorem closure_certificate_dual (u:J→V) (L:Submodule ℝ V) (g:V) :
    g∈closure {x|NativeCert u L x} ↔
      ∀ell:V→L[ℝ]ℝ,(∀j,0≤ell (u j))→(∀b∈L,ell b=0)→0≤ell g := by
  let C:=certCone u L
  have hC : (C:Set V)={x|NativeCert u L x}:=rfl
  have hz:(0:V)∈C.closure := ConvexCone.mem_closure.mpr (subset_closure (zero_certificate u L))
  have hclosed:IsClosed (C.closure:Set V) := by rw [ConvexCone.coe_closure]; exact isClosed_closure
  rw [←hC,←ConvexCone.coe_closure]
  constructor
  · intro hg ell hu hL
    have hs : (C:Set V)⊆ell ⁻¹' Set.Ici 0 := by
      intro x hx
      exact dual_nonnegative_certificate u L x ell.toLinearMap hu hL hx
    have hh:closure (C:Set V)⊆ell ⁻¹' Set.Ici 0:=
      closure_minimal hs (isClosed_Ici.preimage ell.continuous)
    exact hh (ConvexCone.mem_closure.mp hg)
  · intro h
    apply (closed_cone_dual_exact C.closure hclosed hz g).mpr
    intro ell hnon
    apply h ell
    · intro j
      exact hnon _ (ConvexCone.mem_closure.mpr (subset_closure (generator_certificate u L j)))
    · intro b hb
      have hp:0≤ell b:=hnon _ (ConvexCone.mem_closure.mpr (subset_closure (balance_certificate u L b hb)))
      have hn:0≤ell (-b):=hnon _ (ConvexCone.mem_closure.mpr
        (subset_closure (balance_certificate u L (-b) (L.neg_mem hb))))
      rw [map_neg] at hn
      linarith

theorem closed_certificate_dual_iff (u:J→V) (L:Submodule ℝ V) (g:V)
    (hclosed:IsClosed {x|NativeCert u L x}) :
    NativeCert u L g↔
      ∀ell:V→L[ℝ]ℝ,(∀j,0≤ell (u j))→(∀b∈L,ell b=0)→0≤ell g := by
  have h:=closure_certificate_dual u L g
  rw [hclosed.closure_eq] at h
  exact h

end ClosedDual
end OptimalityCertificate
namespace OptimalityCertificate
open Set
open scoped BigOperators
section LocalPrices
variable {I W : Type*} [Fintype I] (X:I→Type*)

def totalLocal (f:(i:I)→X i→ℝ) (x:(i:I)→X i):ℝ := ∑i,f i (x i)

theorem local_price_bound (f p:(i:I)→X i→ℝ) (m:I→ℝ) (B:ℝ)
    (x:(i:I)→X i)
    (hlo:∀i xi,m i≤f i xi+p i xi)
    (hb:totalLocal X p x≤B) :
    (∑i,m i)-B≤totalLocal X f x := by
  have hsum: (∑i,m i)≤∑i,(f i (x i)+p i (x i)) :=
    Finset.sum_le_sum (fun i _=>hlo i (x i))
  rw [Finset.sum_add_distrib] at hsum
  unfold totalLocal at hb ⊢
  linarith

theorem local_price_tight_iff (f p:(i:I)→X i→ℝ) (m:I→ℝ) (B:ℝ)
    (x:(i:I)→X i)
    (hlo:∀i xi,m i≤f i xi+p i xi)
    (hb:totalLocal X p x≤B) :
    totalLocal X f x=(∑i,m i)-B ↔
    (∀i,m i=f i (x i)+p i (x i))∧totalLocal X p x=B := by
  have hgap:∀i,0 ≤ f i (x i)+p i (x i)-m i:=fun i=>sub_nonneg.mpr (hlo i (x i))
  have hsum:0≤∑i,(f i (x i)+p i (x i)-m i):=
    Finset.sum_nonneg (fun i _=>hgap i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hsum
  unfold totalLocal at hb ⊢
  constructor
  · intro he
    have hp:(∑i,p i (x i))=B:=by linarith
    have hs:∑i,(f i (x i)+p i (x i)-m i)=0:=by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
      linarith
    have hg:∀i,f i (x i)+p i (x i)-m i=0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hgap j)).mp hs i (Finset.mem_univ i)
    exact ⟨fun i=>(sub_eq_zero.mp (hg i)).symm,hp⟩
  · rintro ⟨h,hp⟩
    have hs:(∑i,m i)=∑i,(f i (x i)+p i (x i)):=
      Finset.sum_congr rfl (fun i _=>h i)
    rw [Finset.sum_add_distrib] at hs
    linarith

theorem all_marked_global_winners_from_tightness
    (A:Set W) (rho:W→(i:I)→X i)
    (f p:(i:I)→X i→ℝ) (m:I→ℝ) (B:ℝ)
    (hlo:∀i xi,m i≤f i xi+p i xi)
    (hb:∀w∈A,totalLocal X p (rho w)≤B)
    (w0:W) (hw0:w0∈A) (ht:totalLocal X f (rho w0)=(∑i,m i)-B) :
    ∀w∈A, (∀z∈A,totalLocal X f (rho w)≤totalLocal X f (rho z)) ↔
      (∀i,m i=f i (rho w i)+p i (rho w i))∧totalLocal X p (rho w)=B := by
  intro w hw
  rw [←local_price_tight_iff X f p m B (rho w) hlo (hb w hw)]
  constructor
  · intro h
    have hl:=local_price_bound X f p m B (rho w) hlo (hb w hw)
    have hu:=h w0 hw0
    linarith
  · intro h z hz
    rw [h]
    exact local_price_bound X f p m B (rho z) hlo (hb z hz)

variable [∀i,Fintype (X i)]

def expectation (mu:(i:I)→X i→ℝ) (f:(i:I)→X i→ℝ) (i:I) :ℝ :=
  ∑x,mu i x*f i x

omit [Fintype I] in
theorem actual_local_bound_on_distribution (mu:(i:I)→X i→ℝ)
    (g:(i:I)→X i→ℝ) (m:I→ℝ)
    (hm:∀i,∀x,0 ≤ mu i x) (hunit:∀i,∑x,mu i x=1)
    (hlo:∀i x,m i≤g i x) (i:I) :
    m i≤expectation X mu g i := by
  unfold expectation
  calc m i = (∑x,mu i x)*m i := by rw [hunit,one_mul]
    _ = ∑x,mu i x*m i := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hlo i x) (hm i x))

theorem pseudo_marginal_price_bound (mu f p:(i:I)→X i→ℝ) (m:I→ℝ) (B:ℝ)
    (hm:∀i,∀x,0 ≤ mu i x) (hunit:∀i,∑x,mu i x=1)
    (hlo:∀i x,m i≤f i x+p i x)
    (hb:∑i,expectation X mu p i≤B) :
    (∑i,m i)-B≤∑i,expectation X mu f i := by
  have hsum:(∑i,m i)≤∑i,expectation X mu (fun i x=>f i x+p i x) i :=
    Finset.sum_le_sum (fun i _=>actual_local_bound_on_distribution X mu _ m hm hunit hlo i)
  have he:∀i,expectation X mu (fun i x=>f i x+p i x) i=
      expectation X mu f i+expectation X mu p i := by
    intro i
    unfold expectation
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [he,Finset.sum_add_distrib] at hsum
  linarith

end LocalPrices
end OptimalityCertificate
namespace OptimalityCertificate
open Set
open scoped BigOperators
section Triangle

def leftBit (s:Fin 3):Bool := decide (s=1)
def rightBit (s:Fin 3):Bool := decide (s=2)
noncomputable def pairCost (s:Fin 3):ℝ := -(if leftBit s then 1 else 0)/2-(if rightBit s then 1 else 0)/2

def stable3 (x:Fin 3→Bool):Prop := ∀i,¬(x i=true∧x (i+1)=true)

def localState (x:Fin 3→Bool) (i:Fin 3):Fin 3 :=
  if x i then 1 else if x (i+1) then 2 else 0

def edgeCompatible (s:Fin 3→Fin 3):Prop :=
  ∀i,rightBit (s i)=leftBit (s (i+1))

theorem localState_left (x:Fin 3→Bool) (i:Fin 3) :
    leftBit (localState x i)=x i := by
  cases h:x i <;> cases h':x (i+1) <;> simp [leftBit,localState,h,h']

theorem localState_right (x:Fin 3→Bool) (hx:stable3 x) (i:Fin 3) :
    rightBit (localState x i)=x (i+1) := by
  cases h:x i <;> cases h':x (i+1) <;> simp [rightBit,localState,h,h']
  exact (hx i ⟨h,h'⟩).elim

theorem actual_stable_yields_compatible (x:Fin 3→Bool) (hx:stable3 x) :
    edgeCompatible (localState x) :=
  fun i=>(localState_right x hx i).trans (localState_left x (i+1)).symm

theorem state_has_no_double (s:Fin 3) : ¬(leftBit s=true∧rightBit s=true) := by
  exact (by decide : ∀s:Fin 3,¬(leftBit s=true∧rightBit s=true)) s

theorem compatible_yields_stable (s:Fin 3→Fin 3) (hs:edgeCompatible s) :
    stable3 (fun i=>leftBit (s i)) := by
  intro i h
  exact state_has_no_double (s i) ⟨h.1,(hs i).trans h.2⟩

theorem actual_state_reconstruction (s:Fin 3→Fin 3) (hs:edgeCompatible s) :
    localState (fun i=>leftBit (s i))=s := by
  funext i
  change (if leftBit (s i) then 1 else if leftBit (s (i+1)) then 2 else 0)=s i
  rw [←hs i]
  generalize s i = v
  fin_cases v <;> decide

theorem stable_integer_total_bound :
    ∀x:Fin 3→Bool,stable3 x→(∑i,if x i then (1:ℕ) else 0)≤1 := by
  unfold stable3
  decide

noncomputable def stableCost (x:Fin 3→Bool):ℝ := -(∑i,if x i then (1:ℝ) else 0)

theorem actual_stable_optimum_lower (x:Fin 3→Bool) (hx:stable3 x) :
    -1≤stableCost x := by
  have h:=stable_integer_total_bound x hx
  have hr:(∑i,if x i then (1:ℝ) else 0)≤1 := by
    exact_mod_cast h
  unfold stableCost
  linarith

theorem actual_stable_optimum_attained :
    ∃x:Fin 3→Bool,stable3 x∧stableCost x= -1 := by
  refine ⟨fun i=>decide (i=0),?_,?_⟩
  · unfold stable3
    decide
  · norm_num [stableCost,Fin.sum_univ_succ]

def edgePrice (lambda:Fin 3→Bool→ℝ) (i s:Fin 3):ℝ :=
  lambda i (leftBit s)-lambda (i+1) (rightBit s)

theorem actual_pair_price_cancels (lambda:Fin 3→Bool→ℝ)
    (s:Fin 3→Fin 3) (hs:edgeCompatible s) :
    ∑i,edgePrice lambda i (s i)=0 := by
  unfold edgePrice
  have hh:∀i,rightBit (s i)=leftBit (s (i+1)):=hs
  simp_rw [hh]
  norm_num [Fin.sum_univ_succ]
  have h12:(1:Fin 3)+1=2:=by decide
  have h20:(2:Fin 3)+1=0:=by decide
  rw [h12,h20]
  ring

theorem triangle_fractional_dual_gap (lambda:Fin 3→Bool→ℝ) (m:Fin 3→ℝ)
    (h:∀i s,m i≤pairCost s+edgePrice lambda i s) :
    (∑i,m i)≤ -(3:ℝ)/2 := by
  have h01:=h 0 1
  have h02:=h 0 2
  have h11:=h 1 1
  have h12:=h 1 2
  have h21:=h 2 1
  have h22:=h 2 2
  change m 0≤ (-(1:ℝ)/2-0/2)+(lambda 0 true-lambda 1 false) at h01
  change m 0≤ (-(0:ℝ)/2-1/2)+(lambda 0 false-lambda 1 true) at h02
  change m 1≤ (-(1:ℝ)/2-0/2)+(lambda 1 true-lambda 2 false) at h11
  change m 1≤ (-(0:ℝ)/2-1/2)+(lambda 1 false-lambda 2 true) at h12
  change m 2≤ (-(1:ℝ)/2-0/2)+(lambda 2 true-lambda 0 false) at h21
  change m 2≤ (-(0:ℝ)/2-1/2)+(lambda 2 false-lambda 0 true) at h22
  norm_num [Fin.sum_univ_succ] at *
  linarith

theorem triangle_dual_bound_attained :
    ∃lambda:Fin 3→Bool→ℝ,∃m:Fin 3→ℝ,
      (∀i s,m i≤pairCost s+edgePrice lambda i s)∧(∑i,m i)= -(3:ℝ)/2 := by
  refine ⟨fun _ _=>0,fun _=> -(1:ℝ)/2,?_,?_⟩
  · intro i s
    fin_cases s
    · change -(1:ℝ)/2≤ (-(0:ℝ)/2-0/2)+(0-0)
      norm_num
    · change -(1:ℝ)/2≤ (-(1:ℝ)/2-0/2)+(0-0)
      norm_num
    · change -(1:ℝ)/2≤ (-(0:ℝ)/2-1/2)+(0-0)
      norm_num
  · norm_num [Fin.sum_univ_succ]

theorem actual_pair_cost_equals_global (x:Fin 3→Bool) (hx:stable3 x) :
    (∑i,pairCost (localState x i))=stableCost x := by
  unfold pairCost stableCost
  simp_rw [localState_left,localState_right x hx]
  simp only [Fin.sum_univ_three]
  have h12:(1:Fin 3)+1=2:=by decide
  have h20:(2:Fin 3)+1=0:=by decide
  have h01:(0:Fin 3)+1=1:=by decide
  simp only [h01,h12,h20]
  ring

end Triangle
end OptimalityCertificate
namespace OptimalityCertificate
open Set
open scoped BigOperators
section Parity
variable {I J : Type*} [Fintype I] [DecidableEq I]

def bitParity (x:I→Bool):ZMod 2 := ∑i,if x i then 1 else 0

def flipAt (x:I→Bool) (i:I):I→Bool := Function.update x i (!x i)

omit [Fintype I] in
theorem flip_outside_scope (x:I→Bool) (i:I) (S:Set I) (hi:i∉S) :
    ∀j∈S,flipAt x i j=x j := by
  intro j hj
  have hji:j≠i:=by intro h; subst j; exact hi hj
  exact Function.update_of_ne hji _ _

theorem bitParity_flip (x:I→Bool) (i:I) :
    bitParity (flipAt x i)=bitParity x+1 := by
  unfold bitParity
  have hf:(fun j=>if flipAt x i j then (1:ZMod 2) else 0)=
      Function.update (fun j=>if x j then (1:ZMod 2) else 0) i (if !x i then 1 else 0) := by
    funext j
    by_cases h:j=i
    · subst j
      simp [flipAt]
    · simp [flipAt,Function.update_of_ne h]
  rw [hf,Finset.sum_update_of_mem (Finset.mem_univ i)]
  have he:=Finset.sum_erase_add (Finset.univ:Finset I)
    (fun j=>if x j then (1:ZMod 2) else 0) (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase,←he]
  cases hx:x i
  · simp [hx,add_comm]
  · simp [hx]
    have hh:(1:ZMod 2)+1=0:=by decide
    rw [add_assoc,hh,add_zero]

theorem odd_has_even_proper_scope_lift (z:I→Bool) (hz:bitParity z=1)
    (S:Set I) (hp:∃i,i∉S) :
    ∃x:I→Bool,bitParity x=0∧∀j∈S,x j=z j := by
  obtain ⟨i,hi⟩:=hp
  refine ⟨flipAt z i,?_,flip_outside_scope z i S hi⟩
  rw [bitParity_flip,hz]
  decide

theorem proper_scope_nonneg_cannot_detect_odd
    (S:Set I) (hS:∃i,i∉S) (u:(I→Bool)→ℝ)
    (hu:∀x y:I→Bool,(∀i∈S,x i=y i)→u x=u y)
    (hn:∀x,bitParity x=0→0≤u x)
    (z:I→Bool) (hz:bitParity z=1) :
    0≤u z := by
  obtain ⟨x,hx,he⟩:=odd_has_even_proper_scope_lift z hz S hS
  rw [←hu x z he]
  exact hn x hx

theorem no_proper_scope_gap_certificate
    (S:J→Set I) (hS:∀j,∃i,i∉S j)
    (u:J→(I→Bool)→ℝ)
    (hu:∀j,∀x y:I→Bool,(∀i∈S j,x i=y i)→u j x=u j y)
    (hn:∀j x,bitParity x=0→0≤u j x)
    (L:Submodule ℝ ((I→Bool)→ℝ))
    (z:I→Bool) (hz:bitParity z=1)
    (hL:∀b∈L,b z=0) (g:(I→Bool)→ℝ) (hg:g z<0) :
    ¬NativeCert u L g := by
  apply separating_dual_forbids_exact_certificate u L g (evalAt z)
  · intro j
    exact proper_scope_nonneg_cannot_detect_odd (S j) (hS j) (u j) (hu j) (hn j) z hz
  · exact hL
  · exact hg

def hamming (x z:I→Bool):ℕ := (Finset.univ.filter (fun i=>x i≠z i)).card

omit [DecidableEq I] in
theorem opposite_parity_hamming_positive (x z:I→Bool)
    (hx:bitParity x=0) (hz:bitParity z=1) :
    1≤hamming x z := by
  have hne:x≠z := by
    intro h
    rw [h,hz] at hx
    exact one_ne_zero hx
  have h:∃i,x i≠z i:=by
    by_contra! h'
    exact hne (funext h')
  obtain ⟨i,hi⟩:=h
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩

theorem hamming_single_flip (z:I→Bool) (i:I) :
    hamming (flipAt z i) z=1 := by
  have he:Finset.univ.filter (fun j=>flipAt z i j≠z j)=({i}:Finset I) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    by_cases h:j=i
    · subst j
      cases hj:z i <;> simp [flipAt,hj]
    · simp [flipAt,h]
  rw [hamming,he,Finset.card_singleton]

theorem odd_hamming_optimum_one [Nonempty I] (z:I→Bool) (hz:bitParity z=1) :
    (∀x,bitParity x=0→1≤hamming x z)∧∃x,bitParity x=0∧hamming x z=1 := by
  refine ⟨fun x hx=>opposite_parity_hamming_positive x z hx hz,?_⟩
  obtain ⟨i⟩:=inferInstanceAs (Nonempty I)
  refine ⟨flipAt z i,?_,hamming_single_flip z i⟩
  rw [bitParity_flip,hz]
  decide

end Parity
end OptimalityCertificate
namespace OptimalityCertificate
open Set
open scoped BigOperators
section ConvexInterface
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem all_linear_bounds_exact_iff (P M:Set V)
    (hP:Convex ℝ P) (hclosed:IsClosed P) (hsub:P⊆M) :
    M=P ↔ ∀ell:V→L[ℝ]ℝ,∀r:ℝ,(∀p∈P,r≤ell p)→∀m∈M,r≤ell m := by
  constructor
  · rintro rfl ell r h
    exact h
  · intro h
    apply Set.Subset.antisymm _ hsub
    intro m hm
    by_contra hnot
    obtain ⟨ell,r,hm',hp⟩:=geometric_hahn_banach_point_closed hP hclosed hnot
    exact not_lt_of_ge (h ell r (fun p hq=>(hp p hq).le) m hm) hm'

theorem each_cheaper_pseudo_is_separated
    (D:Set V) (ell:V→L[ℝ]ℝ) (b:ℝ)
    (A:I→Set V) (S:Set I)
    (hexact:∀x∈D,(∀i∈S,x∈A i)→b≤ell x) :
    ∀x∈D,ell x<b→∃i∈S,x∉A i := by
  classical
  intro x hx hbad
  by_contra! h
  exact (not_lt_of_ge (hexact x hx h)) hbad

theorem chosen_cuts_exact_bound_iff
    (D:Set V) (ell:V→L[ℝ]ℝ) (b:ℝ)
    (A:I→Set V) (S:Set I) :
    (∀x∈D,(∀i∈S,x∈A i)→b≤ell x)↔
    (∀x∈D,ell x<b→∃i∈S,x∉A i) := by
  classical
  constructor
  · intro h x hx hbad
    by_contra! hn
    exact (not_lt_of_ge (h x hx hn)) hbad
  · intro h x hx hs
    by_contra! hbad
    obtain ⟨i,hi,hno⟩:=h x hx hbad
    exact hno (hs i hi)

end ConvexInterface

section DiracWitness
variable {I W : Type*} [Fintype W] (X:I→Type*) [∀i,DecidableEq (X i)]

theorem dirac_marginals_actual_witness (rho:(i:I)→W→X i)
    (x:(i:I)→X i) (mu:W→ℝ)
    (hmu:∀w,0 ≤ mu w) (hunit:∑w,mu w=1)
    (hdirac:∀i,∑w,(if rho i w≠x i then mu w else 0)=0) :
    ∃w:W,0 < mu w∧∀i,rho i w=x i := by
  classical
  have hex:∃w:W,0 < mu w:=by
    by_contra! hn
    have hs:(∑w,mu w)≤0 := by
      exact Finset.sum_nonpos (fun w _=>hn w)
    linarith
  obtain ⟨w,hw⟩:=hex
  refine ⟨w,hw,?_⟩
  intro i
  by_contra hneq
  have hs:∀z:W,0 ≤ (if rho i z≠x i then mu z else 0):=by
    intro z
    split <;> simp [hmu]
  have hz: (if rho i w≠x i then mu w else 0)=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun z _=>hs z)).mp (hdirac i) w (Finset.mem_univ w)
  rw [if_pos hneq] at hz
  linarith

end DiracWitness

section EqualityCut
variable {E:Type*} [AddCommGroup E] [Module ℝ E]

theorem equality_only_cannot_exclude_triangle_corner
    (B:(ℝ×ℝ)→ₗ[ℝ]E) (b:E)
    (h0:B (0,0)=b) (h1:B (1,0)=b) (h2:B (0,1)=b) :
    B (1,1)=b := by
  have hb:b=0:=h0.symm.trans (map_zero B)
  calc B (1,1)=B ((1,0)+(0,1)) := by congr 1; norm_num
    _=B (1,0)+B (0,1):=map_add B _ _
    _=b:=by rw [h1,h2,hb,add_zero]

end EqualityCut
end OptimalityCertificate
