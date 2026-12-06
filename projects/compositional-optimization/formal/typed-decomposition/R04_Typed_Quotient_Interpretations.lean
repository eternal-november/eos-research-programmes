import Mathlib
namespace TypedQuotients
open scoped BigOperators
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

section Height
variable {D : Type*} [AddCommGroup D]

def DisjointSpan (H : AddSubgroup D) : AddSubgroup D := sSup {U : AddSubgroup D | Disjoint U H}

theorem disjoint_mem (H U : AddSubgroup D) (h : Disjoint U H) {x : D} (hx : x ∈ U) :
    x ∈ DisjointSpan H := AddSubgroup.mem_sSup_of_mem h hx

theorem cyclic_span (H : AddSubgroup D) :
    DisjointSpan H = AddSubgroup.closure {x | Disjoint (AddSubgroup.zmultiples x) H} := by
  apply le_antisymm
  · apply sSup_le
    intro U hU x hx
    apply AddSubgroup.subset_closure
    exact hU.mono_left (AddSubgroup.zmultiples_le.mpr hx)
  · apply (AddSubgroup.closure_le _).2
    intro x hx
    exact disjoint_mem H _ hx (AddSubgroup.mem_zmultiples x)

def torsion (m : ℕ) : AddSubgroup D where
  carrier := {x | m • x = 0}
  zero_mem' := nsmul_zero m
  add_mem' ha hb := by change m • (_+_) = 0; rw [nsmul_add,ha,hb,add_zero]
  neg_mem' ha := by change m • (-_) = 0; rw [neg_nsmul,ha,neg_zero]

theorem mem_torsion {m : ℕ} {x : D} : x ∈ torsion m ↔ m • x = 0 := Iff.rfl

theorem cyclic_prime_iff {p n : ℕ} (hp : p.Prime) {x : D} (hx : addOrderOf x = p ^ (n+1))
    (H : AddSubgroup D) :
    Disjoint (AddSubgroup.zmultiples x) H ↔ p ^ n • x ∉ H := by
  constructor
  · intro hd hm
    have hz := AddSubgroup.disjoint_def.mp hd ((AddSubgroup.zmultiples x).nsmul_mem
      (AddSubgroup.mem_zmultiples x) (p^n)) hm
    have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [hx, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdiv
    omega
  · intro hout
    apply AddSubgroup.disjoint_def.mpr
    intro y hy hyH
    by_contra hne
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    have hkill : (p^(n+1):ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx])
    let g := (p^(n+1):ℤ).gcd k
    have hgdiv : g ∣ p^(n+1) := by
      apply Int.natCast_dvd_natCast.mp
      exact Int.gcd_dvd_left _ _
    obtain ⟨i,hi,hgi⟩ := (Nat.dvd_prime_pow hp).mp hgdiv
    have hi' : i ≤ n := by
      by_contra hh
      have he : i = n+1 := by omega
      have hdiv := Int.gcd_dvd_right (p^(n+1):ℤ) k
      change (g:ℤ) ∣ k at hdiv
      rw [hgi,he] at hdiv
      apply hne
      apply addOrderOf_dvd_iff_zsmul_eq_zero.mp
      simpa only [hx,Nat.cast_pow] using hdiv
    have hgH : (g:ℤ) • x ∈ H := by
      change (((p^(n+1):ℤ).gcd k):ℤ) • x ∈ H
      rw [Int.gcd_eq_gcd_ab,add_zsmul]
      have hkill' : (p^(n+1):ℤ) • x = 0 := by exact_mod_cast hkill
      rw [mul_comm (p^(n+1):ℤ),mul_zsmul,hkill',zsmul_zero,zero_add,mul_comm k,mul_zsmul]
      exact H.zsmul_mem hyH _
    apply hout
    have hgp : g ∣ p^n := by rw [hgi,Nat.pow_dvd_pow_iff_le_right hp.one_lt]; exact hi'
    obtain ⟨m,hm⟩ := hgp
    rw [hm,mul_nsmul]
    exact H.nsmul_mem (by exact_mod_cast hgH) m

theorem killed_by_height_lower {p n : ℕ} (hp : p.Prime) (H : AddSubgroup D) {x : D}
    (hx : p^(n+1) • x = 0) (hn : p^n • x ∉ H) :
    torsion (p^(n+1)) ≤ DisjointSpan H := by
  letI : Fact p.Prime := ⟨hp⟩
  have qualifies (v : D) (hv : p^(n+1) • v = 0) (hnv : p^n • v ∉ H) :
      v ∈ DisjointSpan H := by
    have hne : p^n • v ≠ 0 := fun h => hnv (h ▸ H.zero_mem)
    have ho := addOrderOf_eq_prime_pow hne hv
    exact disjoint_mem H _ ((cyclic_prime_iff hp ho H).2 hnv) (AddSubgroup.mem_zmultiples v)
  intro y hy
  change p^(n+1) • y = 0 at hy
  by_cases hny : p^n • y ∈ H
  · have hxy : p^n • (x+y) ∉ H := by
      rw [nsmul_add]
      intro hz
      exact hn (by simpa using H.sub_mem hz hny)
    have hm := qualifies (x+y) (by rw [nsmul_add,hx,hy,add_zero]) hxy
    simpa using (DisjointSpan H).sub_mem hm (qualifies x hx hn)
  · exact qualifies y hy hny

theorem cyclic_upper {p h : ℕ} (hp : p.Prime) (H : AddSubgroup D)
    (pprimary : ∀ x : D, ∃ k : ℕ, p^k • x = 0)
    (maximal : ∀ (n : ℕ) (x : D), p^(n+1) • x = 0 → p^n • x ∉ H → n+1 ≤ h) :
    DisjointSpan H ≤ torsion (p^h) := by
  rw [cyclic_span]
  apply (AddSubgroup.closure_le _).2
  intro x hx
  change Disjoint (AddSubgroup.zmultiples x) H at hx
  change p^h • x = 0
  obtain ⟨n,hn⟩ := pprimary x
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [hk,Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  cases k with
  | zero => omega
  | succ i =>
    have hd := (cyclic_prime_iff hp hk H).1 hx
    have heq : (p^(i+1):ℕ) • x = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk])
    exact maximal i x heq hd

theorem zero_height {p : ℕ} (hp : p.Prime) (H : AddSubgroup D)
    (pprimary : ∀ x : D, ∃ k : ℕ, p^k • x = 0)
    (maximal : ∀ (n : ℕ) (x : D), p^(n+1) • x = 0 → p^n • x ∉ H → n+1 ≤ 0) :
    DisjointSpan H = ⊥ := by
  have h := cyclic_upper hp H pprimary maximal
  have h0 : torsion (p^0) = (⊥ : AddSubgroup D) := by ext x; simp [mem_torsion]
  rw [h0] at h
  exact le_antisymm h bot_le

theorem attained_height {p h : ℕ} (hp : p.Prime) (H : AddSubgroup D)
    (pprimary : ∀ x : D, ∃ k : ℕ, p^k • x = 0)
    (maximal : ∀ (n : ℕ) (x : D), p^(n+1) • x = 0 → p^n • x ∉ H → n+1 ≤ h)
    (attained : ∃ x : D, p^h • x = 0 ∧ (h=0 ∨ p^(h-1) • x ∉ H)) :
    DisjointSpan H = torsion (p^h) := by
  apply le_antisymm (cyclic_upper hp H pprimary maximal)
  cases h with
  | zero =>
    intro x hx
    change p^0 • x = 0 at hx
    simp at hx
    rw [hx]
    exact (DisjointSpan H).zero_mem
  | succ n =>
    obtain ⟨x,hx,hxH⟩ := attained
    have hm : p^n • x ∉ H := by simpa using hxH
    exact killed_by_height_lower hp H hx hm

end Height

section Fourier
variable {A : Type*} [AddCommGroup A] [Finite A]
abbrev Dual (A : Type*) [AddCommGroup A] := AddChar A ℂ
def freq (f : A → ℂ) : Dual A → ℂ := (AddChar.complexBasis A).equivFun f

def invFreq (a : Dual A → ℂ) : A → ℂ := (AddChar.complexBasis A).equivFun.symm a

theorem freq_inv (a : Dual A → ℂ) : freq (invFreq a) = a :=
  (AddChar.complexBasis A).equivFun.apply_symm_apply a

theorem inv_freq (f : A → ℂ) : invFreq (freq f) = f :=
  (AddChar.complexBasis A).equivFun.symm_apply_apply f

theorem inv_expansion (a : Dual A → ℂ) (x : A) :
    invFreq a x = ∑ χ, a χ * χ x := by
  rw [invFreq,Module.Basis.equivFun_symm_apply]
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AddChar.complexBasis_apply]

theorem expand (f : A → ℂ) (x : A) : f x = ∑ χ, freq f χ * χ x := by
  rw [← inv_expansion,inv_freq]

theorem freq_shift (f : A → ℂ) (t : A) :
    freq (fun x => f (x+t)) = fun χ => freq f χ * χ t := by
  rw [← freq_inv (fun χ => freq f χ * χ t)]
  congr 1
  funext x
  rw [inv_expansion]
  -- evaluate original expansion at x+t
  calc
    f (x+t) = ∑ χ, freq f χ * χ (x+t) := expand f _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [AddChar.map_add_eq_mul]
      ring

def Ann (K : AddSubgroup A) : AddSubgroup (Dual A) where
  carrier := {χ | ∀ x ∈ K, χ x = 1}
  zero_mem' := by simp [AddChar.zero_apply]
  add_mem' ha hb := by
    intro x hx
    rw [AddChar.add_apply,ha x hx,hb x hx,mul_one]
  neg_mem' ha := by
    intro x hx
    rw [AddChar.neg_apply,ha _ (K.neg_mem hx)]

omit [Finite A] in
theorem mem_ann {K : AddSubgroup A} {χ : Dual A} :
    χ ∈ Ann K ↔ ∀ x ∈ K, χ x = 1 := Iff.rfl

def Local (K : AddSubgroup A) (f : A → ℂ) : Prop := ∀ t ∈ K, ∀ x, f (x+t) = f x

theorem fourier_local (K : AddSubgroup A) (f : A → ℂ) :
    Local K f ↔ ∀ χ, freq f χ ≠ 0 → χ ∈ Ann K := by
  constructor
  · intro h χ hn t ht
    have hfun : (fun x => f (x+t)) = f := funext (h t ht)
    have he := congrFun (freq_shift f t) χ
    rw [hfun] at he
    exact mul_left_cancel₀ hn (by simpa using he.symm)
  · intro h t ht x
    have hs : freq (fun x => f (x+t)) = freq f := by
      rw [freq_shift]
      funext χ
      by_cases hf : freq f χ = 0
      · simp [hf]
      · rw [h χ hf t ht,mul_one]
    exact congrFun ((AddChar.complexBasis A).equivFun.injective hs) x

theorem freq_sum {I : Type*} [Fintype I] (f : I → A → ℂ) :
    freq (∑ i, f i) = ∑ i, freq (f i) := by
  simp only [freq,map_sum]

def LocalSum {I : Type*} [Fintype I] (K : I → AddSubgroup A) (f : A → ℂ) : Prop :=
  ∃ g : I → A → ℂ, (∀ i, Local (K i) (g i)) ∧ f = ∑ i, g i

theorem exact_cost_iff {I : Type*} [Fintype I] [Nonempty I]
    (K : I → AddSubgroup A) (f : A → ℂ) :
    LocalSum K f ↔ ∀ χ, freq f χ ≠ 0 → ∃ i, χ ∈ Ann (K i) := by
  constructor
  · rintro ⟨g,hg,hs⟩ χ hn
    by_contra hc
    apply hn
    rw [hs,freq_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hz
    exact hc ⟨i,(fourier_local _ _).1 (hg i) χ hz⟩
  · intro hc
    let owner (χ : Dual A) : I := if h : freq f χ ≠ 0 then (hc χ h).choose else Classical.arbitrary I
    let a (i : I) (χ : Dual A) := if i = owner χ then freq f χ else 0
    refine ⟨fun i => invFreq (a i),?_,?_⟩
    · intro i
      apply (fourier_local _ _).2
      rw [freq_inv]
      intro χ hχ
      have hi : i = owner χ := by by_contra hn; simp [a,hn] at hχ
      subst i
      have hn : freq f χ ≠ 0 := by simpa [a] using hχ
      simpa [owner,hn] using (hc χ hn).choose_spec
    · apply (AddChar.complexBasis A).equivFun.injective
      change freq f = freq (∑ i, invFreq (a i))
      rw [freq_sum]
      simp only [freq_inv]
      funext χ
      simp [a,Finset.sum_apply]

def PreAnn (U : AddSubgroup (Dual A)) : AddSubgroup A where
  carrier := {x | ∀ χ ∈ U, χ x = 1}
  zero_mem' := by simp [AddChar.map_zero_eq_one]
  add_mem' ha hb := by
    intro χ hχ
    rw [AddChar.map_add_eq_mul,ha χ hχ,hb χ hχ,mul_one]
  neg_mem' ha := by
    intro χ hχ
    rw [AddChar.map_neg_eq_inv,ha χ hχ,inv_one]

omit [Finite A] in
theorem mem_preann {U : AddSubgroup (Dual A)} {x : A} :
    x ∈ PreAnn U ↔ ∀ χ ∈ U, χ x = 1 := Iff.rfl

omit [Finite A] in
theorem ann_galois (K : AddSubgroup A) (U : AddSubgroup (Dual A)) :
    U ≤ Ann K ↔ K ≤ PreAnn U := by
  exact ⟨fun h x hx χ hχ => h hχ x hx,fun h χ hχ x hx => h hx χ hχ⟩

omit [Finite A] in
theorem ann_anti : Antitone (Ann (A := A)) :=
  fun _ _ h _ hχ x hx => hχ x (h hx)

omit [Finite A] in
theorem preann_anti : Antitone (PreAnn (A := A)) :=
  fun _ _ h _ hx χ hχ => hx χ (h hχ)

theorem preann_ann (K : AddSubgroup A) : PreAnn (Ann K) = K := by
  apply le_antisymm
  · intro x hx
    by_contra hn
    have hq : (x : A ⧸ K) ≠ 0 := fun h => hn ((QuotientAddGroup.eq_zero_iff x).1 h)
    obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hq
    let χ := ψ.compAddMonoidHom (QuotientAddGroup.mk' K)
    have hm : χ ∈ Ann K := by
      intro y hy
      simp [χ,(QuotientAddGroup.eq_zero_iff y).2 hy]
    exact hψ (hx χ hm)
  · exact (ann_galois _ _).mp le_rfl

theorem ann_preann (U : AddSubgroup (Dual A)) : Ann (PreAnn U) = U := by
  apply le_antisymm
  · intro χ hχ
    by_contra hn
    have hq : (χ : Dual A ⧸ U) ≠ 0 := fun h => hn ((QuotientAddGroup.eq_zero_iff χ).1 h)
    obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hq
    let θ := ψ.compAddMonoidHom (QuotientAddGroup.mk' U)
    obtain ⟨x,hx⟩ := (AddChar.doubleDualEquiv (α := A)).surjective θ
    have he (ρ : Dual A) : ρ x = θ ρ := by
      have h := congrArg (fun c : Dual (Dual A) => c ρ) hx
      simpa [AddChar.coe_doubleDualEquiv,AddChar.doubleDualEmb_apply] using h
    have hm : x ∈ PreAnn U := by
      intro ρ hρ
      rw [he]
      simp [θ,(QuotientAddGroup.eq_zero_iff ρ).2 hρ]
    apply hψ
    change θ χ = 1
    rw [← he]
    exact hχ x hm
  · exact (ann_galois _ _).mpr le_rfl

theorem preann_sup (U V : AddSubgroup (Dual A)) :
    PreAnn (U ⊔ V) = PreAnn U ⊓ PreAnn V := by
  apply le_antisymm (le_inf (preann_anti le_sup_left) (preann_anti le_sup_right))
  apply (ann_galois _ _).mp
  apply sup_le
  · have h := ann_anti (show PreAnn U ⊓ PreAnn V ≤ PreAnn U from inf_le_left)
    simpa only [ann_preann] using h
  · have h := ann_anti (show PreAnn U ⊓ PreAnn V ≤ PreAnn V from inf_le_right)
    simpa only [ann_preann] using h

theorem ann_inf (K L : AddSubgroup A) : Ann (K ⊓ L) = Ann K ⊔ Ann L := by
  have h : PreAnn (Ann K ⊔ Ann L) = K ⊓ L := by rw [preann_sup,preann_ann,preann_ann]
  rw [← h,ann_preann]

theorem preann_iSup {I : Type*} (U : I → AddSubgroup (Dual A)) :
    PreAnn (⨆ i, U i) = ⨅ i, PreAnn (U i) := by
  apply le_antisymm
  · exact le_iInf (fun i => preann_anti (le_iSup U i))
  · apply (ann_galois _ _).mp
    apply iSup_le
    intro i
    rw [← ann_preann (U i)]
    exact ann_anti (iInf_le _ i)

theorem ann_iInf {I : Type*} (N : I → AddSubgroup A) :
    Ann (⨅ i, N i) = ⨆ i, Ann (N i) := by
  have h : (⨅ i, N i) = PreAnn (⨆ i, Ann (N i)) := by
    rw [preann_iSup]
    simp only [preann_ann]
  rw [h,ann_preann]

omit [Finite A] in
theorem ann_bot : Ann (⊥ : AddSubgroup A) = ⊤ := by
  ext χ
  simp [mem_ann,AddSubgroup.mem_bot,AddChar.map_zero_eq_one]

theorem preann_top : PreAnn (⊤ : AddSubgroup (Dual A)) = ⊥ := by
  rw [← ann_bot,preann_ann]

def joint {I : Type*} (N : I → AddSubgroup A) (x : A) : ∀ i, A ⧸ N i := fun _ => ↑x

omit [Finite A] in
theorem joint_injective_iff {I : Type*} (N : I → AddSubgroup A) :
    Function.Injective (joint N) ↔ (⨅ i, N i) = ⊥ := by
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro x hx
    apply AddSubgroup.mem_bot.mpr
    apply h
    funext i
    exact ((QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.mem_iInf.mp hx i)).trans (by simp [joint])
  · intro h x y he
    have hm : x-y ∈ ⨅ i, N i :=
      AddSubgroup.mem_iInf.mpr (fun i => QuotientAddGroup.eq_iff_sub_mem.mp (congrFun he i))
    rw [h,AddSubgroup.mem_bot] at hm
    exact sub_eq_zero.mp hm

theorem joint_dual_iff {I : Type*} (N : I → AddSubgroup A) :
    Function.Injective (joint N) ↔ (⨆ i, Ann (N i)) = ⊤ := by
  rw [joint_injective_iff,← ann_iInf]
  constructor
  · intro h
    rw [h,ann_bot]
  · intro h
    rw [← preann_ann (⨅ i, N i),h,preann_top]

omit [Finite A] in
theorem ann_sup (K L : AddSubgroup A) : Ann (K ⊔ L) = Ann K ⊓ Ann L := by
  apply le_antisymm (le_inf (ann_anti le_sup_left) (ann_anti le_sup_right))
  intro χ hχ x hx
  obtain ⟨a,ha,b,hb,hab⟩ := AddSubgroup.mem_sup.mp hx
  rw [← hab,AddChar.map_add_eq_mul,hχ.1 a ha,hχ.2 b hb,mul_one]

omit [Finite A] in
theorem ann_top : Ann (⊤ : AddSubgroup A) = ⊥ := by
  ext χ
  constructor
  · intro h
    apply AddSubgroup.mem_bot.mpr
    ext x
    exact h x (by trivial)
  · intro h
    rw [AddSubgroup.mem_bot.mp h]
    exact (Ann ⊤).zero_mem

theorem suppl_iff_ann (U C : AddSubgroup A) :
    U ⊔ C = ⊤ ↔ Disjoint (Ann U) (Ann C) := by
  rw [disjoint_iff_inf_le,← ann_sup]
  constructor
  · intro h
    rw [h,ann_top]
  · intro h
    have he : Ann (U ⊔ C) = ⊥ := le_antisymm h bot_le
    rw [← preann_ann (U ⊔ C),he,← ann_top,preann_ann]

theorem meet_supplements (C : AddSubgroup A) :
    sInf {U : AddSubgroup A | U ⊔ C = ⊤} = PreAnn (DisjointSpan (Ann C)) := by
  apply le_antisymm
  · have h : DisjointSpan (Ann C) ≤ Ann (sInf {U : AddSubgroup A | U ⊔ C = ⊤}) := by
      apply sSup_le
      intro P hP
      have hgood : PreAnn P ⊔ C = ⊤ := by
        apply (suppl_iff_ann _ _).2
        simpa [ann_preann] using hP
      have hm : sInf {U : AddSubgroup A | U ⊔ C = ⊤} ≤ PreAnn P := sInf_le hgood
      simpa only [ann_preann] using ann_anti hm
    simpa only [preann_ann] using preann_anti h
  · apply le_sInf
    intro U hU
    have hgood := (suppl_iff_ann U C).1 hU
    have hm : Ann U ≤ DisjointSpan (Ann C) := le_sSup hgood
    simpa only [preann_ann] using preann_anti hm

def multiples (m : ℕ) : AddSubgroup A := (⊤ : AddSubgroup A).map (nsmulAddMonoidHom m)

omit [Finite A] in
theorem ann_multiples (m : ℕ) : Ann (multiples m : AddSubgroup A) = torsion m := by
  ext χ
  constructor
  · intro h
    change m • χ = 0
    ext x
    rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,AddChar.zero_apply]
    apply h
    exact AddSubgroup.mem_map.mpr ⟨x,by trivial,rfl⟩
  · intro h y hy
    obtain ⟨x,_,rfl⟩ := AddSubgroup.mem_map.mp hy
    change m • χ = 0 at h
    change χ (m • x) = 1
    rw [AddChar.map_nsmul_eq_pow,← AddChar.nsmul_apply,h,AddChar.zero_apply]

theorem meet_supplements_height (C : AddSubgroup A) {p h : ℕ} (hp : p.Prime)
    (pprimary : ∀ χ : Dual A, ∃ k : ℕ, p^k • χ = 0)
    (maximal : ∀ (n : ℕ) (χ : Dual A), p^(n+1) • χ = 0 → p^n • χ ∉ Ann C → n+1 ≤ h)
    (attained : ∃ χ : Dual A, p^h • χ = 0 ∧ (h=0 ∨ p^(h-1) • χ ∉ Ann C)) :
    sInf {U : AddSubgroup A | U ⊔ C = ⊤} = multiples (p^h) := by
  rw [meet_supplements,attained_height hp _ pprimary maximal attained,
    ← ann_multiples,preann_ann]

end Fourier

section Tuple
variable {D I : Type*} [AddCommGroup D]

def Exactly (W : I → AddSubgroup D) (S : Set D) (U : I → AddSubgroup D) : Prop :=
  (∀ i, U i ≤ W i) ∧ (⨆ i, U i) = ⊤ ∧ ∀ x ∈ S, ∃ i, x ∈ U i

theorem exact_enlarge {W U V : I → AddSubgroup D} {S : Set D}
    (h : Exactly W S U) (huv : ∀ i, U i ≤ V i) (hvw : ∀ i, V i ≤ W i) :
    Exactly W S V := by
  refine ⟨hvw,top_unique ?_,?_⟩
  · rw [← h.2.1]
    exact iSup_mono huv
  · intro x hx
    obtain ⟨i,hi⟩ := h.2.2 x hx
    exact ⟨i,huv i hi⟩

theorem possible_iff (W : I → AddSubgroup D) (S : Set D) :
    (∃ U, Exactly W S U) ↔ Exactly W S W := by
  refine ⟨?_,fun h => ⟨W,h⟩⟩
  rintro ⟨U,h⟩
  exact exact_enlarge h h.1 (fun _ => le_rfl)

def other (W : I → AddSubgroup D) (i : I) : AddSubgroup D :=
  ⨆ j : {j : I // j ≠ i}, W j

def forced (W : I → AddSubgroup D) (S : Set D) (i : I) : AddSubgroup D :=
  AddSubgroup.closure {x | x ∈ S ∧ ∀ j, j ≠ i → x ∉ W j}

def updated (W : I → AddSubgroup D) (i : I) (V : AddSubgroup D) : I → AddSubgroup D :=
  fun j => if j = i then V else W j

theorem updated_iSup (W : I → AddSubgroup D) (i : I) (V : AddSubgroup D) :
    (⨆ j, updated W i V j) = V ⊔ other W i := by
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases h : j = i
    · simp only [updated,h,if_pos]
      exact le_sup_left
    · simp only [updated,h,if_false]
      exact (le_iSup (fun x : {j // j ≠ i} => W x) ⟨j,h⟩).trans le_sup_right
  · apply sup_le
    · have h := le_iSup (updated W i V) i
      simpa [updated] using h
    · apply iSup_le
      intro j
      have h := le_iSup (updated W i V) j.val
      simpa [updated,j.property] using h

theorem possible_coordinate (W : I → AddSubgroup D) (S : Set D)
    (i : I) (V : AddSubgroup D) :
    (∃ U, Exactly W S U ∧ U i = V) ↔
    V ≤ W i ∧ forced W S i ≤ V ∧ V ⊔ other W i = ⊤ := by
  constructor
  · rintro ⟨U,hU,he⟩
    refine ⟨he ▸ hU.1 i,(AddSubgroup.closure_le _).mpr ?_,?_⟩
    · intro x hx
      obtain ⟨j,hxj⟩ := hU.2.2 x hx.1
      have hj : j = i := by by_contra hj; exact hx.2 j hj (hU.1 j hxj)
      subst j
      exact he ▸ hxj
    · rw [← updated_iSup]
      have h : Exactly W S (updated W i V) := exact_enlarge hU (fun j => by
        by_cases hj : j=i
        · subst j
          simp [updated,he]
        · simp [updated,hj,hU.1 j]) (fun j => by
          by_cases hj : j=i
          · subst j
            simpa [updated,← he] using hU.1 i
          · simp [updated,hj])
      exact h.2.1
  · rintro ⟨hw,ha,hs⟩
    refine ⟨updated W i V,⟨?_,?_,?_⟩,by simp [updated]⟩
    · intro j
      by_cases hj : j=i
      · subst j
        simpa [updated] using hw
      · simp [updated,hj]
    · rwa [updated_iSup]
    · intro x hx
      by_cases hc : ∃ j, j≠i ∧ x ∈ W j
      · obtain ⟨j,hj,hm⟩ := hc
        exact ⟨j,by simpa [updated,hj] using hm⟩
      · have hm : x ∈ V := ha (AddSubgroup.subset_closure ⟨hx,fun j hj hxj => hc ⟨j,hj,hxj⟩⟩)
        exact ⟨i,by simpa [updated] using hm⟩

theorem supplement_restrict {V W H : AddSubgroup D} (hVW : V ≤ W) (hWH : W ⊔ H = ⊤) :
    V ⊔ H = ⊤ ↔ V ⊔ (W ⊓ H) = W := by
  constructor
  · intro h
    apply le_antisymm (sup_le hVW inf_le_left)
    intro x hx
    obtain ⟨v,hv,y,hy,hxy⟩ := AddSubgroup.mem_sup.mp (show x ∈ V ⊔ H by rw [h]; trivial)
    have hm : y = x-v := by rw [← hxy]; abel
    have hyW : y ∈ W := hm.symm ▸ W.sub_mem hx (hVW hv)
    exact AddSubgroup.mem_sup.mpr ⟨v,hv,y,⟨hyW,hy⟩,hxy⟩
  · intro h
    apply top_unique
    rw [← hWH,← h]
    exact sup_le (sup_le le_sup_left (inf_le_right.trans le_sup_right)) le_sup_right

def common (W : I → AddSubgroup D) (S : Set D) (i : I) : AddSubgroup D :=
  sInf { V | ∃ U, Exactly W S U ∧ U i = V }

theorem common_below (W : I → AddSubgroup D) (S : Set D) {U : I → AddSubgroup D}
    (h : Exactly W S U) : ∀ i, common W S i ≤ U i :=
  fun _ => sInf_le ⟨U,h,rfl⟩

theorem least_iff_common (W : I → AddSubgroup D) (S : Set D) :
    (∃ U, Exactly W S U ∧ ∀ V, Exactly W S V → ∀ i, U i ≤ V i) ↔ Exactly W S (common W S) := by
  constructor
  · rintro ⟨U,hU,hmin⟩
    have he : U = common W S := by
      funext i
      apply le_antisymm _ (common_below W S hU i)
      apply le_sInf
      rintro V ⟨R,hR,rfl⟩
      exact hmin _ hR _
    rwa [← he]
  · intro h
    exact ⟨common W S,h,fun _ hv => common_below W S hv⟩

end Tuple

section Factors
variable {A B : Type*} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B]

omit [Finite A] in
theorem char_nonzero (χ : Dual A) (x : A) : χ x ≠ 0 := by
  have he := χ.map_add_eq_mul x (-x)
  rw [add_neg_cancel,AddChar.map_zero_eq_one] at he
  intro h
  rw [h,zero_mul] at he
  exact one_ne_zero he

omit [Finite A] [Finite B] in
theorem char_same_fiber (s : B →+ A) (χ : Dual B) (hχ : χ ∈ Ann s.ker)
    {x y : B} (h : s x = s y) : χ x = χ y := by
  have hk : x-y ∈ s.ker := by simp [AddMonoidHom.mem_ker,h]
  have he := hχ _ hk
  rw [AddChar.map_sub_eq_div] at he
  exact (div_eq_one_iff_eq (char_nonzero χ y)).mp he

omit [Finite A] [Finite B] in
theorem char_factors (s : B →+ A) (hs : Function.Surjective s) (χ : Dual B) :
    χ ∈ Ann s.ker ↔ ∃ ψ : Dual A, χ = ψ.compAddMonoidHom s := by
  constructor
  · intro hc
    let pick (a : A) : B := (hs a).choose
    have hp (a : A) : s (pick a) = a := (hs a).choose_spec
    let ψ : Dual A :=
      ⟨fun a => χ (pick a), by
        have he : s (pick 0) = s 0 := by rw [hp,s.map_zero]
        change χ (pick 0) = 1
        rw [char_same_fiber s χ hc he,AddChar.map_zero_eq_one],
        fun a b => by
          have he : s (pick (a+b)) = s (pick a + pick b) := by rw [hp,s.map_add,hp,hp]
          change χ (pick (a+b)) = χ (pick a) * χ (pick b)
          rw [char_same_fiber s χ hc he,AddChar.map_add_eq_mul]⟩
    refine ⟨ψ,?_⟩
    ext x
    change χ x = χ (pick (s x))
    exact char_same_fiber s χ hc (hp _).symm
  · rintro ⟨ψ,rfl⟩ x hx
    rw [AddChar.compAddMonoidHom_apply,AddMonoidHom.mem_ker.mp hx,AddChar.map_zero_eq_one]

omit [Finite A] in
theorem compatibility_exact (R K : AddSubgroup B) (h : R ≤ K) :
    (∀ χ ∈ Ann R, χ ∈ Ann K) ↔ R = K := by
  constructor
  · intro hf
    have he : Ann R ≤ Ann K := fun _ hx => hf _ hx
    apply le_antisymm h
    simpa only [preann_ann] using preann_anti he
  · intro h
    simp [h]

omit [Finite A] in
theorem missing_relation_witness (R K : AddSubgroup B) (h : R ≤ K) (hne : R ≠ K) :
    ∃ χ ∈ Ann R, χ ∉ Ann K := by
  by_contra hn
  push_neg at hn
  exact hne ((compatibility_exact (B := B) R K h).1 hn)

end Factors

end
end TypedQuotients
