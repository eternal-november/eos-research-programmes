import Mathlib
namespace CrossInterfaces
open scoped BigOperators
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
section Flow
variable {V K : Type*} [Fintype V] [Field K]

def delta (v : V) : V → K := fun u => if u = v then 1 else 0

def incidence (r : V → V → Prop) : Submodule K (V → K) :=
  Submodule.span K {x | ∃ u v, r u v ∧ x = delta u - delta v}

omit [Fintype V] in
theorem path_difference (r : V → V → Prop) {u v : V} (p : Relation.EqvGen r u v) :
    delta (K := K) u - delta v ∈ incidence r := by
  induction p with
  | rel x y h => exact Submodule.subset_span ⟨x,y,h,rfl⟩
  | refl x => simp
  | symm x y h ih =>
    rw [← neg_sub]
    exact (incidence (K:=K) r).neg_mem ih
  | trans x y z h₁ h₂ ih₁ ih₂ =>
    have h := (incidence r).add_mem ih₁ ih₂
    convert h using 1; abel

def compSum (r : V → V → Prop) (v : V) : (V→K) →ₗ[K] K where
  toFun d := ∑ u, if Relation.EqvGen r u v then d u else 0
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : Relation.EqvGen r u v <;> simp [h]
  map_smul' c a := by
    simp only [RingHom.id_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : Relation.EqvGen r u v <;> simp [h]

theorem compSum_delta (r : V → V → Prop) (v u : V) :
    compSum (K := K) r v (delta u) = if Relation.EqvGen r u v then 1 else 0 := by
  change (∑ x, if Relation.EqvGen r x v then (if x = u then 1 else 0) else 0) = _
  rw [Finset.sum_eq_single u]
  · simp
  · intro b _ hne
    simp [hne]
  · simp

theorem incidence_balance (r : V → V → Prop) (v : V) :
    incidence (K := K) r ≤ (compSum r v).ker := by
  apply Submodule.span_le.mpr
  rintro x ⟨u,w,h,rfl⟩
  change compSum (K:=K) r v (delta u - delta w) = 0
  rw [map_sub,compSum_delta,compSum_delta]
  have he : Relation.EqvGen r u v ↔ Relation.EqvGen r w v := by
    have p := Relation.EqvGen.rel u w h
    exact ⟨fun q => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ p) q,
      fun q => Relation.EqvGen.trans _ _ _ p q⟩
  rw [he,sub_self]

def classes (r : V → V → Prop) : Setoid V := ⟨Relation.EqvGen r, Relation.EqvGen.is_equivalence r⟩

def representative (r : V → V → Prop) (v : V) : V := (Quotient.mk (classes r) v).out

omit [Fintype V] in
theorem rep_reachable (r : V → V → Prop) (v : V) :
    Relation.EqvGen r v (representative r v) := by
  have h := Quotient.out_eq (Quotient.mk (classes r) v)
  exact Quotient.exact h.symm

omit [Fintype V] in
theorem rep_equal (r : V → V → Prop) {u v : V} (h : Relation.EqvGen r u v) :
    representative r u = representative r v := by
  unfold representative
  have he : Quotient.mk (classes r) u = Quotient.mk (classes r) v := Quotient.sound h
  rw [he]

omit [Fintype V] in
theorem reachable_of_rep_eq (r : V → V → Prop) {u v : V}
    (h : representative r u = representative r v) : Relation.EqvGen r u v :=
  Relation.EqvGen.trans _ _ _ (rep_reachable r u)
    (h ▸ Relation.EqvGen.symm _ _ (rep_reachable r v))

theorem delta_decomp (d : V → K) : (∑ v, d v • delta v) = d := by
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,delta]
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem balance_rep_term (r : V → V → Prop) (d : V → K)
    (h : ∀ v, compSum r v d = 0) :
    (∑ v, d v • delta (K:=K) (representative r v)) = 0 := by
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,delta,Pi.zero_apply]
  by_cases hx : ∃ v, representative r v = x
  · obtain ⟨v,hv⟩ := hx
    have he (u : V) : x = representative r u ↔ Relation.EqvGen r u v := by
      rw [← hv]
      exact ⟨fun q => reachable_of_rep_eq r q.symm,fun p => (rep_equal r p).symm⟩
    calc
      _ = compSum r v d := by
        change _ = ∑ u, if Relation.EqvGen r u v then d u else 0
        apply Finset.sum_congr rfl
        intro u _
        rw [he]
        split_ifs <;> simp
      _ = 0 := h v
  · apply Finset.sum_eq_zero
    intro u _
    have hu : x ≠ representative r u := fun he => hx ⟨u,he.symm⟩
    simp [hu]

theorem balance_iff_incidence (r : V → V → Prop) (d : V → K) :
    d ∈ incidence r ↔ ∀ v, compSum r v d = 0 := by
  constructor
  · intro hd v
    exact LinearMap.mem_ker.mp (incidence_balance r v hd)
  · intro h
    have hm : (∑ v, d v • (delta (K:=K) v - delta (representative r v))) ∈ incidence r := by
      apply Submodule.sum_mem
      intro v _
      exact (incidence r).smul_mem _ (path_difference r (rep_reachable r v))
    simp_rw [smul_sub] at hm
    rw [Finset.sum_sub_distrib,delta_decomp,balance_rep_term r d h,sub_zero] at hm
    exact hm

abbrev Edges (r : V → V → Prop) := {e : V×V // r e.1 e.2}

def incidenceMap (r : V → V → Prop) : (Edges r → K) →ₗ[K] (V → K) where
  toFun f := ∑ e : Edges r, f e • (delta (K:=K) e.val.1 - delta e.val.2)
  map_add' f g := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem incidenceMap_range (r : V → V → Prop) :
    (incidenceMap (K:=K) r).range = incidence r := by
  apply le_antisymm
  · rintro d ⟨f,rfl⟩
    apply Submodule.sum_mem
    intro e _
    exact (incidence (K:=K) r).smul_mem _ (Submodule.subset_span ⟨_,_,e.property,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro d ⟨u,v,h,rfl⟩
    let e : Edges r := ⟨(u,v),h⟩
    refine ⟨delta e,?_⟩
    change (∑ x : Edges r, (delta (K:=K) e x) • (delta x.val.1 - delta x.val.2)) = _
    rw [Finset.sum_eq_single e]
    · simp [delta,e]
    · intro b _ hne
      simp [delta,hne]
    · simp

theorem component_flow (r : V → V → Prop) (d : V → K) :
    (∃ f, incidenceMap r f = d) ↔ ∀ v, compSum r v d = 0 := by
  rw [← balance_iff_incidence,← incidenceMap_range]
  rfl


def allInc (q : V×V → K) : V → K :=
  ∑ e : V×V, q e • (delta (K:=K) e.1 - delta e.2)

theorem padding_eq (r : V → V → Prop) (f : Edges r → K) :
    allInc (fun e => if h : r e.1 e.2 then f ⟨e,h⟩ else 0) = incidenceMap r f := by
  unfold allInc
  let q : V×V→K := fun e => if h : r e.1 e.2 then f ⟨e,h⟩ else 0
  change (∑ e, q e • (delta (K:=K) e.1 - delta e.2)) = _
  have hs : (∑ e ∈ Finset.univ.filter (fun e : V×V => r e.1 e.2),
       q e • (delta (K:=K) e.1 - delta e.2)) =
      ∑ e, q e • (delta (K:=K) e.1 - delta e.2) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _ h
    have hn : ¬r e.1 e.2 := by simpa using h
    simp [q,hn]
  rw [← hs, Finset.sum_subtype (p := fun e : V×V => r e.1 e.2) _ (by intro x; simp)]
  change (∑ e : Edges r, q e.val • (delta (K:=K) e.val.1 - delta e.val.2)) = _
  change _ = ∑ e : Edges r, f e • (delta (K:=K) e.val.1 - delta e.val.2)
  apply Finset.sum_congr rfl
  intro e _
  simp [q,e.property]

theorem padded_flow (r : V → V → Prop) (d : V → K) :
    (∃ q : V×V→K, (∀ e, ¬r e.1 e.2 → q e=0) ∧ allInc q = d) ↔
      ∀ v, compSum r v d = 0 := by
  constructor
  · rintro ⟨q,hq,hd⟩
    have he : q = fun e => if h : r e.1 e.2 then q e else 0 := by
      funext e
      by_cases h : r e.1 e.2
      · simp [h]
      · simp [h,hq e h]
    have hm : incidenceMap r (fun e => q e.val) = d := by
      rw [← padding_eq,← he,hd]
    exact (component_flow r d).1 ⟨_,hm⟩
  · intro hd
    obtain ⟨f,hf⟩ := (component_flow r d).2 hd
    exact ⟨fun e => if h : r e.1 e.2 then f ⟨e,h⟩ else 0,
      fun e h => dif_neg h,(padding_eq r f).trans hf⟩

end Flow

section Spectral
variable {A V : Type*} [AddCommGroup A] [Finite A] [Fintype V]

abbrev Dual (A : Type*) [AddCommGroup A] := AddChar A ℂ

def coefficients (f : A→ℂ) : Dual A→ℂ := (AddChar.complexBasis A).equivFun f

def functions (a : Dual A→ℂ) : A→ℂ := (AddChar.complexBasis A).equivFun.symm a

def crossingAmplitudes (q : V×V→A→ℂ) (v : V) : A→ℂ :=
  ∑ e : V×V, (delta (K:=ℂ) e.1 v - delta e.2 v) • q e

theorem amplitudes_coefficients (q : V×V→A→ℂ) (v : V) (χ : Dual A) :
    coefficients (crossingAmplitudes q v) χ =
      allInc (fun e => coefficients (q e) χ) v := by
  unfold coefficients crossingAmplitudes allInc
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem spectral_component_transport (r : Dual A → V → V → Prop) (d : V→A→ℂ) :
    (∃ q : V×V→A→ℂ,
      (∀ χ e, ¬r χ e.1 e.2 → coefficients (q e) χ=0) ∧
      ∀ v, crossingAmplitudes q v = d v) ↔
      ∀ χ v, compSum (r χ) v (fun w => coefficients (d w) χ) = 0 := by
  constructor
  · rintro ⟨q,hq,hqd⟩ χ
    apply (padded_flow (r χ) _).1
    refine ⟨fun e => coefficients (q e) χ,hq χ,?_⟩
    funext v
    rw [← amplitudes_coefficients,hqd]
  · intro h
    have hf (χ : Dual A) := (padded_flow (r χ) (fun w => coefficients (d w) χ)).2 (h χ)
    choose f hs he using hf
    let q : V×V→A→ℂ := fun e => functions (fun χ => f χ e)
    have hc (e : V×V) : coefficients (q e) = fun χ => f χ e :=
      (AddChar.complexBasis A).equivFun.apply_symm_apply _
    refine ⟨q,?_,?_⟩
    · intro χ e hn
      rw [hc]
      exact hs χ e hn
    · intro v
      apply (AddChar.complexBasis A).equivFun.injective
      change coefficients (crossingAmplitudes q v) = coefficients (d v)
      funext χ
      rw [amplitudes_coefficients]
      simp_rw [hc]
      exact congrFun (he χ) v

end Spectral

section UniformCuts
variable {I J K : Type*} [Fintype I] [Fintype J] [Field K]

def scope {Z : Type*} (s : Finset Z) : Submodule K (Z→K) where
  carrier := {x | ∀ i ∉ s, x i=0}
  zero_mem' := by simp
  add_mem' ha hb := by intro i hi; simp [ha _ hi,hb _ hi]
  smul_mem' c x hx := by intro i hi; simp [hx _ hi]

theorem mem_scope {Z : Type*} {s : Finset Z} {x : Z→K} :
    x ∈ scope s ↔ ∀ i ∉ s, x i=0 := Iff.rfl

def crossCut (T : (I→K) ≃ₗ[K] (J→K)) (s : Finset I) (t : Finset J) : Submodule K (I→K) :=
  scope s ⊓ (scope t).comap T.toLinearMap

omit [Fintype I] [Fintype J] in
theorem mem_crossCut (T : (I→K) ≃ₗ[K] (J→K)) (s : Finset I) (t : Finset J) (x : I→K) :
    x ∈ crossCut T s t ↔ (∀ i ∉ s, x i = 0) ∧ (∀ j ∉ t, T x j = 0) := by rfl

def cutSpan (T : (I→K) ≃ₗ[K] (J→K)) (a b : ℕ) : Submodule K (I→K) :=
  sSup {U | ∃ s t, s.card ≤ a ∧ t.card ≤ b ∧ U = crossCut T s t}

omit [Fintype I] [Fintype J] in
theorem cut_in_span (T : (I→K) ≃ₗ[K] (J→K)) {a b : ℕ}
    {s : Finset I} {t : Finset J} (hs : s.card ≤ a) (ht : t.card ≤ b) :
    crossCut T s t ≤ cutSpan T a b := le_sSup ⟨s,t,hs,ht,rfl⟩

def IsUniform (T : (I→K) ≃ₗ[K] (J→K)) : Prop :=
  ∀ s t, Module.finrank K (crossCut T s t) = s.card + t.card - Fintype.card I

omit [Fintype J] in
theorem no_small_cut (T : (I→K) ≃ₗ[K] (J→K)) (h : IsUniform T)
    (s : Finset I) (t : Finset J) (hle : s.card+t.card≤Fintype.card I) :
    crossCut T s t = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [h]
  omega

omit [Fintype J] in
theorem no_small_bridge (T : (I→K) ≃ₗ[K] (J→K)) (h : IsUniform T) {a b : ℕ}
    (hab : a+b≤Fintype.card I) : cutSpan T a b=⊥ := by
  apply le_antisymm _ bot_le
  apply sSup_le
  rintro _ ⟨s,t,hs,ht,rfl⟩
  rw [no_small_cut T h s t (by omega)]

omit [Fintype J] in
theorem normalized_cut_vector (T : (I→K) ≃ₗ[K] (J→K)) (h : IsUniform T)
    (s : Finset I) (t : Finset J) (hcard : s.card+t.card=Fintype.card I)
    (i : I) (hi : i∉s) :
    ∃ q ∈ crossCut T (insert i s) t, q i=1 := by
  have hdim : Module.finrank K (crossCut T (insert i s) t) = 1 := by
    rw [h,Finset.card_insert_of_notMem hi]
    omega
  have hn : crossCut T (insert i s) t ≠ ⊥ := by
    intro he
    have hz := Submodule.finrank_eq_zero.mpr he
    omega
  obtain ⟨q,hq,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hqi : q i ≠ 0 := by
    intro he
    have hm : q∈crossCut T s t := by
      rw [mem_crossCut] at hq ⊢
      constructor
      · intro j hj
        by_cases hji : j=i
        · exact hji ▸ he
        · exact hq.1 j (by simp [hji,hj])
      · exact hq.2
    rw [no_small_cut T h s t hcard.le,Submodule.mem_bot] at hm
    exact hne hm
  refine ⟨(q i)⁻¹ • q,(crossCut T (insert i s) t).smul_mem _ hq,?_⟩
  simp [inv_mul_cancel₀ hqi]

omit [Fintype J] in
theorem fixed_new_scope (T : (I→K) ≃ₗ[K] (J→K)) (h : IsUniform T)
    {a b : ℕ} (ha : Fintype.card I - b + 1 ≤ a) (hb : b ≤ Fintype.card I)
    (t : Finset J) (ht : t.card=b) :
    (scope t).comap T.toLinearMap ≤ cutSpan T a b := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I))
    (n := Fintype.card I-b) (by simp)
  have hcard : s.card+t.card=Fintype.card I := by omega
  have hex (i : I) : ∃ q : I→K, (i∈s → q=0) ∧ (i∉s → q∈crossCut T (insert i s) t ∧ q i=1) := by
    by_cases hi : i∈s
    · exact ⟨0,fun _ => rfl,fun hh => (hh hi).elim⟩
    · obtain ⟨q,hq,hqi⟩ := normalized_cut_vector T h s t hcard i hi
      exact ⟨q,fun hh => (hi hh).elim,fun _ => ⟨hq,hqi⟩⟩
  choose q hzero hq using hex
  intro x hx
  let z : I→K := ∑ i, x i • q i
  have hqspan (i : I) : q i ∈ cutSpan T a b := by
    by_cases hi : i∈s
    · rw [hzero _ hi]; exact (cutSpan T a b).zero_mem
    · exact cut_in_span T (by rw [Finset.card_insert_of_notMem hi]; omega) ht.le (hq _ hi).1
  have hzspan : z ∈ cutSpan T a b := (cutSpan T a b).sum_mem (fun i _ =>
    (cutSpan T a b).smul_mem _ (hqspan i))
  have hqscope (i : I) : q i ∈ (scope t).comap T.toLinearMap := by
    by_cases hi : i∈s
    · rw [hzero _ hi]; exact ((scope t).comap T.toLinearMap).zero_mem
    · exact (Submodule.mem_inf.mp (hq _ hi).1).2
  have hzscope : z ∈ (scope t).comap T.toLinearMap := ((scope t).comap T.toLinearMap).sum_mem
    (fun i _ => ((scope t).comap T.toLinearMap).smul_mem _ (hqscope i))
  have hm : x-z ∈ crossCut T s t := by
    apply Submodule.mem_inf.mpr
    refine ⟨?_,((scope t).comap T.toLinearMap).sub_mem hx hzscope⟩
    intro j hj
    change x j - z j = 0
    apply sub_eq_zero.mpr
    unfold z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [(hq j hj).2,mul_one]
    · intro i _ hij
      by_cases hi : i∈s
      · rw [hzero _ hi,Pi.zero_apply,mul_zero]
      · have he := (mem_crossCut T (insert i s) t (q i)).1 (hq i hi).1
        have hmj : j∉insert i s := by simp [Ne.symm hij,hj]
        rw [he.1 j hmj,mul_zero]
    · simp
  rw [no_small_cut T h s t hcard.le,Submodule.mem_bot,sub_eq_zero] at hm
  exact hm.symm ▸ hzspan

theorem uniform_bridge_span (T : (I→K) ≃ₗ[K] (J→K)) (h : IsUniform T)
    (hIJ : Fintype.card J = Fintype.card I) {a b : ℕ}
    (hb : 1≤b) (hbn : b≤Fintype.card I) (hab : Fintype.card I+1≤a+b) :
    cutSpan T a b=⊤ := by
  apply top_unique
  intro x _
  have he (j : J) : T.symm (delta (K:=K) j) ∈ cutSpan T a b := by
    obtain ⟨t,hsub,ht⟩ := Finset.exists_superset_card_eq (s := {j})
      (by simpa using hb) (by omega : b ≤ Fintype.card J)
    apply fixed_new_scope T h (by omega) hbn t ht
    change T (T.symm (delta (K:=K) j)) ∈ scope t
    rw [T.apply_symm_apply]
    intro i hi
    have hm : i≠j := by intro he; subst i; exact hi (hsub (by simp))
    simp [delta,hm]
  have hz : (∑ j, T x j • T.symm (delta (K:=K) j)) ∈ cutSpan T a b :=
    (cutSpan T a b).sum_mem (fun j _ => (cutSpan T a b).smul_mem _ (he j))
  have hsum : ∑ j, T x j • T.symm (delta (K:=K) j) = x := by
    simp_rw [← map_smul]
    rw [← map_sum,delta_decomp,T.symm_apply_apply]
  rwa [hsum] at hz

end UniformCuts

section Agreement
variable {A : Type*} [AddCommGroup A] [Finite A]

def agree (U : AddSubgroup (Dual A)) (x y : A) : Prop :=
  ∀ χ ∈ U, χ x = χ y

def sameChars (x y : A) : AddSubgroup (Dual A) where
  carrier := {χ | χ x = χ y}
  zero_mem' := by simp [AddChar.zero_apply]
  add_mem' := by
    intro φ ψ ha hb
    change (φ+ψ) x = (φ+ψ) y
    change φ x = φ y at ha
    change ψ x = ψ y at hb
    rw [AddChar.add_apply,AddChar.add_apply,ha,hb]
  neg_mem' := by
    intro φ ha
    change (-φ) x = (-φ) y
    change φ x = φ y at ha
    rw [AddChar.neg_apply,AddChar.neg_apply,AddChar.map_neg_eq_inv,AddChar.map_neg_eq_inv,ha]

omit [Finite A] in
theorem agree_iff_le (U : AddSubgroup (Dual A)) (x y : A) :
    agree U x y ↔ U ≤ sameChars x y := by rfl

omit [Finite A] in
theorem family_agreement {Z : Type*} (U : Z→AddSubgroup (Dual A)) (x y : A) :
    (∀ z, agree (U z) x y) ↔ agree (⨆ z, U z) x y := by
  simp only [agree_iff_le,iSup_le_iff]

omit [Finite A] in
theorem agreement_weaken {U W : AddSubgroup (Dual A)} (h : U≤W) {x y : A}
    (he : agree W x y) : agree U x y := fun χ hχ => he χ (h hχ)

theorem outside_character_distinguishes (U : AddSubgroup (Dual A)) {χ : Dual A} (h : χ∉U) :
    ∃ x : A, agree U x 0 ∧ χ x ≠ χ 0 := by
  have hn : (χ : Dual A ⧸ U) ≠ 0 := fun he => h ((QuotientAddGroup.eq_zero_iff χ).1 he)
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hn
  let θ := ψ.compAddMonoidHom (QuotientAddGroup.mk' U)
  obtain ⟨x,hx⟩ := (AddChar.doubleDualEquiv (α:=A)).surjective θ
  have he (ρ : Dual A) : ρ x = θ ρ := by
    have hh := congrArg (fun c : Dual (Dual A) => c ρ) hx
    simpa [AddChar.coe_doubleDualEquiv,AddChar.doubleDualEmb_apply] using hh
  refine ⟨x,?_,?_⟩
  · intro ρ hρ
    rw [he]
    simp [θ,(QuotientAddGroup.eq_zero_iff ρ).2 hρ,AddChar.map_zero_eq_one]
  · rw [he,AddChar.map_zero_eq_one]
    exact hψ

theorem demanded_characters (S : Set (Dual A)) (U : AddSubgroup (Dual A)) :
    (∀ x y, agree U x y → ∀ χ∈S, χ x = χ y) ↔ AddSubgroup.closure S ≤ U := by
  constructor
  · intro hd
    apply (AddSubgroup.closure_le _).2
    intro χ hχ
    by_contra hm
    obtain ⟨x,hx,hn⟩ := outside_character_distinguishes U hm
    exact hn (hd x 0 hx χ hχ)
  · intro h x y he χ hχ
    exact he χ (h (AddSubgroup.subset_closure hχ))

theorem witness_synchronization (U : AddSubgroup (Dual A)) :
    (∀ x y, agree U x y → x=y) ↔ U=⊤ := by
  constructor
  · intro h
    apply top_unique
    intro χ _
    by_contra hm
    obtain ⟨x,hx,hn⟩ := outside_character_distinguishes U hm
    exact hn (congrArg (fun z => χ z) (h x 0 hx))
  · rintro rfl x y hx
    have he : AddChar.doubleDualEquiv x = AddChar.doubleDualEquiv y := by
      ext χ
      simpa [AddChar.coe_doubleDualEquiv,AddChar.doubleDualEmb_apply] using hx χ (by trivial)
    exact AddChar.doubleDualEquiv.injective he

theorem inv_expansion (a : Dual A→ℂ) (x : A) :
    functions a x = ∑ χ, a χ * χ x := by
  rw [functions,Module.Basis.equivFun_symm_apply]
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AddChar.complexBasis_apply]

theorem expansion (f : A→ℂ) (x : A) :
    f x = ∑ χ, coefficients f χ * χ x := by
  rw [← inv_expansion]
  exact congrFun ((AddChar.complexBasis A).equivFun.symm_apply_apply f).symm x

theorem coefficients_shift (f : A→ℂ) (t : A) :
    coefficients (fun x => f (x+t)) = fun χ => coefficients f χ * χ t := by
  apply ((AddChar.complexBasis A).equivFun.symm).injective
  change functions (coefficients _) = functions _
  funext x
  have he := congrFun ((AddChar.complexBasis A).equivFun.symm_apply_apply (fun x => f (x+t))) x
  change functions (coefficients (fun x => f (x+t))) x = f (x+t) at he
  rw [he,inv_expansion]
  calc
    f (x+t) = ∑ χ, coefficients f χ * χ (x+t) := expansion f _
    _ = _ := by apply Finset.sum_congr rfl; intro χ _; rw [AddChar.map_add_eq_mul]; ring

theorem score_sync (f : A→ℂ) (U : AddSubgroup (Dual A)) :
    (∀ x y, agree U x y → f x=f y) ↔
      AddSubgroup.closure {χ | coefficients f χ≠0} ≤ U := by
  constructor
  · intro hs
    apply (AddSubgroup.closure_le _).2
    intro χ hn
    by_contra hm
    obtain ⟨t,ht,hbad⟩ := outside_character_distinguishes U hm
    have he : (fun x => f (x+t))=f := by
      funext x
      apply hs
      intro ρ hr
      rw [AddChar.map_add_eq_mul,ht ρ hr,AddChar.map_zero_eq_one,mul_one]
    have hc := congrFun (coefficients_shift f t) χ
    rw [he] at hc
    apply hbad
    rw [AddChar.map_zero_eq_one]
    apply mul_left_cancel₀ hn
    simpa using hc.symm
  · intro h x y he
    calc
      f x = ∑ χ, coefficients f χ * χ x := expansion f x
      _ = ∑ χ, coefficients f χ * χ y := by
        apply Finset.sum_congr rfl
        intro χ _
        by_cases hf : coefficients f χ=0
        · simp [hf]
        · rw [he χ (h (AddSubgroup.subset_closure hf))]
      _ = f y := (expansion f y).symm

end Agreement

end
end CrossInterfaces
