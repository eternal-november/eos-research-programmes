import Mathlib
namespace TypedCompletion
open Classical
noncomputable section
attribute [local instance] Classical.propDecidable

section Facts
variable {M H T V : Type*}
variable (profile:M→Set H) (defined:M→T→Prop) (valueFact:T→V→H) (noClash:M→Prop)

def Exact (m:M) := noClash m ∧ ∀ t,defined m t→∃ v,valueFact t v∈profile m

def Realized (P:Set H) := ∃ m, Exact profile defined valueFact noClash m ∧ profile m=P

variable (free:Set H→M)
variable (given : ∀ P,P⊆profile (free P))
variable (cmp : ∀ P m,P⊆profile m→profile (free P)⊆profile m)
variable (defCmp : ∀ P m,P⊆profile m→∀ t,defined (free P) t→defined m t)
variable (ncCmp : ∀ P m,P⊆profile m→noClash m→noClash (free P))
variable (uniq : ∀ m,noClash m→∀ t a b,valueFact t a∈profile m→valueFact t b∈profile m→a=b)

include defCmp ncCmp given cmp in
theorem realized_free (P:Set H) (h:Realized profile defined valueFact noClash P) :
    Exact profile defined valueFact noClash (free P) ∧ profile (free P)=P := by
  obtain ⟨m,hm,he⟩:=h
  have hsub:P⊆profile m := he.symm ▸ Set.Subset.rfl
  constructor
  · refine ⟨ncCmp P m hsub hm.1,?_⟩
    intro t ht
    obtain ⟨v,hv⟩ := hm.2 t (defCmp P m hsub t ht)
    exact ⟨v,given P (he ▸ hv)⟩
  · exact Set.Subset.antisymm (he ▸ cmp P m hsub) (given P)

def Down (F:Set (Set H)) :=
  ∀ P∈F,∀ Q∈F,∃ R∈F,R⊆P∧R⊆Q

include given cmp defCmp ncCmp uniq in
theorem filtered_free (F:Set (Set H)) (hne:F.Nonempty) (hd:Down F)
    (hr:∀ P∈F,Realized profile defined valueFact noClash P) :
    Exact profile defined valueFact noClash (free (⋂₀ F)) ∧ profile (free (⋂₀ F))=⋂₀ F := by
  obtain ⟨P0,hP0⟩:=hne
  obtain ⟨m0,hm0,he0⟩:=hr P0 hP0
  let C:=⋂₀ F
  have hsub (P:Set H) (hP:P∈F) : C⊆P := Set.sInter_subset_of_mem hP
  have h0:C⊆profile m0 := he0.symm ▸ hsub P0 hP0
  have hnc:=ncCmp C m0 h0 hm0.1
  constructor
  · refine ⟨hnc,?_⟩
    intro t ht
    obtain ⟨a,ha⟩:=hm0.2 t (defCmp C m0 h0 t ht)
    have hcommon:valueFact t a∈C := by
      apply Set.mem_sInter.mpr
      intro Q hQ
      obtain ⟨R,hR,hRP,hRQ⟩:=hd P0 hP0 Q hQ
      obtain ⟨mR,hmR,heR⟩:=hr R hR
      have hRsub:C⊆profile mR := heR.symm ▸ hsub R hR
      obtain ⟨b,hb⟩:=hmR.2 t (defCmp C mR hRsub t ht)
      have hbR:valueFact t b∈R := heR ▸ hb
      have hb0:valueFact t b∈profile m0 := he0.symm ▸ hRP hbR
      have hab:=uniq m0 hm0.1 t a b ha hb0
      exact hab.symm ▸ hRQ hbR
    exact ⟨a,given C hcommon⟩
  · apply Set.Subset.antisymm
    · apply Set.subset_sInter
      intro P hP
      obtain ⟨m,hm,he⟩:=hr P hP
      exact he ▸ cmp C m (he.symm ▸ hsub P hP)
    · exact given C

include given cmp defCmp ncCmp uniq in
theorem filtered_realized (F:Set (Set H)) (hne:F.Nonempty) (hd:Down F)
    (hr:∀ P∈F,Realized profile defined valueFact noClash P) :
    Realized profile defined valueFact noClash (⋂₀ F) := by
  let h:=filtered_free profile defined valueFact noClash free given cmp defCmp ncCmp uniq F hne hd hr
  exact ⟨free (⋂₀ F),h⟩

include given cmp defCmp ncCmp in
theorem exact_profile_iff (P:Set H) :
    Realized profile defined valueFact noClash P ↔
      Exact profile defined valueFact noClash (free P)∧profile (free P)=P := by
  constructor
  · exact realized_free profile defined valueFact noClash free given cmp defCmp ncCmp P
  · intro h; exact ⟨free P,h⟩

end Facts

section Branch
variable {H B:Type*}
variable (trigger:B→Set H)
def Branch (P:Set H) := ∃ b,trigger b⊆P

theorem branch_monotone {P Q:Set H} (h:P⊆Q) :
    Branch trigger P→Branch trigger Q := by
  rintro ⟨b,hb⟩; exact ⟨b,hb.trans h⟩

theorem finite_lower (F:Set (Set H)) (hne:F.Nonempty) (hd:Down F)
    (Q:Finset (Set H)) (hQ:∀ P∈Q,P∈F) :
    ∃ R∈F,∀ P∈Q,R⊆P := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
      obtain ⟨R,hR⟩:=hne
      exact ⟨R,hR,by simp⟩
  | @insert P Q hp ih =>
      obtain ⟨R,hR,hr⟩:=ih (fun x hx=>hQ x (Finset.mem_insert_of_mem hx))
      obtain ⟨S,hS,hsp,hsr⟩:=hd P (hQ P (Finset.mem_insert_self _ _)) R hR
      refine ⟨S,hS,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hsp
      · exact hsr.trans (hr _ hx)

theorem finite_trigger_meet [Fintype B] (F:Set (Set H)) (hne:F.Nonempty) (hd:Down F)
    (h:∀ P∈F,Branch trigger P) :
    Branch trigger (⋂₀ F) := by
  classical
  by_contra hn
  have hm (b:B):∃ P∈F,¬trigger b⊆P := by
    by_contra hh
    apply hn
    refine ⟨b,Set.subset_sInter ?_⟩
    intro P hp
    by_contra hnot
    exact hh ⟨P,hp,hnot⟩
  choose q hq hnot using hm
  let Q:Finset (Set H):=Finset.univ.image q
  have hQ (P:Set H) (hp:P∈Q):P∈F := by
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hp
    exact hq b
  obtain ⟨R,hR,hr⟩:=finite_lower F hne hd Q hQ
  obtain ⟨b,hb⟩:=h R hR
  exact hnot b (hb.trans (hr _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)))

def Admissible (P:Set (Set H)) : Set (Set H) := {x | x∈P∧Branch trigger x}

theorem admissible_meet [Fintype B] (P:Set (Set H))
    (meet : ∀ F:Set (Set H),F.Nonempty→Down F→F⊆P→⋂₀ F∈P)
    (F:Set (Set H)) (hne:F.Nonempty) (hd:Down F) (hs:F⊆Admissible trigger P) :
    ⋂₀ F∈Admissible trigger P := by
  refine ⟨meet F hne hd (fun q hq=>(hs hq).1),?_⟩
  exact finite_trigger_meet trigger F hne hd (fun q hq=>(hs hq).2)

end Branch

section ProfileOrders
variable {H:Type*}
variable (P:Set (Set H))

def MinProfile (x:Set H) := x∈P ∧ ∀ y∈P,y⊆x→y=x
def LeastProfile (x:Set H) := x∈P ∧ ∀ y∈P,x⊆y

theorem min_in (x:Set H) (h:MinProfile P x) : x∈P := h.1

theorem least_min (x:Set H) (h:LeastProfile P x) : MinProfile P x := by
  refine ⟨h.1,?_⟩; intro y hy he; exact Set.Subset.antisymm he (h.2 y hy)

theorem min_below (meet:∀ F:Set (Set H), F.Nonempty→Down F→F⊆P→⋂₀ F∈P)
    (x:Set H) (hx:x∈P) : ∃ m, MinProfile P m ∧ m⊆x := by
  classical
  obtain ⟨m,hmx,hm⟩:=zorn_superset_nonempty P (fun F hF hch hn=> by
    have hd:Down F := by
      intro a ha b hb
      by_cases he:a=b
      · subst b; exact ⟨a,ha,Set.Subset.rfl,Set.Subset.rfl⟩
      · rcases hch ha hb he with he'|he'
        · exact ⟨a,ha,Set.Subset.rfl,he'⟩
        · exact ⟨b,hb,he',Set.Subset.rfl⟩
    exact ⟨⋂₀ F,meet F hn hd hF,fun q hq=>Set.sInter_subset_of_mem hq⟩) x hx
  refine ⟨m,⟨hm.1,?_⟩,hmx⟩
  intro y hy he
  exact Set.Subset.antisymm he (hm.2 hy he)

theorem least_iff_down (hne:P.Nonempty)
    (meet:∀ F:Set (Set H),F.Nonempty→Down F→F⊆P→⋂₀ F∈P) :
    (∃ x,LeastProfile P x) ↔ Down P := by
  constructor
  · rintro ⟨x,hx⟩ a ha b hb
    exact ⟨x,hx.1,hx.2 a ha,hx.2 b hb⟩
  · intro hd
    exact ⟨⋂₀ P,⟨meet P hne hd Set.Subset.rfl,fun x hx=>Set.sInter_subset_of_mem hx⟩⟩

theorem least_unique (x y:Set H) (hx:LeastProfile P x) (hy:LeastProfile P y) : x=y :=
  Set.Subset.antisymm (hx.2 y hy.1) (hy.2 x hx.1)

def Below (x:Set H) : Set (Set H) := {y | y∈P∧y⊆x}

theorem below_nonempty {x:Set H} (hx:x∈P) : (Below P x).Nonempty :=
  ⟨x,hx,Set.Subset.rfl⟩

theorem min_family_covers (meet:∀ F:Set (Set H), F.Nonempty→Down F→F⊆P→⋂₀ F∈P) :
    ∀ x∈P,∃ m,MinProfile P m∧m⊆x :=
  fun x hx=>min_below P meet x hx

def UniqueBelow : Prop := ∀ x∈P,∃! m,MinProfile P m∧m⊆x

theorem common_lower_from_unique (hu:UniqueBelow P) (x:Set H) (hx:x∈P) :
    Down (Below P x) := by
  intro a ha b hb
  obtain ⟨m,hm,huniq⟩:=hu x hx
  obtain ⟨ma,hma,_⟩:=hu a ha.1
  obtain ⟨mb,hmb,_⟩:=hu b hb.1
  have ea:=huniq ma ⟨hma.1,hma.2.trans ha.2⟩
  have eb:=huniq mb ⟨hmb.1,hmb.2.trans hb.2⟩
  exact ⟨m,⟨hm.1.1,hm.2⟩,ea ▸ hma.2,eb ▸ hmb.2⟩

theorem unique_below_from_lower
    (meet:∀ F:Set (Set H),F.Nonempty→Down F→F⊆P→⋂₀ F∈P)
    (h:∀ x∈P,Down (Below P x)) : UniqueBelow P := by
  intro x hx
  obtain ⟨m,hm,hms⟩:=min_below P meet x hx
  refine ⟨m,⟨hm,hms⟩,?_⟩
  intro k hk
  obtain ⟨z,hz,hzm,hzk⟩:=h x hx m ⟨hm.1,hms⟩ k ⟨hk.1.1,hk.2⟩
  exact (hk.1.2 z hz.1 hzk).symm.trans (hm.2 z hz.1 hzm)

theorem multiinitial_iff_local_down
    (meet:∀ F:Set (Set H),F.Nonempty→Down F→F⊆P→⋂₀ F∈P) :
    UniqueBelow P↔∀ x∈P,Down (Below P x) :=
  ⟨common_lower_from_unique P,unique_below_from_lower P meet⟩

theorem fork_obstruction (x a b:Set H) (hx:x∈P) (ha:MinProfile P a) (hb:MinProfile P b)
    (hax:a⊆x) (hbx:b⊆x) (hne:a≠b) : ¬UniqueBelow P := by
  intro hu
  obtain ⟨m,hm,hu'⟩:=hu x hx
  exact hne ((hu' _ ⟨ha,hax⟩).trans (hu' _ ⟨hb,hbx⟩).symm)

theorem no_local_common_lower (a b:Set H) (ha:MinProfile P a) (hb:MinProfile P b)
    (hne:a≠b) : ¬∃ z∈P,z⊆a∧z⊆b := by
  rintro ⟨z,hz,hza,hzb⟩
  exact hne ((ha.2 z hz hza).symm.trans (hb.2 z hz hzb))

theorem comparable_min_equal (a b:Set H) (ha:MinProfile P a) (hb:MinProfile P b)
    (he:a⊆b) : a=b := hb.2 a ha.1 he

theorem any_intersection_criterion :
    (∃ x,LeastProfile P x) ↔ ⋂₀ P∈P := by
  constructor
  · rintro ⟨x,hx⟩
    have he:x=⋂₀ P := Set.Subset.antisymm (Set.subset_sInter hx.2) (Set.sInter_subset_of_mem hx.1)
    exact he ▸ hx.1
  · intro hh; exact ⟨⋂₀ P,hh,fun y hy=>Set.sInter_subset_of_mem hy⟩

end ProfileOrders

section CanonicalArrows
variable {H M:Type*}
variable (P:Set (Set H)) (profile:M→Set H) (mor:M→M→Type*)
variable (free:Set H→M)
variable (hProf:∀ m,profile m∈P)
variable (hFree:∀ x∈P,profile (free x)=x)
variable (hMap:∀ x∈P,∀ m,Nonempty (mor (free x) m) ↔ x⊆profile m)
variable (hMapUnique:∀ x∈P,∀ m,Subsingleton (mor (free x) m))
variable (preserve:∀ {m n},mor m n→profile m⊆profile n)

include hProf hMap hMapUnique in
theorem canonical_min_cover
    (meet:∀ F:Set (Set H),F.Nonempty→Down F→F⊆P→⋂₀ F∈P) (m:M) :
    ∃ x,MinProfile P x∧Nonempty (mor (free x) m)∧Subsingleton (mor (free x) m) := by
  obtain ⟨x,hx,he⟩:=min_below P meet (profile m) (hProf m)
  exact ⟨x,hx,(hMap x hx.1 m).2 he,hMapUnique x hx.1 m⟩

include hProf hFree hMap in
theorem canonical_unique_iff :
    (∀ m,∃! x,MinProfile P x∧Nonempty (mor (free x) m))↔UniqueBelow P := by
  constructor
  · intro h x hx
    obtain ⟨a,ha,hu⟩:=h (free x)
    refine ⟨a,⟨ha.1,?_⟩,?_⟩
    · simpa [hFree x hx] using (hMap a ha.1.1 _).mp ha.2
    · intro b hb
      apply hu b ⟨hb.1,(hMap b hb.1.1 _).mpr (by simpa [hFree x hx] using hb.2)⟩
  · intro h m
    obtain ⟨a,ha,hu⟩:=h (profile m) (hProf m)
    refine ⟨a,⟨ha.1,(hMap a ha.1.1 _).mpr ha.2⟩,?_⟩
    intro b hb
    exact hu b ⟨hb.1,(hMap b hb.1.1 _).mp hb.2⟩

include hProf preserve hFree in
theorem any_initial_profile (m:M) (h:∀ n,Nonempty (mor m n)) : LeastProfile P (profile m) := by
  refine ⟨hProf m,?_⟩
  intro x hx
  obtain ⟨f⟩:=h (free x)
  simpa [hFree x hx] using preserve f

end CanonicalArrows

section ArbitraryMulti
variable {H M A:Type*}
variable (P:Set (Set H)) (profile:M→Set H) (mor:M→M→Type*)
variable (free:Set H→M)
variable (hProf:∀ m,profile m∈P)
variable (hFree:∀ x∈P,profile (free x)=x)
variable (hMap:∀ x∈P,∀ m,Nonempty (mor (free x) m) ↔ x⊆profile m)
variable (preserve:∀ {m n},mor m n→profile m⊆profile n)
variable (compose:∀ {m n k},mor m n→mor n k→mor m k)

include hProf hFree hMap preserve compose in
theorem any_multi_family_forces_unique
    (meet:∀ F:Set (Set H),F.Nonempty→Down F→F⊆P→⋂₀ F∈P)
    (fam:A→M) (hm:∀ m,∃! a,Nonempty (mor (fam a) m)) : UniqueBelow P := by
  intro x hx
  obtain ⟨a,ha,hax⟩:=min_below P meet x hx
  refine ⟨a,⟨ha,hax⟩,?_⟩
  intro b hb
  obtain ⟨ia,⟨fa⟩,_⟩:=hm (free a)
  obtain ⟨ib,⟨fb⟩,_⟩:=hm (free b)
  have hpa:profile (fam ia)=a := ha.2 _ (hProf _) (by simpa [hFree a ha.1] using preserve fa)
  have hpb:profile (fam ib)=b := hb.1.2 _ (hProf _) (by simpa [hFree b hb.1.1] using preserve fb)
  obtain ⟨ga⟩:Nonempty (mor (free a) (free x)) := (hMap a ha.1 _).2 (by simpa [hFree x hx] using hax)
  obtain ⟨gb⟩:Nonempty (mor (free b) (free x)) := (hMap b hb.1.1 _).2 (by simpa [hFree x hx] using hb.2)
  obtain ⟨i,_,hu⟩:=hm (free x)
  have he:ia=ib := (hu ia ⟨compose fa ga⟩).trans (hu ib ⟨compose fb gb⟩).symm
  exact hpb.symm.trans ((congrArg (fun i=>profile (fam i)) he).symm.trans hpa)

end ArbitraryMulti

section Examples
variable {B:Type*}

def SomeBranch : Set (Set B) := {s|s.Nonempty}

theorem singleton_min (b:B) : MinProfile (SomeBranch (B:=B)) {b} := by
  refine ⟨⟨b,by simp⟩,?_⟩
  intro s hs he
  obtain ⟨a,ha⟩:=hs
  have e:a=b := by simpa using he ha
  apply Set.Subset.antisymm he
  intro x hx
  have hxb:x=b := Set.mem_singleton_iff.mp hx
  simpa [e,hxb] using ha

theorem two_branch_fork (a b:B) (h:a≠b) : ¬ UniqueBelow (SomeBranch (B:=B)) := by
  have hset:{a}≠({b}:Set B) := by
    intro he
    exact h (Set.singleton_eq_singleton_iff.mp he)
  exact fork_obstruction SomeBranch ({a,b}:Set B) {a} {b}
    ⟨a,by simp⟩ (singleton_min a) (singleton_min b) (by simp) (by simp) hset

def Required (b:B) : Set (Set B) := {s|b∈s}

theorem required_least (b:B) : LeastProfile (Required b) {b} := by
  refine ⟨by simp [Required],?_⟩
  intro s hs
  exact Set.singleton_subset_iff.mpr hs

def Tail (n:ℕ) : Set ℕ := {k|n≤k}
def OpenTails : Set (Set ℕ) := {s|∃ n,Tail n⊆s}

theorem tail_strict (n:ℕ) : Tail (n+1)⊂Tail n := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨fun k hk=>Nat.le_trans (Nat.le_succ _) hk,?_⟩
  intro h
  have hn:n∈Tail n := by change n≤n; exact le_rfl
  have hh:n∈Tail (n+1) := h.symm ▸ hn
  exact (Nat.not_succ_le_self n) hh

theorem tail_intersection_empty : (⋂₀ (Set.range Tail))=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hn:=Set.mem_sInter.mp hk (Tail (k+1)) ⟨k+1,rfl⟩
  exact (Nat.not_succ_le_self k) hn

theorem tail_no_min (s:Set ℕ) (hs:s∈OpenTails) : ¬MinProfile OpenTails s := by
  intro hm
  obtain ⟨n,hn⟩:=hs
  have hnext:Tail (n+1)⊆s := (tail_strict n).1.trans hn
  have he:=hm.2 (Tail (n+1)) ⟨n+1,Set.Subset.rfl⟩ hnext
  have hbad:n∈Tail (n+1) := he.symm ▸ hn (by change n≤n; exact le_rfl)
  exact (Nat.not_succ_le_self n) hbad

end Examples

section CompactNative
variable {G:Type*} [CommGroup G]

def report (j:ℕ) (x:G×G) := x.1*x.2^j

theorem report_pow (p j:ℕ) (x:G×G) (h:x.2^p=1) : report j x ^ p=x.1^p := by
  unfold report
  rw [mul_pow,←pow_mul,Nat.mul_comm,pow_mul,h,one_pow,mul_one]

theorem recover_y (j:ℕ) (x:G×G) : report j x / x.2^j=x.1 := by
  unfold report; exact mul_div_cancel_right _ _

theorem full_report_injective (j:ℕ) (x y:G×G) (ht:x.2=y.2) (hr:report j x=report j y) : x=y := by
  apply Prod.ext
  · rw [←recover_y j x,←recover_y j y,ht,hr]
  · exact ht

theorem active_report_identity (S:Set ℕ) (hs:S.Nonempty) (x y:G×G)
    (ht:x.2=y.2) (hr:∀ j∈S,report j x=report j y) : x=y := by
  obtain ⟨j,hj⟩:=hs
  exact full_report_injective j x y ht (hr j hj)

theorem missing_report_ambiguity (p:ℕ) (z:G) (hz:z^p=1) (hne:z≠1) (y τ:G) :
    (y,τ)≠(y*z,τ) ∧ y^p=(y*z)^p := by
  constructor
  · intro he
    have hh:=congrArg Prod.fst he
    change y=y*z at hh
    exact hne (mul_left_cancel (hh.symm.trans (mul_one y).symm))
  · rw [mul_pow,hz,mul_one]

theorem exact_native_record (S:Set ℕ) (j0:ℕ) (hj:j0∈S)
    (p:ℕ) (τ q:G) (hτ:τ^p=1) (r:ℕ→G)
    (he:∀ j∈S,r j*τ^j0=r j0*τ^j)
    (hq:q=(r j0)^p) :
    ∃! x:G×G,x.2=τ ∧ x.1^p=q ∧ ∀ j∈S,report j x=r j := by
  let x:G×G:=(r j0/τ^j0,τ)
  have hx : ∀ j∈S,report j x=r j := by
    intro j hmem
    unfold report
    change (r j0/τ^j0)*τ^j=r j
    calc
      (r j0/τ^j0)*τ^j = (r j0*τ^j)/τ^j0 := by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      _ = _ := by rw [←he j hmem,mul_div_cancel_right]
  refine ⟨x,⟨rfl,?_ ,hx⟩,?_⟩
  · rw [hq,←hx j0 hj,report_pow p j0 x hτ]
  · intro y hy
    exact full_report_injective j0 y x hy.1 ((hy.2.2 j0 hj).trans (hx j0 hj).symm)

def certPair (u:ℤ×ℤ) : ℤ×ℤ := (u.1+2*u.2,u.2)
def certDecode (x:ℤ×ℤ) : ℤ×ℤ := (x.1-2*x.2,x.2)

theorem certPair_left (u:ℤ×ℤ) : certDecode (certPair u)=u := by
  apply Prod.ext <;> simp [certPair,certDecode]

theorem certPair_right (x:ℤ×ℤ) : certPair (certDecode x)=x := by
  apply Prod.ext <;> simp [certPair,certDecode]

theorem cert_claim (k l:ℤ) : (certDecode (k,l)).1+2*(certDecode (k,l)).2=k := by simp [certDecode]

theorem cert_actual_fiber (k:ℤ) : {u:ℤ×ℤ|u.1+2*u.2=k} = Set.range (fun l:ℤ=>certDecode (k,l)) := by
  ext u
  constructor
  · intro hu
    refine ⟨u.2,?_⟩
    apply Prod.ext
    · change k-2*u.2=u.1
      change u.1+2*u.2=k at hu
      omega
    · rfl
  · rintro ⟨l,rfl⟩
    exact cert_claim k l

end CompactNative

section Clauses
variable {B C:Type*}
variable (clauses:C→Set B)
def Covers (S:Set B) : Prop := ∀ c, (S∩clauses c).Nonempty
def Good : Set (Set B) := {S|Covers clauses S}
def Forced : Set B := {b | ∃ c,clauses c={b}}

theorem cover_monotone {S T:Set B} (h:S⊆T) : Covers clauses S → Covers clauses T := by
  intro hc c
  obtain ⟨b,hb,hbc⟩:=hc c
  exact ⟨b,h hb,hbc⟩

theorem all_allowed_covers : Covers clauses Set.univ ↔ ∀ c,(clauses c).Nonempty := by
  simp [Covers]

theorem forced_in_cover {S:Set B} (h:Covers clauses S) : Forced clauses⊆S := by
  intro b hb
  obtain ⟨c,hc⟩:=hb
  obtain ⟨y,hy,hyc⟩:=h c
  rw [hc] at hyc
  have he:y=b := Set.mem_singleton_iff.mp hyc
  exact he ▸ hy

theorem omit_unforced (hn:∀ c,(clauses c).Nonempty) (b:B) (hb:b∉Forced clauses) :
    Covers clauses ({x:B|x≠b}) := by
  intro c
  by_contra hh
  have hs:∀ x∈clauses c,x=b := by
    intro x hx
    by_contra hne
    exact hh ⟨x,hne,hx⟩
  apply hb
  refine ⟨c,?_⟩
  obtain ⟨a,ha⟩:=hn c
  have he:a=b := hs a ha
  apply Set.Subset.antisymm
  · intro x hx; exact Set.mem_singleton_iff.mpr (hs x hx)
  · intro x hx
    have hx':x=b := Set.mem_singleton_iff.mp hx
    exact hx'.symm ▸ (he ▸ ha)

theorem forced_intersection (hn:∀ c,(clauses c).Nonempty) : (⋂₀ (Good clauses))=Forced clauses := by
  ext b
  constructor
  · intro hb
    by_contra hn'
    have ho:=omit_unforced clauses hn b hn'
    have hh:=Set.mem_sInter.mp hb ({x:B|x≠b}) ho
    exact hh rfl
  · intro hb
    apply Set.mem_sInter.mpr
    intro S hS
    exact forced_in_cover clauses hS hb

theorem principal_clauses (hn:∀ c,(clauses c).Nonempty) :
    (∃ S,LeastProfile (Good clauses) S) ↔ Covers clauses (Forced clauses) := by
  rw [any_intersection_criterion,forced_intersection clauses hn]
  rfl

theorem union_covers {S T:Set B} (hs:Covers clauses S) :
    Covers clauses (S∪T) := cover_monotone clauses Set.subset_union_left hs

theorem multi_implies_clauses_principal (hn:∀ c,(clauses c).Nonempty)
    (hm:UniqueBelow (Good clauses)) : Covers clauses (Forced clauses) := by
  have hU:Covers clauses (Set.univ:Set B) := (all_allowed_covers clauses).2 hn
  obtain ⟨m,hm0,hmU⟩:=hm Set.univ hU
  have hleast:LeastProfile (Good clauses) m := by
    refine ⟨hm0.1.1,?_⟩
    intro S hS
    obtain ⟨q,hq,_⟩:=hm S hS
    have he:=hmU q ⟨hq.1,Set.subset_univ _⟩
    exact he ▸ hq.2
  exact (principal_clauses clauses hn).1 ⟨m,hleast⟩

end Clauses

end
end TypedCompletion
