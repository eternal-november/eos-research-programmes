import Mathlib

open Set
namespace GradedFailure
universe u v w
variable {A : Type u}

structure CloseOp (A : Type u) where
  cl : Set A→Set A
  ext : ∀ S,S⊆cl S
  mono : ∀ {S T},S⊆T→cl S⊆cl T
  idem : ∀ S,cl (cl S)=cl S

def Fixed (K : CloseOp A) (S : Set A) : Prop := K.cl S=S

def MonoBad (bad : Set A→Prop) : Prop := ∀ S T,S⊆T→bad S→bad T
def InvariantBad (K : CloseOp A) (bad : Set A→Prop) : Prop :=
  ∀ S,bad (K.cl S)↔bad S
def FiniteBad (bad : Set A→Prop) : Prop :=
  ∀ S,bad S→∃ T : Finset A,(T : Set A)⊆S ∧ bad T

def SafeFix (K : CloseOp A) (bad : Set A→Prop) (S : Set A) : Prop :=
  Fixed K S ∧ ¬bad S

def DirectedFamily {I : Type*} (C : I→Set A) : Prop :=
  ∀ i j,∃ k,C i⊆C k∧C j⊆C k

theorem fixed_closure (K : CloseOp A) (S : Set A) : Fixed K (K.cl S) := K.idem S

theorem fixed_least (K : CloseOp A) (S T : Set A) (h : S⊆T) (ht : Fixed K T) :
    K.cl S⊆T := by
  have hh := K.mono h
  rwa [ht] at hh

theorem closed_join_least (K : CloseOp A) {I : Type*} (C : I→Set A)
    (T : Set A) (ht : Fixed K T) :
    K.cl (⋃ i,C i)⊆T ↔ ∀ i,C i⊆T := by
  constructor
  · intro h i
    exact (Set.subset_iUnion C i).trans ((K.ext _).trans h)
  · intro h
    apply fixed_least K _ _ _ ht
    intro a ha
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    exact h i hi

theorem finite_in_directed {I : Type*} [Nonempty I]
    (C : I→Set A) (hdir : DirectedFamily C)
    (T : Finset A) (hT : (T : Set A)⊆⋃ i,C i) : ∃ i,(T : Set A)⊆C i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Classical.choice inferInstance,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨i,hi⟩ := ih (fun p hp=>hT (Finset.mem_insert_of_mem hp))
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hT (Finset.mem_insert_self _ _))
    obtain ⟨k,hik,hjk⟩ := hdir i j
    refine ⟨k,?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hjk hj
    · exact hik (hi hp)

theorem finite_bad_directed_safe (K : CloseOp A) (bad : Set A→Prop)
    (hm : MonoBad bad) (hi : InvariantBad K bad) (hf : FiniteBad bad)
    {I : Type*} [Nonempty I] (C : I→Set A) (hdir : DirectedFamily C)
    (hC : ∀ i,SafeFix K bad (C i)) :
    SafeFix K bad (K.cl (⋃ i,C i)) := by
  refine ⟨K.idem _,?_⟩
  intro h
  obtain ⟨T,hT,hbad⟩ := hf _ ((hi _).mp h)
  obtain ⟨i,hi⟩ := finite_in_directed C hdir T hT
  exact (hC i).2 (hm _ _ hi hbad)

def FinSeeds (S : Set A) := {T : Finset A // (T : Set A)⊆S}

instance (S : Set A) : Nonempty (FinSeeds S) := ⟨⟨∅,by simp⟩⟩

theorem finite_seed_closures_directed (K : CloseOp A) (S : Set A) :
    DirectedFamily (fun T : FinSeeds S=>K.cl T.val) := by
  classical
  intro i j
  let T := i.val∪j.val
  have hT : (T : Set A)⊆S := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact i.property h
    · exact j.property h
  refine ⟨⟨T,hT⟩,K.mono ?_,K.mono ?_⟩
  · exact fun a ha=>Finset.mem_union_left _ ha
  · exact fun a ha=>Finset.mem_union_right _ ha

theorem finite_seed_closures_generate (K : CloseOp A) (S : Set A) :
    K.cl (⋃ T : FinSeeds S,K.cl T.val)=K.cl S := by
  classical
  apply Subset.antisymm
  · apply fixed_least K _ _ _ (K.idem S)
    intro a ha
    obtain ⟨T,hT⟩ := Set.mem_iUnion.mp ha
    exact K.mono T.property hT
  · apply K.mono
    intro a ha
    let T : FinSeeds S := ⟨{a},by simpa using ha⟩
    exact Set.mem_iUnion.mpr ⟨T,K.ext _ (by simp [T])⟩

theorem directed_safe_finite_bad (K : CloseOp A) (bad : Set A→Prop)
    (hi : InvariantBad K bad)
    (hD : ∀ C : FinSeeds (Set.univ : Set A)→Set A, DirectedFamily C →
      (∀ i,SafeFix K bad (C i))→SafeFix K bad (K.cl (⋃ i,C i))) :
    FiniteBad bad := by
  classical
  intro S hb
  by_contra hno
  -- use all finite seeds intersected with S; indices remain fixed
  let C : FinSeeds (Set.univ : Set A)→Set A :=
    fun T=>K.cl (T.val.filter fun a=>a∈S)
  have hdir : DirectedFamily C := by
    intro i j
    let T := i.val∪j.val
    refine ⟨⟨T,by simp⟩,K.mono ?_,K.mono ?_⟩
    · intro a ha
      obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha,hs⟩
    · intro a ha
      obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ha,hs⟩
  have hC : ∀ i,SafeFix K bad (C i) := by
    intro i
    refine ⟨K.idem _,?_⟩
    intro h
    exact hno ⟨i.val.filter fun a=>a∈S,
      fun a ha=>(Finset.mem_filter.mp ha).2,(hi _).mp h⟩
  have hbad : ¬ bad (K.cl (⋃ i,C i)) := (hD C hdir hC).2
  have he : K.cl (⋃ i,C i)=K.cl S := by
    apply Subset.antisymm
    · apply fixed_least K _ _ _ (K.idem S)
      intro a ha
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      exact K.mono (fun x hx=>(Finset.mem_filter.mp hx).2 : ((i.val.filter fun a=>a∈S : Finset A) : Set A)⊆S) hi
    · apply K.mono
      intro a ha
      let i : FinSeeds (Set.univ : Set A) := ⟨{a},by simp⟩
      exact Set.mem_iUnion.mpr ⟨i,K.ext _ (by simp [i,ha])⟩
  rw [he] at hbad
  exact hbad ((hi S).mpr hb)

theorem finite_bad_iff_directed_closed (K : CloseOp A) (bad : Set A→Prop)
    (hm : MonoBad bad) (hi : InvariantBad K bad) :
    FiniteBad bad ↔
      ∀ C : FinSeeds (Set.univ : Set A)→Set A,DirectedFamily C →
        (∀ i,SafeFix K bad (C i))→SafeFix K bad (K.cl (⋃ i,C i)) :=
  ⟨fun h C hD hC=>finite_bad_directed_safe K bad hm hi h C hD hC,
    directed_safe_finite_bad K bad hi⟩

def Conflict (bad : Set A→Prop) (T : Finset A) : Prop :=
  bad T ∧ ∀ V : Finset A,V⊂T→¬bad V

theorem conflict_minimal_inside (bad : Set A→Prop) (T : Finset A) (h : bad T) :
    ∃ V : Finset A,V⊆T ∧ Conflict bad V := by
  classical
  let C := T.powerset.filter fun (V : Finset A)=>bad (V : Set A)
  have hn : C.Nonempty := ⟨T,by simp [C,h]⟩
  obtain ⟨V,hV,hmin⟩ := Finset.exists_min_image C (fun (V : Finset A)=>V.card) hn
  have hv := Finset.mem_filter.mp hV
  refine ⟨V,Finset.mem_powerset.mp hv.1,hv.2,?_⟩
  intro U hU hu
  have hmem : U∈C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hU.1.trans (Finset.mem_powerset.mp hv.1)),hu⟩
  exact (not_lt_of_ge (hmin U hmem)) (Finset.card_lt_card hU)

theorem conflict_antichain (bad : Set A→Prop) (T U : Finset A)
    (hT : Conflict bad T) (hU : Conflict bad U) (h : T⊆U) : T=U := by
  by_contra hn
  exact hU.2 T (lt_of_le_of_ne h hn) hT.1

theorem bad_iff_contains_conflict (bad : Set A→Prop) (hm : MonoBad bad)
    (hf : FiniteBad bad) (S : Set A) :
    bad S ↔ ∃ T : Finset A,Conflict bad T ∧ (T : Set A)⊆S := by
  constructor
  · intro h
    obtain ⟨T,hT,hb⟩ := hf S h
    obtain ⟨V,hVT,hV⟩ := conflict_minimal_inside bad T hb
    exact ⟨V,hV,fun a ha=>hT (hVT ha)⟩
  · rintro ⟨T,hT,hsub⟩
    exact hm _ _ hsub hT.1

def Hits (bad : Set A→Prop) (K : Set A) : Prop :=
  ∀ F : Finset A,Conflict bad F→∃ a∈F,a∈K

theorem safe_iff_complement_hits (bad : Set A→Prop) (hm : MonoBad bad)
    (hf : FiniteBad bad) (S : Set A) :
    ¬ bad S ↔ Hits bad Sᶜ := by
  classical
  constructor
  · intro hn F hF
    by_contra! he
    exact hn (hm _ _ (fun a ha=>by simpa using he a ha) hF.1)
  · intro h hb
    obtain ⟨F,hF,hsub⟩ := (bad_iff_contains_conflict bad hm hf S).mp hb
    obtain ⟨a,ha,hn⟩ := h F hF
    exact hn (hsub ha)

def MaxRaw (bad : Set A→Prop) (S : Set A) : Prop :=
  ¬bad S ∧ ∀ T,S⊆T→¬bad T→T=S
def MaxFixed (K : CloseOp A) (bad : Set A→Prop) (S : Set A) : Prop :=
  SafeFix K bad S∧∀ T,S⊆T→SafeFix K bad T→T=S

theorem max_raw_is_fixed (K : CloseOp A) (bad : Set A→Prop)
    (hi : InvariantBad K bad) (S : Set A) (h : MaxRaw bad S) : Fixed K S :=
  h.2 _ (K.ext _) (fun hb=>h.1 ((hi _).mp hb))

theorem max_fixed_iff_max_raw (K : CloseOp A) (bad : Set A→Prop)
    (hi : InvariantBad K bad) (S : Set A) :
    MaxFixed K bad S ↔ MaxRaw bad S := by
  constructor
  · rintro ⟨hS,hmax⟩
    refine ⟨hS.2,?_⟩
    intro T hST hT
    have he : K.cl T=S :=
      hmax _ (hST.trans (K.ext _)) ⟨K.idem _,fun h=>hT ((hi _).mp h)⟩
    have hTS := K.ext T
    rw [he] at hTS
    exact Subset.antisymm hTS hST
  · intro h
    exact ⟨⟨max_raw_is_fixed K bad hi S h,h.1⟩,
      fun T hST hT=>h.2 T hST hT.2⟩

def MinHits (bad : Set A→Prop) (K : Set A) : Prop :=
  Hits bad K ∧ ∀ J,J⊆K→Hits bad J→J=K

theorem maximal_complement_minimal_hits (bad : Set A→Prop) (hm : MonoBad bad)
    (hf : FiniteBad bad) (S : Set A) :
    MaxRaw bad S ↔ MinHits bad Sᶜ := by
  constructor
  · rintro ⟨hS,hmax⟩
    refine ⟨(safe_iff_complement_hits bad hm hf S).mp hS,?_⟩
    intro J hJ hHit
    have hn : ¬bad Jᶜ := (safe_iff_complement_hits bad hm hf Jᶜ).mpr (by simpa using hHit)
    have hSS : S⊆Jᶜ := by
      have hh := Set.compl_subset_compl.mpr hJ
      simpa using hh
    have he := hmax _ hSS hn
    have hc := congrArg (fun V : Set A=>Vᶜ) he
    simpa using hc
  · rintro ⟨hS,hmin⟩
    refine ⟨(safe_iff_complement_hits bad hm hf S).mpr hS,?_⟩
    intro T hST hn
    have he := hmin Tᶜ (Set.compl_subset_compl.mpr hST) ((safe_iff_complement_hits bad hm hf T).mp hn)
    have hc := congrArg (fun V : Set A=>Vᶜ) he
    simpa using hc

def IndividuallyGood (bad : Set A→Prop) : Set A :=
  {a | ¬ bad ({a} : Set A)}
def GreatestRaw (bad : Set A→Prop) (S : Set A) : Prop :=
  ¬ bad S ∧ ∀ T,¬bad T→T⊆S

theorem all_safe_subset_singletons (bad : Set A→Prop) (hm : MonoBad bad)
    (S : Set A) (h : ¬bad S) : S⊆IndividuallyGood bad := by
  intro a ha hbad
  exact h (hm _ _ (by simpa using ha) hbad)

theorem greatest_raw_eq_individual (bad : Set A→Prop) (hm : MonoBad bad)
    (S : Set A) (h : GreatestRaw bad S) : S=IndividuallyGood bad := by
  apply Subset.antisymm (all_safe_subset_singletons bad hm S h.1)
  intro a ha
  exact h.2 {a} ha (by simp)

theorem greatest_raw_iff_individual_safe (bad : Set A→Prop) (hm : MonoBad bad) :
    (∃ S,GreatestRaw bad S) ↔ ¬bad (IndividuallyGood bad) := by
  constructor
  · rintro ⟨S,hS⟩
    rw [←greatest_raw_eq_individual bad hm S hS]
    exact hS.1
  · intro h
    exact ⟨_,h,fun T hT=>all_safe_subset_singletons bad hm T hT⟩

theorem greatest_raw_fixed (K : CloseOp A) (bad : Set A→Prop)
    (hi : InvariantBad K bad) (S : Set A) (h : GreatestRaw bad S) : Fixed K S :=
  Subset.antisymm (h.2 _ (fun hb=>h.1 ((hi _).mp hb))) (K.ext _)

theorem greatest_iff_only_singleton_conflicts (bad : Set A→Prop) (hm : MonoBad bad)
    (hf : FiniteBad bad) (hEmpty : ¬bad ∅) :
    (∃ S,GreatestRaw bad S) ↔ ∀ T : Finset A,Conflict bad T→T.card=1 := by
  classical
  rw [greatest_raw_iff_individual_safe bad hm]
  constructor
  · intro h T hT
    by_contra hn
    have htne : T.card≠0 := by
      intro hz
      have ht := Finset.card_eq_zero.mp hz
      exact hEmpty (by simpa [ht] using hT.1)
    have hcard : 1<T.card := by omega
    have hsub : (T : Set A)⊆IndividuallyGood bad := by
      intro a ha
      change ¬bad ({a}:Set A)
      intro hbad
      have hle : ({a}:Finset A)⊆T := Finset.singleton_subset_iff.mpr ha
      have hstrict : ({a}:Finset A)⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨hle,by
        intro he
        have he' := congrArg (fun V : Finset A=>V.card) he
        simp at he'
        omega⟩
      exact hT.2 {a} hstrict (by simpa using hbad)
    exact h (hm _ _ hsub hT.1)
  · intro h hbad
    obtain ⟨T,hT,hsub⟩ := (bad_iff_contains_conflict bad hm hf _).mp hbad
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (h T hT)
    subst T
    have hgood : a∈IndividuallyGood bad := hsub (by simp)
    exact hgood (by simpa using hT.1)


section GradeAssembly
variable {I : Type v}

def AllFail (B : I→Set A→Prop) (S : Set A) : Prop := ∀ i,B i S
def AnyFail (B : I→Set A→Prop) (S : Set A) : Prop := ∃ i,B i S

def RankBound (bad : Set A→Prop) (k : ℕ) : Prop :=
  ∀ S,bad S→∃ T : Finset A,(T : Set A)⊆S∧T.card≤k∧bad T

theorem any_fail_mono (B : I→Set A→Prop) (hm : ∀ i,MonoBad (B i)) :
    MonoBad (AnyFail B) := by
  rintro S T h ⟨i,hi⟩
  exact ⟨i,hm i S T h hi⟩

theorem all_fail_mono (B : I→Set A→Prop) (hm : ∀ i,MonoBad (B i)) :
    MonoBad (AllFail B) :=
  fun S T h hb i=>hm i S T h (hb i)

theorem any_fail_invariant (K : CloseOp A) (B : I→Set A→Prop)
    (hi : ∀ i,InvariantBad K (B i)) : InvariantBad K (AnyFail B) := by
  intro S
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,(hi i S).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,(hi i S).mpr h⟩

theorem all_fail_invariant (K : CloseOp A) (B : I→Set A→Prop)
    (hi : ∀ i,InvariantBad K (B i)) : InvariantBad K (AllFail B) := by
  intro S
  constructor
  · intro h i; exact (hi i S).mp (h i)
  · intro h i; exact (hi i S).mpr (h i)

theorem any_fail_finite (B : I→Set A→Prop) (hf : ∀ i,FiniteBad (B i)) :
    FiniteBad (AnyFail B) := by
  rintro S ⟨i,hi⟩
  obtain ⟨T,hT,hb⟩ := hf i S hi
  exact ⟨T,hT,i,hb⟩

theorem any_fail_rank (B : I→Set A→Prop) (k : ℕ) (hf : ∀ i,RankBound (B i) k) :
    RankBound (AnyFail B) k := by
  rintro S ⟨i,hi⟩
  obtain ⟨T,hT,hk,hb⟩ := hf i S hi
  exact ⟨T,hT,hk,i,hb⟩

theorem all_fail_finite [Fintype I] (B : I→Set A→Prop) (hm : ∀ i,MonoBad (B i))
    (hf : ∀ i,FiniteBad (B i)) : FiniteBad (AllFail B) := by
  classical
  intro S h
  have H : ∀ i,∃ T : Finset A,(T : Set A)⊆S∧B i T := fun i=>hf i S (h i)
  choose T hT hb using H
  let G := Finset.univ.biUnion T
  refine ⟨G,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,hai⟩ := Finset.mem_biUnion.mp ha
    exact hT i hai
  · intro i
    exact hm i _ _ (fun a ha=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩) (hb i)

theorem all_fail_rank [Fintype I] (B : I→Set A→Prop) (hm : ∀ i,MonoBad (B i))
    (k : I→ℕ) (hf : ∀ i,RankBound (B i) (k i)) :
    RankBound (AllFail B) (∑ i,k i) := by
  classical
  intro S h
  have H : ∀ i,∃ T : Finset A,(T : Set A)⊆S∧T.card≤k i∧B i T :=
    fun i=>hf i S (h i)
  choose T hT hK hb using H
  let G := Finset.univ.biUnion T
  refine ⟨G,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,hai⟩ := Finset.mem_biUnion.mp ha
    exact hT i hai
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _=>hK i))
  · intro i
    exact hm i _ _ (fun a ha=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩) (hb i)

theorem any_conflict_is_some_grade (B : I→Set A→Prop) (T : Finset A)
    (h : Conflict (AnyFail B) T) : ∃ i,Conflict (B i) T := by
  obtain ⟨i,hi⟩ := h.1
  exact ⟨i,hi,fun V hV hv=>h.2 V hV ⟨i,hv⟩⟩

theorem grade_conflict_contains_joint_min (B : I→Set A→Prop)
    (i : I) (T : Finset A) (h : Conflict (B i) T) :
    ∃ V : Finset A,V⊆T∧Conflict (AnyFail B) V :=
  conflict_minimal_inside (AnyFail B) T ⟨i,h.1⟩

theorem all_conflict_unions [Fintype I] [DecidableEq A] (B : I→Set A→Prop) (hm : ∀ i,MonoBad (B i))
    (T : Finset A) (h : Conflict (AllFail B) T) :
    ∃ F : I→Finset A,(∀ i,Conflict (B i) (F i)) ∧
      T=Finset.univ.biUnion F := by
  classical
  have H : ∀ i,∃ V : Finset A,V⊆T∧Conflict (B i) V :=
    fun i=>conflict_minimal_inside (B i) T (h.1 i)
  choose F hF hC using H
  let G := Finset.univ.biUnion F
  have hGT : G⊆T := by
    intro a ha
    obtain ⟨i,_,hai⟩ := Finset.mem_biUnion.mp ha
    exact hF i hai
  have hbad : AllFail B G := by
    intro i
    exact hm i _ _ (fun a ha=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩) (hC i).1
  have he : G=T := by
    by_contra hn
    exact h.2 G (Finset.ssubset_iff_subset_ne.mpr ⟨hGT,hn⟩) hbad
  exact ⟨F,hC,he.symm⟩

theorem all_conflict_union_is_bad [Fintype I] [DecidableEq A] (B : I→Set A→Prop) (hm : ∀ i,MonoBad (B i))
    (F : I→Finset A) (hF : ∀ i,Conflict (B i) (F i)) :
    AllFail B (Finset.univ.biUnion F) := by
  classical
  intro i
  exact hm i _ _ (fun a ha=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩) (hF i).1

theorem all_conflict_iff_minimal_union [Fintype I] (B : I→Set A→Prop) (hm : ∀ i,MonoBad (B i))
    [DecidableEq A] (T : Finset A) :
    Conflict (AllFail B) T ↔
      (∃ F : I→Finset A,(∀ i,Conflict (B i) (F i)) ∧ T=Finset.univ.biUnion F) ∧
      (∀ F : I→Finset A,(∀ i,Conflict (B i) (F i))→¬ Finset.univ.biUnion F⊂T) := by
  classical
  constructor
  · intro h
    refine ⟨all_conflict_unions B hm T h,?_⟩
    exact fun F hF hsub=>h.2 _ hsub (all_conflict_union_is_bad B hm F hF)
  · rintro ⟨⟨F,hF,he⟩,hmin⟩
    refine ⟨?_,?_⟩
    · rw [he]
      exact all_conflict_union_is_bad B hm F hF
    · intro V hV hb
      obtain ⟨G,hGV,hG⟩ := conflict_minimal_inside (AllFail B) V hb
      obtain ⟨F',hF',he'⟩ := all_conflict_unions B hm G hG
      have hsub := Finset.ssubset_of_subset_of_ssubset hGV hV
      rw [he'] at hsub
      exact hmin F' hF' hsub

theorem rank_bound_controls_conflict (bad : Set A→Prop) (k : ℕ)
    (h : RankBound bad k) (T : Finset A) (hT : Conflict bad T) : T.card≤k := by
  obtain ⟨V,hVT,hk,hb⟩ := h T hT.1
  have hsub : V⊆T := fun a ha=>hVT ha
  have he : V=T := by
    by_contra hn
    exact hT.2 V (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩) hb
  rwa [he] at hk

end GradeAssembly


section ActualWitnesses
variable {W : Type v}

def Survive (base : Set W) (C : A→Set W) (S : Set A) : Set W :=
  base ∩ ⋂ a∈S,C a
def WB (base : Set W) (C : A→Set W) (S : Set A) : Prop :=
  ¬ (Survive base C S).Nonempty

theorem mem_survive_iff (base : Set W) (C : A→Set W) (S : Set A) (w : W) :
    w∈Survive base C S ↔ w∈base∧∀ a∈S,w∈C a := by
  simp [Survive]

theorem witness_survive_anti (base : Set W) (C : A→Set W) (S T : Set A)
    (h : S⊆T) : Survive base C T⊆Survive base C S := by
  intro w hw
  rw [mem_survive_iff] at hw ⊢
  exact ⟨hw.1,fun a ha=>hw.2 a (h ha)⟩

theorem witness_bad_mono (base : Set W) (C : A→Set W) : MonoBad (WB base C) := by
  intro S T h hn ht
  exact hn (ht.mono (witness_survive_anti base C S T h))

def WitnessKernel (C : A→Set W) (w : W) : Set A := {a | w∈C a}

theorem witness_closed_kernel_descends (K : CloseOp A) (base : Set W) (C : A→Set W)
    (hK : ∀ w∈base,Fixed K (WitnessKernel C w)) (S : Set A) :
    Survive base C (K.cl S)=Survive base C S := by
  apply Subset.antisymm (witness_survive_anti base C S _ (K.ext S))
  intro w hw
  rw [mem_survive_iff] at hw ⊢
  have hsub : S⊆WitnessKernel C w := fun a ha=>hw.2 a ha
  have hc := fixed_least K S _ hsub (hK w hw.1)
  exact ⟨hw.1,fun a ha=>hc ha⟩

theorem witness_bad_invariant (K : CloseOp A) (base : Set W) (C : A→Set W)
    (hK : ∀ w∈base,Fixed K (WitnessKernel C w)) :
    InvariantBad K (WB base C) := by
  intro S
  unfold WB
  rw [witness_closed_kernel_descends K base C hK S]

section Topology
variable [TopologicalSpace W]

theorem compact_survive (base : Set W) (hb : IsCompact base) (C : A→Set W)
    (hc : ∀ a,IsClosed (C a)) (S : Set A) : IsCompact (Survive base C S) := by
  exact hb.inter_right (isClosed_iInter fun a=>isClosed_iInter fun _=>hc a)

theorem witness_finite_to_global (base : Set W) (hb : IsCompact base) (C : A→Set W)
    (hc : ∀ a,IsClosed (C a)) (S : Set A)
    (h : ∀ T : Finset A,(T : Set A)⊆S→(Survive base C T).Nonempty) :
    (Survive base C S).Nonempty := by
  classical
  let D : S→Set W := fun a=>C a.val
  have hfin : ∀ T : Finset S,(base∩⋂ i∈T,D i).Nonempty := by
    intro T
    let U := T.image Subtype.val
    have hU : (U : Set A)⊆S := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact i.property
    obtain ⟨w,hw⟩ := h U hU
    rw [mem_survive_iff] at hw
    refine ⟨w,hw.1,?_⟩
    simp only [Set.mem_iInter]
    exact fun i hi=>hw.2 i.val (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  obtain ⟨w,hwb,hw⟩ := hb.inter_iInter_nonempty D (fun a=>hc a.val) hfin
  refine ⟨w,(mem_survive_iff base C S w).mpr ⟨hwb,?_⟩⟩
  exact fun a ha=>Set.mem_iInter.mp hw ⟨a,ha⟩

theorem witness_finite_bad (base : Set W) (hb : IsCompact base) (C : A→Set W)
    (hc : ∀ a,IsClosed (C a)) : FiniteBad (WB base C) := by
  intro S h
  by_contra hn
  have hfin : ∀ T : Finset A,(T : Set A)⊆S→(Survive base C T).Nonempty := by
    intro T hT
    by_contra hno
    exact hn ⟨T,hT,hno⟩
  exact h (witness_finite_to_global base hb C hc S hfin)

theorem witness_compact_bad_iff_finite (base : Set W) (hb : IsCompact base)
    (C : A→Set W) (hc : ∀ a,IsClosed (C a)) (S : Set A) :
    WB base C S ↔ ∃ T : Finset A,(T : Set A)⊆S ∧ WB base C T := by
  constructor
  · exact witness_finite_bad base hb C hc S
  · rintro ⟨T,hT,hb⟩
    exact witness_bad_mono base C _ _ hT hb

def Sublevel (base : Set W) (f : W→ℝ) (r : ℝ) : Set W :=
  base∩{w | f w≤r}

theorem witness_sublevel_compact (base : Set W) (hb : IsCompact base)
    (f : W→ℝ) (hf : Continuous f) (r : ℝ) : IsCompact (Sublevel base f r) :=
  hb.inter_right (isClosed_le hf continuous_const)

theorem survive_sublevel_exact (base : Set W) (C : A→Set W) (S : Set A) (f : W→ℝ) (r : ℝ) :
    Survive (Sublevel base f r) C S=Survive base C S∩{w | f w≤r} := by
  ext w
  simp only [mem_survive_iff,Sublevel,Set.mem_inter_iff,Set.mem_setOf_eq]
  tauto

theorem cost_threshold_finite_iff (base : Set W) (hb : IsCompact base)
    (C : A→Set W) (hc : ∀ a,IsClosed (C a)) (f : W→ℝ) (hf : Continuous f)
    (S : Set A) (r : ℝ) :
    (∃ w∈Survive base C S,f w≤r) ↔
      ∀ T : Finset A,(T : Set A)⊆S→∃ w∈Survive base C T,f w≤r := by
  constructor
  · rintro ⟨w,hw,hr⟩ T hT
    exact ⟨w,witness_survive_anti base C _ _ hT hw,hr⟩
  · intro h
    have H : ∀ T : Finset A,(T : Set A)⊆S→(Survive (Sublevel base f r) C T).Nonempty := by
      intro T hT
      obtain ⟨w,hw,hr⟩ := h T hT
      rw [survive_sublevel_exact]
      exact ⟨w,hw,hr⟩
    obtain ⟨w,hw⟩ := witness_finite_to_global _ (witness_sublevel_compact base hb f hf r) C hc S H
    rw [survive_sublevel_exact] at hw
    exact ⟨w,hw.1,hw.2⟩

theorem cost_threshold_bad_finite (base : Set W) (hb : IsCompact base)
    (C : A→Set W) (hc : ∀ a,IsClosed (C a)) (f : W→ℝ) (hf : Continuous f)
    (r : ℝ) :
    FiniteBad (fun S=>¬ ∃ w∈Survive base C S,f w≤r) := by
  classical
  intro S hn
  have h := hn
  rw [cost_threshold_finite_iff base hb C hc f hf S r] at h
  push_neg at h
  obtain ⟨T,hT,ht⟩ := h
  refine ⟨T,hT,?_⟩
  rintro ⟨w,hw,hr⟩
  exact (not_lt_of_ge hr) (ht w hw)

theorem actual_min_attained (base : Set W) (hb : IsCompact base) (C : A→Set W)
    (hc : ∀ a,IsClosed (C a)) (f : W→ℝ) (hf : Continuous f) (S : Set A)
    (hne : (Survive base C S).Nonempty) :
    ∃ w∈Survive base C S,∀ u∈Survive base C S,f w≤f u :=
  (compact_survive base hb C hc S).exists_isMinOn hne hf.continuousOn

def HasValue (base : Set W) (C : A→Set W) (f : W→ℝ) (S : Set A) (r : ℝ) : Prop :=
  (∃ w∈Survive base C S,f w=r) ∧ ∀ w∈Survive base C S,r≤f w

theorem attained_value_unique (base : Set W) (C : A→Set W) (f : W→ℝ) (S : Set A) (r t : ℝ)
    (hr : HasValue base C f S r) (ht : HasValue base C f S t) : r=t := by
  obtain ⟨w,hw,he⟩ := hr.1
  obtain ⟨u,hu,he'⟩ := ht.1
  exact le_antisymm (he' ▸ hr.2 u hu) (he ▸ ht.2 w hw)

theorem value_anti_feasible (base : Set W) (C : A→Set W) (f : W→ℝ) (S T : Set A)
    (h : S⊆T) (r t : ℝ) (hr : HasValue base C f S r) (ht : HasValue base C f T t) :
    r≤t := by
  obtain ⟨w,hw,he⟩ := ht.1
  rw [←he]
  exact hr.2 w (witness_survive_anti base C _ _ h hw)

theorem value_exists_if_feasible (base : Set W) (hb : IsCompact base) (C : A→Set W)
    (hc : ∀ a,IsClosed (C a)) (f : W→ℝ) (hf : Continuous f) (S : Set A)
    (hne : (Survive base C S).Nonempty) :
    ∃ r,HasValue base C f S r := by
  obtain ⟨w,hw,hmin⟩ := actual_min_attained base hb C hc f hf S hne
  exact ⟨f w,⟨w,hw,rfl⟩,hmin⟩

theorem exact_value_finite_upper_iff (base : Set W) (hb : IsCompact base)
    (C : A→Set W) (hc : ∀ a,IsClosed (C a)) (f : W→ℝ) (hf : Continuous f)
    (S : Set A) (v r : ℝ) (hv : HasValue base C f S v) :
    v≤r ↔ ∀ T : Finset A,(T : Set A)⊆S→∃ w∈Survive base C T,f w≤r := by
  rw [←cost_threshold_finite_iff base hb C hc f hf S r]
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := hv.1
    exact ⟨w,hw,he.symm ▸ h⟩
  · rintro ⟨w,hw,h⟩
    exact (hv.2 w hw).trans h

theorem all_ties_exact_finite_restriction (base : Set W) (C : A→Set W) (f : W→ℝ)
    (S : Set A) (v : ℝ) (hv : HasValue base C f S v) (w : W) :
    (w∈Survive base C S∧f w=v) ↔
      (∀ T : Finset A,(T : Set A)⊆S→w∈Survive base C T∧f w≤v) := by
  classical
  constructor
  · rintro ⟨hw,he⟩ T hT
    exact ⟨witness_survive_anti base C _ _ hT hw,le_of_eq he⟩
  · intro h
    have h0 := h ∅ (by simp)
    have hwb : w∈base := ((mem_survive_iff base C _ _).mp h0.1).1
    have hs : w∈Survive base C S := (mem_survive_iff base C S w).mpr ⟨hwb,by
      intro a ha
      have h1 := h {a} (by simpa using ha)
      exact ((mem_survive_iff base C _ _).mp h1.1).2 a (by simp)⟩
    exact ⟨hs,le_antisymm h0.2 (hv.2 w hs)⟩

theorem preserves_baseline_value_iff_some_tie (base : Set W) (C : A→Set W) (f : W→ℝ)
    (S : Set A) (v : ℝ) (hv : HasValue base C f ∅ v) :
    HasValue base C f S v ↔ ∃ w∈Survive base C S,f w=v := by
  constructor
  · exact fun h=>h.1
  · intro h
    exact ⟨h,fun w hw=>hv.2 w (witness_survive_anti base C ∅ S (empty_subset _) hw)⟩

theorem loses_tie_one_seed (base : Set W) (C : A→Set W) (S : Set A) (w : W)
    (hw : w∈base) :
    w∉Survive base C S ↔ ∃ a∈S,w∉C a := by
  classical
  rw [mem_survive_iff]
  simp [hw]

end Topology
end ActualWitnesses


section EnvelopeAndValue
variable {W : Type v}

theorem finite_ground_directed_stationary [Fintype A] {I : Type*} [Nonempty I]
    (C : I→Set A) (hD : DirectedFamily C) :
    ∃ i,C i=(⋃ j,C j) := by
  classical
  let T := Finset.univ.filter fun a=>a∈⋃ j,C j
  have hT : (T : Set A)=(⋃ j,C j) := by
    ext a; simp [T]
  obtain ⟨i,hi⟩ := finite_in_directed C hD T (by rw [hT])
  rw [hT] at hi
  exact ⟨i,Subset.antisymm (Set.subset_iUnion C i) hi⟩

theorem finite_component_union [Fintype A] {I : Type*} (C : I→Set A) :
    ∃ J : Finset I,(⋃ i,C i)=(⋃ i∈J,C i) := by
  classical
  let T := Finset.univ.filter fun a=>a∈⋃ i,C i
  have h : ∀ a : T,∃ i,a.val∈C i := by
    intro a
    exact Set.mem_iUnion.mp ((Finset.mem_filter.mp a.property).2)
  choose k hk using h
  let J := T.attach.image (fun a=>k a)
  refine ⟨J,Subset.antisymm ?_ ?_⟩
  · intro a ha
    have ht : a∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    apply Set.mem_iUnion.mpr
    exact ⟨k ⟨a,ht⟩,Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨⟨a,ht⟩,Finset.mem_attach _ _,rfl⟩,hk ⟨a,ht⟩⟩⟩
  · intro a ha
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨_,hi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,hi⟩

theorem finite_witness_rank (base : Finset W) (C : A→Set W) :
    RankBound (WB (base : Set W) C) base.card := by
  classical
  intro S h
  have H : ∀ w : base,∃ a∈S,w.val∉C a := by
    intro w
    by_contra hn
    push_neg at hn
    exact h ⟨w.val,(mem_survive_iff _ _ _ _).mpr ⟨w.property,hn⟩⟩
  choose a ha hn using H
  let T := base.attach.image fun w=>a w
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha i
  · exact Finset.card_image_le.trans (by simp)
  · rintro ⟨w,hw⟩
    rw [mem_survive_iff] at hw
    let i : base := ⟨w,hw.1⟩
    have ht : a i∈T := Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩
    exact hn i (hw.2 _ ht)

theorem cost_bad_mono (base : Set W) (C : A→Set W) (f : W→ℝ) (r : ℝ) :
    MonoBad (fun S=>¬∃ w∈Survive base C S,f w≤r) := by
  intro S T h hn
  rintro ⟨w,hw,hr⟩
  exact hn ⟨w,witness_survive_anti base C _ _ h hw,hr⟩

theorem cost_bad_invariant (K : CloseOp A) (base : Set W) (C : A→Set W)
    (hK : ∀ w∈base,Fixed K (WitnessKernel C w)) (f : W→ℝ) (r : ℝ) :
    InvariantBad K (fun S=>¬∃ w∈Survive base C S,f w≤r) := by
  intro S
  change (¬∃ w∈Survive base C (K.cl S),f w≤r) ↔ (¬∃ w∈Survive base C S,f w≤r)
  rw [witness_closed_kernel_descends K base C hK S]

theorem value_finite_least_upper_bound [TopologicalSpace W]
    (base : Set W) (hb : IsCompact base) (C : A→Set W)
    (hc : ∀ a,IsClosed (C a)) (f : W→ℝ) (hf : Continuous f)
    (S : Set A) (v : ℝ) (hv : HasValue base C f S v)
    (vT : FinSeeds S→ℝ) (hvs : ∀ T,HasValue base C f T.val (vT T)) :
    IsLUB (Set.range vT) v := by
  constructor
  · rintro r ⟨T,rfl⟩
    exact value_anti_feasible base C f _ _ T.property _ v (hvs T) hv
  · intro r hr
    apply (exact_value_finite_upper_iff base hb C hc f hf S v r hv).mpr
    intro T hT
    let a : FinSeeds S := ⟨T,hT⟩
    obtain ⟨w,hw,he⟩ := (hvs a).1
    exact ⟨w,hw,he ▸ hr ⟨a,rfl⟩⟩

end EnvelopeAndValue

section SharpAlternatives
variable {I : Type v} {J : I→Type w}

def BlockBad (i : I) (S : Set (Σ i,J i)) : Prop := ∀ j : J i,Sigma.mk i j∈S

theorem block_bad_mono (i : I) : MonoBad (BlockBad (J:=J) i) :=
  fun S T h hb j=>h (hb j)

theorem all_blocks_bad_iff_univ (S : Set (Σ i,J i)) :
    AllFail (BlockBad (J:=J)) S↔S=Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    rintro ⟨i,j⟩
    exact h i j
  · intro h i j
    simp [h]

def BlockConstraint (i : I) (a : Σ i,J i) : Set (J i) :=
  {j|a≠Sigma.mk i j}

theorem block_witness_bad_exact (i : I) (S : Set (Σ i,J i)) :
    WB (Set.univ : Set (J i)) (BlockConstraint i) S↔BlockBad i S := by
  classical
  constructor
  · intro h j
    by_contra hn
    exact h ⟨j,(mem_survive_iff _ _ _ _).mpr ⟨Set.mem_univ _,by
      intro a ha he
      exact hn (he ▸ ha)⟩⟩
  · intro h
    rintro ⟨j,hj⟩
    rw [mem_survive_iff] at hj
    exact hj.2 _ (h j) rfl

theorem complete_block_conflict [Fintype (Σ i,J i)] :
    Conflict (AllFail (BlockBad (J:=J))) (Finset.univ : Finset (Σ i,J i)) := by
  classical
  refine ⟨(all_blocks_bad_iff_univ _).mpr (by simp),?_⟩
  intro T hT hb
  have he := (all_blocks_bad_iff_univ _).mp hb
  have hUT : Finset.univ⊆T := by
    intro a ha
    exact (show a∈(T : Set (Σ i,J i)) by rw [he];trivial)
  exact hT.2 hUT

end SharpAlternatives


section CrossRules
variable {I : Type v}

def CrossClosed (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (H : Set A) : Prop :=
  ∀ F a,rules F a→(∀ i∈F,tests i H)→a∈H

inductive CrossDerive (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (S : Set A) : A→Prop
  | seed {a} : a∈S→CrossDerive tests rules S a
  | infer (F : Finset I) (T : Finset A) (a : A) :
      rules F a→(∀ i∈F,tests i T)→
      (∀ b∈T,CrossDerive tests rules S b)→CrossDerive tests rules S a

def RawC (tests : I→Set A→Prop) (rules : Finset I→A→Prop) (S : Set A) : Set A :=
  {a | CrossDerive tests rules S a}

theorem cross_raw_ext (tests : I→Set A→Prop) (rules : Finset I→A→Prop) (S : Set A) :
    S⊆RawC tests rules S := fun _ h=>CrossDerive.seed h

theorem cross_raw_mono (tests : I→Set A→Prop) (rules : Finset I→A→Prop) (S T : Set A)
    (h : S⊆T) : RawC tests rules S⊆RawC tests rules T := by
  intro a ha
  change CrossDerive tests rules S a at ha
  induction ha with
  | seed hS => exact CrossDerive.seed (h hS)
  | infer F T a hr ht hp ih => exact CrossDerive.infer F T a hr ht ih

theorem cross_raw_least (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (hm : ∀ i,MonoBad (tests i)) (S H : Set A) (hSH : S⊆H)
    (hH : CrossClosed tests rules H) : RawC tests rules S⊆H := by
  intro a ha
  change CrossDerive tests rules S a at ha
  induction ha with
  | seed hs => exact hSH hs
  | infer F T a hr ht hp ih =>
    exact hH F a hr (fun i hi=>hm i _ _ ih (ht i hi))

theorem cross_raw_closed (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (hm : ∀ i,MonoBad (tests i)) (hf : ∀ i,FiniteBad (tests i)) (S : Set A) :
    CrossClosed tests rules (RawC tests rules S) := by
  classical
  intro F a hr ht
  have h : ∀ i∈F,∃ T : Finset A,(T : Set A)⊆RawC tests rules S∧tests i T :=
    fun i hi=>hf i _ (ht i hi)
  choose T hT hgood using h
  let G := F.attach.biUnion fun i=>T i i.property
  have hg : ∀ i∈F,tests i G := by
    intro i hi
    exact hm i _ _ (fun b hb=>Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_attach _ _,hb⟩)
      (hgood i hi)
  have hsub : (G : Set A)⊆RawC tests rules S := by
    intro b hb
    obtain ⟨i,_,hbi⟩ := Finset.mem_biUnion.mp hb
    exact hT i i.property hbi
  exact CrossDerive.infer F G a hr hg hsub

theorem cross_raw_finite_support (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (S : Set A) (a : A) (ha : a∈RawC tests rules S) :
    ∃ T : Finset A,(T : Set A)⊆S∧a∈RawC tests rules T := by
  classical
  change CrossDerive tests rules S a at ha
  induction ha with
  | @seed a hs =>
    exact ⟨{a},by simpa using hs,CrossDerive.seed (by simp)⟩
  | infer F T a hr ht hp ih =>
    choose V hV ha using ih
    let G := T.attach.biUnion fun b=>V b b.property
    have hGS : (G : Set A)⊆S := by
      intro b hb
      obtain ⟨i,_,hbi⟩ := Finset.mem_biUnion.mp hb
      exact hV i i.property hbi
    refine ⟨G,hGS,CrossDerive.infer F T a hr ht ?_⟩
    intro b hb
    apply cross_raw_mono tests rules (V b hb : Set A) (G : Set A) ?_ (ha b hb)
    intro c hc
    exact Finset.mem_biUnion.mpr ⟨⟨b,hb⟩,Finset.mem_attach _ _,hc⟩

theorem cross_raw_finite_set_support (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (S : Set A) (F : Finset A) (hF : (F : Set A)⊆RawC tests rules S) :
    ∃ T : Finset A,(T : Set A)⊆S∧(F : Set A)⊆RawC tests rules T := by
  classical
  have H : ∀ a∈F,∃ T : Finset A,(T : Set A)⊆S∧a∈RawC tests rules T :=
    fun a ha=>cross_raw_finite_support tests rules S a (hF ha)
  choose T hT ha using H
  let G := F.attach.biUnion fun x=>T x x.property
  refine ⟨G,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,hai⟩ := Finset.mem_biUnion.mp ha
    exact hT i i.property hai
  · intro a hai
    apply cross_raw_mono tests rules (T a hai : Set A) (G : Set A) ?_ (ha a hai)
    intro b hb
    exact Finset.mem_biUnion.mpr ⟨⟨a,hai⟩,Finset.mem_attach _ _,hb⟩

def Joint (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop) (S : Set A) : Set A :=
  K.cl (RawC tests rules S)

theorem joint_cross_closed (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (hm : ∀ i,MonoBad (tests i)) (hf : ∀ i,FiniteBad (tests i))
    (hi : ∀ i,InvariantBad K (tests i)) (S : Set A) :
    CrossClosed tests rules (Joint K tests rules S) := by
  intro F a hr ht
  exact K.ext _ (cross_raw_closed tests rules hm hf S F a hr
    (fun i hfi=>(hi i _).mp (ht i hfi)))

theorem joint_least (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (hm : ∀ i,MonoBad (tests i)) (S H : Set A) (hS : S⊆H)
    (hH : Fixed K H) (hC : CrossClosed tests rules H) :
    Joint K tests rules S⊆H :=
  fixed_least K _ _ (cross_raw_least tests rules hm S H hS hC) hH

theorem joint_extensive (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (S : Set A) : S⊆Joint K tests rules S :=
  (cross_raw_ext tests rules S).trans (K.ext _)

theorem joint_mono (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (S T : Set A) (h : S⊆T) : Joint K tests rules S⊆Joint K tests rules T :=
  K.mono (cross_raw_mono tests rules S T h)

theorem joint_idempotent (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (hm : ∀ i,MonoBad (tests i)) (hf : ∀ i,FiniteBad (tests i))
    (hi : ∀ i,InvariantBad K (tests i)) (S : Set A) :
    Joint K tests rules (Joint K tests rules S)=Joint K tests rules S :=
  Subset.antisymm (joint_least K tests rules hm _ _ (Subset.refl _) (K.idem _)
    (joint_cross_closed K tests rules hm hf hi S)) (joint_extensive K tests rules _)

def JointOp (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (hm : ∀ i,MonoBad (tests i)) (hf : ∀ i,FiniteBad (tests i))
    (hi : ∀ i,InvariantBad K (tests i)) : CloseOp A :=
  ⟨Joint K tests rules,joint_extensive K tests rules,
    fun {_ _}=>joint_mono K tests rules _ _,joint_idempotent K tests rules hm hf hi⟩

def JointBad (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (bad : Set A→Prop) (S : Set A) : Prop := bad (Joint K tests rules S)

theorem joint_bad_mono (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (bad : Set A→Prop) (hm : MonoBad bad) : MonoBad (JointBad K tests rules bad) :=
  fun S T h=>hm _ _ (joint_mono K tests rules S T h)

theorem joint_bad_invariant (K : CloseOp A) (tests : I→Set A→Prop) (rules : Finset I→A→Prop)
    (hm : ∀ i,MonoBad (tests i)) (hf : ∀ i,FiniteBad (tests i))
    (hi : ∀ i,InvariantBad K (tests i)) (bad : Set A→Prop) :
    InvariantBad (JointOp K tests rules hm hf hi) (JointBad K tests rules bad) := by
  intro S
  change bad (Joint K tests rules (Joint K tests rules S))↔bad (Joint K tests rules S)
  rw [joint_idempotent K tests rules hm hf hi S]

theorem joint_bad_finite_support (K : CloseOp A) (tests : I→Set A→Prop)
    (rules : Finset I→A→Prop) (bad : Set A→Prop) (hm : MonoBad bad)
    (hi : InvariantBad K bad) (hf : FiniteBad bad) :
    FiniteBad (JointBad K tests rules bad) := by
  intro S h
  have hb : bad (RawC tests rules S) := (hi _).mp h
  obtain ⟨F,hF,hbF⟩ := hf _ hb
  obtain ⟨T,hT,hFT⟩ := cross_raw_finite_set_support tests rules S F hF
  exact ⟨T,hT,(hi _).mpr (hm _ _ hFT hbF)⟩

end CrossRules

section FlagSharpness

def LeftSeeds (S : Set (A⊕Unit)) : Set A := {a | Sum.inl a∈S}

def FlagJoin (K : CloseOp A) (t : Set A→Prop) (S : Set (A⊕Unit)) : Set (A⊕Unit) :=
  {x | match x with
       | Sum.inl a=>a∈K.cl (LeftSeeds S)
       | Sum.inr _=> Sum.inr ()∈S∨ t (LeftSeeds S)}

theorem flag_join_left (K : CloseOp A) (t : Set A→Prop) (S : Set (A⊕Unit)) :
    LeftSeeds (FlagJoin K t S)=K.cl (LeftSeeds S) := rfl

theorem flag_join_flag (K : CloseOp A) (t : Set A→Prop) (S : Set (A⊕Unit)) :
    Sum.inr ()∈FlagJoin K t S ↔ Sum.inr ()∈S∨t (LeftSeeds S) := Iff.rfl

theorem flag_join_ext (K : CloseOp A) (t : Set A→Prop) (S : Set (A⊕Unit)) :
    S⊆FlagJoin K t S := by
  rintro (a|u) h
  · exact K.ext _ h
  · cases u
    exact Or.inl h

theorem flag_join_mono (K : CloseOp A) (t : Set A→Prop) (hm : MonoBad t)
    (S T : Set (A⊕Unit)) (h : S⊆T) :
    FlagJoin K t S⊆FlagJoin K t T := by
  have hl : LeftSeeds S⊆LeftSeeds T := fun a ha=>h ha
  rintro (a|u) h
  · exact K.mono hl h
  · rcases h with h|ht
    · exact Or.inl (‹S⊆T› h)
    · exact Or.inr (hm _ _ hl ht)

theorem flag_join_idem (K : CloseOp A) (t : Set A→Prop) (hi : InvariantBad K t)
    (S : Set (A⊕Unit)) : FlagJoin K t (FlagJoin K t S)=FlagJoin K t S := by
  ext a
  cases a with
  | inl a =>
    change a∈K.cl (LeftSeeds (FlagJoin K t S)) ↔ a∈K.cl (LeftSeeds S)
    rw [flag_join_left,K.idem]
  | inr u =>
    cases u
    rw [flag_join_flag,flag_join_flag,flag_join_left,hi]
    tauto

def FlagBad (K : CloseOp A) (t : Set A→Prop) (S : Set (A⊕Unit)) : Prop :=
  Sum.inr ()∈FlagJoin K t S

def LiftLeft (S : Set A) : Set (A⊕Unit) := Sum.inl '' S

theorem left_of_lift (S : Set A) : LeftSeeds (LiftLeft S)=S := by
  ext a
  simp [LeftSeeds,LiftLeft]

theorem flag_bad_lift_iff (K : CloseOp A) (t : Set A→Prop) (S : Set A) :
    FlagBad K t (LiftLeft S)↔t S := by
  unfold FlagBad
  rw [flag_join_flag,left_of_lift]
  simp [LiftLeft]

theorem left_finite_support (T : Finset (A⊕Unit)) :
    ∃ V : Finset A,(V : Set A)=LeftSeeds T := by
  classical
  let f : A⊕Unit→Finset A := Sum.elim (fun a=>{a}) (fun _=>∅)
  refine ⟨T.biUnion f,?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨c,hc,hac⟩ := Finset.mem_biUnion.mp ha
    cases c with
    | inl c =>
      have he : a=c := by simpa [f] using hac
      exact he.symm ▸ hc
    | inr c => simp [f] at hac
  · intro ha
    exact Finset.mem_biUnion.mpr ⟨Sum.inl a,ha,by simp [f]⟩

theorem finite_flag_failure_implies_finite_trigger (K : CloseOp A) (t : Set A→Prop)
    (h : FiniteBad (FlagBad K t)) : FiniteBad t := by
  intro S ht
  obtain ⟨T,hT,hb⟩ := h _ ((flag_bad_lift_iff K t S).mpr ht)
  obtain ⟨V,hV⟩ := left_finite_support (A:=A) T
  have hnot : Sum.inr ()∉(T : Set (A⊕Unit)) := by
    intro hn
    have hh := hT hn
    simp [LiftLeft] at hh
  have hbad : t (LeftSeeds T) := ((flag_join_flag K t T).mp hb).resolve_left hnot
  refine ⟨V,?_,?_⟩
  · intro a ha
    rw [hV] at ha
    have hp : Sum.inl a∈LiftLeft S := hT ha
    simpa [LiftLeft] using hp
  · rwa [hV]

theorem nonfinite_trigger_obstruction (K : CloseOp A) (t : Set A→Prop) (h : ¬ FiniteBad t) :
    ¬ FiniteBad (FlagBad K t) :=
  fun hf=>h (finite_flag_failure_implies_finite_trigger K t hf)

end FlagSharpness

section NativeDiscrete
variable {X : Type u} {Y : Type v}

def ThresholdEq (D : X→X→ℝ) (τ : ℝ) : X→X→Prop :=
  Relation.EqvGen (fun x y=>D x y<τ)

def DiscreteAdmitted (D : X→X→ℝ) (τ : ℝ) (f : X→Y) : Prop :=
  ∀ x y,f x≠f y→τ≤D x y

theorem discrete_native_iff_constant_threshold (D : X→X→ℝ) (τ : ℝ) (f : X→Y) :
    DiscreteAdmitted D τ f↔∀ x y,ThresholdEq D τ x y→f x=f y := by
  constructor
  · intro h x y he
    change Relation.EqvGen (fun x y=>D x y<τ) x y at he
    induction he with
    | rel a b hlt => by_contra hn; exact (not_lt_of_ge (h a b hn)) hlt
    | refl a => rfl
    | symm a b _ h => exact h.symm
    | trans a b c _ _ h1 h2 => exact h1.trans h2
  · intro h x y hn
    by_contra! hlt
    exact hn (h x y (Relation.EqvGen.rel x y hlt))

def ThresholdSetoid (D : X→X→ℝ) (τ : ℝ) : Setoid X :=
  ⟨ThresholdEq D τ,Relation.EqvGen.is_equivalence _⟩

def ThresholdLabel (D : X→X→ℝ) (τ : ℝ) (x : X) : Quotient (ThresholdSetoid D τ) :=
  Quotient.mk _ x

theorem threshold_label_exact (D : X→X→ℝ) (τ : ℝ) (x y : X) :
    ThresholdLabel D τ x=ThresholdLabel D τ y↔ThresholdEq D τ x y := Quotient.eq

theorem threshold_label_admissible (D : X→X→ℝ) (τ : ℝ) :
    DiscreteAdmitted D τ (ThresholdLabel D τ) :=
  (discrete_native_iff_constant_threshold D τ _).mpr
    (fun x y h=>(threshold_label_exact D τ x y).mpr h)

theorem threshold_distinct_classes_separated (D : X→X→ℝ) (τ : ℝ)
    (x y : X) (h : ¬ThresholdEq D τ x y) : τ≤D x y :=
  threshold_label_admissible D τ x y (fun he=>h ((threshold_label_exact D τ x y).mp he))

theorem threshold_factor (D : X→X→ℝ) (τ : ℝ) (f : X→Y) (hf : DiscreteAdmitted D τ f) :
    ∃ g : Quotient (ThresholdSetoid D τ)→Y,∀ x,g (ThresholdLabel D τ x)=f x := by
  refine ⟨Quotient.lift f (fun x y h=>(discrete_native_iff_constant_threshold D τ f).mp hf x y h),?_⟩
  intro x
  rfl

end NativeDiscrete

end GradedFailure
