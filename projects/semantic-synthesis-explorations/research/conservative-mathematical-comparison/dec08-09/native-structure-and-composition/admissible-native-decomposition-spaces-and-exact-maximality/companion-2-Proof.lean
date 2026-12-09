import Mathlib
open Set

namespace AdmissibleSpace
section ActualProbes
variable {E X : Type*} [TopologicalSpace X]
variable (P:E→Set X) (A:Set X)

def marks (x:X) : Set E := {e|x∈P e}

def containsFinite (F:Finset E) : Set X := ⋂ e∈F,P e

omit [TopologicalSpace X] in
theorem containsFinite_iff (F:Finset E) (x:X) :
    x∈containsFinite P F ↔ (↑F:Set E)⊆marks P x := by
  simp [containsFinite,marks,Set.subset_def]

theorem containsFinite_open (h:∀e,IsOpen (P e)) (F:Finset E) :
    IsOpen (containsFinite P F) := by
  exact isOpen_biInter_finset (fun e _=>h e)

theorem containsFinite_closed (h:∀e,IsClosed (P e)) (F:Finset E) :
    IsClosed (containsFinite P F) := by
  exact isClosed_biInter (fun e _=>h e)

def Extendible (S:Set E) : Prop := ∃x∈A,S⊆marks P x

def FinitelyExtendible (S:Set E) : Prop :=
  ∀ F:Finset E,(↑F:Set E)⊆S→Extendible P A (↑F)

theorem finite_positive_exact (hc:IsCompact A) (hp:∀e,IsClosed (P e)) (S:Set E) :
    FinitelyExtendible P A S ↔ Extendible P A S := by
  classical
  constructor
  · intro h
    have hfin:∀ u:Finset S,(A∩⋂ i∈u,P (i:E)).Nonempty := by
      intro u
      let T:Finset E:=u.image Subtype.val
      have hTS:(↑T:Set E)⊆S := by
        intro e he
        obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp he
        exact z.property
      obtain ⟨x,hx,ht⟩:=h T hTS
      refine ⟨x,hx,Set.mem_iInter₂.mpr ?_⟩
      intro i hi
      exact ht (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    obtain ⟨x,hx,hall⟩:=hc.inter_iInter_nonempty (fun i:S=>P i) (fun i=>hp i) hfin
    exact ⟨x,hx,fun e he=>Set.mem_iInter.mp hall ⟨e,he⟩⟩
  · rintro ⟨x,hx,hs⟩ F hF
    exact ⟨x,hx,hF.trans hs⟩

def maximalRecords : Set X :=
  {x|x∈A ∧ ∀y∈A, marks P x⊆marks P y→marks P y⊆marks P x}

def Blocker (e:E) (F:Finset E) : Prop :=
  ¬∃x∈A, e∈marks P x ∧ (↑F:Set E)⊆marks P x

theorem maximal_blocker_iff (hc:IsCompact A) (hp:∀e,IsClosed (P e)) (x:X) :
    x∈maximalRecords P A ↔
      x∈A ∧ ∀e∉marks P x,∃F:Finset E,(↑F:Set E)⊆marks P x∧Blocker P A e F := by
  classical
  constructor
  · rintro ⟨hx,hm⟩
    refine ⟨hx,?_⟩
    intro e he
    by_contra! h
    have hf:FinitelyExtendible P (A∩P e) (marks P x) := by
      intro F hF
      have hn := h F hF
      unfold Blocker at hn
      push Not at hn
      obtain ⟨y,hy,he',hsub⟩:=hn
      exact ⟨y,⟨hy,he'⟩,hsub⟩
    obtain ⟨y,hy,hsub⟩:=
      (finite_positive_exact P (A∩P e) (hc.inter_right (hp e)) hp (marks P x)).mp hf
    exact he (hm y hy.1 hsub hy.2)
  · rintro ⟨hx,hb⟩
    refine ⟨hx,?_⟩
    intro y hy hsub e he
    by_contra hn
    obtain ⟨F,hF,hbF⟩:=hb e hn
    exact hbF ⟨y,hy,he,hF.trans hsub⟩

omit [TopologicalSpace X] in
theorem maximal_supported_iff (x:X) (hx:x∈A) :
    x∈maximalRecords P A ↔
      ∀e∉marks P x,¬Extendible P A (insert e (marks P x)) := by
  constructor
  · rintro ⟨_,hm⟩ e he ⟨y,hy,hs⟩
    exact he (hm y hy (fun z hz=>hs (Set.mem_insert_of_mem _ hz))
      (hs (Set.mem_insert _ _)))
  · intro h
    refine ⟨hx,?_⟩
    intro y hy hs e he
    by_contra hn
    exact h e hn ⟨y,hy,by
      intro z hz
      rcases hz with rfl|hz
      · exact he
      · exact hs hz⟩

end ActualProbes
end AdmissibleSpace
namespace AdmissibleSpace
open Set
section UniformBlocker
variable {E X : Type*} [TopologicalSpace X]
variable (P:E→Set X) (A:Set X)

def UniformBlocker : Prop :=
  ∀ e:E, ∃ B:Finset (Finset E),
    (∀ F∈B,Blocker P A e F) ∧
    (∀x∈maximalRecords P A,e∈marks P x∨
      ∃F∈B,(↑F:Set E)⊆marks P x)

theorem compact_maxima_have_uniform_blockers
    (hc:IsCompact A) (hp:∀e,IsClopen (P e))
    (hm:IsCompact (maximalRecords P A)) : UniformBlocker P A := by
  classical
  intro e
  let T := {F:Finset E // Blocker P A e F}
  have hcov:(maximalRecords P A \ P e)⊆⋃ t:T,containsFinite P t.val := by
    intro x hx
    obtain ⟨F,hF,hb⟩:=
      ((maximal_blocker_iff P A hc (fun e=>(hp e).isClosed) x).mp hx.1).2 e hx.2
    exact Set.mem_iUnion.mpr ⟨⟨F,hb⟩,(containsFinite_iff P F x).mpr hF⟩
  obtain ⟨B,hB⟩:=
    (hm.diff (hp e).isOpen).elim_finite_subcover (fun t:T=>containsFinite P t.val)
      (fun t=>containsFinite_open P (fun e=>(hp e).isOpen) t.val) hcov
  refine ⟨B.image Subtype.val,?_,?_⟩
  · intro F hF
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hF
    exact t.property
  · intro x hx
    by_cases he:e∈marks P x
    · exact Or.inl he
    · obtain ⟨t,ht,hx'⟩:=Set.mem_iUnion₂.mp (hB ⟨hx,he⟩)
      exact Or.inr ⟨t.val,Finset.mem_image.mpr ⟨t,ht,rfl⟩,
        (containsFinite_iff P t.val x).mp hx'⟩

theorem uniform_blockers_make_maxima_compact
    (hc:IsCompact A) (hp:∀e,IsClopen (P e))
    (h:UniformBlocker P A) : IsCompact (maximalRecords P A) := by
  classical
  choose B hB hcov using h
  let Q:E→Set X := fun e=>P e∪⋃ F∈B e,containsFinite P F
  have hQ:∀e,IsClosed (Q e) := by
    intro e
    exact (hp e).isClosed.union (isClosed_biUnion_finset (fun F _=>
      containsFinite_closed P (fun e=>(hp e).isClosed) F))
  have heq:maximalRecords P A=A∩⋂e,Q e := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1,Set.mem_iInter.mpr ?_⟩
      intro e
      rcases hcov e x hx with he|⟨F,hF,hs⟩
      · exact Or.inl he
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨F,hF,(containsFinite_iff P F x).mpr hs⟩)
    · intro hx
      apply (maximal_blocker_iff P A hc (fun e=>(hp e).isClosed) x).mpr
      refine ⟨hx.1,?_⟩
      intro e he
      rcases (Set.mem_iInter.mp hx.2 e : x∈Q e) with hh|hh
      · exact (he hh).elim
      · obtain ⟨F,hF,hs⟩:=Set.mem_iUnion₂.mp hh
        exact ⟨F,(containsFinite_iff P F x).mp hs,hB e F hF⟩
  rw [heq]
  exact hc.inter_right (isClosed_iInter hQ)

theorem maximal_compactness_iff_uniform
    (hc:IsCompact A) (hp:∀e,IsClopen (P e)) :
    IsCompact (maximalRecords P A)↔UniformBlocker P A :=
  ⟨compact_maxima_have_uniform_blockers P A hc hp,
    uniform_blockers_make_maxima_compact P A hc hp⟩

theorem maximal_closed_iff_uniform [T2Space X]
    (hc:IsCompact A) (hp:∀e,IsClopen (P e)) :
    IsClosed (maximalRecords P A)↔UniformBlocker P A := by
  constructor
  · intro h
    exact (maximal_compactness_iff_uniform P A hc hp).mp
      (hc.of_isClosed_subset h (fun _ hx=>hx.1))
  · intro h
    exact ((maximal_compactness_iff_uniform P A hc hp).mpr h).isClosed

end UniformBlocker
end AdmissibleSpace
namespace AdmissibleSpace
open Set
section MaxExistence
variable {E X : Type*}

theorem finite_in_chain_union (C:Set (Set E)) (hc:IsChain (·⊆·) C) (hn:C.Nonempty)
    (F:Finset E) (hF:(↑F:Set E)⊆⋃₀ C) :
    ∃s∈C,(↑F:Set E)⊆s := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨s,hs⟩:=hn
    exact ⟨s,hs,by simp⟩
  | @insert e F he ih =>
    have hFC:(↑F:Set E)⊆⋃₀C:=by
      intro z hz
      exact hF (Finset.mem_insert_of_mem hz)
    obtain ⟨s,hs,hFs⟩:=ih hFC
    obtain ⟨t,ht,het⟩:=Set.mem_sUnion.mp (hF (Finset.mem_insert_self e F))
    rcases hc.total hs ht with hst|hts
    · refine ⟨t,ht,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact het
      · exact hst (hFs h)
    · refine ⟨s,hs,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact hts het
      · exact hFs h

variable [TopologicalSpace X] (P:E→Set X) (A:Set X)

theorem compatible_faces_max_extend
    (hc:IsCompact A) (hp:∀e,IsClosed (P e)) (S:Set E) (hs:Extendible P A S) :
    ∃x∈maximalRecords P A,S⊆marks P x := by
  let C:Set (Set E):={T|Extendible P A T}
  have chain : ∀ c⊆C,IsChain (·⊆·) c→c.Nonempty→
      ∃ ub∈C,∀t∈c,t⊆ub := by
    intro c hcC hch hnon
    refine ⟨⋃₀c,?_,fun t ht x hx=>Set.mem_sUnion.mpr ⟨t,ht,hx⟩⟩
    apply (finite_positive_exact P A hc hp (⋃₀c)).mp
    intro F hF
    obtain ⟨t,ht,hFt⟩:=finite_in_chain_union c hch hnon F hF
    obtain ⟨x,hx,hsub⟩:=hcC ht
    exact ⟨x,hx,hFt.trans hsub⟩
  obtain ⟨M,hSM,hM⟩:=zorn_subset_nonempty C chain S hs
  obtain ⟨x,hx,hxM⟩:=hM.1
  have hv:marks P x∈C:=⟨x,hx,Subset.rfl⟩
  have he:marks P x=M:=Set.Subset.antisymm (hM.2 hv hxM) hxM
  refine ⟨x,⟨hx,?_⟩,?_⟩
  · intro y hy hxy
    exact (hM.2 (show marks P y∈C from ⟨y,hy,Subset.rfl⟩)
       (by simpa [he] using hxy)).trans hxM
  · rw [he]
    exact hSM

theorem actual_choice_max_extend
    (hc:IsCompact A) (hp:∀e,IsClosed (P e)) (x:X) (hx:x∈A) :
    ∃y∈maximalRecords P A,marks P x⊆marks P y :=
  compatible_faces_max_extend P A hc hp (marks P x) ⟨x,hx,Subset.rfl⟩

def mayMarks : Set E := ⋃x∈A,marks P x

def greatestRecord : Set X := {x|x∈A∧∀y∈A,marks P y⊆marks P x}

theorem greatest_iff_possible_joint (hc:IsCompact A) (hp:∀e,IsClosed (P e)) :
    (greatestRecord P A).Nonempty↔FinitelyExtendible P A (mayMarks P A) := by
  rw [finite_positive_exact P A hc hp]
  constructor
  · rintro ⟨x,hx,hg⟩
    exact ⟨x,hx,fun e he=>by
      obtain ⟨y,hy,he'⟩:=Set.mem_iUnion₂.mp he
      exact hg y hy he'⟩
  · rintro ⟨x,hx,hg⟩
    exact ⟨x,hx,fun y hy e he=>hg (Set.mem_iUnion₂.mpr ⟨y,hy,he⟩)⟩

theorem absent_greatest_finite_obstruction
    (hc:IsCompact A) (hp:∀e,IsClosed (P e)) :
    ¬(greatestRecord P A).Nonempty↔
      ∃F:Finset E,(↑F:Set E)⊆mayMarks P A∧¬Extendible P A (↑F) := by
  rw [greatest_iff_possible_joint P A hc hp]
  unfold FinitelyExtendible
  push Not
  rfl

def scopedMaximal (S:Set E):Set X :=
  {x|x∈A∧∀y∈A,(marks P x∩S)⊆(marks P y∩S)→
        (marks P y∩S)⊆(marks P x∩S)}

theorem every_projected_maximum_lifts
    (hc:IsCompact A) (hp:∀e,IsClosed (P e)) (S:Set E) (x:X)
    (hx:x∈scopedMaximal P A S) :
    ∃y∈maximalRecords P A,marks P y∩S=marks P x∩S := by
  obtain ⟨y,hy,hxy⟩:=actual_choice_max_extend P A hc hp x hx.1
  have hs:marks P x∩S⊆marks P y∩S:=fun e he=>⟨hxy he.1,he.2⟩
  exact ⟨y,hy,Set.Subset.antisymm (hx.2 y hy.1 hs) hs⟩

theorem scoped_maximal_iff_local_blockers
    (hc:IsCompact A) (hp:∀e,IsClosed (P e)) (S:Set E) (x:X) :
    x∈scopedMaximal P A S↔
    x∈A∧∀e∈S,e∉marks P x→∃F:Finset E,(↑F:Set E)⊆marks P x∩S∧Blocker P A e F := by
  classical
  constructor
  · rintro ⟨hx,hmax⟩
    refine ⟨hx,?_⟩
    intro e he hx'
    by_contra! h
    have hfin:FinitelyExtendible P (A∩P e) (marks P x∩S) := by
      intro F hF
      have hn:=h F hF
      unfold Blocker at hn
      push Not at hn
      obtain ⟨y,hy,hy',hsub⟩:=hn
      exact ⟨y,⟨hy,hy'⟩,hsub⟩
    obtain ⟨y,hy,hs⟩:=(finite_positive_exact P (A∩P e) (hc.inter_right (hp e)) hp _).mp hfin
    have hsub:marks P x∩S⊆marks P y∩S:=fun z hz=>⟨hs hz,hz.2⟩
    exact hx' (hmax y hy.1 hsub ⟨hy.2,he⟩).1
  · rintro ⟨hx,hb⟩
    refine ⟨hx,?_⟩
    intro y hy hs e he
    refine ⟨?_,he.2⟩
    by_contra hn
    obtain ⟨F,hF,hB⟩:=hb e he.2 hn
    exact hB ⟨y,hy,he.1,fun z hz=>(hs (hF hz)).1⟩

end MaxExistence
end AdmissibleSpace
namespace AdmissibleSpace
open Set Filter
open scoped Topology
section BooleanProjections
universe u
variable {I W : Type u} [TopologicalSpace W]

def JointProbe (F:I→Set W) : Set ((I→Bool)×W) :=
  {z|∀i,z.1 i=true→z.2∈F i}

theorem jointProbe_closed (F:I→Set W) (hF:∀i,IsClosed (F i)) :
    IsClosed (JointProbe F) := by
  have he:JointProbe F=⋂i,({z:((I→Bool)×W)|z.1 i=false} ∪ Prod.snd ⁻¹' F i) := by
    ext z
    simp only [JointProbe,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_union,Set.mem_preimage]
    constructor
    · intro h i
      cases hi:z.1 i with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h i hi)
    · intro h i hi
      rcases h i with hh|hh
      · rw [hi] at hh; contradiction
      · exact hh
  rw [he]
  apply isClosed_iInter
  intro i
  have hc : Continuous (fun z:(I→Bool)×W=>z.1 i) := (continuous_apply i).comp continuous_fst
  have hfirst:IsClosed {z:(I→Bool)×W|z.1 i=false} := by
    change IsClosed ((fun z:(I→Bool)×W=>z.1 i) ⁻¹' ({false}:Set Bool))
    exact isClosed_singleton.preimage hc
  exact hfirst.union ((hF i).preimage continuous_snd)

def finiteBits [DecidableEq I] (s:Finset I) : I→Bool := fun i=>decide (i∈s)

theorem finiteBits_tendsto [DecidableEq I] :
    Tendsto (finiteBits (I:=I)) atTop (𝓝 (fun _=>true)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he:(fun s:Finset I=>finiteBits s i)=ᶠ[atTop] (fun _=>true) := by
    filter_upwards [eventually_ge_atTop ({i}:Finset I)] with s hs
    apply decide_eq_true
    exact hs (Finset.mem_singleton_self i)
  exact (Filter.tendsto_congr' he).mpr tendsto_const_nhds

omit [TopologicalSpace W] in
theorem all_finite_bits_project (F:I→Set W)
    (hfin:∀u:Finset I,(⋂i∈u,F i).Nonempty)
    [DecidableEq I] (s:Finset I) : finiteBits s∈Prod.fst '' JointProbe F := by
  obtain ⟨w,hw⟩:=hfin s
  refine ⟨(finiteBits s,w),?_,rfl⟩
  intro i hi
  exact Set.mem_iInter₂.mp hw i (of_decide_eq_true hi)

omit [TopologicalSpace W] in
theorem all_true_not_project (F:I→Set W) (hglob:⋂i,F i=∅) :
    (fun _=>true)∉Prod.fst '' JointProbe F := by
  rintro ⟨z,hz,he⟩
  have hw:z.2∈⋂i,F i := Set.mem_iInter.mpr (fun i=>hz i (congrFun he i))
  rw [hglob] at hw
  exact hw

omit [TopologicalSpace W] in
theorem fip_projection_not_closed (F:I→Set W)
    (hfin:∀u:Finset I,(⋂i∈u,F i).Nonempty) (hglob:⋂i,F i=∅) :
    ¬IsClosed (Prod.fst '' JointProbe F) := by
  classical
  intro h
  exact all_true_not_project F hglob (h.mem_of_tendsto finiteBits_tendsto
    (Filter.Eventually.of_forall (all_finite_bits_project F hfin)))

theorem boolean_projection_compactness_iff :
    CompactSpace W ↔
    ∀ (I:Type u) (C:Set ((I→Bool)×W)),IsClosed C→IsClosed (Prod.fst '' C) := by
  constructor
  · intro h I C hc
    letI:CompactSpace W:=h
    exact isClosedMap_fst_of_compactSpace C hc
  · intro h
    refine ⟨(isCompact_iff_finite_subfamily_closed).mpr ?_⟩
    intro I F hF h0
    have hg:⋂i,F i=∅ := by simpa using h0
    by_contra! hfin
    have hf:∀u:Finset I,(⋂i∈u,F i).Nonempty := by
      intro u
      simpa using hfin u
    exact fip_projection_not_closed F hf hg (h I _ (jointProbe_closed F hF))

end BooleanProjections
end AdmissibleSpace
namespace AdmissibleSpace
open Set
section SignedEvidence
variable {E X : Type*} [TopologicalSpace X]
variable (P:E→Set X) (A:Set X)

theorem finite_signed_exact (hc:IsCompact A) (hp:∀e,IsClopen (P e)) (S:Set E) :
    (∀F:Finset E,∃x∈A,∀e∈F,(e∈marks P x↔e∈S)) ↔
    ∃x∈A,marks P x=S := by
  classical
  constructor
  · intro h
    let Q:E→Set X:=fun e=>if e∈S then P e else (P e)ᶜ
    have hq:∀e,IsClosed (Q e):=by
      intro e
      by_cases he:e∈S
      · simpa [Q,he] using (hp e).isClosed
      · simpa [Q,he] using (hp e).isOpen.isClosed_compl
    have hf:FinitelyExtendible Q A Set.univ := by
      intro F _
      obtain ⟨x,hx,hF⟩:=h F
      refine ⟨x,hx,?_⟩
      intro e he
      change x∈Q e
      by_cases hs:e∈S
      · simpa [Q,hs] using (hF e he).mpr hs
      · have hn:x∉P e:=fun hxp=>hs ((hF e he).mp hxp)
        simpa [Q,hs] using hn
    obtain ⟨x,hx,ha⟩:=(finite_positive_exact Q A hc hq Set.univ).mp hf
    refine ⟨x,hx,?_⟩
    ext e
    have he:x∈Q e:=ha (Set.mem_univ e)
    by_cases hs:e∈S
    · simp [marks,hs,Q] at he ⊢
      exact he
    · simp [marks,hs,Q] at he ⊢
      exact he
  · rintro ⟨x,hx,hs⟩ F
    exact ⟨x,hx,fun e _=>by rw [hs]⟩

def PositiveCert (B:Set X) (F:Finset E) : Prop :=
  ∀y∈A,(↑F:Set E)⊆marks P y→y∈B

theorem upward_truth_has_positive_support
    (B:Set X) (hc:IsCompact A) (hb:IsOpen B) (hp:∀e,IsClosed (P e))
    (hup:∀x∈A,∀y∈A,marks P x⊆marks P y→x∈B→y∈B)
    (x:X) (hx:x∈A∩B) :
    ∃F:Finset E,(↑F:Set E)⊆marks P x∧PositiveCert P A B F := by
  classical
  by_contra! h
  have hf:FinitelyExtendible P (A\B) (marks P x) := by
    intro F hF
    have hn:=h F hF
    unfold PositiveCert at hn
    push Not at hn
    obtain ⟨y,hy,hs,hny⟩:=hn
    exact ⟨y,⟨hy,hny⟩,hs⟩
  obtain ⟨y,hy,hs⟩:=(finite_positive_exact P (A\B) (hc.diff hb) hp _).mp hf
  exact hy.2 (hup x hx.1 y hy.1 hs hx.2)

theorem clopen_upward_uniform_positive_support
    (B:Set X) (hc:IsCompact A) (hb:IsClopen B) (hp:∀e,IsClopen (P e))
    (hup:∀x∈A,∀y∈A,marks P x⊆marks P y→x∈B→y∈B) :
    ∃G:Finset (Finset E),(∀F∈G,PositiveCert P A B F)∧
      ∀x∈A,(x∈B↔∃F∈G,(↑F:Set E)⊆marks P x) := by
  classical
  let T:Type _ := {F:Finset E // PositiveCert P A B F}
  have hcov:A∩B⊆⋃t:T,containsFinite P t.val := by
    intro x hx
    obtain ⟨F,hF,hd⟩:=upward_truth_has_positive_support P A B hc hb.isOpen
      (fun e=>(hp e).isClosed) hup x hx
    exact Set.mem_iUnion.mpr ⟨⟨F,hd⟩,(containsFinite_iff P F x).mpr hF⟩
  obtain ⟨G,hG⟩:=(hc.inter_right hb.isClosed).elim_finite_subcover
    (fun t:T=>containsFinite P t.val)
    (fun t=>containsFinite_open P (fun e=>(hp e).isOpen) t.val) hcov
  refine ⟨G.image Subtype.val,?_,?_⟩
  · intro F hF
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hF
    exact t.property
  · intro x hx
    constructor
    · intro hb'
      obtain ⟨t,ht,hx'⟩:=Set.mem_iUnion₂.mp (hG ⟨hx,hb'⟩)
      exact ⟨t.val,Finset.mem_image.mpr ⟨t,ht,rfl⟩,(containsFinite_iff P t.val x).mp hx'⟩
    · rintro ⟨F,hF,hsub⟩
      obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hF
      exact t.property x hx hsub

def DiffPair (B:Set X) : Set (X×X) :=
  (B×ˢ Bᶜ) ∪ (Bᶜ×ˢ B)

omit [TopologicalSpace X] in
theorem diffPair_iff (B:Set X) (x y:X) :
    (x,y)∈DiffPair B↔¬(x∈B↔y∈B) := by
  classical
  simp [DiffPair]
  tauto

theorem diffPair_open (B:Set X) (h:IsClopen B) : IsOpen (DiffPair B) :=
  (h.isOpen.prod h.isClosed.isOpen_compl).union (h.isClosed.isOpen_compl.prod h.isOpen)

theorem diffPair_closed (B:Set X) (h:IsClopen B) : IsClosed (DiffPair B) :=
  (h.isClosed.prod h.isOpen.isClosed_compl).union (h.isOpen.isClosed_compl.prod h.isClosed)

theorem finite_readout_support
    (B:Set X) (hc:IsCompact A) (hb:IsClopen B) (hp:∀e,IsClopen (P e))
    (hgrade:∀x∈A,∀y∈A,(∀e,x∈P e↔y∈P e)→(x∈B↔y∈B)) :
    ∃F:Finset E,∀x∈A,∀y∈A,(∀e∈F,x∈P e↔y∈P e)→(x∈B↔y∈B) := by
  classical
  let C: Set (X×X) := (A×ˢ A)∩DiffPair B
  have hC:IsCompact C := (hc.prod hc).inter_right (diffPair_closed B hb)
  have hcov:C⊆⋃e,DiffPair (P e) := by
    intro z hz
    by_contra! h
    have hh:∀e,z.1∈P e↔z.2∈P e := by
      intro e
      by_contra hn
      exact h (Set.mem_iUnion.mpr ⟨e,(diffPair_iff (P e) z.1 z.2).mpr hn⟩)
    exact (diffPair_iff B z.1 z.2).mp hz.2 (hgrade _ hz.1.1 _ hz.1.2 hh)
  obtain ⟨F,hF⟩:=hC.elim_finite_subcover (fun e=>DiffPair (P e))
    (fun e=>diffPair_open (P e) (hp e)) hcov
  refine ⟨F,?_⟩
  intro x hx y hy hxy
  by_contra hn
  obtain ⟨e,he,hsep⟩:=Set.mem_iUnion₂.mp (hF ⟨⟨hx,hy⟩,(diffPair_iff B x y).mpr hn⟩)
  exact (diffPair_iff (P e) x y).mp hsep (hxy e he)

end SignedEvidence
end AdmissibleSpace
namespace AdmissibleSpace
open Set Filter
open scoped Topology
section FiniteCompletion
variable {I J : Type*}

def agreesOn (F:Finset I) (x y:I→Bool) : Prop :=
  ∀i∈F,x i=y i

theorem closure_exact_finite_patterns (A:Set (I→Bool)) (x:I→Bool) :
    x∈closure A↔∀F:Finset I,∃y∈A,agreesOn F x y := by
  classical
  constructor
  · intro h F
    let U:Set (I→Bool):=⋂i∈F,{y|x i=y i}
    have hU:IsOpen U := by
      apply isOpen_biInter_finset
      intro i _
      have he : {y:I→Bool|x i=y i}=(fun y:I→Bool=>y i) ⁻¹' {x i} := by
        ext y
        simp [eq_comm]
      rw [he]
      exact (isOpen_discrete {x i}).preimage (continuous_apply i)
    have hx:x∈U := Set.mem_iInter₂.mpr (fun _ _=>rfl)
    obtain ⟨y,hy,hyA⟩:=(mem_closure_iff.mp h) U hU hx
    exact ⟨y,hyA,Set.mem_iInter₂.mp hy⟩
  · intro h
    choose y hy hmatching using h
    have ht:Tendsto y atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have he:(fun F:Finset I=>y F i)=ᶠ[atTop](fun _=>x i) := by
        filter_upwards [eventually_ge_atTop ({i}:Finset I)] with F hF
        exact (hmatching F i (hF (Finset.mem_singleton_self i))).symm
      exact (Filter.tendsto_congr' he).mpr tendsto_const_nhds
    exact isClosed_closure.mem_of_tendsto ht (Filter.Eventually.of_forall (fun F=>subset_closure (hy F)))

theorem actual_closed_iff_finite_pattern_complete (A:Set (I→Bool)) :
    IsClosed A ↔ ∀x:I→Bool,(∀F:Finset I,∃y∈A,agreesOn F x y)→x∈A := by
  constructor
  · intro h x hx
    have he:closure A=A:=h.closure_eq
    rw [←he]
    exact (closure_exact_finite_patterns A x).mpr hx
  · intro h
    have he:closure A=A := by
      apply Set.Subset.antisymm
      · intro x hx
        exact h x ((closure_exact_finite_patterns A x).mp hx)
      · exact subset_closure
    rw [←he]
    exact isClosed_closure

theorem finite_observation_supported_extension
    (A:Set (I→Bool)) (B:Set (J→Bool)) (f:A→(J→Bool)) (hf:∀x:A,f x∈B)
    (S:J→Finset I)
    (hs:∀j:J,∀x y:A,agreesOn (S j) x.val y.val→f x j=f y j) :
    ∃g: ↥(closure A) → (J→Bool),
      (∀x:closure A,g x∈closure B) ∧
      (∀x:A,g ⟨x.val,subset_closure x.property⟩=f x)∧
      (∀j:J,∀ (x y : ↥(closure A)), agreesOn (S j) x.val y.val → g x j = g y j) := by
  classical
  have hm:∀x:closure A,∀j:J,∃y:A,agreesOn (S j) x.val y.val := by
    intro x j
    obtain ⟨y,hy,he⟩:=(closure_exact_finite_patterns A x.val).mp x.property (S j)
    exact ⟨⟨y,hy⟩,he⟩
  choose w hw using hm
  let g:↥(closure A) → (J→Bool):=fun x j=>f (w x j) j
  refine ⟨g,?_,?_,?_⟩
  · intro x
    apply (closure_exact_finite_patterns B (g x)).mpr
    intro F
    obtain ⟨y,hy,hxy⟩:=(closure_exact_finite_patterns A x.val).mp x.property (F.biUnion S)
    let ya:A:=⟨y,hy⟩
    refine ⟨f ya,hf ya,?_⟩
    intro j hj
    change f (w x j) j=f ya j
    apply hs j
    intro i hi
    exact (hw x j i hi).symm.trans
      (hxy i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩))
  · intro x
    funext j
    apply hs j
    intro i hi
    exact (hw ⟨x.val,subset_closure x.property⟩ j i hi).symm
  · intro j x y hxy
    apply hs j
    intro i hi
    exact (hw x j i hi).symm.trans ((hxy i hi).trans (hw y j i hi))

theorem finite_supported_extension_unique
    (A:Set (I→Bool)) (g h:↥(closure A) → (J→Bool)) (S T:J→Finset I)
    (hg:∀j:J,∀ (x y : ↥(closure A)), agreesOn (S j) x.val y.val → g x j = g y j)
    (hh:∀j:J,∀ (x y : ↥(closure A)), agreesOn (T j) x.val y.val → h x j = h y j)
    (he:∀x:A,g ⟨x.val,subset_closure x.property⟩=h ⟨x.val,subset_closure x.property⟩) :
    g=h := by
  classical
  funext x j
  obtain ⟨y,hy,hm⟩:=(closure_exact_finite_patterns A x.val).mp x.property ((S j)∪(T j))
  let z:closure A:=⟨y,subset_closure hy⟩
  have hS:agreesOn (S j) x.val z.val:=fun i hi=>hm i (Finset.mem_union_left _ hi)
  have hT:agreesOn (T j) x.val z.val:=fun i hi=>hm i (Finset.mem_union_right _ hi)
  exact (hg j x z hS).trans ((congrFun (he ⟨y,hy⟩) j).trans (hh j x z hT).symm)

end FiniteCompletion
end AdmissibleSpace
namespace AdmissibleSpace
open Set Filter
open scoped Topology
section SharpExamples

def oneHot (n:ℕ) : ℕ→Bool := fun i=>decide (i=n)

def oneChoice : Set (ℕ→Bool) := {x|∀i j,x i=true→x j=true→i=j}

def choiceProbe (n:ℕ):Set (ℕ→Bool) := {x|x n=true}

theorem oneChoice_closed : IsClosed oneChoice := by
  classical
  apply (actual_closed_iff_finite_pattern_complete oneChoice).mpr
  intro x hx i j hi hj
  obtain ⟨y,hy,hm⟩:=hx ({i,j}:Finset ℕ)
  exact hy i j ((hm i (by simp)).symm.trans hi) ((hm j (by simp)).symm.trans hj)

theorem oneHot_is_maximal (n:ℕ) :
    oneHot n∈maximalRecords choiceProbe oneChoice := by
  refine ⟨?_,?_⟩
  · intro i j hi hj
    exact (of_decide_eq_true hi).trans (of_decide_eq_true hj).symm
  · intro y hy hsub i hi
    have hn:n∈marks choiceProbe (oneHot n):=by simp [marks,choiceProbe,oneHot]
    have he:i=n:=hy i n hi (hsub hn)
    simp [marks,choiceProbe,oneHot,he]

theorem zero_not_maximal : (fun _=>false:ℕ→Bool)∉maximalRecords choiceProbe oneChoice := by
  intro h
  have he:0∈marks choiceProbe (oneHot 0):=by simp [marks,choiceProbe,oneHot]
  have hs:marks choiceProbe (fun _=>false)⊆marks choiceProbe (oneHot 0):=by
    intro i hi
    change false=true at hi
    contradiction
  have hz:=h.2 (oneHot 0) (oneHot_is_maximal 0).1 hs he
  change false=true at hz
  contradiction

theorem oneHot_tendsto_zero : Tendsto oneHot atTop (𝓝 (fun _=>false)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he:(fun n:ℕ=>oneHot n i)=ᶠ[atTop](fun _=>false) := by
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    have hne:i≠n:=by omega
    simp [oneHot,hne]
  exact (Filter.tendsto_congr' he).mpr tendsto_const_nhds

theorem actual_max_layer_not_closed :
    ¬IsClosed (maximalRecords choiceProbe oneChoice) := by
  intro h
  exact zero_not_maximal (h.mem_of_tendsto oneHot_tendsto_zero
    (Filter.Eventually.of_forall oneHot_is_maximal))

theorem each_finite_exclusion_has_maximum (F:Finset ℕ) :
    ∃x∈maximalRecords choiceProbe oneChoice,∀n∈F,x n=false := by
  obtain ⟨n,_,hn⟩:=Set.infinite_univ.exists_notMem_finset F
  refine ⟨oneHot n,oneHot_is_maximal n,?_⟩
  intro i hi
  have hne:i≠n:=by
    intro h
    rw [h] at hi
    exact hn hi
  simp [oneHot,hne]

theorem no_maximum_satisfies_all_exclusions :
    ¬∃x∈maximalRecords choiceProbe oneChoice,∀n,x n=false := by
  rintro ⟨x,hx,h⟩
  have he:x=fun _=>false := funext h
  exact zero_not_maximal (he ▸ hx)

theorem no_invariant_pair_of_three :
    ¬∃F:Finset (Fin 3),F.card=2∧∀i:Fin 3,i∈F↔i+1∈F := by decide

end SharpExamples

section Cofinality
variable {X Y E F : Type*} (p:X→Set E) (q:Y→Set F)
theorem greatest_transport_iff_cofinal (t:X→Y) (x:X)
    (hg:∀z:X,p z⊆p x)
    (hm:∀a b:X,p a⊆p b→q (t a)⊆q (t b)) :
    (∀y:Y,q y⊆q (t x))↔∀y:Y,∃z:X,q y⊆q (t z) := by
  constructor
  · intro h y
    exact ⟨x,h y⟩
  · intro h y
    obtain ⟨z,hz⟩:=h y
    exact hz.trans (hm z x (hg z))
end Cofinality

end AdmissibleSpace
namespace AdmissibleSpace
open Set Filter
open scoped Topology
section ClosedJoint
variable {X Y Z I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem joint_closed_constraints_exact [CompactSpace X] (C:I→Set X)
    (hc:∀i,IsClosed (C i)) :
    (⋂i,C i).Nonempty↔∀F:Finset I,(⋂i∈F,C i).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩ F
    exact ⟨x,Set.mem_iInter₂.mpr (fun i _=>Set.mem_iInter.mp hx i)⟩
  · intro h
    obtain ⟨x,_,hx⟩:=isCompact_univ.inter_iInter_nonempty C hc
      (fun F=>by simpa using h F)
    exact ⟨x,hx⟩

def relCompose (R:Set (X×Y)) (S:Set (Y×Z)) : Set (X×Z) :=
  {z|∃y,(z.1,y)∈R∧(y,z.2)∈S}

theorem compact_middle_relCompose_closed [CompactSpace Y]
    (R:Set (X×Y)) (S:Set (Y×Z)) (hR:IsClosed R) (hS:IsClosed S) :
    IsClosed (relCompose R S) := by
  let f:((X×Z)×Y)→X×Y:=fun z=>(z.1.1,z.2)
  let g:((X×Z)×Y)→Y×Z:=fun z=>(z.2,z.1.2)
  have hf:Continuous f := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hg:Continuous g := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have hC:IsClosed (f ⁻¹' R∩g ⁻¹' S) := (hR.preimage hf).inter (hS.preimage hg)
  have he:Prod.fst '' (f ⁻¹' R∩g ⁻¹' S)=relCompose R S := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,hp.1,hp.2⟩
    · rintro ⟨y,hyR,hyS⟩
      exact ⟨(z,y),⟨hyR,hyS⟩,rfl⟩
  rw [←he]
  exact isClosedMap_fst_of_compactSpace _ hC

theorem relational_middle_witness_closed (R:Set (X×Y)) (S:Set (Y×Z))
    (hR:IsClosed R) (hS:IsClosed S) (x:X) (z:Z) :
    IsClosed {y:Y|(x,y)∈R∧(y,z)∈S} := by
  change IsClosed ((fun y:Y=>(x,y)) ⁻¹' R∩(fun y:Y=>(y,z)) ⁻¹' S)
  exact (hR.preimage (continuous_const.prodMk continuous_id)).inter
    (hS.preimage (continuous_id.prodMk continuous_const))

end ClosedJoint

section WinnerClosed
variable {Ω U V : Type*} [TopologicalSpace Ω] [TopologicalSpace U] [TopologicalSpace V]

def loserSet (L:Ω→Set V) (O:Set ((Ω×U)×V)) : Set (Ω×U) :=
  {p|∃y∈L p.1,(p,y)∈O}

theorem lower_hit_open_loser (L:Ω→Set V)
    (hhit:∀W:Set V,IsOpen W→IsOpen {w:Ω|∃y∈L w,y∈W})
    (O:Set ((Ω×U)×V)) (ho:IsOpen O) :
    IsOpen (loserSet (U:=U) L O) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨y,hy,hyO⟩:=hp
  obtain ⟨A,B,hA,hB,hpA,hyB,hsub⟩:=isOpen_prod_iff.mp ho p y hyO
  let H:Set Ω:={w|∃y∈L w,y∈B}
  have hH:IsOpen H:=hhit B hB
  have hh:IsOpen (A∩Prod.fst ⁻¹' H):=hA.inter (hH.preimage continuous_fst)
  apply Filter.mem_of_superset (hh.mem_nhds ⟨hpA,⟨y,hy,hyB⟩⟩)
  intro q hq
  obtain ⟨z,hz,hzB⟩:=hq.2
  exact ⟨z,hz,hsub ⟨hq.1,hzB⟩⟩

def winnerGraph (F:Set (Ω×U)) (L:Ω→Set V) (R:Set ((Ω×U)×V)) : Set (Ω×U) :=
  {p|p∈F∧∀y∈L p.1,(p,y)∈R}

theorem lower_hit_winner_graph_closed
    (F:Set (Ω×U)) (L:Ω→Set V) (R:Set ((Ω×U)×V))
    (hF:IsClosed F) (hR:IsClosed R)
    (hhit:∀W:Set V,IsOpen W→IsOpen {w:Ω|∃y∈L w,y∈W}) :
    IsClosed (winnerGraph F L R) := by
  have he:winnerGraph F L R=F∩(loserSet L Rᶜ)ᶜ := by
    ext p
    simp [winnerGraph,loserSet]
  rw [he]
  exact hF.inter ((lower_hit_open_loser L hhit Rᶜ hR.isOpen_compl).isClosed_compl)

end WinnerClosed
end AdmissibleSpace
