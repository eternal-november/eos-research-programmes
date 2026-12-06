import Mathlib

namespace CommonObservable
open Set Classical
noncomputable section

section Trace
variable {I M O : Type*}

def trace (X:I→ Set M) (f:I→ M→ O) (i:I) : Set O := f i '' X i

def Joint (X:I→ Set M) (f:I→ M→ O) (a:I→ M) : Prop :=
  (∀ i,a i∈X i) ∧ ∀ i j,f i (a i)=f j (a j)

def Retained (X:I→ Set M) (f:I→ M→ O) (i:I) (x:M) : Prop :=
  ∃ a:I→ M,Joint X f a∧a i=x

def AllRetained (X:I→ Set M) (f:I→ M→ O) : Prop :=
  ∀ i x,x∈X i→ Retained X f i x

theorem retained_local (X:I→ Set M) (f:I→ M→ O) (i:I) (x:M)
    (h:Retained X f i x) : x∈X i := by
  rcases h with ⟨a,ha,hax⟩
  rw [←hax]; exact ha.1 i

theorem retained_traces (X:I→ Set M) (f:I→ M→ O) (i:I) (x:M)
    (h:Retained X f i x) : ∀ j,f i x∈trace X f j := by
  rcases h with ⟨a,ha,hax⟩
  intro j
  refine ⟨a j,ha.1 j,?_⟩
  rw [←hax]; exact (ha.2 i j).symm

theorem actual_lift_from_traces (X:I→ Set M) (f:I→ M→ O) (i:I) (x:M)
    (hx:x∈X i) (h:∀j,f i x∈trace X f j) :
    Retained X f i x := by
  classical
  let a : I→ M := fun j=>if j=i then x else Classical.choose (h j)
  have ha : ∀ j,a j∈X j := by
    intro j
    by_cases hj:j=i
    · subst j; simp [a,hx]
    · simpa [a,hj] using (Classical.choose_spec (h j)).1
  have hb : ∀ j,f j (a j)=f i x := by
    intro j
    by_cases hj:j=i
    · subst j; simp [a]
    · simpa [a,hj] using (Classical.choose_spec (h j)).2
  exact ⟨a,⟨ha,fun j k=>(hb j).trans (hb k).symm⟩,by simp [a]⟩

theorem retained_iff_trace (X:I→ Set M) (f:I→ M→ O) (i:I) (x:M) :
    Retained X f i x ↔ x∈X i∧∀j,f i x∈trace X f j := by
  exact ⟨fun h=>⟨retained_local X f i x h,retained_traces X f i x h⟩,
    fun h=>actual_lift_from_traces X f i x h.1 h.2⟩

theorem all_retained_iff (X:I→ Set M) (f:I→ M→ O) :
    AllRetained X f ↔ ∀i j,trace X f i=trace X f j := by
  constructor
  · intro h i j
    apply Set.Subset.antisymm
    · rintro z ⟨x,hx,rfl⟩
      exact retained_traces X f i x (h i x hx) j
    · rintro z ⟨x,hx,rfl⟩
      exact retained_traces X f j x (h j x hx) i
  · intro h i x hx
    apply actual_lift_from_traces X f i x hx
    intro j
    rw [←h i j]
    exact ⟨x,hx,rfl⟩

theorem local_missing_trace (X:I→ Set M) (f:I→ M→ O) (i j:I) (x:M)
    (h:f i x∉trace X f j) : ¬Retained X f i x :=
  fun h' => h (retained_traces X f i x h' j)

theorem trace_conservative_coarsens {P:Type*} (X:I→ Set M) (f:I→ M→ O)
    (g:O→ P) (h:AllRetained X f) :
    AllRetained X (fun i=>g∘f i) := by
  intro i x hx
  rcases h i x hx with ⟨a,ha,hax⟩
  exact ⟨a,⟨ha.1,fun j k=>congrArg g (ha.2 j k)⟩,hax⟩

theorem additional_constraints_cannot_repair
    (X:I→ Set M) (f:I→ M→ O) (P:(I→ M)→ Prop)
    (h:∀i x,x∈X i→∃a,Joint X f a∧P a∧a i=x) :
    AllRetained X f := by
  intro i x hx
  rcases h i x hx with ⟨a,ha,_,hax⟩
  exact ⟨a,ha,hax⟩

end Trace

section Graph
variable {I M:Type*} (E:I→ I→ Prop) (R:I→ I→ M→ M→ Prop)

def Good (X:I→ Set M) (a:I→ M) : Prop :=
  (∀i,a i∈X i)∧∀i j,E i j→ R i j (a i) (a j)

def trim (X:I→ Set M) (i:I) : Set M :=
  {x|x∈X i∧∀j,E i j→∃y∈X j,R i j x y}

theorem trim_le (X:I→ Set M) : ∀i,trim E R X i ⊆ X i :=
  fun _ _ h=>h.1

theorem trim_mono (X Y:I→ Set M) (h:∀i,X i⊆Y i) :
    ∀i,trim E R X i⊆trim E R Y i := by
  intro i x hx
  refine ⟨h i hx.1,?_⟩
  intro j hij
  rcases hx.2 j hij with ⟨y,hy,hxy⟩
  exact ⟨y,h j hy,hxy⟩

theorem good_trim_iff (X:I→ Set M) (a:I→ M) :
    Good E R X a ↔ Good E R (trim E R X) a := by
  constructor
  · intro h
    exact ⟨fun i=>⟨h.1 i,fun j hij=>⟨a j,h.1 j,h.2 i j hij⟩⟩,h.2⟩
  · intro h
    exact ⟨fun i=>(h.1 i).1,h.2⟩

def stages (X:I→ Set M) : Nat→ I→ Set M
  | 0 => X
  | n+1 => trim E R (stages X n)

theorem stages_decreasing (X:I→ Set M) (n:Nat) :
    ∀i,stages E R X (n+1) i⊆stages E R X n i :=
  trim_le E R (stages E R X n)

theorem good_stages (X:I→ Set M) (a:I→ M) (h:Good E R X a) :
    ∀n,Good E R (stages E R X n) a := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact (good_trim_iff E R _ a).mp ih

def limit (X:I→ Set M) (i:I) : Set M :=
  {x|∀n,x∈stages E R X n i}

theorem good_limit (X:I→ Set M) (a:I→ M) :
    Good E R X a ↔ Good E R (limit E R X) a := by
  constructor
  · intro h
    exact ⟨fun i n=>(good_stages E R X a h n).1 i,h.2⟩
  · intro h
    exact ⟨fun i=>h.1 i 0,h.2⟩

theorem fixed_subfamily_le_limit (X Y:I→ Set M)
    (h:∀i,Y i⊆X i) (hf:trim E R Y=Y) :
    ∀i,Y i⊆limit E R X i := by
  have h' : ∀n i,Y i⊆stages E R X n i := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro i
      rw [←hf]
      exact trim_mono E R Y (stages E R X n) (by simpa only [hf] using ih) i
  exact fun i x hx n=>h' n i hx

-- Compactness of the actual nested closed matching fibers supplies this
-- simultaneous-witness property, not merely independent finite matches.
def NestedWitness (X:I→ Set M) : Prop :=
  ∀ i j x,(∀ n,∃y∈stages E R X n j,R i j x y) →
       ∃y∈limit E R X j,R i j x y

theorem limit_fixed (X:I→ Set M) (h:NestedWitness E R X) :
    trim E R (limit E R X)=limit E R X := by
  funext i
  ext x
  constructor
  · exact fun hx=>hx.1
  · intro hx
    refine ⟨hx,?_⟩
    intro j hij
    apply h i j x
    intro n
    exact (hx (n+1)).2 j hij

theorem greatest_limit (X:I→ Set M) (h:NestedWitness E R X) :
    trim E R (limit E R X)=limit E R X ∧
      (∀Y:I→ Set M,(∀i,Y i⊆X i)→trim E R Y=Y→∀i,Y i⊆limit E R X i) :=
  ⟨limit_fixed E R X h,fun Y hY hf=>fixed_subfamily_le_limit E R X Y hY hf⟩

end Graph

section Tree
variable {M:Type*}
inductive BTree (M:Type*) where
  | leaf (X:Set M)
  | branch (X:Set M) (l r:BTree M) (Rl Rr:M→ M→ Prop)

def Assignment : BTree M→ Type _
  | .leaf _ => M
  | .branch _ l r _ _ => M×Assignment l×Assignment r

def root : (t:BTree M)→ Assignment t→ M
  | .leaf _, a=>a
  | .branch _ _ _ _ _, a=>a.1

def TreeValid : (t:BTree M)→ Assignment t→ Prop
  | .leaf X, a=>a∈X
  | .branch X l r Rl Rr, a=>
      a.1∈X ∧ TreeValid l a.2.1 ∧ TreeValid r a.2.2 ∧
                  Rl a.1 (root l a.2.1) ∧ Rr a.1 (root r a.2.2)

def TreeProfile : BTree M→ Set M
  | .leaf X => X
  | .branch X l r Rl Rr =>
      {x|x∈X∧(∃y∈TreeProfile l,Rl x y)∧(∃z∈TreeProfile r,Rr x z)}

theorem tree_profile_iff_actual (t:BTree M) (x:M) :
    x∈TreeProfile t ↔ ∃a:Assignment t,TreeValid t a∧root t a=x := by
  induction t generalizing x with
  | leaf X =>
    constructor
    · intro h
      exact ⟨x,h,rfl⟩
    · rintro ⟨a,ha,hax⟩
      change a=x at hax
      subst a; exact ha
  | branch X l r Rl Rr ihl ihr =>
    constructor
    · rintro ⟨hx,⟨y,hy,hxy⟩,⟨z,hz,hxz⟩⟩
      obtain ⟨a,ha,har⟩ := (ihl y).mp hy
      obtain ⟨b,hb,hbr⟩ := (ihr z).mp hz
      refine ⟨(x,a,b),⟨hx,ha,hb,?_,?_⟩,rfl⟩
      · rw [har]; exact hxy
      · rw [hbr]; exact hxz
    · rintro ⟨a,ha,hax⟩
      change a.1=x at hax
      obtain ⟨hx,hl,hr,hRl,hRr⟩ := ha
      rw [←hax]
      exact ⟨hx,⟨root l a.2.1,(ihl _).mpr ⟨a.2.1,hl,rfl⟩,hRl⟩,
                ⟨root r a.2.2,(ihr _).mpr ⟨a.2.2,hr,rfl⟩,hRr⟩⟩

theorem tree_compatible_iff_nonempty (t:BTree M) :
    (TreeProfile t).Nonempty ↔ ∃a:Assignment t,TreeValid t a := by
  constructor
  · rintro ⟨x,hx⟩
    rcases (tree_profile_iff_actual t x).mp hx with ⟨a,ha,_⟩
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨root t a,(tree_profile_iff_actual t _).mpr ⟨a,ha,rfl⟩⟩

end Tree

section Boolean
variable {I M:Type*}

def Agree (A:Set (Set M)) (x y:M) : Prop :=
  ∀b∈A,(x∈b↔y∈b)

def Safe (X:I→ Set M) (b:Set M) : Prop :=
  ∀i j x,x∈X i→∃y∈X j,(x∈b↔y∈b)

def Conservative (X:I→ Set M) (A:Set (Set M)) : Prop :=
  ∀i j x,x∈X i→∃y∈X j,Agree A x y

def IsBA (A:Set (Set M)) : Prop :=
  Set.univ∈A ∧ (∀b∈A,bᶜ∈A)∧ (∀b∈A,∀c∈A,b∩c∈A)

theorem BA_empty (A:Set (Set M)) (h:IsBA A) : ∅∈A := by
  simpa using h.2.1 Set.univ h.1

theorem BA_union (A:Set (Set M)) (h:IsBA A) (b c:Set M)
    (hb:b∈A) (hc:c∈A) : b∪c∈A := by
  have h' := h.2.1 _ (h.2.2 _ (h.2.1 b hb) _ (h.2.1 c hc))
  have he : (bᶜ∩cᶜ)ᶜ=b∪c := by
    ext x
    simp only [Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rwa [he] at h'

theorem agree_refl (A:Set (Set M)) (x:M) : Agree A x x :=
  fun _ _=>Iff.rfl

theorem agree_symm (A:Set (Set M)) (x y:M) (h:Agree A x y) :
    Agree A y x := fun b hb=>(h b hb).symm

theorem agree_trans (A:Set (Set M)) (x y z:M)
    (h:Agree A x y) (k:Agree A y z) : Agree A x z :=
  fun b hb=>(h b hb).trans (k b hb)

theorem conservative_safe (X:I→ Set M) (A:Set (Set M)) (h:Conservative X A)
    (b:Set M) (hb:b∈A) : Safe X b := by
  intro i j x hx
  rcases h i j x hx with ⟨y,hy,hxy⟩
  exact ⟨y,hy,hxy b hb⟩

theorem conservative_mono (X:I→ Set M) (A B:Set (Set M))
    (h:A⊆B) (hb:Conservative X B) : Conservative X A := by
  intro i j x hx
  rcases hb i j x hx with ⟨y,hy,hxy⟩
  exact ⟨y,hy,fun b hba=>hxy b (h hba)⟩

theorem safe_complement (X:I→ Set M) (b:Set M) :
    Safe X b ↔ Safe X bᶜ := by
  constructor
  · intro h i j x hx
    rcases h i j x hx with ⟨y,hy,hxy⟩
    exact ⟨y,hy,by simpa only [Set.mem_compl_iff] using not_congr hxy⟩
  · intro h i j x hx
    rcases h i j x hx with ⟨y,hy,hxy⟩
    exact ⟨y,hy,by simpa only [Set.mem_compl_iff,not_not] using not_congr hxy⟩

theorem safe_univ (X:I→ Set M) (h:∀i,(X i).Nonempty) :
    Safe X Set.univ := by
  intro i j x hx
  rcases h j with ⟨y,hy⟩
  exact ⟨y,hy,by simp⟩

theorem safe_empty (X:I→ Set M) (h:∀i,(X i).Nonempty) :
    Safe X ∅ := by
  simpa using (safe_complement X Set.univ).mp (safe_univ X h)

def Cell (x:M) (s:Finset (Set M)) : Set M :=
  {y|∀b∈s,(x∈b↔y∈b)}

theorem cell_refl (x:M) (s:Finset (Set M)) : x∈Cell x s :=
  fun _ _=>Iff.rfl

theorem cell_empty (x:M) : Cell x ∅=Set.univ := by
  ext y; simp [Cell]

theorem cell_insert (x:M) (b:Set M) (s:Finset (Set M)) :
    Cell x (insert b s)= (if x∈b then b else bᶜ)∩Cell x s := by
  classical
  ext y
  by_cases h:x∈b <;> simp [Cell,h,Finset.mem_insert,forall_eq_or_imp]

theorem cell_in_algebra (A:Set (Set M)) (h:IsBA A) (x:M)
    (s:Finset (Set M)) (hs:∀b∈s,b∈A) : Cell x s∈A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [cell_empty]; exact h.1
  | insert b s hb ih =>
    rw [cell_insert]
    apply h.2.2
    · have hbA: b∈A := hs b (Finset.mem_insert_self b s)
      by_cases hxb:x∈b
      · simpa [hxb] using hbA
      · simpa [hxb] using h.2.1 b hbA
    · exact ih (fun c hc=>hs c (Finset.mem_insert_of_mem hc))

-- Finitely many matching requirements extend jointly by compactness
-- of the actual native trace set and closedness of the available tests.
def CompactGrade (X:I→ Set M) (V:Set (Set M)) : Prop :=
  ∀j A x,A⊆V →
    (∀s:Finset (Set M),(∀b∈s,b∈A) → ∃y∈X j,y∈Cell x s) →
    ∃y∈X j,Agree A x y

theorem conservative_iff_all_safe (X:I→ Set M) (V A:Set (Set M))
    (hV:CompactGrade X V) (hA:IsBA A) (hle:A⊆V) :
    Conservative X A ↔ ∀b∈A,Safe X b := by
  constructor
  · intro h b hb; exact conservative_safe X A h b hb
  · intro h i j x hx
    apply hV j A x hle
    intro s hs
    have hcell := cell_in_algebra A hA x s hs
    rcases h (Cell x s) hcell i j x hx with ⟨y,hy,hxy⟩
    exact ⟨y,hy,hxy.mp (cell_refl x s)⟩

def Single (b:Set M) : Set (Set M) :=
  {c|c=∅∨c=Set.univ∨c=b∨c=bᶜ}

theorem single_contains (b:Set M) : b∈Single b := by simp [Single]

theorem single_algebra (b:Set M) : IsBA (Single b) := by
  refine ⟨by simp [Single],?_,?_⟩
  · intro c hc
    change c=∅∨c=Set.univ∨c=b∨c=bᶜ at hc
    rcases hc with h|h|h|h <;> subst c <;> simp [Single]
  · intro c hc d hd
    change c=∅∨c=Set.univ∨c=b∨c=bᶜ at hc
    change d=∅∨d=Set.univ∨d=b∨d=bᶜ at hd
    rcases hc with h|h|h|h <;> subst c <;>
      rcases hd with k|k|k|k <;> subst d <;> simp [Single]

theorem single_available (V:Set (Set M)) (h:IsBA V) (b:Set M)
    (hb:b∈V) : Single b⊆V := by
  intro c hc
  rcases hc with h'|h'|h'|h' <;> subst c
  · exact BA_empty V h
  · exact h.1
  · exact hb
  · exact h.2.1 _ hb

theorem single_conservative (X:I→ Set M) (b:Set M) (h:Safe X b) :
    Conservative X (Single b) := by
  intro i j x hx
  rcases h i j x hx with ⟨y,hy,hxy⟩
  refine ⟨y,hy,?_⟩
  intro c hc
  rcases hc with h'|h'|h'|h' <;> subst c
  · simp
  · simp
  · exact hxy
  · exact not_congr hxy

def SafeSet (X:I→ Set M) (V:Set (Set M)) : Set (Set M) :=
  {b|b∈V∧Safe X b}

def Greatest (X:I→ Set M) (V A:Set (Set M)) : Prop :=
  IsBA A∧A⊆V∧Conservative X A∧
       ∀B,IsBA B→ B⊆V→ Conservative X B→ B⊆A

theorem greatest_eq_safe (X:I→ Set M) (V A:Set (Set M)) (hV:IsBA V)
    (h:Greatest X V A) : A=SafeSet X V := by
  apply Set.Subset.antisymm
  · intro b hb
    exact ⟨h.2.1 hb,conservative_safe X A h.2.2.1 b hb⟩
  · intro b hb
    exact h.2.2.2 (Single b) (single_algebra b)
      (single_available V hV b hb.1) (single_conservative X b hb.2)
      (single_contains b)

theorem safe_set_isBA (X:I→ Set M) (V:Set (Set M)) (hV:IsBA V)
    (hn:∀i,(X i).Nonempty)
    (hm:∀b∈SafeSet X V,∀c∈SafeSet X V,b∩c∈SafeSet X V) :
    IsBA (SafeSet X V) :=
  ⟨⟨hV.1,safe_univ X hn⟩,
   fun b hb=>⟨hV.2.1 b hb.1,(safe_complement X b).mp hb.2⟩,hm⟩

theorem greatest_iff_meet_closed (X:I→ Set M) (V:Set (Set M))
    (hV:IsBA V) (hn:∀i,(X i).Nonempty) (hc:CompactGrade X V) :
    (∃A,Greatest X V A) ↔
      ∀b∈SafeSet X V,∀c∈SafeSet X V,b∩c∈SafeSet X V := by
  constructor
  · rintro ⟨A,hA⟩
    have he := greatest_eq_safe X V A hV hA
    rw [←he]; exact hA.1.2.2
  · intro hm
    let A := SafeSet X V
    have hba : IsBA A := safe_set_isBA X V hV hn hm
    have hle : A⊆V := fun _ hb=>hb.1
    refine ⟨A,hba,hle,(conservative_iff_all_safe X V A hc hba hle).mpr
                         (fun _ hb=>hb.2),?_⟩
    intro B hB hBV hBC b hb
    exact ⟨hBV hb,conservative_safe X B hBC b hb⟩

theorem unsafe_meet_forbids_greatest (X:I→ Set M) (V:Set (Set M))
    (hV:IsBA V) (b c:Set M) (hb:b∈SafeSet X V) (hc:c∈SafeSet X V)
    (hbad:¬Safe X (b∩c)) : ¬∃A,Greatest X V A := by
  rintro ⟨A,hA⟩
  have he := greatest_eq_safe X V A hV hA
  have hb' : b∈A := he.symm ▸ hb
  have hc' : c∈A := he.symm ▸ hc
  exact hbad (conservative_safe X A hA.2.2.1 (b∩c) (hA.1.2.2 b hb' c hc'))

end Boolean

section CorrelationExample
def corrTrace : Bool→ Set (Bool×Bool)
  | false=>{x|x.1=x.2}
  | true=>{x|x.1≠x.2}
def first : Set (Bool×Bool) := {x|x.1=true}
def second : Set (Bool×Bool) := {x|x.2=true}

theorem first_safe : Safe corrTrace first := by
  intro i j x hx
  refine ⟨(x.1, if j then !x.1 else x.1), ?_, ?_⟩
  · cases j <;> cases x.1 <;> simp [corrTrace]
  · rfl

theorem second_safe : Safe corrTrace second := by
  intro i j x hx
  refine ⟨(if j then !x.2 else x.2,x.2), ?_, ?_⟩
  · cases j <;> cases x.2 <;> simp [corrTrace]
  · rfl

theorem joint_correlation_unsafe : ¬Safe corrTrace (first∩second) := by
  intro h
  obtain ⟨y,hy,hxy⟩ := h false true (true,true) (by simp [corrTrace])
  have hy' : y∈first∩second := hxy.mp (by simp [first,second])
  change y.1≠y.2 at hy
  exact hy (hy'.1.trans hy'.2.symm)

theorem no_greatest_full_boolean : ¬∃A,Greatest corrTrace Set.univ A := by
  apply unsafe_meet_forbids_greatest corrTrace Set.univ
      (by simp [IsBA]) first second ⟨by trivial,first_safe⟩
      ⟨by trivial,second_safe⟩ joint_correlation_unsafe

end CorrelationExample

section Exact
variable {M N B I : Type*}
def NewWitness (e:M→ N) (F:Set M) (H:Set N) (x:N) : Prop :=
  x∈H∧∀a∈F,e a≠x

theorem exact_iff_omits (e:M→ N) (F:Set M) (H:Set N) (hle:e ''F⊆H) :
    e ''F=H ↔ ∀x,¬NewWitness e F H x := by
  constructor
  · intro h x hx
    have hx' : x∈e ''F := h.symm ▸ hx.1
    rcases hx' with ⟨a,ha,he⟩
    exact hx.2 a ha he
  · intro h
    apply Set.Subset.antisymm hle
    intro x hx
    by_contra h'
    apply h x
    exact ⟨hx,fun a ha he=>h' ⟨a,ha,he⟩⟩

theorem old_identity_retained (e:M→ N) (he:Function.Injective e) (a b:M) :
    e a=e b ↔ a=b := ⟨fun h=>he h,congrArg e⟩

theorem finite_fiber_exact [DecidableEq N] (e:M→ N) (F:Finset M) (H:Finset N)
    (he:Function.Injective e) (hsub:F.image e⊆H) (hc:F.card=H.card) :
    F.image e=H := by
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective F he,hc]

-- Base parameter predicates of genuinely different native theories.
def projected (P:I→ B→ M→ Prop) (i:I) (b:B) : Prop := ∃a,P i b a
def ExactParameters (P:I→ B→ M→ Prop) : Prop :=
  ∀i b a,P i b a→∃f:I→ M,(∀j,P j b (f j))∧f i=a

theorem exact_parameters_iff (P:I→ B→ M→ Prop) :
    ExactParameters P ↔ ∀i j b,projected P i b ↔ projected P j b := by
  constructor
  · intro h i j b
    constructor
    · rintro ⟨a,ha⟩
      rcases h i b a ha with ⟨f,hf,_⟩
      exact ⟨f j,hf j⟩
    · rintro ⟨a,ha⟩
      rcases h j b a ha with ⟨f,hf,_⟩
      exact ⟨f i,hf i⟩
  · intro h i b a ha
    classical
    have hw:∀j,∃x,P j b x := fun j=>(h i j b).mp ⟨a,ha⟩
    let f:I→ M := fun j=>if j=i then a else Classical.choose (hw j)
    refine ⟨f,?_,by simp [f]⟩
    intro j
    by_cases hj:j=i
    · subst j; simpa [f] using ha
    · simpa [f,hj] using Classical.choose_spec (hw j)

theorem missing_parameter_obstruction (P:I→ B→ M→ Prop) (i j:I) (b:B)
    (hi:projected P i b) (hj:¬projected P j b) : ¬ExactParameters P := by
  intro h; exact hj ((exact_parameters_iff P).mp h i j b |>.mp hi)

end Exact


section Topological
variable {I M O : Type*} [TopologicalSpace M]

theorem compact_grade_of_clopen (X:I→Set M) (V:Set (Set M))
    (hx:∀i,IsCompact (X i)) (hv:∀b∈V,IsClopen b) :
    CompactGrade X V := by
  classical
  intro j A x hA hs
  let t : A → Set M := fun b=>if x∈b.1 then b.1 else b.1ᶜ
  have htc : ∀b,IsClosed (t b) := by
    intro b
    by_cases hb:x∈b.1
    · simpa [t,hb] using (hv b.1 (hA b.2)).isClosed
    · simpa [t,hb] using (hv b.1 (hA b.2)).compl.isClosed
  have hfin : ∀u:Finset A,(X j ∩ ⋂b∈u,t b).Nonempty := by
    intro u
    have hu : ∀b∈u.image Subtype.val,b∈A := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨c,hc,rfl⟩
      exact c.2
    obtain ⟨y,hy,hcell⟩ := hs (u.image Subtype.val) hu
    refine ⟨y,hy,Set.mem_iInter.mpr ?_⟩
    intro b
    apply Set.mem_iInter.mpr
    intro hb
    have hmatch := hcell b.1 (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
    by_cases h:x∈b.1
    · simpa [t,h] using hmatch.mp h
    · have hny : y∉b.1 := fun hy'=>h (hmatch.mpr hy')
      simpa [t,h] using hny
  obtain ⟨y,hy,hall⟩ := (hx j).inter_iInter_nonempty t htc hfin
  refine ⟨y,hy,?_⟩
  intro b hb
  have hmem := Set.mem_iInter.mp hall (⟨b,hb⟩:A)
  by_cases h:x∈b
  · have h' : y∈b := by simpa [t,h] using hmem
    exact iff_of_true h h'
  · have h' : y∉b := by simpa [t,h] using hmem
    exact iff_of_false h h'

theorem compact_joint_hub [TopologicalSpace O] [T2Space O]
    (X:I→Set M) (f:I→ M→O) (hx:∀i,IsCompact (X i))
    (hf:∀i,Continuous (f i)) :
    IsCompact {a:I→ M|Joint X f a} := by
  let D : Set (I→ M) := {a|∀i,a i∈X i}
  let E : Set (I→ M) := ⋂i,⋂j,{a|f i (a i)=f j (a j)}
  have hcD : IsCompact D := isCompact_pi_infinite hx
  have hcE : IsClosed E := by
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_eq ((hf i).comp (continuous_apply i))
      ((hf j).comp (continuous_apply j))
  have he : {a:I→ M|Joint X f a}=D∩E := by
    ext a
    simp [Joint,D,E]
  rw [he]
  exact hcD.inter_right hcE

theorem compact_projection_hub [T2Space M] [TopologicalSpace O] [T2Space O]
    (X:I→Set M) (f:I→ M→O) (hx:∀i,IsCompact (X i))
    (hf:∀i,Continuous (f i)) (i:I) :
    IsClosed {x|Retained X f i x} := by
  have h := ((compact_joint_hub X f hx hf).image
                      (continuous_apply (A:=fun _=>M) i)).isClosed
  convert h using 1

theorem finite_closed_obstruction {J:Type*} (D:Set M) (hs:IsCompact D)
    (F:J→ Set M) (hc:∀j,IsClosed (F j)) (hempty:D∩⋂j,F j=∅) :
    ∃u:Finset J,D∩⋂j∈u,F j=∅ := by
  by_contra! h
  have h' := hs.inter_iInter_nonempty F hc h
  rw [hempty] at h'
  exact Set.not_nonempty_empty h'

variable [T2Space M]
variable (E:I→I→Prop) (R:I→I→ M→ M→Prop)

theorem match_projection_closed (X:I→Set M) (hx:∀i,IsCompact (X i))
    (hR:∀i j,IsClosed {p:M×M|R i j p.1 p.2}) (i j:I) :
    IsClosed {x|x∈X i∧∃y∈X j,R i j x y} := by
  have hK : IsCompact ((X i×ˢX j)∩{p:M×M|R i j p.1 p.2}) :=
    ((hx i).prod (hx j)).inter_right (hR i j)
  have h := (hK.image continuous_fst).isClosed
  convert h using 1
  ext x
  constructor
  · rintro ⟨hxi,y,hyj,hxy⟩
    exact ⟨(x,y),⟨⟨hxi,hyj⟩,hxy⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hab⟩,rfl⟩
    exact ⟨ha,b,hb,hab⟩

theorem compact_trim (X:I→Set M) (hx:∀i,IsCompact (X i))
    (hR:∀i j,IsClosed {p:M×M|R i j p.1 p.2}) (i:I) :
    IsCompact (trim E R X i) := by
  classical
  let D : I→Set M := fun j=>if E i j then {x|x∈X i∧∃y∈X j,R i j x y} else Set.univ
  have hc : ∀j,IsClosed (D j) := by
    intro j
    by_cases h:E i j
    · simpa [D,h] using match_projection_closed R X hx hR i j
    · simp [D,h]
  have he : trim E R X i=X i∩⋂j,D j := by
    ext x
    constructor
    · intro h
      refine ⟨h.1,Set.mem_iInter.mpr ?_⟩
      intro j
      by_cases hj:E i j
      · simpa [D,hj] using (show x∈{x|x∈X i∧∃y∈X j,R i j x y} from
                                          ⟨h.1,h.2 j hj⟩)
      · simp [D,hj]
    · intro h
      refine ⟨h.1,?_⟩
      intro j hj
      have hh := Set.mem_iInter.mp h.2 j
      have hh' : x∈{x|x∈X i∧∃y∈X j,R i j x y} := by simpa [D,hj] using hh
      exact hh'.2
  rw [he]
  exact (hx i).inter_right (isClosed_iInter hc)

theorem stages_compact (X:I→Set M) (hx:∀i,IsCompact (X i))
    (hR:∀i j,IsClosed {p:M×M|R i j p.1 p.2}) :
    ∀n i,IsCompact (stages E R X n i) := by
  intro n
  induction n with
  | zero=>exact hx
  | succ n ih=>exact compact_trim E R _ ih hR

theorem stages_antitone (X:I→Set M) (i:I) :
    Antitone (fun n=>stages E R X n i) :=
  antitone_nat_of_succ_le (fun n=>stages_decreasing E R X n i)

theorem nested_witness_compact (X:I→Set M) (hx:∀i,IsCompact (X i))
    (hR:∀i j,IsClosed {p:M×M|R i j p.1 p.2}) :
    NestedWitness E R X := by
  intro i j x h
  let t : Nat→Set M := fun n=>stages E R X n j∩{y|R i j x y}
  have hs : IsClosed {y|R i j x y} :=
    (hR i j).preimage (continuous_const.prodMk continuous_id)
  have ht : ∀n,IsCompact (t n) := fun n=>
    (stages_compact E R X hx hR n j).inter_right hs
  have hc : ∀n,IsClosed (t n) := fun n=>(ht n).isClosed
  have hd : Directed (fun s t:Set M=>s⊇t) t := by
    intro a b
    refine ⟨max a b,?_,?_⟩
    · intro y hy
      exact ⟨stages_antitone E R X j (le_max_left a b) hy.1,hy.2⟩
    · intro y hy
      exact ⟨stages_antitone E R X j (le_max_right a b) hy.1,hy.2⟩
  have hn : ∀n,(t n).Nonempty := by
    intro n
    obtain ⟨y,hy,hxy⟩:=h n
    exact ⟨y,hy,hxy⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd hn ht hc
  exact ⟨y,fun n=>(Set.mem_iInter.mp hy n).1,(Set.mem_iInter.mp hy 0).2⟩

theorem actual_closed_limit_fixed (X:I→Set M) (hx:∀i,IsCompact (X i))
    (hR:∀i j,IsClosed {p:M×M|R i j p.1 p.2}) :
    trim E R (limit E R X)=limit E R X :=
  limit_fixed E R X (nested_witness_compact E R X hx hR)

end Topological


section Hub
variable {I M B O:Type*}
def HubFilter (Q:Set B) (X:I→ Set M) (s:I→ B→ O) (r:I→ M→ O) : Set B :=
  {q|q∈Q∧∀i,s i q∈trace X r i}

def HubValid (Q:Set B) (X:I→ Set M) (s:I→ B→ O) (r:I→ M→ O)
    (q:B) (a:I→ M) : Prop :=
  q∈Q∧∀i,a i∈X i∧r i (a i)=s i q

def HubRetained (Q:Set B) (X:I→ Set M) (s:I→ B→ O) (r:I→ M→ O)
    (i:I) (x:M) : Prop :=
  ∃q a,HubValid Q X s r q a∧a i=x

theorem hub_filter_iff_actual (Q:Set B) (X:I→ Set M) (s:I→ B→ O) (r:I→ M→ O)
    (q:B) : q∈HubFilter Q X s r ↔ ∃a,HubValid Q X s r q a := by
  constructor
  · intro h
    exact ⟨fun i=>Classical.choose (h.2 i),
          h.1,fun i=>Classical.choose_spec (h.2 i)⟩
  · rintro ⟨a,ha⟩
    exact ⟨ha.1,fun i=>⟨a i,(ha.2 i).1,(ha.2 i).2⟩⟩

theorem hub_native_projection (Q:Set B) (X:I→ Set M) (s:I→ B→ O)
    (r:I→ M→ O) (i:I) (x:M) :
    HubRetained Q X s r i x ↔ x∈X i∧ r i x∈s i '' HubFilter Q X s r := by
  constructor
  · rintro ⟨q,a,ha,hax⟩
    rw [←hax]
    exact ⟨(ha.2 i).1,⟨q,(hub_filter_iff_actual Q X s r q).mpr ⟨a,ha⟩,
                        (ha.2 i).2.symm⟩⟩
  · rintro ⟨hx,q,hq,hqx⟩
    classical
    let a:I→ M := fun j=>if j=i then x else Classical.choose (hq.2 j)
    refine ⟨q,a,⟨hq.1,?_⟩,by simp [a]⟩
    intro j
    by_cases hji:j=i
    · subst j; simpa [a,hx] using hqx.symm
    · simpa [a,hji] using Classical.choose_spec (hq.2 j)

theorem hub_trace_containment (Q:Set B) (X:I→ Set M) (s:I→ B→ O)
    (r:I→ M→ O) (i:I) : s i '' HubFilter Q X s r⊆trace X r i := by
  rintro z ⟨q,hq,rfl⟩
  exact hq.2 i

theorem hub_conservative_iff (Q:Set B) (X:I→ Set M) (s:I→ B→ O) (r:I→ M→ O) :
    (∀i x,x∈X i→ HubRetained Q X s r i x) ↔
       ∀i,trace X r i=s i '' HubFilter Q X s r := by
  constructor
  · intro h i
    apply Set.Subset.antisymm _ (hub_trace_containment Q X s r i)
    rintro z ⟨x,hx,rfl⟩
    exact ((hub_native_projection Q X s r i x).mp (h i x hx)).2
  · intro h i x hx
    apply (hub_native_projection Q X s r i x).mpr
    refine ⟨hx,?_⟩
    rw [←h i]
    exact ⟨x,hx,rfl⟩

theorem hub_filter_compact [TopologicalSpace B] [TopologicalSpace M]
    [TopologicalSpace O] [T2Space O]
    (Q:Set B) (X:I→ Set M) (s:I→ B→ O) (r:I→ M→ O)
    (hq:IsCompact Q) (hx:∀i,IsCompact (X i))
    (hs:∀i,Continuous (s i)) (hr:∀i,Continuous (r i)) :
    IsCompact (HubFilter Q X s r) := by
  have he : HubFilter Q X s r = Q∩⋂i,(s i)⁻¹' trace X r i := by
    ext q
    simp [HubFilter]
  rw [he]
  apply hq.inter_right
  apply isClosed_iInter
  intro i
  exact ((hx i).image (hr i)).isClosed.preimage (hs i)

end Hub

end
end CommonObservable
