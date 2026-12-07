import Mathlib
namespace TypedSubstitution
open scoped BigOperators

section Exact
variable {I S R : Type*} {A B : I → Type*}
def Fiber (f : S → R) (r : R) := {s : S // f s = r}

def Graft (p : S → (i : I) → A i) (d : (i : I) → B i → A i) :=
  Σ s : S, (i : I) → Fiber (d i) (p s i)

def Graft.decode (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (q : S → R) : Graft p d → R := fun w => q w.1

def Graft.fiberEquiv (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (q : S → R) (r : R) :
    Fiber (Graft.decode p d q) r ≃
      Σ s : Fiber q r, (i : I) → Fiber (d i) (p s.1 i) where
  toFun w := ⟨⟨w.1.1,w.2⟩,w.1.2⟩
  invFun w := ⟨⟨w.1.1,w.2⟩,w.1.2⟩
  left_inv := by intro w; cases w; rfl
  right_inv := by intro w; cases w; rfl

theorem graft_coverage_iff (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (q : S → R) :
    Function.Surjective (Graft.decode p d q) ↔
      ∀ r : R, ∃ s, q s = r ∧ ∀ i, ∃ b : B i, d i b = p s i := by
  classical
  constructor
  · intro h r
    rcases h r with ⟨w,hw⟩
    exact ⟨w.1,hw,fun i=>⟨(w.2 i).1,(w.2 i).2⟩⟩
  · intro h r
    rcases h r with ⟨s,hs,hh⟩
    choose b hb using hh
    exact ⟨⟨s,fun i=>⟨b i,hb i⟩⟩,hs⟩

theorem graft_outer_coverage (p : S → (i : I) → A i) (d : (i : I) → B i → A i) :
    Function.Surjective (fun w : Graft p d=>w.1) ↔
      ∀ s i, ∃ b : B i, d i b = p s i := by
  classical
  constructor
  · intro h s i
    rcases h s with ⟨w,hw⟩
    exact ⟨(w.2 i).1,hw ▸ (w.2 i).2⟩
  · intro h s
    choose b hb using h s
    exact ⟨⟨s,fun i=>⟨b i,hb i⟩⟩,rfl⟩

theorem graft_coverage_of_surj (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (q : S → R) (hq : Function.Surjective q) (hd : ∀ i,Function.Surjective (d i)) :
    Function.Surjective (Graft.decode p d q) := by
  rw [graft_coverage_iff]
  intro r
  rcases hq r with ⟨s,hs⟩
  exact ⟨s,hs,fun i=>hd i (p s i)⟩

theorem graft_inner_inj (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (hd : ∀ i,Function.Injective (d i)) :
    Function.Injective (fun w : Graft p d=>w.1) := by
  intro w w' h
  rcases w with ⟨s,x⟩
  rcases w' with ⟨s',y⟩
  dsimp at h
  subst s'
  have e : x=y := by
    funext i
    apply Subtype.ext
    exact hd i ((x i).2.trans (y i).2.symm)
  subst y
  rfl

theorem graft_decode_inj (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (q : S → R) (hq : Function.Injective q) (hd : ∀ i,Function.Injective (d i)) :
    Function.Injective (Graft.decode p d q) :=
  hq.comp (graft_inner_inj p d hd)

theorem graft_decode_bijective (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (q : S → R) (hq : Function.Bijective q) (hd : ∀ i,Function.Bijective (d i)) :
    Function.Bijective (Graft.decode p d q) :=
  ⟨graft_decode_inj p d q hq.1 (fun i=>(hd i).1),
   graft_coverage_of_surj p d q hq.2 (fun i=>(hd i).2)⟩

theorem graft_unique_iff (p : S → (i : I) → A i) (d : (i : I) → B i → A i)
    (q : S → R) (hq : Function.Bijective q) :
    Function.Bijective (Graft.decode p d q) ↔
      ∀ s i, ∃! b, d i b = p s i := by
  classical
  constructor
  · intro h s i
    rcases (graft_coverage_iff p d q).1 h.2 (q s) with ⟨s',hs',hex⟩
    have he := hq.1 hs'
    subst s'
    choose b hb using hex
    refine ⟨b i,hb i,?_⟩
    intro b' hb'
    let x : (j:I)→Fiber (d j) (p s j) := fun j=>⟨b j,hb j⟩
    let y := Function.update x i ⟨b',hb'⟩
    have hw : (⟨s,x⟩ : Graft p d)=⟨s,y⟩ := h.1 rfl
    have hx : x=y := by simpa using hw
    have hi := congrArg Subtype.val (congrFun hx i)
    simpa [x,y] using hi.symm
  · intro h
    constructor
    · intro w w' he
      rcases w with ⟨s,x⟩
      rcases w' with ⟨s',y⟩
      have hs : s=s' := hq.1 he
      subst s'
      have he' : x=y := by
        funext i
        apply Subtype.ext
        rcases h s i with ⟨b,hb,hu⟩
        exact (hu _ (x i).2).trans (hu _ (y i).2).symm
      subst y
      rfl
    · rw [graft_coverage_iff]
      intro r
      rcases hq.2 r with ⟨s,hs⟩
      exact ⟨s,hs,fun i=>(h s i).exists⟩

variable {S' S'' : Type*} {B' B'' : I → Type*}
def Graft.map {p : S → (i:I)→A i} {p' : S'→(i:I)→A i}
    {d : (i:I)→B i→A i} {d' : (i:I)→B' i→A i}
    (u:S→S') (v:(i:I)→B i→B' i)
    (hp : ∀ s i,p' (u s) i=p s i) (hd : ∀ i b,d' i (v i b)=d i b) :
    Graft p d → Graft p' d' :=
  fun w=>⟨u w.1,fun i=>⟨v i (w.2 i).1,(hd i _).trans ((w.2 i).2.trans (hp w.1 i).symm)⟩⟩

theorem graft_map_identity (p : S→(i:I)→A i) (d : (i:I)→B i→A i) :
    Graft.map (p:=p) (p':=p) (d:=d) (d':=d) id (fun _=>id)
      (fun _ _=>rfl) (fun _ _=>rfl) = id := by
  funext w
  rcases w with ⟨s,b⟩
  rfl

theorem graft_map_comp
    {p : S→(i:I)→A i} {p' : S'→(i:I)→A i} {p'' : S''→(i:I)→A i}
    {d : (i:I)→B i→A i} {d' : (i:I)→B' i→A i} {d'' : (i:I)→B'' i→A i}
    (u:S→S') (u':S'→S'') (v:(i:I)→B i→B' i) (v':(i:I)→B' i→B'' i)
    (hp:∀ s i,p' (u s) i=p s i) (hp':∀ s i,p'' (u' s) i=p' s i)
    (hd:∀ i b,d' i (v i b)=d i b) (hd':∀ i b,d'' i (v' i b)=d' i b) :
    Graft.map u' v' hp' hd' ∘ Graft.map u v hp hd =
      Graft.map (p:=p) (p':=p'') (d:=d) (d':=d'') (u'∘u) (fun i=>v' i∘v i)
         (fun s i=>(hp' (u s) i).trans (hp s i))
         (fun i b=>(hd' i (v i b)).trans (hd i b)) := by
  funext w
  rfl

theorem context_map_iff {A T T' : Type*} (d:T→A) (d':T'→A) (u:T→T') :
    (∀ a t,d t=a → d' (u t)=a) ↔ ∀ t,d' (u t)=d t := by
  constructor
  · intro h t
    exact h (d t) t rfl
  · intro h a t ht
    exact (h t).trans ht

end Exact

section Reindex
variable {I J A : Type*}

theorem reindex_inj_iff [Nontrivial A] (σ : J→I) :
    Function.Injective (fun x:I→A => x∘σ) ↔ Function.Surjective σ := by
  classical
  constructor
  · intro h i
    by_contra! hn
    obtain ⟨a,b,hab⟩:=exists_pair_ne A
    let x:I→A:=fun _=>a
    let y:I→A:=fun k=>if k=i then b else a
    have e : x∘σ=y∘σ := by
      funext j
      simp [x,y,hn j]
    have hii := congrFun (h e) i
    exact hab (by simpa [x,y] using hii)
  · intro h x y he
    funext i
    rcases h i with ⟨j,hj⟩
    simpa [Function.comp_def,hj] using congrFun he j

theorem reindex_surj_iff [Nontrivial A] (σ : J→I) :
    Function.Surjective (fun x:I→A=>x∘σ) ↔ Function.Injective σ := by
  classical
  constructor
  · intro h j k he
    by_contra hn
    obtain ⟨a,b,hab⟩:=exists_pair_ne A
    let y:J→A:=fun l=>if l=j then a else b
    rcases h y with ⟨x,hx⟩
    have e1 := congrFun hx j
    have e2 := congrFun hx k
    have hj : x (σ j)=a := by simpa [Function.comp_def,y] using e1
    have hk : x (σ k)=b := by simpa [Function.comp_def,y,Ne.symm hn] using e2
    exact hab (hj.symm.trans ((congrArg x he).trans hk))
  · intro h y
    let a:A:=Classical.choice inferInstance
    let x:I→A:=fun i=>if hi:∃j,σ j=i then y (Classical.choose hi) else a
    refine ⟨x,?_⟩
    funext j
    have he : ∃k,σ k=σ j := ⟨j,rfl⟩
    have hk : Classical.choose he=j := h (Classical.choose_spec he)
    simp [x,he,hk]

theorem reindex_bijective_iff [Nontrivial A] (σ:J→I) :
    Function.Bijective (fun x:I→A=>x∘σ) ↔ Function.Bijective σ := by
  change (Function.Injective _ ∧ Function.Surjective _) ↔
    (Function.Injective σ ∧ Function.Surjective σ)
  rw [reindex_inj_iff,reindex_surj_iff,and_comm]

theorem grouped_product_surj {I J A B : Type*} [Nonempty B]
    (σ : J→I) (h : J→A→B) :
    Function.Surjective (fun x:I→A=>fun j=>h j (x (σ j))) ↔
      ∀ i,Function.Surjective (fun a:A=>fun j:{j:J//σ j=i}=>h j.1 a) := by
  classical
  constructor
  · intro hh i y
    let z:J→B:=fun j=>if he:σ j=i then y ⟨j,he⟩ else Classical.choice inferInstance
    rcases hh z with ⟨x,hx⟩
    refine ⟨x i,?_⟩
    funext j
    have e:=congrFun hx j.1
    simpa [z,j.2] using e
  · intro hh y
    have he : ∀i,∃a:A, ∀ j:{j:J//σ j=i}, h j.1 a=y j.1 := by
      intro i
      rcases hh i (fun j=>y j.1) with ⟨a,ha⟩
      exact ⟨a,fun j=>congrFun ha j⟩
    choose x hx using he
    exact ⟨x,funext (fun j=>hx (σ j) ⟨j,rfl⟩)⟩

theorem grouped_product_inj {I J A B : Type*} [Nonempty A]
    (σ : J→I) (h : J→A→B) :
    Function.Injective (fun x:I→A=>fun j=>h j (x (σ j))) ↔
      ∀ i,Function.Injective (fun a:A=>fun j:{j:J//σ j=i}=>h j.1 a) := by
  classical
  constructor
  · intro hh i a b he
    let x:I→A:=fun k=>if k=i then a else Classical.choice inferInstance
    let y:I→A:=fun k=>if k=i then b else Classical.choice inferInstance
    have e : (fun j=>h j (x (σ j)))=(fun j=>h j (y (σ j))) := by
      funext j
      by_cases hd:σ j=i
      · simpa [x,y,hd] using congrFun he ⟨j,hd⟩
      · simp [x,y,hd]
    simpa [x,y] using congrFun (hh e) i
  · intro hh x y he
    funext i
    apply hh i
    funext j
    simpa [j.2] using congrFun he j.1

end Reindex

section Values
variable {I J A B C : Type*} [CompleteLattice A] [CompleteLattice B] [CompleteLattice C]

theorem binary_inf_substitution (f:A→B→C) (x:I→A) (y:J→B)
    (h₁:∀ b, f (⨅ i,x i) b=⨅ i,f (x i) b)
    (h₂:∀ a, f a (⨅ j,y j)=⨅ j,f a (y j)) :
    f (⨅ i,x i) (⨅ j,y j)=⨅ i,⨅ j,f (x i) (y j) := by
  rw [h₁]
  simp_rw [h₂]

end Values
section Attained
variable {I : Type*} {A V : I→Type*} {W : Type*}
  [∀ i, Preorder (V i)] [Preorder W]

theorem product_attained_min (g : ((i:I)→V i)→W)
    (c : (i:I)→A i→V i) (a : (i:I)→A i)
    (hm : ∀ v w, (∀ i,v i≤w i) → g v≤g w)
    (ha : ∀ i x,c i (a i)≤c i x) :
    ∀ x : (i:I)→A i, g (fun i=>c i (a i))≤g (fun i=>c i (x i)) :=
  fun x=>hm _ _ (fun i=>ha i (x i))

omit [(i : I) → Preorder (V i)] [Preorder W] in
theorem all_min_lifts_iff
    (g : ((i:I)→V i)→W) (c:(i:I)→A i→V i) (a:(i:I)→A i) :
    (∀ x:(i:I)→A i, g (fun i=>c i (x i))=g (fun i=>c i (a i)) ↔ ∀ i,c i (x i)=c i (a i)) ↔
      ∀ x:(i:I)→A i, g (fun i=>c i (x i))=g (fun i=>c i (a i)) → ∀ i,c i (x i)=c i (a i) := by
  constructor
  · intro h x hx
    exact (h x).1 hx
  · intro h x
    constructor
    · exact h x
    · intro h'
      exact congrArg g (funext h')

theorem strict_monotone_reflects_all_min
    (g : ((i:I)→V i)→W) (c:(i:I)→A i→V i) (a:(i:I)→A i)
    (ha : ∀ i x,c i (a i)≤c i x)
    (hs : ∀ v w, (∀ i,v i≤w i) → (∃ i,v i≠w i) → g v<g w) :
    ∀ x:(i:I)→A i, g (fun i=>c i (x i))=g (fun i=>c i (a i)) ↔ ∀ i,c i (x i)=c i (a i) := by
  intro x
  constructor
  · intro he i
    by_contra hn
    have h := hs (fun i=>c i (a i)) (fun i=>c i (x i)) (fun i=>ha i (x i))
      ⟨i,Ne.symm hn⟩
    exact (ne_of_lt h) he.symm
  · intro h
    exact congrArg g (funext h)

end Attained

section Count
def SumClosed (K:Set ℕ):Prop :=
  ∀ n∈K, ∀ f:Fin n→ℕ, (∀i,f i∈K)→(∑ i,f i)∈K

theorem count_shift_add (K:Set ℕ) (h1:1∈K) (h:SumClosed K)
    (a b:ℕ) (ha:a+1∈K) (hb:b+1∈K) : a+b+1∈K := by
  classical
  let f:Fin (a+1)→ℕ:=fun i=>if i=0 then b+1 else 1
  have hf:∀i,f i∈K:=by intro i; by_cases he:i=0 <;> simp [f,he,hb,h1]
  have hs:=h (a+1) ha f hf
  have he : ∑ i, f i=a+b+1 := by
    rw [Fin.sum_univ_succ]
    simp [f]
    omega
  rw [he] at hs
  exact hs

theorem count_linear_family (K:Set ℕ) (h1:1∈K) (h:SumClosed K)
    (a:ℕ) (ha:a+1∈K) : ∀ k,k*a+1∈K := by
  intro k
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    have hk:=count_shift_add K h1 h (k*a) a ih ha
    simpa [Nat.succ_mul,Nat.add_assoc] using hk

theorem nontrivial_grade_unbounded (K:Set ℕ) (h1:1∈K) (h:SumClosed K)
    (a:ℕ) (ha:0<a) (hk:a+1∈K) : ∀ N,∃ n∈K,N<n := by
  intro N
  refine ⟨(N+1)*a+1,count_linear_family K h1 h a hk (N+1),?_⟩
  have hh : (N+1)*1 ≤ (N+1)*a := Nat.mul_le_mul_left _ (by omega)
  have hh' : N+1≤(N+1)*a := by simpa using hh
  exact (Nat.lt_succ_self N).trans_le (hh'.trans (Nat.le_succ _))

theorem zero_two_grade_all (K:Set ℕ) (h0:0∈K) (h1:1∈K)
    (h2:2∈K) (h:SumClosed K) : ∀ n,n∈K := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    let f:Fin 2→ℕ:=fun i=>if i=0 then n else 1
    have hf:∀i,f i∈K:=by intro i; by_cases he:i=0 <;> simp [f,he,ih,h1]
    have hh:=h 2 h2 f hf
    simpa [f,Fin.sum_univ_two,Nat.succ_eq_add_one] using hh

end Count

section Principal
variable {W U C : Type*}
def Lifts (q:U→C) (f:W→C) := {g:W→U//∀w,q (g w)=f w}
def liftsEquiv (q:U→C) (f:W→C) :
    Lifts q f ≃ ((w:W)→Fiber q (f w)) where
  toFun g w := ⟨g.1 w,g.2 w⟩
  invFun a := ⟨fun w=>(a w).1,fun w=>(a w).2⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl

theorem unique_lifts_iff (q:U→C) (f:W→C) :
    (∃! g:W→U,∀w,q (g w)=f w) ↔ ∀w,∃!u:U,q u=f w := by
  classical
  constructor
  · rintro ⟨g,hg,hu⟩ w
    refine ⟨g w,hg w,?_⟩
    intro u hh
    let g':W→U:=Function.update g w u
    have he:∀z,q (g' z)=f z:=by
      intro z
      by_cases hz:z=w
      · subst z; simpa [g'] using hh
      · simpa [g',hz] using hg z
    have huniq := congrFun (hu g' he) w
    simpa [g'] using huniq
  · intro h
    choose g hg hu using h
    exact ⟨g,hg,fun g' hg'=>funext (fun w=>hu w (g' w) (hg' w))⟩

theorem principal_boundary_iff (q:U→C) :
    (∀ b:C, ∃!g:Unit→U,∀w,q (g w)=b) ↔ Function.Bijective q := by
  constructor
  · intro h
    have hh:∀b:C,∃!u:U,q u=b:=fun b=>(unique_lifts_iff q (fun _:Unit=>b)).1 (h b) ()
    constructor
    · intro x y he
      rcases hh (q x) with ⟨u,hu,he'⟩
      exact (he' x rfl).trans (he' y he.symm).symm
    · intro b
      exact (hh b).exists
  · intro h b
    apply (unique_lifts_iff q (fun _:Unit=>b)).2
    intro w
    rcases h.2 b with ⟨u,hu⟩
    exact ⟨u,hu,fun v hv=>h.1 (hv.trans hu.symm)⟩

theorem duplicate_middle_obstruction :
    ¬ Function.Bijective (fun _:Bool=>()) := by
  intro h
  have hn : true=false := h.1 rfl
  contradiction

end Principal

section Kernels
variable {I X Y : Type*}

def KernelBelow (f:I→X) (g:I→Y) : Prop :=
  ∀ i j,f i=f j → g i=g j

theorem factor_iff_kernel [Nonempty Y] (f:I→X) (g:I→Y) :
    (∃ h:X→Y, h∘f=g) ↔ KernelBelow f g := by
  classical
  constructor
  · rintro ⟨h,he⟩ i j hij
    rw [←he]
    exact congrArg h hij
  · intro h
    let b:Y:=Classical.choice inferInstance
    let u:X→Y:=fun x=>if he:∃i,f i=x then g (Classical.choose he) else b
    refine ⟨u,funext (fun i=>?_ )⟩
    have he:∃j,f j=f i:=⟨i,rfl⟩
    simp only [u,Function.comp_apply,dif_pos he]
    exact h _ _ (Classical.choose_spec he)

theorem factor_unique_surj (f:I→X) (g:I→Y) (hs:Function.Surjective f)
    (u v:X→Y) (hu:u∘f=g) (hv:v∘f=g) : u=v := by
  funext x
  rcases hs x with ⟨i,hi⟩
  have he := (congrFun hu i).trans (congrFun hv i).symm
  simpa [Function.comp_def,hi] using he

theorem natural_subset_kernel_upward
    {I:Type u} (P:∀X:Type v,(I→X)→Prop)
    (hn:∀ {X Y:Type v},∀ f:I→X,∀ h:X→Y,P X f→P Y (h∘f))
    {X Y:Type v} [Nonempty Y] (f:I→X) (g:I→Y)
    (hp:P X f) (hk:KernelBelow f g) : P Y g := by
  rcases (factor_iff_kernel f g).2 hk with ⟨h,he⟩
  rw [←he]
  exact hn f h hp

theorem natural_subset_same_kernel
    {I:Type u} (P:∀X:Type v,(I→X)→Prop)
    (hn:∀ {X Y:Type v},∀ f:I→X,∀ h:X→Y,P X f→P Y (h∘f))
    {X Y:Type v} [Nonempty X] [Nonempty Y] (f:I→X) (g:I→Y)
    (h1:KernelBelow f g) (h2:KernelBelow g f) : P X f ↔ P Y g := by
  exact ⟨fun h=>natural_subset_kernel_upward P hn f g h h1,
    fun h=>natural_subset_kernel_upward P hn g f h h2⟩

theorem shared_partition_no_distinct_tags {J K A : Type*} (f:I→J) (g:I→K) (a:A) : (fun _ : J=>a)∘f=(fun _ : K=>a)∘g := rfl

theorem union_branches_not_injective {J K : Type*} (f:I→J) (g:I→K) :
    ¬ Function.Injective (fun z:(J→Unit) ⊕ (K→Unit)=>
      match z with | .inl h => h∘f | .inr h=>h∘g) := by
  intro h
  have e : (Sum.inl (fun _:J=>()) : (J→Unit)⊕(K→Unit)) =
     Sum.inr (fun _:K=>()) := h rfl
  contradiction

end Kernels
section CompleteCount

theorem count_sum_closed_positive_iff (K:Set ℕ) (h1:1∈K) (h0:0∉K) :
    SumClosed K ↔ ∀ a b, a+1∈K → b+1∈K → a+b+1∈K := by
  constructor
  · intro h
    exact count_shift_add K h1 h
  · intro h n hn f hf
    have hn' : 0<n := Nat.pos_of_ne_zero (fun hn0=>h0 (hn0 ▸ hn))
    have hfpos : ∀i,0<f i := fun i=>Nat.pos_of_ne_zero (fun he=>h0 (he ▸ hf i))
    have hh : ∀ s:Finset (Fin n), (∑ i∈s,(f i-1))+1∈K := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h1
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        apply h
        · have he:f a-1+1=f a:=by have :=hfpos a; omega
          rw [he]
          exact hf a
        · exact ih
    have hsum : (∑ i, f i)=n+∑ i,(f i-1) := by
      calc
        _ = ∑ i:Fin n, ((f i-1)+1) := Finset.sum_congr rfl (fun i _=>by have :=hfpos i;omega)
        _ = _ := by simp [Finset.sum_add_distrib,add_comm]
    have hc : n-1+1∈K := by simpa [Nat.sub_add_cancel (by omega : 1≤n)] using hn
    have hfull :=h (n-1) (∑ i,(f i-1)) hc (hh Finset.univ)
    have he : n-1+(∑ i,(f i-1))+1=n+∑ i,(f i-1) := by omega
    rw [he] at hfull
    rw [hsum]
    exact hfull

theorem count_grade_downward (K:Set ℕ) (h0:0∈K) (h1:1∈K)
    (h:SumClosed K) (n m:ℕ) (hn:n∈K) (hbound:m≤n) : m∈K := by
  classical
  let e : Fin m → Fin n := fun i=>⟨i.val,lt_of_lt_of_le i.isLt hbound⟩
  have hinj:Function.Injective e := fun i j hij=>Fin.ext (congrArg (fun k:Fin n=>k.val) hij)
  let S : Finset (Fin n):=Finset.univ.image e
  let f : Fin n→ℕ :=fun i=>if i∈S then 1 else 0
  have hf:∀i,f i∈K:=by intro i;by_cases he:i∈S <;> simp [f,he,h0,h1]
  have hs:∑i,f i=m := by
    have hcard:S.card=m := by simp [S,Finset.card_image_of_injective _ hinj]
    simpa [f,Finset.sum_boole] using hcard
  have hm:=h n hn f hf
  rw [hs] at hm
  exact hm

theorem zero_positive_grade_all (K:Set ℕ) (h0:0∈K) (h1:1∈K) (h:SumClosed K)
    (n:ℕ) (hn:2≤n) (hmem:n∈K) : ∀ m,m∈K :=
  zero_two_grade_all K h0 h1 (count_grade_downward K h0 h1 h n 2 hmem hn) h

end CompleteCount

section CompleteExact
variable {I S R : Type*} {A B : I→Type*}

def Viable (p:S→(i:I)→A i) (d:(i:I)→B i→A i) (s:S) : Prop :=
  ∀i,∃b:B i,d i b=p s i

theorem graft_bijective_general_iff (p:S→(i:I)→A i) (d:(i:I)→B i→A i) (q:S→R):
    Function.Bijective (Graft.decode p d q) ↔
    (∀r,∃!s,q s=r ∧ Viable p d s) ∧
    (∀s,Viable p d s→∀i,∃!b:B i,d i b=p s i) := by
  classical
  constructor
  · intro h
    constructor
    · intro r
      rcases h.2 r with ⟨w,hw⟩
      have hV:Viable p d w.1:=fun i=>⟨(w.2 i).1,(w.2 i).2⟩
      refine ⟨w.1,⟨hw,hV⟩,?_⟩
      intro s hs
      choose x hx using hs.2
      have he : (⟨s,fun i=>⟨x i,hx i⟩⟩ : Graft p d)=w := h.1 (hs.1.trans hw.symm)
      exact congrArg Sigma.fst he
    · intro s hs i
      choose b hb using hs
      refine ⟨b i,hb i,?_⟩
      intro b' hb'
      let x : (j:I)→Fiber (d j) (p s j) :=fun j=>⟨b j,hb j⟩
      let y := Function.update x i ⟨b',hb'⟩
      have hw : (⟨s,x⟩ : Graft p d)=⟨s,y⟩ := h.1 rfl
      have hx : x=y := by simpa using hw
      have he := congrArg Subtype.val (congrFun hx i)
      simpa [x,y] using he.symm
  · rintro ⟨hR,hI⟩
    constructor
    · intro w w' he
      rcases w with ⟨s,x⟩
      rcases w' with ⟨s',y⟩
      have hs : Viable p d s :=fun i=>⟨(x i).1,(x i).2⟩
      have hs' : Viable p d s' :=fun i=>⟨(y i).1,(y i).2⟩
      rcases hR (q s) with ⟨t,ht,hub⟩
      have hse:s=s' := (hub s ⟨rfl,hs⟩).trans (hub s' ⟨he.symm,hs'⟩).symm
      subst s'
      have hxy : x=y := by
        funext i
        apply Subtype.ext
        rcases hI s hs i with ⟨b,hb,hu⟩
        exact (hu _ (x i).2).trans (hu _ (y i).2).symm
      subst y
      rfl
    · rw [graft_coverage_iff]
      intro r
      exact (hR r).exists

end CompleteExact

section LinearChange
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem independent_coefficients_exact (a b:I→ℝ) (c d:ℝ)
    (h:∀v:I→ℝ,c+∑i,a i*v i=d+∑i,b i*v i) :
    c=d ∧ a=b := by
  have he : c=d := by simpa using h (fun _=>0)
  refine ⟨he,funext (fun i=>?_ )⟩
  have hh := h (fun j=>if j=i then 1 else 0)
  simp [mul_ite,he] at hh
  exact hh

end LinearChange

theorem nonstrict_outer_plateau :
    max (1:ℝ) 3 = max 2 3 ∧ (1:ℝ)<2 := by norm_num


section Nested
variable {S I : Type*} {F : S → I → Type*}
    {G : (s:S) → (i:I) → F s i → Type*}
def dependent_reassociate :
    (Σ s:S, (i:I) → Σ t:F s i, G s i t) ≃
      (Σ z:(Σ s:S, (i:I) → F s i), (i:I) → G z.1 i (z.2 i)) where
  toFun w := ⟨⟨w.1,fun i=>(w.2 i).1⟩,fun i=>(w.2 i).2⟩
  invFun w := ⟨w.1.1,fun i=>⟨w.1.2 i,w.2 i⟩⟩
  left_inv := by
    rintro ⟨s,g⟩
    rfl
  right_inv := by
    rintro ⟨⟨s,f⟩,g⟩
    rfl
theorem dependent_reassociate_nonempty :
    Nonempty (Σ s:S, (i:I) → Σ t:F s i,G s i t) ↔
      Nonempty (Σ z:(Σ s:S, (i:I)→F s i), (i:I)→G z.1 i (z.2 i)) :=
  ⟨fun ⟨w⟩=>⟨dependent_reassociate w⟩,
   fun ⟨w⟩=>⟨dependent_reassociate.symm w⟩⟩
end Nested

end TypedSubstitution
