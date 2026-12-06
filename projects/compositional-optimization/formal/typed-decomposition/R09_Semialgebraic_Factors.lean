import Mathlib
namespace SemialgebraicFactors
open Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

section Masks
variable {I X : Type*} [DecidableEq I]

def patch (S : Finset I) (x a : I → X) : I → X := fun i => if i ∈ S then x i else a i

@[simp] theorem patch_empty (x a : I→X) : patch ∅ x a=a := by
  funext i; simp [patch]

@[simp] theorem patch_self (S : Finset I) (x : I→X) : patch S x x=x := by
  funext i; simp [patch]

theorem patch_member (S : Finset I) (x a : I→X) (i:I) (h:i∈S) : patch S x a i=x i := by simp [patch,h]

theorem patch_nonmember (S : Finset I) (x a : I→X) (i:I) (h:i∉S) : patch S x a i=a i := by simp [patch,h]

theorem patch_union (S T : Finset I) (x a : I→X) :
    patch S x (patch T x a)=patch (S∪T) x a := by
  funext i
  by_cases hs:i∈S <;> by_cases ht:i∈T <;> simp [patch,hs,ht]

theorem patch_insert (S : Finset I) (i:I) (x a:I→X) :
    patch (insert i S) x a=patch {i} x (patch S x a) := by
  rw [patch_union]
  congr 1

theorem patch_comm {S T : Finset I} (h : Disjoint S T) (x y a : I→X) :
    patch S x (patch T y a)=patch T y (patch S x a) := by
  funext i
  by_cases hs:i∈S
  · have ht:i∉T := Finset.disjoint_left.mp h hs
    simp [patch,hs,ht]
  · by_cases ht:i∈T <;> simp [patch,hs,ht]

theorem patch_agree (S : Finset I) (x y a : I→X)
    (h:∀ i∈S,x i=y i) : patch S x a=patch S y a := by
  funext i
  by_cases hi:i∈S
  · simp [patch,hi,h i hi]
  · simp [patch,hi]

theorem patch_univ [Fintype I] (x a : I→X) : patch Finset.univ x a=x := by
  funext i; simp [patch]

def Local (S : Finset I) {G : Type*} (g : (I→X)→G) :=
    ∀ x y, (∀ i∈S,x i=y i) → g x=g y

theorem patch_local {G : Type*} (S : Finset I) (a : I→X) (f : (I→X)→G) :
    Local S (fun x=> f (patch S x a)) := by
  intro x y h; change f (patch S x a)=f (patch S y a); rw [patch_agree S x y a h]

theorem local_patch_agree {G : Type*} {S T : Finset I} (f : (I→X)→G)
    (hl : Local S f) (h : Disjoint S T) (x a : I→X) : f (patch T x a)=f a := by
  apply hl
  intro i hi; simp [patch,Finset.disjoint_left.mp h hi]

theorem local_swap_irrelevant {G : Type*} {U T : Finset I} (f : (I→X)→G)
    (hl : Local U f) (h : Disjoint U T) (S : Finset I) (x y a:I→X) :
    f (patch S x (patch T y a))=f (patch S x a) := by
  apply hl; intro i hi
  have ht:i∉T := Finset.disjoint_left.mp h hi
  by_cases hs:i∈S <;> simp [patch,hs,ht]

end Masks

section Differences
variable {I X G : Type*} [DecidableEq I] [AddCommGroup G]

def CrossZero (f:(I→X)→G) (i j:I) :=
    ∀ x y a, f (patch {i} x (patch {j} y a))-f (patch {j} y a)
      =f (patch {i} x a)-f a

theorem cross_swap (f:(I→X)→G) (i j:I) (h:i≠j) (hc:CrossZero f i j) :
    CrossZero f j i := by
  intro x y a
  have hd : Disjoint ({i}:Finset I) {j} := by simp [h]
  have he := hc y x a
  rw [patch_comm hd] at he
  rw [sub_eq_sub_iff_add_eq_add] at he ⊢
  simpa [add_comm] using he

theorem local_crosszero_left (f:(I→X)→G) (S:Finset I) (h:Local S f)
    (i j:I) (hi:i∉S) : CrossZero f i j := by
  intro x y a
  have hd:Disjoint S ({i}:Finset I) := by simpa [Finset.disjoint_singleton_right]
  rw [local_patch_agree f h hd,local_patch_agree f h hd]
  simp

theorem local_crosszero_right (f:(I→X)→G) (S:Finset I) (h:Local S f)
    (i j:I) (hj:j∉S) : CrossZero f i j := by
  intro x y a
  have hd:Disjoint S ({j}:Finset I) := by simpa [Finset.disjoint_singleton_right]
  rw [local_swap_irrelevant f h hd,local_patch_agree f h hd]

theorem single_invariant (f:(I→X)→G) (i:I) (T:Finset I)
    (h:∀ j∈T,CrossZero f i j) (x y a:I→X) :
    f (patch {i} x (patch T y a))-f (patch T y a)=f (patch {i} x a)-f a := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
      rw [patch_insert, h j (Finset.mem_insert_self _ _)]
      exact ih (fun l hl=>h l (Finset.mem_insert_of_mem hl))

theorem block_invariant (f:(I→X)→G) (S T:Finset I)
    (hd:Disjoint S T) (h:∀ i∈S,∀ j∈T,CrossZero f i j) (x y a:I→X) :
    f (patch S x (patch T y a))-f (patch T y a)=f (patch S x a)-f a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      have hst : Disjoint S T := Finset.disjoint_left.mpr (fun j hj => Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hj))
      have hc := ih hst (fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k hk)
      have hs := single_invariant f i T (h i (Finset.mem_insert_self _ _)) x y (patch S x a)
      rw [← patch_comm hst] at hs
      calc
        f (patch (insert i S) x (patch T y a))-f (patch T y a) =
          (f (patch {i} x (patch S x (patch T y a)))-f (patch S x (patch T y a)))+
          (f (patch S x (patch T y a))-f (patch T y a)) := by rw [patch_insert]; abel
        _ = (f (patch {i} x (patch S x a))-f (patch S x a))+
          (f (patch S x a)-f a) := by rw [hs,hc]
        _ = f (patch (insert i S) x a)-f a := by rw [patch_insert]; abel

theorem block_add (f:(I→X)→G) (S T:Finset I)
    (hd:Disjoint S T) (h:∀ i∈S,∀ j∈T,CrossZero f i j) (x a:I→X) :
    f (patch (S∪T) x a)-f a =
      (f (patch S x a)-f a)+(f (patch T x a)-f a) := by
  have hh:=block_invariant f S T hd h x x a
  rw [patch_union] at hh
  calc
    f (patch (S∪T) x a)-f a =
      (f (patch (S∪T) x a)-f (patch T x a))+(f (patch T x a)-f a) := by abel
    _ = _ := by rw [hh]

variable {B:Type*} [DecidableEq B]

omit [DecidableEq B] in
theorem sum_crosszero (L:Finset B) (g:B→(I→X)→G) (i j:I)
    (h:∀ b∈L,CrossZero (g b) i j) : CrossZero (fun x=>∑ b∈L,g b x) i j := by
  intro x y a
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb; exact h b hb x y a

omit [DecidableEq B] in
theorem covered_crosszero (L:Finset B) (U:B→Finset I) (g:B→(I→X)→G)
    (hg:∀ b∈L,Local (U b) (g b))
    (i j:I) (h:∀ b∈L,i∉U b ∨ j∉U b) :
    CrossZero (fun x=>∑ b∈L,g b x) i j := by
  apply sum_crosszero
  intro b hb
  rcases h b hb with hi|hj
  · exact local_crosszero_left (g b) (U b) (hg b hb) i j hi
  · exact local_crosszero_right (g b) (U b) (hg b hb) i j hj

theorem partition_anchored (L:Finset B) (U:B→Finset I) (f:(I→X)→G)
    (hd:∀ b∈L,∀ c∈L,b≠c→Disjoint (U b) (U c))
    (hc:∀ b∈L,∀ c∈L,b≠c→∀ i∈U b,∀ j∈U c,CrossZero f i j)
    (x a:I→X) :
    f (patch (L.biUnion U) x a)-f a=∑ b∈L,(f (patch (U b) x a)-f a) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert b L hb ih =>
      have hdis : Disjoint (U b) (L.biUnion U) := by
        apply Finset.disjoint_left.mpr
        intro i hi hmem
        obtain ⟨c,hcL,hiC⟩ := Finset.mem_biUnion.mp hmem
        have hne:b≠c := by intro h; subst c; exact hb hcL
        exact Finset.disjoint_left.mp (hd b (Finset.mem_insert_self _ _) c (Finset.mem_insert_of_mem hcL) hne) hi hiC
      have hcross : ∀ i∈U b,∀ j∈L.biUnion U,CrossZero f i j := by
        intro i hi j hj
        obtain ⟨c,hcL,hjC⟩ := Finset.mem_biUnion.mp hj
        have hne:b≠c := by intro h; subst c; exact hb hcL
        exact hc b (Finset.mem_insert_self _ _) c (Finset.mem_insert_of_mem hcL) hne i hi j hjC
      rw [Finset.biUnion_insert,Finset.sum_insert hb,block_add f (U b) (L.biUnion U) hdis hcross]
      rw [ih (fun b hb c hc hne => hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hne)
        (fun b hb c hcL hne => hc b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hcL) hne)]

theorem partition_reconstruct [Fintype I] (L:Finset B) (U:B→Finset I) (f:(I→X)→G)
    (cover:L.biUnion U=Finset.univ)
    (hd:∀ b∈L,∀ c∈L,b≠c→Disjoint (U b) (U c))
    (hc:∀ b∈L,∀ c∈L,b≠c→∀ i∈U b,∀ j∈U c,CrossZero f i j)
    (x a:I→X) :
    f x=f a+∑ b∈L,(f (patch (U b) x a)-f a) := by
  have hh:=partition_anchored L U f hd hc x a
  rw [cover,patch_univ] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

end Differences

section ProductRecognition
variable {I X B : Type*} [DecidableEq I] [DecidableEq B]

def Visible (P:Set (I→X)) (U:Finset I) (x:I→X) :=
  ∃ y∈P, ∀ i∈U,x i=y i

omit [DecidableEq B] in
theorem local_zero_from_joint (L:Finset B) (U:B→Finset I) (D:(I→X)→ℝ)
    (a x:I→X) (hn:∀ x,0≤D x) (hrec:∀ x,D x=∑ b∈L,D (patch (U b) x a))
    (hx:D x=0) (b:B) (hb:b∈L) : D (patch (U b) x a)=0 := by
  have hsum:=hrec x
  rw [hx] at hsum
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hn _)).mp hsum.symm b hb

omit [DecidableEq B] in
theorem product_recognition (L:Finset B) (U:B→Finset I) (D:(I→X)→ℝ)
    (a x:I→X) (hn:∀ x,0≤D x) (hrec:∀ x,D x=∑ b∈L,D (patch (U b) x a)) :
    D x=0 ↔ ∀ b∈L,Visible {z|D z=0} (U b) x := by
  constructor
  · intro h b hb
    exact ⟨x,h,fun i _=>rfl⟩
  · intro h
    rw [hrec]
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨y,hy,he⟩ := h b hb
    rw [patch_agree (U b) x y a he]
    exact local_zero_from_joint L U D a y hn hrec hy b hb

theorem zero_anchor_partition [Fintype I] (L:Finset B) (U:B→Finset I) (D:(I→X)→ℝ)
    (cover:L.biUnion U=Finset.univ)
    (hd:∀ b∈L,∀ c∈L,b≠c→Disjoint (U b) (U c))
    (hc:∀ b∈L,∀ c∈L,b≠c→∀ i∈U b,∀ j∈U c,CrossZero D i j)
    (a:I→X) (ha:D a=0) (x:I→X) :
    D x=∑ b∈L,D (patch (U b) x a) := by
  rw [partition_reconstruct L U D cover hd hc x a,ha]
  simp

theorem exact_product_from_cross [Fintype I] (L:Finset B) (U:B→Finset I) (D:(I→X)→ℝ)
    (cover:L.biUnion U=Finset.univ)
    (hd:∀ b∈L,∀ c∈L,b≠c→Disjoint (U b) (U c))
    (hc:∀ b∈L,∀ c∈L,b≠c→∀ i∈U b,∀ j∈U c,CrossZero D i j)
    (a:I→X) (ha:D a=0) (hn:∀ x,0≤D x) (x:I→X) :
    D x=0 ↔ ∀ b∈L,Visible {z|D z=0} (U b) x :=
  product_recognition L U D a x hn (zero_anchor_partition L U D cover hd hc a ha)

end ProductRecognition

section Finest
variable {I X G B K:Type*} [DecidableEq I] [AddCommGroup G]
variable (F:K→(I→X)→G)

def Edge (i j:I):Prop := i≠j ∧ ∃ k,¬CrossZero (F k) i j

theorem edge_symm {i j:I} (h:Edge F i j) : Edge F j i := by
  obtain ⟨hij,k,hk⟩:=h
  exact ⟨Ne.symm hij,k,fun hz=>hk (cross_swap (F k) j i (Ne.symm hij) hz)⟩

def Respects (owner:I→B) : Prop := ∀ i j, Edge F i j → owner i=owner j

theorem respects_iff (owner:I→B) : Respects F owner ↔
    ∀ i j,owner i≠owner j→∀ k,CrossZero (F k) i j := by
  constructor
  · intro h i j hn k
    by_contra hz
    exact hn (h i j ⟨fun e=>hn (congrArg owner e),k,hz⟩)
  · intro h i j he
    by_contra hn
    obtain ⟨_,k,hk⟩:=he
    exact hk (h i j hn k)

theorem path_respected (owner:I→B) (h:Respects F owner) {i j:I}
    (hp:Relation.ReflTransGen (Edge F) i j) : owner i=owner j := by
  induction hp with
  | refl => rfl
  | tail _ he ih => exact ih.trans (h _ _ he)

theorem path_has_edge {i j:I} (h:Edge F i j) :
    Relation.ReflTransGen (Edge F) i j := .single h

theorem path_symm {i j:I} (h:Relation.ReflTransGen (Edge F) i j) :
    Relation.ReflTransGen (Edge F) j i := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (edge_symm F he)).trans ih

def componentSetoid : Setoid I where
  r:=Relation.ReflTransGen (Edge F)
  iseqv:=⟨fun _=>.refl,fun h=>path_symm F h,fun h h' => h.trans h'⟩

def component (i:I) : Quotient (componentSetoid F) := Quotient.mk _ i

theorem component_eq_iff (i j:I) : component F i=component F j ↔
    Relation.ReflTransGen (Edge F) i j := Quotient.eq

theorem component_admissible : Respects F (component F) := by
  intro i j hej
  exact (component_eq_iff F i j).mpr (path_has_edge F hej)

theorem component_finest (owner:I→B) (h:Respects F owner) (i j:I)
    (he:component F i=component F j) : owner i=owner j :=
  path_respected F owner h ((component_eq_iff F i j).mp he)

end Finest

section Certificates
variable {I X W G:Type*} [DecidableEq I] [AddCommGroup G]

def projected (E:Set (X×W)) : Set X := Prod.fst '' E

omit [DecidableEq I] in
theorem product_projection (E:I→Set (X×W)) (x:I→X) :
    (∀ i,x i∈projected (E i)) ↔
      ∃ e:I→X×W,(∀ i,e i∈E i) ∧ ∀ i,(e i).1=x i := by
  constructor
  · intro h
    choose e he hxe using h
    exact ⟨e,he,hxe⟩
  · rintro ⟨e,he,hx⟩ i
    exact ⟨e i,he i,hx i⟩

theorem component_fiber_constant (L:Finset I) (E:I→Set (X×W))
    (f:(I→X)→G) (g:I→X×W→G) (e0:I→X×W) (he0:∀ i,e0 i∈E i)
    (h:∀ e:I→X×W,(∀ i,e i∈E i)→f (fun i=>(e i).1)=∑ i∈L,g i (e i))
    (i:I) (hi:i∈L) (u v:X×W) (hu:u∈E i) (hv:v∈E i) (he:u.1=v.1) :
    g i u=g i v := by
  let eu:=Function.update e0 i u
  let ev:=Function.update e0 i v
  have hmem (w:X×W) (hw:w∈E i) (j:I) : Function.update e0 i w j∈E j := by
    by_cases hj:j=i
    · subst j; simpa using hw
    · simpa [Function.update_of_ne hj] using he0 j
  have hproj : (fun j=>(eu j).1)=(fun j=>(ev j).1) := by
    funext j
    by_cases hj:j=i
    · subst j; simpa [eu,ev] using he
    · simp [eu,ev,Function.update_of_ne hj]
  have hsum := (h eu (hmem u hu)).symm.trans (congrArg f hproj |>.trans (h ev (hmem v hv)))
  have hrest: (∑ j∈L.erase i,g j (eu j))=∑ j∈L.erase i,g j (ev j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne: j≠i := (Finset.mem_erase.mp hj).1
    simp [eu,ev,Function.update_of_ne hne]
  rw [←Finset.sum_erase_add _ _ hi,←Finset.sum_erase_add _ _ hi] at hsum
  rw [hrest] at hsum
  have hh:=add_left_cancel hsum
  simpa [eu,ev] using hh

end Certificates

section Mobius
variable {I X G : Type*} [DecidableEq I] [AddCommGroup G]

def delta (S:Finset I) (f:(I→X)→G) (a x:I→X) : G :=
  ∑ T∈S.powerset, ((-1:ℤ)^(S.card-T.card)) • f (patch T x a)

@[simp] theorem delta_empty (f:(I→X)→G) (a x:I→X) : delta ∅ f a x=f a := by
  simp [delta]

theorem powerset_piece_disjoint {S:Finset I} {i:I} (hi:i∉S) :
    Disjoint S.powerset (S.powerset.image (insert i)) := by
  apply Finset.disjoint_left.mpr
  intro T ht hmem
  obtain ⟨V,_,he⟩ := Finset.mem_image.mp hmem
  have htS:=Finset.mem_powerset.mp ht
  have hnot:i∉T := fun h=>hi (htS h)
  exact hnot (he ▸ Finset.mem_insert_self _ _)

theorem powerset_insert_injective {S:Finset I} {i:I} (hi:i∉S) :
    Set.InjOn (insert i) (↑S.powerset:Set (Finset I)) := by
  intro T hT V hV h
  have ht:i∉T := fun hh=>hi ((Finset.mem_powerset.mp hT) hh)
  have hv:i∉V := fun hh=>hi ((Finset.mem_powerset.mp hV) hh)
  have he:=congrArg (fun z:Finset I=>z.erase i) h
  simpa [Finset.erase_insert ht,Finset.erase_insert hv] using he

theorem delta_insert {S:Finset I} {i:I} (hi:i∉S)
    (f:(I→X)→G) (a x:I→X) :
    delta (insert i S) f a x=delta S f (patch {i} x a) x-delta S f a x := by
  unfold delta
  rw [Finset.powerset_insert, Finset.sum_union (powerset_piece_disjoint hi),
    Finset.sum_image (powerset_insert_injective hi)]
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hts:=Finset.mem_powerset.mp hT
  have ht:i∉T := fun h=>hi (hts h)
  have hcard:=Finset.card_le_card hts
  rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem ht]
  have hc:S.card+1-T.card=(S.card-T.card)+1 := by omega
  rw [hc,Nat.add_sub_add_right,pow_succ, mul_smul,neg_one_zsmul]
  have hp : patch (insert i T) x a=patch T x (patch {i} x a) := by
    rw [patch_union]
    congr 1
    simp
  rw [hp]
  rw [smul_neg]
  abel

theorem delta_expansion (S:Finset I) (f:(I→X)→G) (a x:I→X) :
    (∑ T∈S.powerset,delta T f a x)=f (patch S x a) := by
  induction S using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.powerset_insert,Finset.sum_union (powerset_piece_disjoint hi),
        Finset.sum_image (powerset_insert_injective hi)]
      have hh: (∑ T∈S.powerset,delta (insert i T) f a x)=
          ∑ T∈S.powerset,(delta T f (patch {i} x a) x-delta T f a x) := by
        apply Finset.sum_congr rfl
        intro T hT
        exact delta_insert (fun h=>hi ((Finset.mem_powerset.mp hT) h)) f a x
      rw [hh,Finset.sum_sub_distrib,ih a,ih (patch {i} x a)]
      have hp:patch (insert i S) x a=patch S x (patch {i} x a) := by
        rw [patch_union]; congr 1; simp
      rw [hp]; abel

theorem delta_local (S:Finset I) (f:(I→X)→G) (a:I→X) :
    Local S (fun x=>delta S f a x) := by
  intro x y h
  unfold delta
  apply Finset.sum_congr rfl
  intro T hT
  rw [patch_agree T x y a (fun i hi=>h i ((Finset.mem_powerset.mp hT) hi))]

theorem delta_local_zero (S U:Finset I) (f:(I→X)→G) (hl:Local U f)
    (hn:¬S⊆U) (a x:I→X) : delta S f a x=0 := by
  have h : ∃ i∈S,i∉U := by
    by_contra hh
    apply hn
    intro i hi
    by_contra hiu
    exact hh ⟨i,hi,hiu⟩
  obtain ⟨i,hi,hiu⟩:=h
  have hnmem:i∉S.erase i := Finset.notMem_erase _ _
  rw [←Finset.insert_erase hi,delta_insert hnmem]
  have hd:Disjoint U ({i}:Finset I) := by simpa [Finset.disjoint_singleton_right]
  unfold delta
  have hsame:(∑ T∈(S.erase i).powerset,(-1:ℤ)^((S.erase i).card-T.card) • f (patch T x (patch {i} x a)))=
      ∑ T∈(S.erase i).powerset,(-1:ℤ)^((S.erase i).card-T.card) • f (patch T x a) := by
    apply Finset.sum_congr rfl; intro T hT
    rw [local_swap_irrelevant f hl hd]
  rw [hsame,sub_self]

variable {B:Type*} [DecidableEq B]

omit [DecidableEq B] in
theorem delta_sum (S:Finset I) (L:Finset B) (g:B→(I→X)→G) (a x:I→X):
    delta S (fun z=>∑ b∈L,g b z) a x = ∑ b∈L,delta S (g b) a x := by
  unfold delta
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq B] in
theorem scope_necessary (L:Finset B) (U:B→Finset I) (f:(I→X)→G)
    (g:B→(I→X)→G) (hl:∀ b∈L,Local (U b) (g b))
    (hf:∀ x,f x=∑ b∈L,g b x) (S:Finset I)
    (hn:∀ b∈L,¬S⊆U b) (a x:I→X) : delta S f a x=0 := by
  have he:f=(fun z=>∑ b∈L,g b z) := funext hf
  rw [he,delta_sum]
  apply Finset.sum_eq_zero
  intro b hb
  exact delta_local_zero S (U b) (g b) (hl b hb) (hn b hb) a x

theorem scope_sufficient [Fintype I] (L:Finset B) (U:B→Finset I) (f:(I→X)→G) (a:I→X)
    (h:∀ S:Finset I, (∀ b∈L,¬S⊆U b)→∀ x,delta S f a x=0) :
    ∃ g:B→(I→X)→G,(∀ b∈L,Local (U b) (g b))∧∀ x,f x=∑ b∈L,g b x := by
  classical
  let owner (S:Finset I):Option B :=
    if p:∃ b∈L,S⊆U b then some p.choose else none
  have ho (S:Finset I) (b:B) (hb:owner S=some b): b∈L ∧ S⊆U b := by
    by_cases p:∃ b∈L,S⊆U b
    · have he:p.choose=b := by simpa [owner,p] using hb
      simpa [←he] using p.choose_spec
    · simp [owner,p] at hb
  let g (b:B) (x:I→X):G :=
    ∑ S∈(Finset.univ:Finset I).powerset, if owner S=some b then delta S f a x else 0
  refine ⟨g,?_,?_⟩
  · intro b hb x y he
    unfold g
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hh:owner S=some b
    · simp only [hh,if_true]
      exact delta_local S f a x y (fun i hi=>he i ((ho S b hh).2 hi))
    · simp [hh]
  · intro x
    have he:=delta_expansion (Finset.univ:Finset I) f a x
    rw [patch_univ] at he
    rw [←he]
    unfold g
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases p:∃ b∈L,S⊆U b
    · have hp:owner S=some p.choose := by simp [owner,p]
      rw [Finset.sum_eq_single p.choose]
      · simp [hp]
      · intro b _ hne; simp [hp,Ne.symm hne]
      · intro hh; exact (hh p.choose_spec.1).elim
    · have hz:delta S f a x=0 := h S (fun b hb hsub=>p ⟨b,hb,hsub⟩) x
      simp [owner,p,hz]

theorem scope_iff [Fintype I] (L:Finset B) (U:B→Finset I) (f:(I→X)→G) (a:I→X) :
    (∃ g:B→(I→X)→G,(∀ b∈L,Local (U b) (g b))∧∀ x,f x=∑ b∈L,g b x) ↔
      ∀ S:Finset I,(∀ b∈L,¬S⊆U b)→∀ x,delta S f a x=0 := by
  constructor
  · rintro ⟨g,hl,hf⟩ S hn x
    exact scope_necessary L U f g hl hf S hn a x
  · exact scope_sufficient L U f a

end Mobius

end
end SemialgebraicFactors
