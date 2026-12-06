import Mathlib

namespace ReusableNative
open Classical
open scoped BigOperators
noncomputable section

section Incidence
universe u v
variable {V : Type u} {E : Type v} {G H : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [AddCommGroup G] [AddCommGroup H]

def single {I : Type*} [DecidableEq I] (i : I) (a : G) : I → G :=
  fun j => if j = i then a else 0

theorem single_same {I : Type*} [DecidableEq I] (i : I) (a : G) :
    single i a i = a := by simp [single]

theorem single_other {I : Type*} [DecidableEq I] {i j : I} (h : j ≠ i) (a : G) :
    single i a j = 0 := by simp [single,h]

theorem single_zero {I : Type*} [DecidableEq I] (i : I) : single i (0:G) = 0 := by
  ext j; simp [single]

theorem single_add {I : Type*} [DecidableEq I] (i : I) (a b : G) :
    single i (a+b) = single i a + single i b := by
  ext j; simp [single]; split <;> simp_all

theorem single_neg {I : Type*} [DecidableEq I] (i : I) (a : G) :
    single i (-a) = -(single i a) := by
  ext j; simp [single]; split <;> simp_all

theorem single_map {I : Type*} [DecidableEq I] (f : G →+ H) (i : I) (a : G) :
    (fun j => f (single i a j)) = single i (f a) := by
  ext j; by_cases hj : j=i <;> simp [single,hj]

theorem sum_single_cut {I : Type*} [DecidableEq I] (S : Finset I) (i : I) (a : G) :
    (∑ j∈S, single i a j) = if i∈S then a else 0 := by
  simp [single]

theorem sum_single_recover {I : Type*} [Fintype I] [DecidableEq I] (x : I→G) :
    (∑ i,single i (x i)) = x := by
  ext j
  simp [single,Finset.sum_ite_eq,Finset.sum_ite_eq']

def bd (s t : E → V) : (E→G) →+ (V→G) where
  toFun x v := ∑ e, (single (t e) (x e) v - single (s e) (x e) v)
  map_zero' := by ext v; simp [single]
  map_add' x y := by
    ext v
    change (∑ e,(single (t e) (x e+y e) v-single (s e) (x e+y e) v)) =
      (∑ e,(single (t e) (x e) v-single (s e) (x e) v))+
      ∑ e,(single (t e) (y e) v-single (s e) (y e) v)
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    rw [single_add,single_add,Pi.add_apply,Pi.add_apply]
    abel

theorem bd_apply (s t : E→V) (x : E→G) (v : V) :
    bd s t x v = ∑e,(single (t e) (x e) v-single (s e) (x e) v) := rfl

theorem bd_single (s t : E→V) (e : E) (a : G) :
    bd s t (single e a) = single (t e) a-single (s e) a := by
  ext v
  rw [bd_apply]
  rw [Finset.sum_eq_single e]
  · simp [single]
  · intro b hb hbe
    simp [single,hbe]
  · simp

theorem bd_cut (s t : E→V) (C : Finset V) (x : E→G) :
    (∑v∈C,bd s t x v) =
      ∑e,((if t e∈C then x e else 0)-(if s e∈C then x e else 0)) := by
  simp only [bd_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib,sum_single_cut,sum_single_cut]

theorem bd_total (s t : E→V) (x : E→G) : (∑v,bd s t x v)=0 := by
  rw [bd_cut]; simp

def deposit (root : V→V) : (V→G) →+ (V→G) where
  toFun x v := ∑ i,single (root i) (x i) v
  map_zero' := by ext v; simp [single]
  map_add' x y := by
    ext v
    change (∑ i,single (root i) (x i+y i) v) =
      (∑ i,single (root i) (x i) v)+∑ i,single (root i) (y i) v
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [single_add,Pi.add_apply]

theorem deposit_apply (root : V→V) (x : V→G) (v : V) :
    deposit root x v = ∑ i,single (root i) (x i) v := rfl

theorem deposit_single (root : V→V) (v : V) (a : G) :
    deposit root (single v a)=single (root v) a := by
  ext w
  rw [deposit_apply,Finset.sum_eq_single v]
  · simp [single]
  · intro b hb hn; simp [single,hn]
  · simp

theorem deposit_bd (s t : E→V) (root : V→V)
    (hr : ∀e, root (s e)=root (t e)) (x : E→G) :
    deposit root (bd s t x)=0 := by
  rw [←sum_single_recover x, map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [bd_single,map_sub,deposit_single,deposit_single,hr]
  simp

theorem bd_map (s t : E→V) (f : G→+H) (x : E→G) :
    (fun v=>f (bd s t x v))=bd s t (fun e=>f (x e)) := by
  ext v; simp only [bd_apply,map_sum,map_sub]
  apply Finset.sum_congr rfl
  intro e _
  simp only [single]
  split <;> split <;> simp_all

theorem deposit_map (root : V→V) (f : G→+H) (x : V→G) :
    (fun v=>f (deposit root x v))=deposit root (fun v=>f (x v)) := by
  ext v; simp only [deposit_apply,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : v=root e <;> simp [single,ht]

inductive Walk (s t : E→V) : V→V→Type (max u v)
  | nil (v : V) : Walk s t v v
  | forward {u : V} (e : E) (p : Walk s t u (s e)) : Walk s t u (t e)
  | backward {u : V} (e : E) (p : Walk s t u (t e)) : Walk s t u (s e)

variable {s t : E→V}
def walkFlow : {u v : V} → Walk s t u v → G → E→G
  | _,_,.nil _,_ => 0
  | _,_,.forward e p,a => walkFlow p a + single e a
  | _,_,.backward e p,a => walkFlow p a - single e a

theorem bd_walk {u v : V} (p : Walk s t u v) (a : G) :
    bd s t (walkFlow p a)=single v a-single u a := by
  induction p with
  | nil => simp [walkFlow]
  | forward e p ih =>
    rw [walkFlow,map_add,ih,bd_single]
    abel
  | backward e p ih =>
    rw [walkFlow,map_sub,ih,bd_single]
    abel

def walkWithin (T : Finset E) : {u v : V} → Walk s t u v → Prop
  | _,_,.nil _ => True
  | _,_,.forward e p => e∈T ∧ walkWithin T p
  | _,_,.backward e p => e∈T ∧ walkWithin T p

def supported (T : Finset E) (x : E→G) : Prop := ∀e, e∉T → x e=0

theorem supported_zero (T : Finset E) : supported T (0:E→G) := by
  intro e he; rfl

theorem supported_add {T : Finset E} {x y : E→G}
    (hx : supported T x) (hy : supported T y) : supported T (x+y) := by
  intro e he; simp [hx e he,hy e he]

theorem supported_sub {T : Finset E} {x y : E→G}
    (hx : supported T x) (hy : supported T y) : supported T (x-y) := by
  intro e he; simp [hx e he,hy e he]

theorem supported_single {T : Finset E} {e : E} (he : e∈T) (a : G) :
    supported T (single e a) := by
  intro j hj
  have h : j≠e := fun eq=>hj (eq.symm ▸ he)
  exact single_other h a

theorem walk_supported {T : Finset E} {u v : V} (p : Walk s t u v)
    (h : walkWithin T p) (a : G) : supported T (walkFlow p a) := by
  induction p with
  | nil => simpa [walkFlow] using (supported_zero (G:=G) T)
  | forward e p ih =>
    have h' : e∈T ∧ walkWithin T p := by simpa [walkWithin] using h
    simpa [walkFlow] using (supported_add (ih h'.2) (supported_single h'.1 a))
  | backward e p ih =>
    have h' : e∈T ∧ walkWithin T p := by simpa [walkWithin] using h
    simpa [walkFlow] using (supported_sub (ih h'.2) (supported_single h'.1 a))

theorem walk_map {u v : V} (p : Walk s t u v) (f : G→+H) (a : G) :
    (fun e=>f (walkFlow p a e))=walkFlow p (f a) := by
  induction p with
  | nil => ext j; simp [walkFlow]
  | forward e p ih =>
    ext j
    have hh := congrFun ih j
    simp only [walkFlow,Pi.add_apply,map_add,hh]
    by_cases h : j=e <;> simp [single,h]
  | backward e p ih =>
    ext j
    have hh := congrFun ih j
    simp only [walkFlow,Pi.sub_apply,map_sub,hh]
    by_cases h : j=e <;> simp [single,h]

def sectionFlow (root : V→V) (p : ∀v,Walk s t (root v) v) (c : V→G) : E→G :=
  ∑v,walkFlow (p v) (c v)

theorem section_boundary (root : V→V) (p : ∀v,Walk s t (root v) v) (c : V→G) :
    bd s t (sectionFlow root p c)=c-deposit root c := by
  unfold sectionFlow
  rw [map_sum]
  simp only [bd_walk]
  rw [Finset.sum_sub_distrib,sum_single_recover]
  congr 1
  ext v; simp [deposit_apply,Finset.sum_apply]

theorem section_supported (T : Finset E) (root : V→V)
    (p : ∀v,Walk s t (root v) v) (hp : ∀v,walkWithin T (p v)) (c : V→G) :
    supported T (sectionFlow root p c) := by
  intro e he
  simp only [sectionFlow,Finset.sum_apply]
  exact Finset.sum_eq_zero (fun v _=>walk_supported (p v) (hp v) (c v) e he)

theorem section_correct (root : V→V) (p : ∀v,Walk s t (root v) v)
    (c : V→G) (hc : deposit root c=0) :
    bd s t (sectionFlow root p c)=c := by simp [section_boundary,hc]

theorem section_map (root : V→V) (p : ∀v,Walk s t (root v) v)
    (f : G→+H) (c : V→G) :
    (fun e=>f (sectionFlow root p c e))=sectionFlow root p (fun v=>f (c v)) := by
  ext e
  simp only [sectionFlow,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  exact congrFun (walk_map (p v) f (c v)) e

def crosses (C : Finset V) (e : E) : Prop := (s e∈C) ≠ (t e∈C)

theorem tree_injective (T : Finset E)
    (hcut : ∀e∈T,∃C : Finset V, crosses (s:=s) (t:=t) C e ∧
       (∀j∈T,j≠e→¬crosses (s:=s) (t:=t) C j))
    {x : E→G} (hx : supported T x) (hz : bd s t x=0) : x=0 := by
  ext e
  by_cases he : e∈T
  · obtain ⟨C,hC,hrest⟩:=hcut e he
    have hsum := bd_cut s t C x
    rw [hz] at hsum
    simp only [Pi.zero_apply,Finset.sum_const_zero] at hsum
    rw [Finset.sum_eq_single e] at hsum
    · unfold crosses at hC
      by_cases hs : s e∈C <;> by_cases ht : t e∈C
      · exact (hC (propext ⟨fun _=>ht,fun _=>hs⟩)).elim
      · simpa [hs,ht] using hsum.symm
      · simpa [hs,ht] using hsum.symm
      · exact (hC (propext ⟨fun h=>False.elim (hs h),fun h=>False.elim (ht h)⟩)).elim
    · intro j hj hje
      by_cases hjT : j∈T
      · have hh := hrest j hjT hje
        have heq : (s j∈C)=(t j∈C) := not_not.mp hh
        simp only [heq,sub_self]
      · simp [hx j hjT]
    · simp
  · exact hx e he

theorem tree_unique (T : Finset E)
    (hcut : ∀e∈T,∃C : Finset V, crosses (s:=s) (t:=t) C e ∧
       (∀j∈T,j≠e→¬crosses (s:=s) (t:=t) C j))
    {x y : E→G} (hx : supported T x) (hy : supported T y)
    (h : bd s t x=bd s t y) : x=y := by
  apply sub_eq_zero.mp
  apply tree_injective T hcut (supported_sub hx hy)
  rw [map_sub,h,sub_self]

def restrictOff (T : Finset E) (x : E→G) : E→G :=
  fun e=>if e∈T then 0 else x e

theorem restrictOff_tree (T : Finset E) (x : E→G) {e : E} (h : e∈T) :
    restrictOff T x e=0 := by simp [restrictOff,h]

theorem restrictOff_free (T : Finset E) (x : E→G) {e : E} (h : e∉T) :
    restrictOff T x e=x e := by simp [restrictOff,h]

theorem restrictOff_idem (T : Finset E) (x : E→G) :
    restrictOff T (restrictOff T x)=restrictOff T x := by
  ext e; by_cases h:e∈T <;> simp [restrictOff,h]

theorem restrictOff_supported (T : Finset E) (x : E→G) (h : supported T x) :
    restrictOff T x=0 := by ext e; by_cases he:e∈T <;> simp [restrictOff,he,h e]

theorem residual_supported (T : Finset E) (x : E→G) :
    supported T (x-restrictOff T x) := by intro e he; simp [restrictOff,he]

theorem restrictOff_add (T : Finset E) (x y : E→G) :
    restrictOff T (x+y)=restrictOff T x+restrictOff T y := by
  ext e; by_cases he:e∈T <;> simp [restrictOff,he]

theorem restrictOff_map (T : Finset E) (x : E→G) (f : G→+H) :
    (fun e=>f (restrictOff T x e))=restrictOff T (fun e=>f (x e)) := by
  ext e; by_cases he:e∈T <;> simp [restrictOff,he]

def assemble (root : V→V) (p : ∀v,Walk s t (root v) v)
    (c : V→G) (z : E→G) : E→G :=
  sectionFlow root p (c-bd s t z)+z

theorem assemble_boundary (root : V→V) (p : ∀v,Walk s t (root v) v)
    (hr : ∀e,root (s e)=root (t e)) (c : V→G)
    (hc : deposit root c=0) (z : E→G) :
    bd s t (assemble root p c z)=c := by
  unfold assemble
  rw [map_add,section_boundary,map_sub,hc,deposit_bd s t root hr,sub_zero,sub_zero]
  abel

theorem assemble_free (T : Finset E) (root : V→V) (p : ∀v,Walk s t (root v) v)
    (hp : ∀v,walkWithin T (p v)) (c : V→G) (z : E→G) :
    restrictOff T (assemble root p c z)=restrictOff T z := by
  unfold assemble
  rw [restrictOff_add,restrictOff_supported T _ (section_supported T root p hp _),zero_add]

theorem assemble_original (T : Finset E) (root : V→V) (p : ∀v,Walk s t (root v) v)
    (hp : ∀v,walkWithin T (p v)) (hr : ∀e,root (s e)=root (t e))
    (hcut : ∀e∈T,∃C : Finset V, crosses (s:=s) (t:=t) C e ∧
       (∀j∈T,j≠e→¬crosses (s:=s) (t:=t) C j))
    (c : V→G) (x : E→G) (hx : bd s t x=c) :
    assemble root p c (restrictOff T x)=x := by
  have hc : deposit root c=0 := by rw [←hx]; exact deposit_bd s t root hr x
  let y:=assemble root p c (restrictOff T x)
  have hy : bd s t y=c := assemble_boundary root p hr c hc _
  have hfree : restrictOff T y=restrictOff T x := by
    unfold y; rw [assemble_free T root p hp,restrictOff_idem]
  have heq : y-restrictOff T x=x-restrictOff T x := by
    apply tree_unique T hcut
    · rw [←hfree]; exact residual_supported T y
    · exact residual_supported T x
    · simp [hy,hx]
  exact sub_left_inj.mp heq

theorem assemble_map (root : V→V) (p : ∀v,Walk s t (root v) v)
    (f : G→+H) (c : V→G) (z : E→G) :
    (fun e=>f (assemble root p c z e))=assemble root p (fun v=>f (c v)) (fun e=>f (z e)) := by
  unfold assemble
  have he : (fun v=>f ((c-bd s t z) v)) =
    (fun v=>f (c v))-bd s t (fun e=>f (z e)) := by
    ext v; simp only [Pi.sub_apply,map_sub]; rw [←congrFun (bd_map s t f z) v]
  ext e
  simp only [Pi.add_apply,map_add]
  rw [congrFun (section_map root p f (c-bd s t z)) e]
  rw [he]

def Solutions (s t : E→V) (c : V→G) := {x : E→G // bd s t x=c}
def Free (T : Finset E) (G : Type*) [AddCommGroup G] :=
  {z : E→G // restrictOff T z=z}

def solutionEquiv (T : Finset E) (root : V→V) (p : ∀v,Walk s t (root v) v)
    (hp : ∀v,walkWithin T (p v)) (hr : ∀e,root (s e)=root (t e))
    (hcut : ∀e∈T,∃C : Finset V, crosses (s:=s) (t:=t) C e ∧
       (∀j∈T,j≠e→¬crosses (s:=s) (t:=t) C j))
    (c : V→G) (hc : deposit root c=0) : Free T G ≃ Solutions s t c where
  toFun z:=⟨assemble root p c z.val,assemble_boundary root p hr c hc z.val⟩
  invFun x:=⟨restrictOff T x.val,restrictOff_idem T x.val⟩
  left_inv z:=by apply Subtype.ext; exact (assemble_free T root p hp c z.val).trans z.property
  right_inv x:=by apply Subtype.ext; exact assemble_original T root p hp hr hcut c x.val x.property

theorem incidence_exists_iff (root : V→V) (p : ∀v,Walk s t (root v) v)
    (hr : ∀e,root (s e)=root (t e)) (c : V→G) :
    (∃x : E→G,bd s t x=c) ↔ deposit root c=0 := by
  constructor
  · rintro ⟨x,h⟩; rw [←h]; exact deposit_bd s t root hr x
  · intro h; exact ⟨sectionFlow root p c,section_correct root p c h⟩

end Incidence


section ClauseLogic
variable {I : Type*} [DecidableEq I]
abbrev Lit (I : Type*) := I × Bool
abbrev Clause (I : Type*) := Finset (Lit I)

def ltrue (v : I→Bool) (l : Lit I) : Prop := v l.1=l.2
def sat (v : I→Bool) (C : Clause I) : Prop := ∃ l∈C,ltrue v l
def models (F : Set (Clause I)) (v : I→Bool) : Prop := ∀C∈F,sat v C

theorem sat_mono {v : I→Bool} {C D : Clause I} (h : C⊆D) :
    sat v C→sat v D := by
  rintro ⟨l,hl,ht⟩
  exact ⟨l,h hl,ht⟩

theorem sat_empty (v : I→Bool) : ¬sat v ∅ := by simp [sat]

theorem sat_unit (v : I→Bool) (i : I) (b : Bool) :
    sat v ({(i,b)}:Clause I) ↔ v i=b := by simp [sat,ltrue]

theorem sat_union (v : I→Bool) (C D : Clause I) :
    sat v (C∪D) ↔ sat v C ∨ sat v D := by
  unfold sat; simp only [Finset.mem_union]
  aesop

theorem resolve_sound (v : I→Bool) (i : I) (C D : Clause I)
    (hc : sat v (insert (i,true) C)) (hd : sat v (insert (i,false) D)) :
    sat v (C∪D) := by
  apply (sat_union v C D).2
  cases hv:v i
  · left
    rcases hc with ⟨l,hl,ht⟩
    rcases Finset.mem_insert.mp hl with hl|hl
    · subst l; simp [ltrue,hv] at ht
    · exact ⟨l,hl,ht⟩
  · right
    rcases hd with ⟨l,hl,ht⟩
    rcases Finset.mem_insert.mp hl with hl|hl
    · subst l; simp [ltrue,hv] at ht
    · exact ⟨l,hl,ht⟩

inductive Derives (F : Set (Clause I)) : Clause I→Prop
  | premise {C} : C∈F→Derives F C
  | weaken {C D} : Derives F C→C⊆D→Derives F D
  | resolve (i : I) {C D} : Derives F (insert (i,true) C) →
      Derives F (insert (i,false) D) → Derives F (C∪D)

theorem derives_sound {F : Set (Clause I)} {C : Clause I}
    (h : Derives F C) (v : I→Bool) (hv : models F v) : sat v C := by
  induction h with
  | premise h => exact hv _ h
  | weaken _ h ih => exact sat_mono h ih
  | resolve i _ _ ih jh => exact resolve_sound v i _ _ ih jh

theorem derives_refutes (F : Set (Clause I)) (h : Derives F ∅) : ¬∃v,models F v := by
  rintro ⟨v,hv⟩
  exact sat_empty v (derives_sound h v hv)

theorem derives_monotone {F H : Set (Clause I)} (h : F⊆H)
    {C : Clause I} (d : Derives F C) : Derives H C := by
  induction d with
  | premise hm => exact .premise (h hm)
  | weaken _ hh ih => exact .weaken ih hh
  | resolve i _ _ ih jh => exact .resolve i ih jh

theorem derives_cut {F H : Set (Clause I)}
    (h : ∀ C∈H,Derives F C) {C : Clause I} (d : Derives H C) :
    Derives F C := by
  induction d with
  | premise hd => exact h _ hd
  | weaken _ hh ih => exact .weaken ih hh
  | resolve i _ _ ih jh => exact .resolve i ih jh

def block (s : Finset I) (v : I→Bool) : Clause I :=
  s.image (fun i=>(i,!v i))

theorem block_empty (v : I→Bool) : block ∅ v=∅ := by simp [block]

theorem block_insert (s : Finset I) (i : I) (v : I→Bool) :
    block (insert i s) v=insert (i,!v i) (block s v) := by simp [block]

theorem block_congr {a b : I→Bool} {s : Finset I} (h : ∀i∈s,a i=b i) :
    block s a=block s b := by
  unfold block
  apply Finset.image_congr
  intro i hi; simp [h i hi]

theorem block_false (s : Finset I) (v : I→Bool) : ¬sat v (block s v) := by
  rintro ⟨l,hl,ht⟩
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hl
  unfold ltrue at ht
  cases hv:v i <;> simp [hv] at ht

theorem false_lit_sign (v : I→Bool) (l : Lit I) (h : ¬ltrue v l) :
    l.2= !v l.1 := by
  rcases l with ⟨i,b⟩
  cases hb:b <;> cases hv:v i <;> simp_all [ltrue]

theorem false_clause_subset_block [Fintype I] (v : I→Bool)
    (C : Clause I) (h : ¬sat v C) :
    C⊆block Finset.univ v := by
  intro l hl
  have hs : ¬ltrue v l := fun ht=>h ⟨l,hl,ht⟩
  apply Finset.mem_image.mpr
  refine ⟨l.1,Finset.mem_univ _,?_⟩
  exact Prod.ext rfl (false_lit_sign v l hs).symm

theorem cube_eliminate (F : Set (Clause I)) (fixed : Clause I)
    (s : Finset I) (h : ∀v : I→Bool,Derives F (fixed∪block s v)) :
    Derives F fixed := by
  induction s using Finset.induction_on with
  | empty => have hh:=h (fun _=>false); simpa [block_empty] using hh
  | @insert i s hi ih =>
    apply ih
    intro v
    let a:=Function.update v i false
    let b:=Function.update v i true
    have ha : block s a=block s v := by
      apply block_congr; intro j hj
      have hn : j≠i := by intro hji; exact hi (hji ▸ hj)
      simp [a,Function.update_of_ne hn]
    have hb : block s b=block s v := by
      apply block_congr; intro j hj
      have hn : j≠i := by intro hji; exact hi (hji ▸ hj)
      simp [b,Function.update_of_ne hn]
    have h1:=h a
    have h2:=h b
    rw [block_insert,ha] at h1
    rw [block_insert,hb] at h2
    have hta : Bool.not (a i)=true := by simp [a]
    have htb : Bool.not (b i)=false := by simp [b]
    rw [hta,Finset.union_insert] at h1
    rw [htb,Finset.union_insert] at h2
    have hd:=Derives.resolve i h1 h2
    simpa using hd

theorem derives_complete [Fintype I] (F : Set (Clause I))
    (h : ¬∃v,models F v) : Derives F ∅ := by
  apply cube_eliminate F ∅ Finset.univ
  intro v
  have hn : ¬models F v := fun hm=> h ⟨v,hm⟩
  unfold models at hn
  push_neg at hn
  obtain ⟨C,hF,hC⟩:=hn
  exact .weaken (.premise hF) (by simpa using false_clause_subset_block v C hC)

theorem refutation_iff [Fintype I] (F : Set (Clause I)) :
    Derives F ∅ ↔ ¬∃v,models F v :=
  ⟨derives_refutes F,derives_complete F⟩

theorem derives_unit_complete [Fintype I] (F : Set (Clause I)) (i : I) (b : Bool)
    (h : ∀ v : I→Bool,models F v→v i=b) :
    Derives F ({(i,b)}:Clause I) := by
  apply cube_eliminate F {(i,b)} (Finset.univ.erase i)
  intro v
  let a:=Function.update v i (!b)
  have ha : a i=!b := by simp [a]
  have hn : ¬models F a := by
    intro hm
    have hh:=h a hm
    cases b <;> simp_all
  unfold models at hn
  push_neg at hn
  obtain ⟨C,hF,hC⟩:=hn
  apply Derives.weaken (.premise hF)
  intro l hl
  have hs:=false_lit_sign a l (fun ht=>hC ⟨l,hl,ht⟩)
  apply Finset.mem_union.mpr
  by_cases hi : l.1=i
  · left
    apply Finset.mem_singleton.mpr
    apply Prod.ext hi
    rw [hi,ha,Bool.not_not] at hs
    exact hs
  · right
    apply Finset.mem_image.mpr
    refine ⟨l.1,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,?_⟩
    refine Prod.ext ?_ ?_
    · rfl
    · simpa [a,Function.update_of_ne hi] using hs.symm


def renameLit {J : Type*} (u : I→J) (l : Lit I) : Lit J := (u l.1,l.2)
def renameClause {J : Type*} [DecidableEq J] (u : I→J) (C : Clause I) : Clause J :=
  C.image (renameLit u)

theorem rename_clause_insert {J : Type*} [DecidableEq J] (u : I→J)
    (i : I) (b : Bool) (C : Clause I) :
    renameClause u (insert (i,b) C)=insert (u i,b) (renameClause u C) := by
  simp [renameClause,renameLit]

theorem rename_clause_union {J : Type*} [DecidableEq J] (u : I→J) (C D : Clause I) :
    renameClause u (C∪D)=renameClause u C∪renameClause u D := by exact Finset.image_union _ _

theorem rename_clause_comp {J K : Type*} [DecidableEq J] [DecidableEq K]
    (u : I→J) (v : J→K) (C : Clause I) :
    renameClause v (renameClause u C)=renameClause (v∘u) C := by
  rw [renameClause,renameClause,Finset.image_image]
  rfl

theorem rename_sat {J : Type*} [DecidableEq J] (u : I→J)
    (v : J→Bool) (C : Clause I) :
    sat v (renameClause u C) ↔ sat (v∘u) C := by
  constructor
  · rintro ⟨l,hl,ht⟩
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hl
    exact ⟨a,ha,ht⟩
  · rintro ⟨l,hl,ht⟩
    exact ⟨renameLit u l,Finset.mem_image.mpr ⟨l,hl,rfl⟩,ht⟩

theorem rename_derives {J : Type*} [DecidableEq J] (u : I→J)
    {F : Set (Clause I)} {C : Clause I} (h : Derives F C) :
    Derives (renameClause u '' F) (renameClause u C) := by
  induction h with
  | premise hm => exact .premise ⟨_,hm,rfl⟩
  | weaken _ hh ih => exact .weaken ih (Finset.image_subset_image hh)
  | resolve i _ _ hi hj =>
    rw [rename_clause_insert] at hi hj
    rw [rename_clause_union]
    exact .resolve (u i) hi hj

theorem fragment_apply {J : Type*} [DecidableEq J] (u : I→J)
    {F : Set (Clause I)} {C : Clause I} (d : Derives F C)
    {H : Set (Clause J)} (h : ∀ D∈F,Derives H (renameClause u D)) :
    Derives H (renameClause u C) := by
  apply derives_cut _ (rename_derives u d)
  rintro D ⟨B,hB,rfl⟩
  exact h B hB

theorem family_refutation_iff [Fintype I] {X : Type*}
    (F : ℕ→Set (Clause I)) (bad : ℕ→X→Prop)
    (hf : ∀n,(∃v,models (F n) v) ↔ ∃x,bad n x) :
    (∀n,Derives (F n) ∅) ↔ ∀n x,¬bad n x := by
  constructor
  · intro d n x hx
    exact derives_refutes _ (d n) ((hf n).2 ⟨x,hx⟩)
  · intro h n
    apply derives_complete
    intro hv
    obtain ⟨x,hx⟩:=(hf n).1 hv
    exact h n x hx

end ClauseLogic

section GateGraph

def trace (g : (n : ℕ)→(Fin n→Bool)→Bool) (n : ℕ) : Bool :=
  g n (fun i=>trace g i.val)
termination_by n
decreasing_by exact i.isLt

def TraceLaw (g : (n : ℕ)→(Fin n→Bool)→Bool) (t : ℕ→Bool) :=
  ∀n,t n=g n (fun i=>t i.val)

theorem trace_law (g : (n : ℕ)→(Fin n→Bool)→Bool) : TraceLaw g (trace g) := by
  intro n
  rw [trace]

theorem trace_unique {g : (n : ℕ)→(Fin n→Bool)→Bool} {a b : ℕ→Bool}
    (ha : TraceLaw g a) (hb : TraceLaw g b) : a=b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [ha n,hb n]
    congr 1
    funext i
    exact ih i.val i.isLt

theorem trace_exists_unique (g : (n : ℕ)→(Fin n→Bool)→Bool) :
    ∃! t,TraceLaw g t :=
  ⟨trace g,trace_law g,fun _ h=>trace_unique h (trace_law g)⟩

theorem trace_prefix {g h : (n : ℕ)→(Fin n→Bool)→Bool} (k : ℕ)
    (hh : ∀n<k,g n=h n) : ∀n<k,trace g n=trace h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [trace_law g n,trace_law h n,hh n hn]
    congr 1
    funext i
    exact ih i.val i.isLt (i.isLt.trans hn)

theorem and_exact (a b z : Bool) :
    z=(a&&b) ↔ ((!(z)||a)=true ∧ (!(z)||b)=true ∧ (!a||!b||z)=true) := by
  cases a <;> cases b <;> cases z <;> decide

theorem or_exact (a b z : Bool) :
    z=(a||b) ↔ ((!a||z)=true ∧ (!b||z)=true ∧ (a||b||!z)=true) := by
  cases a <;> cases b <;> cases z <;> decide

theorem not_exact (a z : Bool) :
    z=(!a) ↔ ((a||z)=true ∧ (!a||!z)=true) := by
  cases a <;> cases z <;> decide

theorem alias_exact (a z : Bool) :
    z=a ↔ ((!a||z)=true ∧ (a||!z)=true) := by
  cases a <;> cases z <;> decide

end GateGraph

end
end ReusableNative

-- fresh uniform reuse verification
