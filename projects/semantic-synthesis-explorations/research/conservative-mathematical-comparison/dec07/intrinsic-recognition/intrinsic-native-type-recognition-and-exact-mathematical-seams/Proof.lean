import Mathlib
namespace IntrinsicNativeType

section Relation
variable {X:Type*}
def Included (r s:X  →  X  →  Prop):Prop:=∀⦃x y⦄,r x y  →  s x y
def RelComp (r s:X  →  X  →  Prop):X  →  X  →  Prop:=fun x y=>∃z,r x z ∧ s z y
def RelMeet (r s:X  →  X  →  Prop):X  →  X  →  Prop:=fun x y=>r x y ∧ s x y
def RelEq (r s:X  →  X  →  Prop):Prop:=∀ x y,r x y ↔ s x y

theorem comp_mono {r r' s s':X  →  X  →  Prop}
    (h:Included r r') (h':Included s s'):Included (RelComp r s) (RelComp r' s') := by
  rintro x y ⟨z,hz,hz'⟩
  exact ⟨z,h hz,h' hz'⟩

theorem comp_inside {r s j:X  →  X  →  Prop}(hr:Included r j)(hs:Included s j)
    (ht:Transitive j):Included (RelComp r s) j := by
  rintro x y ⟨z,hz,hz'⟩
  exact ht (hr hz) (hs hz')

theorem comp_contains_left {r s:X  →  X  →  Prop}(hs:Reflexive s):Included r (RelComp r s) :=
  fun {_ y} h=>⟨y,h,hs y⟩
theorem comp_contains_right {r s:X  →  X  →  Prop}(hr:Reflexive r):Included s (RelComp r s) :=
  fun {x _} h=>⟨x,hr x,h⟩

theorem comp_flip {r s:X  →  X  →  Prop}(hr:Symmetric r)(hs:Symmetric s):
    ∀x y,RelComp r s x y ↔ RelComp s r y x := by
  intro x y
  constructor <;> rintro ⟨z,h,h'⟩
  · exact ⟨z,hs h',hr h⟩
  · exact ⟨z,hr h',hs h⟩

theorem compose_commute_of_symmetric {r s j:X  →  X  →  Prop}(hr:Symmetric r)(hs:Symmetric s)
    (hj:Symmetric j)(he:RelEq (RelComp r s) j):RelEq (RelComp r s) (RelComp s r) := by
  intro x y
  exact (he x y).trans ((show j x y ↔ j y x from ⟨fun h=>hj h,fun h=>hj h⟩).trans ((he y x).symm.trans (comp_flip hr hs y x)))

theorem comp_least_common {r s j:X  →  X  →  Prop} (he:RelEq (RelComp r s) j)
    (k:X  →  X  →  Prop)(hkr:Included r k)(hks:Included s k)(ht:Transitive k):Included j k :=
  fun {x y} h=>comp_inside hkr hks ht ((he x y).2 h)

theorem commute_comp_trans {r s:X  →  X  →  Prop}(hr:Transitive r)(hs:Transitive s)
    (hc:RelEq (RelComp r s) (RelComp s r)):Transitive (RelComp r s) := by
  rintro x y z ⟨u,hxu,huy⟩ ⟨v,hyv,hvz⟩
  obtain ⟨w,huw,hwv⟩:RelComp r s u v:=(hc u v).2 ⟨y,huy,hyv⟩
  exact ⟨w,hr hxu huw,hs hwv hvz⟩

theorem commute_comp_equivalence {r s:X  →  X  →  Prop}(hr:Equivalence r)(hs:Equivalence s)
    (hc:RelEq (RelComp r s) (RelComp s r)):Equivalence (RelComp r s) := by
  refine ⟨fun x=>⟨x,hr.refl x,hs.refl x⟩,?_,?_⟩
  · intro x y h
    exact (hc y x).2 ((comp_flip (r:=r) (s:=s) (fun {_ _} h=>hr.symm h) (fun {_ _} h=>hs.symm h) x y).1 h)
  · intro x y z huv hvw
    exact commute_comp_trans (r:=r) (s:=s) (fun {_ _ _} h h' =>hr.trans h h') (fun {_ _ _} h h' =>hs.trans h h') hc huv hvw

theorem pair_exact_iff {r s j:X  →  X  →  Prop}(hr:Included r j)(hs:Included s j)(ht:Transitive j):
    (∀x y,j x y  →  ∃z,r x z ∧ s z y) ↔ RelEq (RelComp r s) j :=
  ⟨fun he x y=>⟨fun h=>comp_inside hr hs ht h,he x y⟩,fun he x y=>(he x y).2⟩

theorem exact_pair_unique {r s:X  →  X  →  Prop}(hr:Equivalence r)(hs:Equivalence s)
    (hsep:∀x y,r x y  →  s x y  →  x=y) {x y z z':X}
    (h1:r x z)(h2:s z y)(h1':r x z')(h2':s z' y):z=z' :=
  hsep _ _ (hr.trans (hr.symm h1) h1') (hs.trans h2 (hs.symm h2'))

theorem common_seam_forced {r s j j':X  →  X  →  Prop}
    (he:RelEq (RelComp r s) j)(he':RelEq (RelComp r s) j'):RelEq j j' :=
  fun x y=>(he x y).symm.trans (he' x y)

theorem weaken_seam_not_repair {r s j k:X  →  X  →  Prop}
    (hjk:Included j k)(h:∃x y,j x y ∧ ¬RelComp r s x y):
    ∃x y,k x y ∧ ¬RelComp r s x y := by
  obtain ⟨x,y,hxy,hno⟩:=h;exact ⟨x,y,hjk hxy,hno⟩
end Relation

section Cut
variable {X I:Type*} (r:I  →  X  →  X  →  Prop)
def BlockRel (p:I  →  Prop):X  →  X  →  Prop:=fun x y=>∀i,p i  →  r i x y
theorem block_equivalence (p:I  →  Prop)(h:∀i,Equivalence (r i)):Equivalence (BlockRel r p) := by
  refine ⟨fun x i _=>(h i).refl x,?_,?_⟩
  · intro x y z i hi;exact (h i).symm (z i hi)
  · intro x y z a b i hi;exact (h i).trans (a i hi) (b i hi)
theorem block_antitone {p q:I  →  Prop}(h:∀i,p i  →  q i):
    Included (BlockRel r q) (BlockRel r p) :=
  by intro x y a i hi;exact a i (h i hi)
theorem block_to_member (p:I  →  Prop)(i:I)(hi:p i):Included (BlockRel r p) (r i) :=
  by intro x y h;exact h i hi
theorem block_union (p q:I  →  Prop):RelEq (BlockRel r (fun i=>p i ∨ q i)) (RelMeet (BlockRel r p) (BlockRel r q)) := by
  intro x y
  constructor
  · intro h;exact ⟨fun i hi=>h i (Or.inl hi),fun i hi=>h i (Or.inr hi)⟩
  · rintro ⟨hp,hq⟩ i hi
    exact hi.elim (hp i) (hq i)
theorem cut_restrict {p q p' q':I  →  Prop}{j:X  →  X  →  Prop}
    (hp:∀i,p' i  →  p i)(hq:∀i,q' i  →  q i)
    (he:RelEq (RelComp (BlockRel r p) (BlockRel r q)) j)
    (h1:Included (BlockRel r p') j)(h2:Included (BlockRel r q') j)(hj:Transitive j):
    RelEq (RelComp (BlockRel r p') (BlockRel r q')) j :=
  fun x y=>⟨fun h=>comp_inside h1 h2 hj h,fun h=>comp_mono (block_antitone r hp) (block_antitone r hq) ((he x y).2 h)⟩
theorem merge_two_blocks (p q:I  →  Prop)(h:∀i,Equivalence (r i))
    {j:X  →  X  →  Prop}(he:∀x y,j x y  →  RelComp (BlockRel r p) (BlockRel r q) x y)
    (labels:I  →  X) {x y:X}(hx:∀i,p i  →  r i (labels i) x)
    (hy:∀i,q i  →  r i (labels i) y)(hj:j x y):
    ∃z,∀i,p i ∨ q i  →  r i (labels i) z := by
  obtain ⟨z,hxz,hzy⟩:=he x y hj
  refine ⟨z,?_⟩
  intro i hi
  rcases hi with hi|hi
  · exact (h i).trans (hx i hi) (hxz i hi)
  · exact (h i).trans (hy i hi) ((h i).symm (hzy i hi))
def CompatFamily (edge:I  →  I  →  Prop)(j:I  →  I  →  X  →  X  →  Prop)(labels:I  →  X):Prop:=
  ∀i k,edge i k  →  j i k (labels i) (labels k)
theorem cut_necessary (edge:I  →  I  →  Prop)(j:I  →  I  →  X  →  X  →  Prop)
    (hself:∀ i k,Reflexive (j i k))
    (hsym:∀i k,∀x y,j i k x y ↔ j k i y x)
    (cut:I  →  Bool)(a b:I)(ha:cut a=true)(hb:cut b=false)
    (hcross:∀i k,edge i k  →  cut i ≠ cut k  →  (i=a ∧ k=b) ∨ (i=b ∧ k=a))
    (hex:∀ l,CompatFamily edge j l  →  ∃z,∀i,r i (l i) z)
    (hr:∀i,Symmetric (r i)):
    ∀x y,j a b x y  →  RelComp (BlockRel r (fun i=>cut i=true)) (BlockRel r (fun i=>cut i=false)) x y := by
  intro x y h
  let l:I  →  X:=fun i=>if cut i=true then x else y
  have hl:CompatFamily edge j l := by
    intro i k hek
    by_cases hsame:cut i=cut k
    · unfold l
      rw [hsame]
      split <;> apply hself
    · rcases hcross i k hek hsame with ⟨hi,hk⟩|⟨hi,hk⟩
      · rw [hi,hk];simpa [l,ha,hb] using h
      · rw [hi,hk];simpa [l,ha,hb] using (hsym a b x y).1 h
  obtain ⟨z,hz⟩:=hex l hl
  refine ⟨z,?_,?_⟩
  · intro i hi;simpa [l,hi] using hz i
  · intro i hi;apply hr i;simpa [l,hi] using hz i
theorem joint_injective_of_intersection (hsep:∀x y,(∀i,r i x y)  →  x=y)
    (p:I  →  Prop)(q:I  →  Prop)(hall:∀i,p i ∨ q i){x y:X}
    (hp:BlockRel r p x y)(hq:BlockRel r q x y):x=y :=
  hsep _ _ (fun i=>(hall i).elim (hp i) (hq i))
end Cut

section Kernel
variable {X A B V:Type*}
def Ker (f:X  →  A):X  →  X  →  Prop:=fun x y=>f x=f y
theorem ker_equiv (f:X  →  A):Equivalence (Ker f) :=
  ⟨fun _=>rfl,fun h=>h.symm,fun h h'=>h.trans h'⟩
theorem joint_ker (f:X  →  A)(g:X  →  B):RelEq (Ker (fun x=>(f x,g x))) (RelMeet (Ker f) (Ker g)) := by
  intro x y
  exact ⟨fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h=>Prod.ext h.1 h.2⟩
theorem kernel_joint_separation (f:X  →  A)(g:X  →  B):
    Function.Injective (fun x=>(f x,g x)) ↔ ∀x y,Ker f x y  →  Ker g x y  →  x=y := by
  constructor
  · intro h x y h1 h2;exact h (Prod.ext h1 h2)
  · intro h x y he;exact h x y (congrArg Prod.fst he) (congrArg Prod.snd he)
theorem native_kernel_invariant {f:X  →  A}{g:X  →  B}(v:A  →  B)(hv:Function.Injective v)
    (h:∀x,g x=v (f x)):RelEq (Ker f) (Ker g) := by
  intro x y
  unfold Ker
  rw [h x,h y]
  exact ⟨congrArg v,fun h=>hv h⟩
theorem value_descends_iff (f:X  →  A)(c:X  →  V)(hf:Function.Surjective f):
    (∃d:A  →  V,∀x,d (f x)=c x) ↔ Included (Ker f) (Ker c) := by
  constructor
  · rintro ⟨d,hd⟩ x y h
    unfold Ker at *
    rw [←hd x,←hd y,h]
  · intro h
    classical
    let s:A  →  X:=fun a=>Classical.choose (hf a)
    have hs:∀a,f (s a)=a:=fun a=>Classical.choose_spec (hf a)
    exact ⟨c∘s,fun x=>h (hs (f x))⟩
theorem quotient_factor_unique (f:X  →  A)(c:X  →  V)(hf:Function.Surjective f)
    (d d':A  →  V)(h:∀x,d (f x)=c x)(h':∀x,d' (f x)=c x):d=d' := by
  funext a
  obtain ⟨x,rfl⟩:=hf a
  exact (h x).trans (h' x).symm
end Kernel

section NativeSymmetry
variable {X:Type*} (r:X  →  X  →  Prop)
def Preserves₂ (f:X  →  X  →  X):Prop:=∀{a b c d:X},r a b  →  r c d  →  r (f a c) (f b d)
theorem idempotent_violation (hr:Equivalence r){a b c:X}
    (hab:r a b)(hne:a ≠ b)(hnac:¬r a c):
    ∃f:X  →  X  →  X,(∀x,f x x=x) ∧ ¬Preserves₂ r f := by
  classical
  have hac:a ≠ c:=fun h=>hnac (h ▸ hr.refl a)
  have hbc:b ≠ c:=fun h=>hnac (h ▸ hab)
  let f:X  →  X  →  X:=fun x y=>if x=y then x else if x=a then a else c
  have hdiag:∀x,f x x=x:=by intro x;simp [f]
  have h1:f a c=a:=by simp [f,hac]
  have h2:f b c=c:=by simp [f,hbc,Ne.symm hne]
  refine ⟨f,hdiag,?_⟩
  intro hp
  have hh:=hp hab (hr.refl c)
  rw [h1,h2] at hh
  exact hnac hh
theorem all_idempotent_equivalences_trivial (hr:Equivalence r)
    (h:∀f:X  →  X  →  X,(∀x,f x x=x)  →  Preserves₂ r f):
    (∀x y,r x y ↔ x=y) ∨ (∀x y,r x y) := by
  classical
  by_cases he:∃a b,r a b ∧ a ≠ b
  · obtain ⟨a,b,hab,hne⟩:=he
    have hall:∀c,r a c:=by
      intro c
      by_contra hn
      obtain ⟨f,hid,hnot⟩:=idempotent_violation r hr hab hne hn
      exact hnot (h f hid)
    exact Or.inr fun x y=>hr.trans (hr.symm (hall x)) (hall y)
  · left
    intro x y
    constructor
    · intro hxy
      by_contra hn
      exact he ⟨x,y,hxy,hn⟩
    · rintro rfl;exact hr.refl x
end NativeSymmetry

section Lattice
variable {L:Type*} [DistribLattice L]
def MeetIrred (m:L):Prop:=∀a b,a ⊓ b=m  →  a=m ∨ b=m
theorem meet_irred_prime {m:L}(hm:MeetIrred m)(a b:L):
    a ⊓ b ≤ m ↔ a ≤ m ∨ b ≤ m := by
  constructor
  · intro h
    have hh:(a ⊔ m) ⊓ (b ⊔ m)=m := by
      rw [←sup_inf_right]
      exact sup_eq_right.mpr h
    rcases hm _ _ hh with ha|hb
    · exact Or.inl (sup_eq_right.mp ha)
    · exact Or.inr (sup_eq_right.mp hb)
  · rintro (ha|hb)
    · exact le_trans inf_le_left ha
    · exact le_trans inf_le_right hb
def Labels (M:Set L)(a:L):Set L:={m|m ∈ M ∧ a ≤ m}
theorem labels_join (M:Set L)(a b:L):Labels M (a ⊔ b)=Labels M a ∩ Labels M b := by
  ext m
  change (m ∈ M ∧ a ⊔ b ≤ m) ↔ ((m ∈ M ∧ a ≤ m) ∧ (m ∈ M ∧ b ≤ m))
  rw [sup_le_iff]
  tauto
theorem labels_meet (M:Set L)(hm:∀m ∈ M,MeetIrred m)(a b:L):
    Labels M (a ⊓ b)=Labels M a ∪ Labels M b := by
  ext m
  change (m ∈ M ∧ a ⊓ b ≤ m) ↔ ((m ∈ M ∧ a ≤ m) ∨ (m ∈ M ∧ b ≤ m))
  constructor
  · rintro ⟨hM,hle⟩
    rcases (meet_irred_prime (hm m hM) a b).1 hle with ha|hb
    · exact Or.inl ⟨hM,ha⟩
    · exact Or.inr ⟨hM,hb⟩
  · rintro (⟨hM,ha⟩|⟨hM,hb⟩)
    · exact ⟨hM,le_trans inf_le_left ha⟩
    · exact ⟨hM,le_trans inf_le_right hb⟩
theorem labels_detect (M:Set L)(hsep:∀a b,(∀m ∈ M,a ≤ m  →  b ≤ m)  →  b ≤ a)
    {a b:L}(h:Labels M a=Labels M b):a=b := by
  apply le_antisymm
  · apply hsep b a
    intro m hm hb
    have he:m ∈ Labels M b:=⟨hm,hb⟩
    rw [←h] at he
    exact he.2
  · apply hsep a b
    intro m hm ha
    have he:m ∈ Labels M a:=⟨hm,ha⟩
    rw [h] at he
    exact he.2
end Lattice

section Tree
variable {X I:Type*}
inductive CutTree (I:Type*)
  | leaf : I  →  CutTree I
  | join : I  →  I  →  CutTree I  →  CutTree I  →  CutTree I

def Support : CutTree I  →  I  →  Prop
  | .leaf i => fun j=>j=i
  | .join _ _ t u => fun j=>Support t j ∨ Support u j

def ValidTree (r:I → X → X → Prop)(j:I → I → X → X → Prop):CutTree I → Prop
  | .leaf _ => True
  | .join a b t u =>
      Support t a ∧ Support u b ∧ ValidTree r j t ∧ ValidTree r j u ∧
      RelEq (RelComp (BlockRel r (Support t)) (BlockRel r (Support u))) (j a b)

def TreeCompatible (j:I → I → X → X → Prop)(labels:I → X):CutTree I → Prop
  | .leaf _=>True
  | .join a b t u=>TreeCompatible j labels t ∧ TreeCompatible j labels u ∧ j a b (labels a) (labels b)

theorem actual_tree_merge (r:I → X → X → Prop)(j:I → I → X → X → Prop)
    (hr:∀i,Equivalence (r i))(hj:∀a b,Equivalence (j a b))
    (h₁:∀a b,Included (r a) (j a b))(h₂:∀a b,Included (r b) (j a b))
    (labels:I → X)(tree:CutTree I)(hv:ValidTree r j tree)(hc:TreeCompatible j labels tree):
    ∃x,∀i,Support tree i  →  r i (labels i) x := by
  induction tree with
  | leaf i =>
    refine ⟨labels i,?_⟩
    intro k hk
    change k=i at hk
    subst k
    exact (hr i).refl _
  | join a b t u iht ihu =>
    obtain ⟨ha,hb,hvt,hvu,hrel⟩:=hv
    obtain ⟨hct,hcu,hseam⟩:=hc
    obtain ⟨x,hx⟩:=iht hvt hct
    obtain ⟨y,hy⟩:=ihu hvu hcu
    have hxy:j a b x y:=(hj a b).trans ((hj a b).symm (h₁ a b (hx a ha))) ((hj a b).trans hseam (h₂ a b (hy b hb)))
    exact merge_two_blocks r (Support t) (Support u) hr (fun x y h=>(hrel x y).2 h) labels hx hy hxy
end Tree
end IntrinsicNativeType
