import Mathlib

namespace CoherentGrades
open Set Classical
open scoped BigOperators
noncomputable section

section Cosets
variable {G I:Type*} [Group G]

def LCoset (a:G) (N:Subgroup G) : Set G := {x|a⁻¹*x∈N}
def SProd (A B:Subgroup G) : Set G := {z|∃a∈A,∃b∈B,a*b=z}

theorem coset_self (a:G) (N:Subgroup G) : a∈LCoset a N := by
  change a⁻¹*a∈N
  simp

theorem coset_one (N:Subgroup G) : LCoset 1 N=(N:Set G) := by
  ext x; simp [LCoset]

theorem coset_recenter (a b:G) (N:Subgroup G) (hb:b∈LCoset a N) :
    LCoset a N=LCoset b N := by
  change a⁻¹*b∈N at hb
  ext x
  change a⁻¹*x∈N ↔ b⁻¹*x∈N
  constructor
  · intro hx
    have h:=N.mul_mem (N.inv_mem hb) hx
    convert h using 1 <;> group
  · intro hx
    have h:=N.mul_mem hb hx
    convert h using 1 <;> group

theorem two_cosets_iff (a b:G) (A B:Subgroup G) :
    (LCoset a A∩LCoset b B).Nonempty ↔ a⁻¹*b∈SProd A B := by
  constructor
  · rintro ⟨z,hz,hz'⟩
    refine ⟨a⁻¹*z,hz,(b⁻¹*z)⁻¹,B.inv_mem hz',?_⟩
    group
  · rintro ⟨u,hu,v,hv,h⟩
    refine ⟨a*u,?_,?_⟩
    · change a⁻¹*(a*u)∈A
      simpa using hu
    · change b⁻¹*(a*u)∈B
      have he : b⁻¹*(a*u)=v⁻¹ := by
        calc
          b⁻¹*(a*u)= (a⁻¹*b)⁻¹*u := by group
          _=(u*v)⁻¹*u := by rw [h]
          _=v⁻¹ := by group
      rw [he]; exact B.inv_mem hv

theorem product_top_left (B:Subgroup G) : SProd (⊤:Subgroup G) B=Set.univ := by
  ext z
  constructor
  · intro _; trivial
  · intro _
    exact ⟨z,by trivial,1,B.one_mem,mul_one z⟩

theorem product_inf_subset (A B C:Subgroup G) :
    SProd (A⊓B) C⊆SProd A C∩SProd B C := by
  rintro z ⟨x,hx,y,hy,h⟩
  exact ⟨⟨x,hx.1,y,hy,h⟩,⟨x,hx.2,y,hy,h⟩⟩

variable [DecidableEq I]
def MeetAll (N:I→Subgroup G) (s:Finset I) : Subgroup G where
  carrier:={x|∀i∈s,x∈N i}
  one_mem':=fun i _=>(N i).one_mem
  mul_mem':=fun ha hb i hi=>(N i).mul_mem (ha i hi) (hb i hi)
  inv_mem':=fun ha i hi=>(N i).inv_mem (ha i hi)

theorem meetAll_empty (N:I→Subgroup G) :
    MeetAll N ∅=⊤ := by
  ext x; simp [MeetAll]

theorem meetAll_insert (N:I→Subgroup G) (j:I) (s:Finset I) :
    MeetAll N (insert j s)=N j⊓MeetAll N s := by
  ext x
  change (∀i∈insert j s,x∈N i) ↔ x∈N j∧∀i∈s,x∈N i
  simp [Finset.mem_insert,forall_eq_or_imp]

def ClosedGrades (L:Set (Subgroup G)) : Prop :=
  ⊤∈L∧∀A∈L,∀B∈L,A⊓B∈L

-- For a lattice of normal subgroups this is join over meet distributivity,
-- since each normal subgroup join is their subgroup product.
def ProductDistrib (L:Set (Subgroup G)) : Prop :=
  ∀A∈L,∀B∈L,∀C∈L,SProd (A⊓B) C=SProd A C∩SProd B C

theorem meetAll_in_grades (L:Set (Subgroup G)) (N:I→Subgroup G)
    (hc:ClosedGrades L) (hN:∀i,N i∈L) (s:Finset I) :
    MeetAll N s∈L := by
  induction s using Finset.induction_on with
  | empty => rw [meetAll_empty]; exact hc.1
  | insert i s hi ih =>
    rw [meetAll_insert]
    exact hc.2 _ (hN i) _ ih

theorem finite_distrib_product (L:Set (Subgroup G)) (N:I→Subgroup G)
    (hc:ClosedGrades L) (hd:ProductDistrib L) (hN:∀i,N i∈L)
    (C:Subgroup G) (hC:C∈L) (s:Finset I) (z:G) :
    z∈SProd (MeetAll N s) C ↔ ∀i∈s,z∈SProd (N i) C := by
  induction s using Finset.induction_on with
  | empty => simp [meetAll_empty,product_top_left]
  | insert i s hi ih =>
    rw [meetAll_insert,hd _ (hN i) _ (meetAll_in_grades L N hc hN s) C hC]
    change (z∈SProd (N i) C∧z∈SProd (MeetAll N s) C) ↔ _
    rw [ih]
    simp [Finset.mem_insert,forall_eq_or_imp]

theorem common_coset_recenter (N:I→Subgroup G) (a:I→G) (s:Finset I)
    (z:G) (hz:∀i∈s,z∈LCoset (a i) (N i)) :
    {w|∀i∈s,w∈LCoset (a i) (N i)}=LCoset z (MeetAll N s) := by
  ext x
  constructor
  · intro hx
    change ∀i∈s,z⁻¹*x∈N i
    intro i hi
    have h:=hx i hi
    rw [coset_recenter (a i) z (N i) (hz i hi)] at h
    exact h
  · intro hx i hi
    rw [coset_recenter (a i) z (N i) (hz i hi)]
    exact hx i hi

theorem distributive_CRT (L:Set (Subgroup G)) (N:I→Subgroup G)
    (hc:ClosedGrades L) (hd:ProductDistrib L) (hN:∀i,N i∈L)
    (a:I→G) (s:Finset I)
    (hp:∀i∈s,∀j∈s,(LCoset (a i) (N i)∩LCoset (a j) (N j)).Nonempty) :
    ∃z,∀i∈s,z∈LCoset (a i) (N i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | insert j s hj ih =>
    obtain ⟨z,hz⟩:=ih (fun i hi k hk=>hp i (Finset.mem_insert_of_mem hi)
                                          k (Finset.mem_insert_of_mem hk))
    have hm : z⁻¹*a j∈SProd (MeetAll N s) (N j) := by
      apply (finite_distrib_product L N hc hd hN (N j) (hN j) s _).mpr
      intro i hi
      have hpair:=hp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self j s)
      rw [coset_recenter (a i) z (N i) (hz i hi)] at hpair
      exact (two_cosets_iff z (a j) (N i) (N j)).mp hpair
    obtain ⟨w,hw,hwj⟩:=(two_cosets_iff z (a j) (MeetAll N s) (N j)).mpr hm
    refine ⟨w,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with he|he
    · subst i; exact hwj
    · have h : w∈LCoset z (N i) := hw i he
      rw [←coset_recenter (a i) z (N i) (hz i he)] at h
      exact h

theorem CRT_iff_pairwise (L:Set (Subgroup G)) (N:I→Subgroup G)
    (hc:ClosedGrades L) (hd:ProductDistrib L) (hN:∀i,N i∈L)
    (a:I→G) (s:Finset I) :
    (∃z,∀i∈s,z∈LCoset (a i) (N i)) ↔
    (∀i∈s,∀j∈s,(LCoset (a i) (N i)∩LCoset (a j) (N j)).Nonempty) := by
  constructor
  · rintro ⟨z,hz⟩ i hi j hj
    exact ⟨z,hz i hi,hz j hj⟩
  · exact distributive_CRT L N hc hd hN a s

theorem nondistrib_three_coset_obstruction (A B C:Subgroup G) (b:G)
    (hA:b∈SProd A C) (hB:b∈SProd B C) (hbad:b∉SProd (A⊓B) C) :
    ((A:Set G)∩(B:Set G)).Nonempty ∧
    ((A:Set G)∩LCoset b C).Nonempty ∧
    ((B:Set G)∩LCoset b C).Nonempty ∧
    ¬∃z,z∈A∧z∈B∧z∈LCoset b C := by
  refine ⟨⟨1,A.one_mem,B.one_mem⟩,?_,?_,?_⟩
  · have h : (1:G)⁻¹*b∈SProd A C := by simpa
    simpa only [coset_one] using (two_cosets_iff 1 b A C).mpr h
  · have h : (1:G)⁻¹*b∈SProd B C := by simpa
    simpa only [coset_one] using (two_cosets_iff 1 b B C).mpr h
  · rintro ⟨z,hz,hz',hz''⟩
    have he:(LCoset 1 (A⊓B)∩LCoset b C).Nonempty := by
      rw [coset_one]
      exact ⟨z,⟨hz,hz'⟩,hz''⟩
    exact hbad (by simpa using (two_cosets_iff 1 b (A⊓B) C).mp he)

theorem normal_product_sup (A B:Subgroup G) [B.Normal] :
    SProd A B=((A⊔B:Subgroup G):Set G) := by
  ext z
  exact (Subgroup.mem_sup_of_normal_right (s:=A) (t:=B) (x:=z)).symm

theorem normal_pairwise_coset_iff (a b:G) (A B:Subgroup G) [B.Normal] :
    (LCoset a A∩LCoset b B).Nonempty ↔ a⁻¹*b∈A⊔B := by
  rw [two_cosets_iff,normal_product_sup]
  rfl

theorem actual_normal_distrib (L:Set (Subgroup G))
    (hn:∀N∈L,N.Normal)
    (hd:∀A∈L,∀B∈L,∀C∈L,(A⊓B)⊔C=(A⊔C)⊓(B⊔C)) :
    ProductDistrib L := by
  intro A hA B hB C hC
  letI : C.Normal := hn C hC
  rw [normal_product_sup,normal_product_sup,normal_product_sup,hd A hA B hB C hC]
  rfl

theorem actual_normal_distrib_CRT (L:Set (Subgroup G)) (N:I→Subgroup G)
    (hc:ClosedGrades L) (hn:∀S∈L,S.Normal)
    (hd:∀A∈L,∀B∈L,∀C∈L,(A⊓B)⊔C=(A⊔C)⊓(B⊔C))
    (hN:∀i,N i∈L) (a:I→G) (s:Finset I)
    (hp:∀i∈s,∀j∈s,(a i)⁻¹*a j∈N i⊔N j) :
    ∃z,∀i∈s,z∈LCoset (a i) (N i) := by
  apply distributive_CRT L N hc (actual_normal_distrib L hn hd) hN a s
  intro i hi j hj
  letI:(N j).Normal:=hn (N j) (hN j)
  exact (normal_pairwise_coset_iff (a i) (a j) (N i) (N j)).mpr (hp i hi j hj)

end Cosets

section Potentials
variable {G V E H:Type*} [Group G] [Group H]

-- The quotient equality for a marked G-torsor is obtained by actual cancellation.
theorem quotient_mark_iff (q:G→*H) (h b c:G) :
    q (h*b)=q c ↔ q h=q (c*b⁻¹) := by
  simp only [map_mul,map_inv]
  constructor
  · intro he
    calc q h=q h*q b*(q b)⁻¹ := by group
      _=q c*(q b)⁻¹ := by rw [he]
  · intro he
    rw [he]; group

theorem ratio_shift_iff {G:Type*} [Group G] (a b c d:G) :
    (a*b)*(c*d)⁻¹=a*c⁻¹ ↔ b=d := by
  constructor
  · intro h
    have h': b*d⁻¹=1 := by
      calc b*d⁻¹=a⁻¹*((a*b)*(c*d)⁻¹)*c := by group
        _=a⁻¹*(a*c⁻¹)*c := by rw [h]
        _=1 := by group
    calc b=(b*d⁻¹)*d := by group
      _=d := by rw [h']; simp
  · rintro rfl; group

def ratio (g:V→G) (u v:V) : G := g v*(g u)⁻¹

theorem ratio_self (g:V→G) (v:V) : ratio g v v=1 := by simp [ratio]
theorem ratio_reverse (g:V→G) (u v:V) : ratio g v u=(ratio g u v)⁻¹ := by
  simp [ratio]
theorem ratio_comp (g:V→G) (u v w:V) :
    ratio g v w*ratio g u v=ratio g u w := by
  unfold ratio; group

def pathGain (r:V→V→G) : V→List V→G
  | _,[]=>1
  | v,w::ws=>pathGain r w ws*r v w

def lastVertex : V→List V→V
  | v,[]=>v
  | _,w::ws=>lastVertex w ws

theorem path_potential (g:V→G) (v:V) (p:List V) :
    pathGain (ratio g) v p=ratio g v (lastVertex v p) := by
  induction p generalizing v with
  | nil => simp [pathGain,lastVertex,ratio]
  | cons w ws ih =>
    rw [pathGain,ih w,lastVertex]
    exact ratio_comp g v w (lastVertex w ws)

theorem closed_walk_trivial (g:V→G) (v:V) (p:List V)
    (h:lastVertex v p=v) : pathGain (ratio g) v p=1 := by
  rw [path_potential,h,ratio_self]

theorem same_endpoint_path (g:V→G) (v:V) (p r:List V)
    (h:lastVertex v p=lastVertex v r) :
    pathGain (ratio g) v p=pathGain (ratio g) v r := by
  simp only [path_potential,h]

theorem ratio_shift_actual (g k:V→G) (u v:V) :
    ratio (g*k) u v=ratio g u v ↔ k v=k u := by
  exact ratio_shift_iff (g v) (k v) (g u) (k u)

theorem same_edge_maps_iff (tail head:E→V) (g h:V→G) :
    (∀e,ratio h (tail e) (head e)=ratio g (tail e) (head e)) ↔
    (∀e,(g (head e))⁻¹*h (head e)=(g (tail e))⁻¹*h (tail e)) := by
  let k:V→G:=g⁻¹*h
  have he:g*k=h := by simp [k]
  constructor <;> intro hh e
  · apply (ratio_shift_actual g k (tail e) (head e)).mp
    rw [he]; exact hh e
  · rw [←he]
    exact (ratio_shift_actual g k (tail e) (head e)).mpr (hh e)

-- Relative extension of a provisional fine assignment: a common root
-- correction whose quotient values match all upper grades propagates along
-- the original actual path products, even in a noncommutative group.
theorem aligned_root_propagates (q:G→*H) (x root k:G) (y s:H)
    (h:q (x*root⁻¹)=y*s⁻¹) (hk:q (root*k)=s) :
    q (x*k)=y := by
  calc
    q (x*k)=q (x*root⁻¹)*q (root*k) := by
      rw [←map_mul]; congr 1; group
    _=(y*s⁻¹)*s := by rw [h,hk]
    _=y := by group

theorem aligned_all_root_projections
    {J:Type*} {H:J→Type*} [∀j,Group (H j)]
    (q:∀j,G→*(H j)) (g:V→G) (r:V)
    (p:∀j,V→H j) (k:G)
    (hrel:∀j v,q j (ratio g r v)=p j v*(p j r)⁻¹)
    (hk:∀j,q j (g r*k)=p j r) :
    ∀j v,q j (g v*k)=p j v := by
  intro j v
  exact aligned_root_propagates (q j) (g v) (g r) k (p j v) (p j r)
    (hrel j v) (hk j)

variable {Q:E→Type*} [∀e,Group (Q e)]
def PotOK (tail head:E→V) (q:∀e,G→*(Q e)) (a:E→G) (g:V→G) : Prop :=
  ∀e,q e (ratio g (tail e) (head e))=q e (a e)

def Homogeneous (tail head:E→V) (q:∀e,G→*(Q e)) : Subgroup (V→G) where
  carrier:={k|∀e,q e (k (head e))=q e (k (tail e))}
  one_mem':=by intro e; simp
  mul_mem':=by
    intro x y hx hy e
    change q e (x (head e)*y (head e))=q e (x (tail e)*y (tail e))
    rw [map_mul,map_mul,hx e,hy e]
  inv_mem':=by
    intro x hx e
    change q e ((x (head e))⁻¹)=q e ((x (tail e))⁻¹)
    rw [map_inv,map_inv,hx e]

theorem potential_shift_iff (tail head:E→V) (q:∀e,G→*(Q e)) (a:E→G)
    (g k:V→G) (hg:PotOK tail head q a g) :
    PotOK tail head q a (g*k) ↔ k∈Homogeneous tail head q := by
  constructor
  · intro h e
    have he:=h e
    rw [←hg e] at he
    simp only [ratio,Pi.mul_apply,map_mul,map_inv] at he
    exact (ratio_shift_iff _ _ _ _).mp he
  · intro h e
    rw [←hg e]
    simp only [ratio,Pi.mul_apply,map_mul,map_inv]
    exact (ratio_shift_iff _ _ _ _).mpr (h e)

theorem solution_coset (tail head:E→V) (q:∀e,G→*(Q e)) (a:E→G)
    (g0 h:V→G) (hg:PotOK tail head q a g0) :
    PotOK tail head q a h ↔ g0⁻¹*h∈Homogeneous tail head q := by
  have he:g0*(g0⁻¹*h)=h := by simp
  have hh:=potential_shift_iff tail head q a g0 (g0⁻¹*h) hg
  rw [he] at hh
  exact hh

theorem solution_exact_affine (tail head:E→V) (q:∀e,G→*(Q e)) (a:E→G)
    (g0 h:V→G) (hg:PotOK tail head q a g0) :
    PotOK tail head q a h ↔ ∃k∈Homogeneous tail head q,g0*k=h := by
  constructor
  · intro hh
    exact ⟨g0⁻¹*h,(solution_coset tail head q a g0 h hg).mp hh,by simp⟩
  · rintro ⟨k,hk,rfl⟩
    exact (potential_shift_iff tail head q a g0 k hg).mpr hk

def potentialEquiv (tail head:E→V) (q:∀e,G→*(Q e)) (a:E→G)
    (g0:V→G) (hg:PotOK tail head q a g0) :
    {h:V→G//PotOK tail head q a h}≃(Homogeneous tail head q) where
  toFun h:=⟨g0⁻¹*h.1,(solution_coset tail head q a g0 h.1 hg).mp h.2⟩
  invFun k:=⟨g0*k.1,(potential_shift_iff tail head q a g0 k.1 hg).mpr k.2⟩
  left_inv h:=by apply Subtype.ext; simp
  right_inv k:=by apply Subtype.ext; simp

theorem constant_in_homogeneous (tail head:E→V) (q:∀e,G→*(Q e))
    (k:V→G) (hk:∀e,k (head e)=k (tail e)) : k∈Homogeneous tail head q :=
  fun e=>congrArg (q e) (hk e)

theorem gauge_edge (b g:V→G) (u v:V) :
    ratio (b*g) u v=b v*ratio g u v*(b u)⁻¹ := by
  simp only [ratio,Pi.mul_apply]; group

theorem gauge_in_solution_coordinates (b g0 k:V→G) :
    g0⁻¹*(b*(g0*k))=(g0⁻¹*b*g0)*k := by group

end Potentials

section Additive
variable {C D U:Type*} [AddCommGroup C] [AddCommGroup D] [AddCommGroup U]
def LiftSol (d:C→+D) (ω:D) : Set C := {b|d b=-ω}

theorem obstruction_iff (d:C→+D) (ω:D) :
    (LiftSol d ω).Nonempty ↔ ω∈d.range := by
  constructor
  · rintro ⟨b,hb⟩
    change d b=-ω at hb
    exact ⟨-b,by rw [map_neg,hb,neg_neg]⟩
  · rintro ⟨b,hb⟩
    exact ⟨-b,by change d (-b)=-ω; rw [map_neg,hb]⟩

theorem correction_shift_iff (d:C→+D) (ω:D) (b k:C) (hb:b∈LiftSol d ω) :
    b+k∈LiftSol d ω ↔ k∈d.ker := by
  change d b=-ω at hb
  simp [LiftSol,AddMonoidHom.mem_ker,map_add,hb]

theorem correction_all_solutions (d:C→+D) (ω:D) (b0:C)
    (hb:b0∈LiftSol d ω) :
    LiftSol d ω={b|∃k∈d.ker,b0+k=b} := by
  ext b
  constructor
  · intro h
    have he:b0+(b-b0)=b := by abel
    refine ⟨b-b0,?_,he⟩
    apply (correction_shift_iff d ω b0 (b-b0) hb).mp
    rw [he]; exact h
  · rintro ⟨k,hk,rfl⟩
    exact (correction_shift_iff d ω b0 k hb).mpr hk

theorem reference_change (d:C→+D) (ω:D) (r b:C) :
    b∈LiftSol d ω ↔ b-r∈LiftSol d (ω+d r) := by
  change d b=-ω ↔ d (b-r)=-(ω+d r)
  rw [map_sub]
  constructor <;> intro h
  · rw [h]; abel
  · calc d b=(d b-d r)+d r := by abel
      _= -(ω+d r)+d r := by rw [h]
      _=-ω := by abel

theorem obstruction_reference_invariant (d:C→+D) (ω:D) (r:C) :
    ω∈d.range ↔ ω+d r∈d.range := by
  constructor
  · intro h
    exact d.range.add_mem h ⟨r,rfl⟩
  · intro h
    have h' := d.range.sub_mem h (show d r∈d.range from ⟨r,rfl⟩)
    simpa using h'

theorem gauge_lift_invariant (d:C→+D) (p:U→+C)
    (h:d.comp p=0) (ω:D) (b:C) (x:U) :
    b∈LiftSol d ω ↔ b+p x∈LiftSol d ω := by
  have hz:d (p x)=0 := DFunLike.congr_fun h x
  simp [LiftSol,map_add,hz]

theorem gauge_range_in_kernel (d:C→+D) (p:U→+C) (h:d.comp p=0) :
    p.range≤d.ker := by
  rintro x ⟨u,rfl⟩
  exact AddMonoidHom.mem_ker.mpr (DFunLike.congr_fun h u)

theorem gauge_equiv_iff_kernel_difference (d:C→+D) (p:U→+C)
    (h:d.comp p=0) (ω:D) (b0 b k:C) (hb:b0∈LiftSol d ω) :
    (∃u,b0+k=b+p u) ↔ b0+k-b∈p.range := by
  constructor
  · rintro ⟨u,he⟩
    refine ⟨u,?_⟩
    rw [he]; abel
  · rintro ⟨u,hu⟩
    refine ⟨u,?_⟩
    rw [hu]; abel

-- Recursive word comparisons in the genuine induced additive coefficient action.
variable {A S:Type*} [AddCommGroup A]
def correctionWord (c:S→C→+A) (α:S→A→+A) : List S→C→+A
  | []=>0
  | s::ss=>c s+(α s).comp (correctionWord c α ss)

theorem correction_word_add (c:S→C→+A) (α:S→A→+A) (w:List S) (x y:C) :
    correctionWord c α w (x+y)=correctionWord c α w x+correctionWord c α w y :=
  map_add _ _ _

theorem correction_word_cons (c:S→C→+A) (α:S→A→+A) (s:S) (ss:List S) (x:C) :
    correctionWord c α (s::ss) x=c s x+α s (correctionWord c α ss x) := rfl

theorem twisted_vertex_step (α β:A→+A) (x y z:A) :
    (z-α y)+α (y-β x)=z-(α.comp β) x := by
  simp [map_sub]

theorem relation_curvature (ω bp br:A) :
    ω+(bp-br)=0 ↔ bp-br=-ω := by
  constructor <;> intro h
  · calc bp-br= -ω+(ω+(bp-br)) := by abel
      _= -ω := by rw [h]; simp
  · rw [h]; abel

theorem relation_gauge_cancels (α:A→+A) (x y a b:A) :
    (a+(y-α x))-(b+(y-α x))=a-b := by abel

end Additive

section Linear
variable {k P Q:Type*} [Field k]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

theorem dual_obstruction_exact (D:P→ₗ[k]Q) (b:Q) :
    b∈D.range ↔ ∀ℓ:Q→ₗ[k]k,(∀x,ℓ (D x)=0)→ℓ b=0 := by
  constructor
  · rintro ⟨x,rfl⟩ ℓ h
    exact h x
  · intro h
    by_contra hbad
    let N:=D.range
    have hq:N.mkQ b≠0 := by
      rw [Submodule.mkQ_apply,ne_eq,Submodule.Quotient.mk_eq_zero]
      exact hbad
    let B:=Module.Basis.ofVectorSpace k (Q⧸N)
    have hn:B.repr (N.mkQ b)≠0 := B.repr.map_ne_zero_iff.mpr hq
    obtain ⟨i,hi⟩:=Finsupp.ne_iff.mp hn
    let ℓ : Q→ₗ[k]k := (Finsupp.lapply i).comp (B.repr.toLinearMap.comp N.mkQ)
    have hz:∀x,ℓ (D x)=0 := by
      intro x
      have h':N.mkQ (D x)=0 := by
        rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact ⟨x,rfl⟩
      simp [ℓ,h']
    exact hi (by simpa [ℓ] using h ℓ hz)

theorem dual_failure_certificate (D:P→ₗ[k]Q) (b:Q) :
    b∉D.range ↔ ∃ℓ:Q→ₗ[k]k,(∀x,ℓ (D x)=0)∧ℓ b≠0 := by
  rw [dual_obstruction_exact]
  push_neg
  rfl

variable {V E W O:Type*} [AddCommGroup W] [Module k W]
  [AddCommGroup O] [Module k O]

def ObsIncidence (tail head:E→V) (q:E→W→ₗ[k]O) :
    (V→W)→ₗ[k](E→O) where
  toFun g:=fun e=>q e (g (head e)-g (tail e))
  map_add' x y:=by
    ext e
    change q e ((x (head e)+y (head e))-(x (tail e)+y (tail e)))=_
    rw [show (x (head e)+y (head e))-(x (tail e)+y (tail e))=
      (x (head e)-x (tail e))+(y (head e)-y (tail e)) by abel]
    simp
  map_smul' r x:=by
    ext e
    simp [smul_sub]

theorem incidence_const_zero (tail head:E→V) (q:E→W→ₗ[k]O) (x:W) :
    ObsIncidence tail head q (fun _=>x)=0 := by
  ext e; simp [ObsIncidence]

variable [Fintype E] [Fintype V] [DecidableEq V]

def Total (ℓ:E→O→ₗ[k]k) : (E→O)→ₗ[k]k where
  toFun x:=∑e,ℓ e (x e)
  map_add' x y:=by simp [Finset.sum_add_distrib]
  map_smul' r x:=by simp [Finset.mul_sum]

theorem total_incidence (tail head:E→V) (q:E→W→ₗ[k]O)
    (ℓ:E→O→ₗ[k]k) (g:V→W) :
    Total ℓ (ObsIncidence tail head q g)=
      ∑e,ℓ e (q e (g (head e)-g (tail e))) := rfl

theorem vertex_single_decomposition (g:V→W) :
    g=∑v,Pi.single v (g v) := by
  ext v
  simp [Finset.sum_apply,Pi.single_apply]

theorem local_vertex_dual_suffices (tail head:E→V) (q:E→W→ₗ[k]O)
    (ℓ:E→O→ₗ[k]k)
    (h:∀v x,Total ℓ (ObsIncidence tail head q (Pi.single v x))=0) :
    ∀g,Total ℓ (ObsIncidence tail head q g)=0 := by
  intro g
  conv_lhs => rw [vertex_single_decomposition g]
  rw [map_sum,map_sum]
  simp [h]

theorem local_vertex_dual_iff (tail head:E→V) (q:E→W→ₗ[k]O)
    (ℓ:E→O→ₗ[k]k) :
    (∀g,Total ℓ (ObsIncidence tail head q g)=0) ↔
    (∀v x,Total ℓ (ObsIncidence tail head q (Pi.single v x))=0) :=
  ⟨fun h v x=>h _,local_vertex_dual_suffices tail head q ℓ⟩

theorem mixed_dual_obstruction (tail head:E→V) (q:E→W→ₗ[k]O)
    (ℓ:E→O→ₗ[k]k) (a:E→O)
    (h:∀v x,Total ℓ (ObsIncidence tail head q (Pi.single v x))=0)
    (hbad:Total ℓ a≠0) :
    a∉(ObsIncidence tail head q).range := by
  rintro ⟨g,rfl⟩
  exact hbad (local_vertex_dual_suffices tail head q ℓ h g)

end Linear

end
end CoherentGrades
