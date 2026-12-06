import Mathlib

namespace IntegratedDoctrine
open Set Classical
open scoped BigOperators
noncomputable section

section Linear
variable {k V G Q:Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup G] [Module k G]
  [AddCommGroup Q] [Module k Q]

def NativeJoint (C:Set V) (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) : Set (V×G) :=
  {p|p.1∈C∧d p.2=F p.1}
def K (C:Set V) (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) : Set V :=
  {x|x∈C∧F x∈d.range}

theorem quotient_residual_iff (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) (x:V) :
    d.range.mkQ (F x)=0 ↔ ∃g,d g=F x := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem joint_projection_iff (C:Set V) (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) (x:V) :
    x∈K C F d ↔ ∃g,(x,g)∈NativeJoint C F d := by
  constructor
  · rintro ⟨hx,g,hg⟩
    exact ⟨g,hx,hg⟩
  · rintro ⟨g,hx,hg⟩
    exact ⟨hx,g,hg⟩

theorem actual_projection_eq (C:Set V) (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) :
    Prod.fst '' NativeJoint C F d=K C F d := by
  ext x
  constructor
  · rintro ⟨⟨v,g⟩,hp,rfl⟩
    exact (joint_projection_iff C F d v).mpr ⟨g,hp⟩
  · intro hx
    obtain ⟨g,hg⟩:=(joint_projection_iff C F d x).mp hx
    exact ⟨(x,g),hg,rfl⟩

theorem native_joint_residual_eq (C:Set V) (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) :
    K C F d={x|x∈C∧(d.range.mkQ.comp F) x=0} := by
  ext x
  exact and_congr_right (fun _=>(quotient_residual_iff F d x).symm)

theorem potential_fiber (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) (x:V) (g0 g:G)
    (h:d g0=F x) : d g=F x ↔ g-g0∈d.ker := by
  change d g=F x ↔ d (g-g0)=0
  rw [map_sub,h,sub_eq_zero]

theorem affine_potential_fiber (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) (x:V) (g0:G)
    (h:d g0=F x) :
    {g|d g=F x}={g|∃y∈d.ker,g=g0+y} := by
  ext g
  constructor
  · intro hg
    refine ⟨g-g0,(potential_fiber F d x g0 g h).mp hg,?_⟩
    abel
  · rintro ⟨y,hy,rfl⟩
    change d y=0 at hy
    simp [map_add,h,hy]

theorem linear_dual_exact (d:G→ₗ[k]Q) (b:Q) :
    b∈d.range ↔ ∀l:Q→ₗ[k]k,(∀g,l (d g)=0)→l b=0 := by
  constructor
  · rintro ⟨g,rfl⟩ l h
    exact h g
  · intro h
    by_contra hb
    let N:=d.range
    have hq:N.mkQ b≠0 := by
      rw [Submodule.mkQ_apply,ne_eq,Submodule.Quotient.mk_eq_zero]
      exact hb
    let B:=Module.Basis.ofVectorSpace k (Q⧸N)
    have hn:B.repr (N.mkQ b)≠0 := B.repr.map_ne_zero_iff.mpr hq
    obtain ⟨i,hi⟩:=Finsupp.ne_iff.mp hn
    let l : Q→ₗ[k]k := (Finsupp.lapply i).comp (B.repr.toLinearMap.comp N.mkQ)
    have hz:∀g,l (d g)=0 := by
      intro g
      have h':N.mkQ (d g)=0 := by
        rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact ⟨g,rfl⟩
      simp [l,h']
    exact hi (by simpa [l] using h l hz)

theorem combined_dual_test (C:Set V) (F:V→ₗ[k]Q) (d:G→ₗ[k]Q) (x:V) :
    x∈K C F d ↔ x∈C∧∀l:Q→ₗ[k]k,(∀g,l (d g)=0)→l (F x)=0 :=
  and_congr_right (fun _=>linear_dual_exact d (F x))

theorem compressed_test_not_assume_reconstruction
    {Y:Type*} [AddCommGroup Y] [Module k Y]
    (D:Set V) (L:V→ₗ[k]Q) (T:Q→ₗ[k]Y)
    (h:∀x∈D,T (L x)=0→L x=0) :
    ∀x∈D,T (L x)=0↔L x=0 := by
  intro x hx
  exact ⟨h x hx,fun he=>by rw [he,map_zero]⟩

end Linear

section LiteralMaps
variable {V E G:Type*} [AddCommGroup G]

def diff (g:V→G) (u v:V) : G := g v-g u

theorem literal_change_iff (g k:V→G) (u v:V) :
    diff (g+k) u v=diff g u v ↔ k v=k u := by
  change (g v+k v)-(g u+k u)=g v-g u ↔ k v=k u
  constructor
  · intro h
    have he:k v-k u=((g v+k v)-(g u+k u))-(g v-g u):=by abel
    rw [h,sub_self] at he
    exact sub_eq_zero.mp he
  · intro h; rw [h]; abel

theorem actual_edge_identity (tail head:E→V) (g g':V→G) :
    (∀e,diff g' (tail e) (head e)=diff g (tail e) (head e)) ↔
    (∀e,(g'-g) (head e)=(g'-g) (tail e)) := by
  have he:g+(g'-g)=g':=by abel
  constructor <;> intro h e
  · apply (literal_change_iff g (g'-g) (tail e) (head e)).mp
    rw [he]; exact h e
  · have hp:diff (g+(g'-g)) (tail e) (head e)=diff g (tail e) (head e):=
      (literal_change_iff g (g'-g) (tail e) (head e)).mpr (h e)
    rw [he] at hp
    exact hp

end LiteralMaps

section Profile
variable {k Q:Type*} [Field k] [AddCommGroup Q] [Module k Q]

def ConstantMatch (D:Set Q) : Prop := ∀x∈D,∀y∈D,(x=0↔y=0)

theorem unmatched_cell_constant (D:Set Q) (h:(0:Q)∉D) :
    ConstantMatch D := by
  intro x hx y hy
  have h1:x≠0:=fun he=>h (he ▸ hx)
  have h2:y≠0:=fun he=>h (he ▸ hy)
  exact iff_of_false h1 h2

theorem matched_span_constant_iff (D:Set Q) (S:Submodule k Q)
    (h:D=(S:Set Q)) : ConstantMatch D ↔ S=⊥ := by
  rw [h]
  constructor
  · intro hc
    apply le_antisymm _ bot_le
    intro x hx
    have he:x=0:=(hc x hx 0 S.zero_mem).mpr rfl
    simp [he]
  · intro he
    rw [he]
    intro x hx y hy
    have hx':x=0:=by simpa using hx
    have hy':y=0:=by simpa using hy
    exact iff_of_true hx' hy'

theorem matched_nontrivial_same_profile_obstruction (D:Set Q) (S:Submodule k Q)
    (h:D=(S:Set Q)) (hne:S≠⊥) :
    (0:Q)∈D∧∃y∈D,y≠0 := by
  rw [h]
  refine ⟨S.zero_mem,?_⟩
  by_contra hbad
  push_neg at hbad
  apply hne
  apply le_antisymm _ bot_le
  intro x hx
  simp [hbad x hx]

end Profile

section Cones
variable {V G Q U I:Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup U] [Module ℝ U] [Fintype I]

def ConicClosed (C:Set V) : Prop :=
  (0:V)∈C∧(∀x∈C,∀y∈C,x+y∈C)∧(∀r:ℝ,0≤r→∀x∈C,r•x∈C)

theorem conic_sum (C:Set V) (h:ConicClosed C) {J:Type*} (s:Finset J)
    (x:J→V) (hx:∀j∈s,x j∈C) : (∑j∈s,x j)∈C := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using h.1
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact h.2.1 (x j) (hx j (Finset.mem_insert_self j s)) _
      (ih (fun k hk=>hx k (Finset.mem_insert_of_mem hk)))

theorem conic_joint (C:Set V) (F:V→ₗ[ℝ]Q) (d:G→ₗ[ℝ]Q)
    (h:ConicClosed C) :
    ConicClosed (NativeJoint C F d) := by
  refine ⟨⟨h.1,by simp⟩,?_,?_⟩
  · intro x hx y hy
    refine ⟨h.2.1 x.1 hx.1 y.1 hy.1,?_⟩
    change d (x.2+y.2)=F (x.1+y.1)
    rw [map_add,map_add,hx.2,hy.2]
  · intro r hr x hx
    refine ⟨h.2.2 r hr x.1 hx.1,?_⟩
    change d (r•x.2)=F (r•x.1)
    rw [map_smul,map_smul,hx.2]

theorem conic_eliminated (C:Set V) (F:V→ₗ[ℝ]Q) (d:G→ₗ[ℝ]Q)
    (h:ConicClosed C) : ConicClosed (K C F d) := by
  refine ⟨⟨h.1,by simpa using d.range.zero_mem⟩,?_,?_⟩
  · intro x hx y hy
    refine ⟨h.2.1 x hx.1 y hy.1,?_⟩
    change F (x+y)∈d.range
    rw [map_add]
    exact d.range.add_mem hx.2 hy.2
  · intro r hr x hx
    refine ⟨h.2.2 r hr x hx.1,?_⟩
    change F (r•x)∈d.range
    rw [map_smul]
    exact d.range.smul_mem r hx.2

def GenCone (a:I→U) : Set U :=
  {x|∃b:I→ℝ,(∀i,0≤b i)∧∑i,b i•a i=x}

theorem generators_mem (a:I→U) (i:I) : a i∈GenCone a := by
  classical
  refine ⟨fun j=>if i=j then 1 else 0, ?_,?_⟩
  · intro j; by_cases h:i=j <;> simp [h]
  · simp

theorem every_point_lift_from_generators (a:I→U) (C:Set V)
    (π:V→ₗ[ℝ]U) (hC:ConicClosed C)
    (h:∀i,a i∈π '' C) :
    GenCone a⊆π '' C := by
  classical
  intro x hx
  obtain ⟨b,hb,hx'⟩:=hx
  let z:I→V:=fun i=>Classical.choose (h i)
  have hz:∀i,z i∈C∧π (z i)=a i:=fun i=>Classical.choose_spec (h i)
  refine ⟨∑i,b i•z i,?_ ,?_⟩
  · apply conic_sum C hC
    intro i hi
    exact hC.2.2 (b i) (hb i) (z i) (hz i).1
  · rw [map_sum]
    simp only [map_smul]
    simp_rw [(hz _).2]
    exact hx'

theorem generator_conservation_iff (a:I→U) (C:Set V)
    (π:V→ₗ[ℝ]U) (hC:ConicClosed C) (hle:π '' C⊆GenCone a) :
    π '' C=GenCone a ↔ ∀i,a i∈π '' C := by
  constructor
  · intro h i
    rw [h]; exact generators_mem a i
  · intro h
    exact le_antisymm hle (every_point_lift_from_generators a C π hC h)

theorem joint_generator_projection (a:I→U) (C:Set V)
    (π:V→ₗ[ℝ]U) (F:V→ₗ[ℝ]Q) (d:G→ₗ[ℝ]Q)
    (hC:ConicClosed C) (hle:π '' K C F d⊆GenCone a) :
    π '' K C F d=GenCone a ↔
      ∀i,∃x∈C,∃g,π x=a i∧d g=F x := by
  rw [generator_conservation_iff a (K C F d) π (conic_eliminated C F d hC) hle]
  constructor
  · intro h i
    obtain ⟨x,hx,he⟩:=h i
    obtain ⟨g,hg⟩:= (joint_projection_iff C F d x).mp hx
    exact ⟨x,hg.1,g,he,hg.2⟩
  · intro h i
    obtain ⟨x,hx,g,he,hg⟩:=h i
    exact ⟨x,(joint_projection_iff C F d x).mpr ⟨g,hx,hg⟩,he⟩

end Cones

section PositiveMarks
variable {V E:Type*} {I:E→Type*}

theorem positive_difference (a:ℝ) :
    ∃p n:ℝ,0<p∧0<n∧p-n=a := by
  refine ⟨1+max a 0,1+max (-a) 0,?_,?_,?_⟩
  · linarith [le_max_right a 0]
  · linarith [le_max_right (-a) 0]
  · by_cases h:0≤a
    · rw [max_eq_left h,max_eq_right (by linarith : -a≤0)]; ring
    · rw [max_eq_right (by linarith : a≤0),
          max_eq_left (by linarith : 0≤ -a)]; ring

def PosMarks (x:V→(e:E)→I e→ℝ) : Prop :=
  ∀v e r,0<x v e r
def MarkLabels (tail head:E→V) (x:V→(e:E)→I e→ℝ) : (e:E)→I e→ℝ :=
  fun e r=>x (head e) e r-x (tail e) e r

theorem positive_mark_labels_surjective (tail head:E→V)
    (h:∀e,tail e≠head e) (a:(e:E)→I e→ℝ) :
    ∃x:V→(e:E)→I e→ℝ,PosMarks x∧MarkLabels tail head x=a := by
  classical
  let p : (e:E)→I e→ℝ := fun e r=>Classical.choose (positive_difference (a e r))
  let n : (e:E)→I e→ℝ := fun e r=>
    Classical.choose (Classical.choose_spec (positive_difference (a e r)))
  have hp:∀e r,0<p e r∧0<n e r∧p e r-n e r=a e r :=
    fun e r=>Classical.choose_spec (Classical.choose_spec (positive_difference (a e r)))
  let x:V→(e:E)→I e→ℝ := fun v e r=>if v=head e then p e r else n e r
  refine ⟨x,?_,?_⟩
  · intro v e r
    by_cases he:v=head e
    · simpa [x,he] using (hp e r).1
    · simpa [x,he] using (hp e r).2.1
  · funext e r
    simpa [MarkLabels,x,h e] using (hp e r).2.2

theorem constant_marks_zero_labels (tail head:E→V) (old:(e:E)→I e→ℝ)
    (i:V) :
    ∃x:V→(e:E)→I e→ℝ,x i=old∧MarkLabels tail head x=0 := by
  refine ⟨fun _=>old,rfl,?_⟩
  funext e r
  simp [MarkLabels]

theorem exact_nonnegative_old_marks (tail head:E→V) (old:(e:E)→I e→ℝ)
    (i:V) (h:∀e r,0≤old e r) :
    ∃x:V→(e:E)→I e→ℝ,x i=old∧(∀v e r,0≤x v e r)∧
                                  MarkLabels tail head x=0 := by
  refine ⟨fun _=>old,rfl,fun _=>h,?_⟩
  funext e r
  simp [MarkLabels]

theorem incompatible_labels_with_positive_supply (tail head:E→V)
    (h:∀e,tail e≠head e)
    {P:Type*} (F:P→((e:E)→I e→ℝ)) (a:(e:E)→I e→ℝ)
    (hbad:∀g,F g≠a) :
    ∃x:V→(e:E)→I e→ℝ,PosMarks x∧∀g,F g≠MarkLabels tail head x := by
  obtain ⟨x,hx,he⟩:=positive_mark_labels_surjective tail head h a
  exact ⟨x,hx,fun g=>by rw [he]; exact hbad g⟩

end PositiveMarks

section FullPosProfile
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem positive_point_zero_test (x a:I→ℝ)
    (hx:∀i,0<x i) (ha:∀i,0≤a i) :
    (∑i,a i*x i)=0 ↔ ∀i,a i=0 := by
  constructor
  · intro h i
    have hn:∀j∈Finset.univ,0≤a j*x j:=fun j _=>mul_nonneg (ha j) (hx j).le
    have hzero:∀j∈Finset.univ,a j*x j=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hn).mp h
    exact (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_right (ne_of_gt (hx i))
  · intro h; simp [h]

theorem identical_full_positive_tests (x y a:I→ℝ)
    (hx:∀i,0<x i) (hy:∀i,0<y i) (ha:∀i,0≤a i) :
    (∑i,a i*x i)=0 ↔ (∑i,a i*y i)=0 :=
  (positive_point_zero_test x a hx ha).trans
      (positive_point_zero_test y a hy ha).symm

end FullPosProfile

section Countermodels
theorem three_line_label_inconsistent :
    ¬∃h:ℝ×ℝ,h.1=0∧h.2=0∧h.1+h.2=1 := by
  rintro ⟨h,h1,h2,h3⟩
  linarith

theorem first_two_line_match : ∃h:ℝ×ℝ,h.1=0∧h.2=0 :=
  ⟨(0,0),rfl,rfl⟩
theorem first_last_line_match : ∃h:ℝ×ℝ,h.1=0∧h.1+h.2=1 := by
  exact ⟨(0,1),rfl,by norm_num⟩
theorem second_last_line_match : ∃h:ℝ×ℝ,h.2=0∧h.1+h.2=1 := by
  exact ⟨(1,0),rfl,by norm_num⟩

theorem correlated_mark_iff (x y:ℝ) :
    (∃h:ℝ,h=y-x∧h=2*y-x) ↔ y=0 := by
  constructor
  · rintro ⟨h,h1,h2⟩; linarith
  · intro hy; subst y
    refine ⟨0-x,rfl,?_⟩
    ring

theorem old_first_retained (x:ℝ) :
    ∃y:ℝ,0≤y∧∃h:ℝ,h=y-x∧h=2*y-x :=
  ⟨0,le_rfl,(correlated_mark_iff x 0).mpr rfl⟩

theorem positive_second_not_retained (y:ℝ) (hy:0<y) :
    ¬∃x:ℝ,∃h:ℝ,h=y-x∧h=2*y-x := by
  rintro ⟨x,h,h1,h2⟩
  exact (ne_of_gt hy) ((correlated_mark_iff x y).mp ⟨h,h1,h2⟩)

def Diag : Set (ℝ×ℝ):={p|0≤p.1∧p.1=p.2}
def Orth : Set (ℝ×ℝ):={p|0≤p.1∧0≤p.2}

theorem diagonal_coordinate_marginals :
    (∃p∈Diag,p.1=0)∧(∃p∈Diag,0<p.1)∧
    (∃p∈Diag,p.2=0)∧(∃p∈Diag,0<p.2) := by
  refine ⟨⟨(0,0),by simp [Diag],rfl⟩,⟨(1,1),by norm_num [Diag],by norm_num⟩,
          ⟨(0,0),by simp [Diag],rfl⟩,⟨(1,1),by norm_num [Diag],by norm_num⟩⟩

theorem orthant_coordinate_marginals :
    (∃p∈Orth,p.1=0)∧(∃p∈Orth,0<p.1)∧
    (∃p∈Orth,p.2=0)∧(∃p∈Orth,0<p.2) := by
  refine ⟨⟨(0,0),by simp [Orth],rfl⟩,⟨(1,1),by norm_num [Orth],by norm_num⟩,
          ⟨(0,0),by simp [Orth],rfl⟩,⟨(1,1),by norm_num [Orth],by norm_num⟩⟩

theorem conjunction_fails_one_cone :
    (∃p∈Orth,0<p.1∧p.2=0)∧¬∃p∈Diag,0<p.1∧p.2=0 := by
  constructor
  · exact ⟨(1,0),by norm_num [Orth],by norm_num,rfl⟩
  · rintro ⟨p,hp,hpos,hzero⟩
    have he:p.1=p.2:=hp.2
    linarith

end Countermodels

end
end IntegratedDoctrine
