import Mathlib
open Set
namespace IncrementalObstruction
section Completion
variable {X Y Q A : Type*}
def Match (K : Set X) (q : Q→X→A) (S : Set Q) (x : X) : Set X :=
  {y∈K | ∀j∈S,q j y=q j x}
def CommonOutput (B : Set X) (out : X→Set Y) :=
  ∃o : Y,∀y∈B,o∈out y
def Conflict (out : X→Set Y) (B : Set X) := ¬CommonOutput B out
def Cut (q : Q→X→A) (x : X) (B : Set X) : Set Q :=
  {j | ∃y∈B,q j y≠q j x}

theorem hit_iff_separates (K : Set X) (q : Q→X→A) (S : Set Q) (x : X)
    (B : Set X) (hB : B⊆K) :
    (∃j∈S,j∈Cut q x B) ↔ ¬B⊆Match K q S x := by
  constructor
  · rintro ⟨j,hj,y,hy,hn⟩ h
    exact hn ((h hy).2 j hj)
  · intro h
    by_contra hn
    apply h
    intro y hy
    refine ⟨hB hy,fun j hj=>?_⟩
    by_contra hne
    exact hn ⟨j,hj,y,hy,hne⟩

theorem exact_hypergraph_leaf (K : Set X) (q : Q→X→A) (S : Set Q) (x : X)
    (out : X→Set Y) :
    CommonOutput (Match K q S x) out ↔
    ∀B⊆K,Conflict out B→∃j∈S,j∈Cut q x B := by
  constructor
  · rintro ⟨o,ho⟩ B hB hC
    apply (hit_iff_separates K q S x B hB).mpr
    intro h
    exact hC ⟨o,fun y hy=>ho y (h hy)⟩
  · intro h
    by_contra hn
    have hm : Match K q S x⊆K := fun _ hy=>hy.1
    have hh := (hit_iff_separates K q S x _ hm).mp (h _ hm hn)
    exact hh (Subset.rfl)

theorem finite_conflict [TopologicalSpace Y] [CompactSpace Y]
    (out : X→Set Y) (hc : ∀x,IsClosed (out x)) (B : Set X)
    (h : Conflict out B) :
    ∃F : Finset B, ¬∃o : Y,∀x∈F,o∈out x.val := by
  classical
  by_contra hn
  push_neg at hn
  have hfip : ∀F : Finset B,((univ : Set Y)∩⋂ x∈F,out x.val).Nonempty := by
    intro F
    obtain ⟨o,ho⟩:=hn F
    refine ⟨o,mem_univ _,mem_iInter.mpr (fun a=>mem_iInter.mpr (fun ha=>ho a ha))⟩
  obtain ⟨o,_,ho⟩:=isCompact_univ.inter_iInter_nonempty (fun x : B=>out x.val)
    (fun x=>hc x.val) hfip
  exact h ⟨o,fun x hx=>mem_iInter.mp ho ⟨x,hx⟩⟩

theorem compact_hypergraph_leaf [TopologicalSpace Y] [CompactSpace Y]
    (K : Set X) (q : Q→X→A) (S : Set Q) (x : X)
    (out : X→Set Y) (hc : ∀x,IsClosed (out x)) :
    CommonOutput (Match K q S x) out ↔
    ∀B⊆K,B.Finite→ Conflict out B→∃j∈S,j∈Cut q x B := by
  constructor
  · intro h B hB _ hC
    exact (exact_hypergraph_leaf K q S x out).mp h B hB hC
  · intro h
    by_contra hn
    obtain ⟨F,hF⟩:=finite_conflict out hc (Match K q S x) hn
    let B : Set X := Subtype.val '' (↑F : Set (Match K q S x))
    have hm : B⊆Match K q S x := by
      rintro y ⟨a,_,rfl⟩
      exact a.property
    have hB : B.Finite := (F.finite_toSet.image Subtype.val)
    have hC : Conflict out B := by
      rintro ⟨o,ho⟩
      exact hF ⟨o,fun a ha=>ho a.val ⟨a,ha,rfl⟩⟩
    exact ((hit_iff_separates K q S x B (fun y hy=>(hm hy).1)).mp
        (h B (fun y hy=>(hm hy).1) hB hC)) hm

theorem exact_value_certificate (K : Set X) (q : Q→X→A) (S : Set Q) (x : X)
    (hx : x∈K) (f : X→Y) :
    CommonOutput (Match K q S x) (fun y=>{f y}) ↔
      ∀y∈K,f y≠f x→∃j∈S,q j y≠q j x := by
  classical
  constructor
  · rintro ⟨o,ho⟩ y hy hne
    have hx' := ho x ⟨hx,fun _ _=>rfl⟩
    by_contra hn
    push_neg at hn
    have hy' := ho y ⟨hy,hn⟩
    exact hne (hy'.symm.trans hx')
  · intro h
    refine ⟨f x,?_⟩
    intro y hy
    by_contra hn
    have hne : f y≠f x := fun he=>hn he.symm
    obtain ⟨j,hj,hq⟩:=h y hy.1 hne
    exact hq (hy.2 j hj)

theorem approximate_pair_obstruction [MetricSpace Y]
    (f : X→Y) (eps : ℝ) (a b : X)
    (hd : 2*eps<dist (f a) (f b)) :
    ¬∃o : Y,dist (f a) o≤eps∧dist (f b) o≤eps := by
  rintro ⟨o,ha,hb⟩
  have h:=dist_triangle (f a) o (f b)
  rw [dist_comm o (f b)] at h
  linarith

end Completion
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section Pivots
variable {I : Type*} {D : I→Type*}
def Agree (S : Set I) (x y : ∀i,D i) := ∀i∈S,x i=y i
def Pivot (E : (∀i,D i)→(∀i,D i)→Prop) (x : ∀i,D i) (i : I) :=
  ∃y : ∀i,D i,(∀j,j≠i→x j=y j)∧¬E x y
def Relevant (E : (∀i,D i)→(∀i,D i)→Prop) : Set I :=
  {i | ∃x,Pivot E x i}
def CertificateAt (E : (∀i,D i)→(∀i,D i)→Prop) (S : Set I) (x : ∀i,D i) :=
  ∀y,Agree S x y→ E x y
def Controls (E : (∀i,D i)→(∀i,D i)→Prop) (S : Set I) :=
  ∀x,CertificateAt E S x

theorem pivot_must_read (E : (∀i,D i)→(∀i,D i)→Prop) (S : Set I)
    (z : ∀i,D i) (hz : CertificateAt E S z) (i : I) (hp : Pivot E z i) : i∈S := by
  by_contra hn
  obtain ⟨y,ha,hne⟩:=hp
  apply hne
  apply hz y
  intro j hj
  exact ha j (fun h=>hn (h▸hj))

theorem simultaneous_pivots_certificate (E : (∀i,D i)→(∀i,D i)→Prop)
    (z : ∀i,D i) (R S : Set I) (hp : ∀i∈R,Pivot E z i)
    (hc : CertificateAt E S z) : R⊆S :=
  fun i hi=>pivot_must_read E S z hc i (hp i hi)

theorem irrelevant_change_equiv (E : (∀i,D i)→(∀i,D i)→Prop)
    (i : I) (hi : i∉Relevant E) (x y : ∀i,D i)
    (ha : ∀j,j≠i→x j=y j) : E x y := by
  by_contra hn
  exact hi ⟨x,y,ha,hn⟩

noncomputable def Splice (S : Finset I) (x y : ∀i,D i) : ∀i,D i := by
  classical exact fun i=>if i∈S then y i else x i

theorem splice_irrelevant (E : (∀i,D i)→(∀i,D i)→Prop) (hE : Equivalence E)
    (x y : ∀i,D i) (S : Finset I) (h : ∀i∈S,i∉Relevant E) :
    E x (Splice S x y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have he : Splice ∅ x y=x := by funext i; simp [Splice]
      rw [he]; exact hE.refl _
  | @insert i S hi ih =>
      apply hE.trans (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
      apply irrelevant_change_equiv E i (h i (Finset.mem_insert_self _ _))
      intro j hj
      simp [Splice,hj]

theorem relevant_controls [Fintype I] (E : (∀i,D i)→(∀i,D i)→Prop)
    (hE : Equivalence E) : Controls E (Relevant E) := by
  classical
  intro x y h
  let S : Finset I := Finset.univ.filter (fun i=>i∉Relevant E)
  have hEq : Splice S x y=y := by
    funext i
    by_cases hi : i∈Relevant E
    · simpa [Splice,S,hi] using h i hi
    · simp [Splice,S,hi]
  rw [←hEq]
  exact splice_irrelevant E hE x y S (fun i hi=>(Finset.mem_filter.mp hi).2)

theorem minimal_weighted_pivots [Fintype I] (E : (∀i,D i)→(∀i,D i)→Prop)
    (z : ∀i,D i) (R S : Finset I) (hp : ∀i∈R,Pivot E z i)
    (hc : CertificateAt E (↑S) z) (w : I→ℝ) (hw : ∀i,0≤w i) :
    (∑ i∈R,w i)≤∑i∈S,w i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact pivot_must_read E (↑S) z hc i (hp i hi)
  · intro i _ _
    exact hw i

end Pivots
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section Menus
variable {I Q : Type*} {D : I→Type*} {V : Q→Type*} [∀q,LinearOrder (V q)]
def Winner (M : Q→Set I) (s : ∀q i,D i→V q) (z : ∀i,D i) (q : Q) (i : I) :=
  i∈M q ∧ ∀j∈M q,s q i (z i)≤s q j (z j)
def RowEq (M : Q→Set I) (s : ∀q i,D i→V q) (z w : ∀i,D i) (q : Q) :=
  (∀i,Winner M s z q i↔Winner M s w q i) ∧
  (∀i,Winner M s z q i→s q i (z i)=s q i (w i))
def MenusEq (M : Q→Set I) (s : ∀q i,D i→V q) (z w : ∀i,D i) :=
  ∀q,RowEq M s z w q

theorem row_eq_symm (M : Q→Set I) (s : ∀q i,D i→V q)
    (z w : ∀i,D i) (q : Q) (h : RowEq M s z w q) : RowEq M s w z q :=
  ⟨fun i=>(h.1 i).symm,fun i hi=>(h.2 i ((h.1 i).mpr hi)).symm⟩

theorem menus_equivalence (M : Q→Set I) (s : ∀q i,D i→V q) :
    Equivalence (MenusEq M s) := by
  refine ⟨fun z q=>⟨fun _=>Iff.rfl,fun _ _=>rfl⟩,?_,?_⟩
  · intro z w h q
    exact row_eq_symm M s z w q (h q)
  · intro z w v h1 h2 q
    exact ⟨fun i=>(h1 q).1 i |>.trans ((h2 q).1 i),
      fun i hi=>((h1 q).2 i hi).trans ((h2 q).2 i (((h1 q).1 i).mp hi))⟩

theorem row_eq_of_equal_scores (M : Q→Set I) (s : ∀q i,D i→V q)
    (z w : ∀i,D i) (q : Q)
    (h : ∀i∈M q,s q i (z i)=s q i (w i)) : RowEq M s z w q := by
  refine ⟨fun i=>?_,fun i hi=>h i hi.1⟩
  constructor
  · rintro ⟨hi,hm⟩
    refine ⟨hi,fun j hj=>?_⟩
    rw [←h i hi,←h j hj]
    exact hm j hj
  · rintro ⟨hi,hm⟩
    refine ⟨hi,fun j hj=>?_⟩
    rw [h i hi,h j hj]
    exact hm j hj

theorem losing_increase_unchanged (M : Q→Set I) (s : ∀q i,D i→V q)
    (z w : ∀i,D i) (q : Q) (x : I)
    (hx : x∈M q) (hother : ∀j,j≠x→z j=w j)
    (hle : s q x (z x)≤s q x (w x))
    (hn : ¬Winner M s z q x) : RowEq M s z w q := by
  classical
  have hex : ∃y∈M q,s q y (z y)<s q x (z x) := by
    by_contra h
    push_neg at h
    exact hn ⟨hx,h⟩
  obtain ⟨y,hy,hlt⟩:=hex
  have hyx : y≠x := by rintro rfl; exact lt_irrefl _ hlt
  have hyEq : s q y (z y)=s q y (w y) := by rw [hother y hyx]
  have hn' : ¬Winner M s w q x := by
    intro hwin
    have hh := hwin.2 y hy
    rw [←hyEq] at hh
    exact (not_lt_of_ge (hle.trans hh)) hlt
  refine ⟨?_,?_⟩
  · intro i
    by_cases hi : i=x
    · subst i
      simp [hn,hn']
    · constructor
      · intro hwin
        refine ⟨hwin.1,fun j hj=>?_⟩
        rw [←hother i hi]
        by_cases hjx : j=x
        · subst j
          exact (hwin.2 x hx).trans hle
        · rw [←hother j hjx]
          exact hwin.2 j hj
      · intro hwin
        refine ⟨hwin.1,fun j hj=>?_⟩
        rw [hother i hi]
        by_cases hjx : j=x
        · subst j
          exact (hwin.2 y hy).trans (by rw [←hyEq]; exact hlt.le)
        · rw [hother j hjx]
          exact hwin.2 j hj
  · intro i hi
    have hnix : i≠x := fun h=>hn (h▸hi)
    rw [hother i hnix]

def LowWinnerWitness (M : Q→Set I) (s : ∀q i,D i→V q) (x : I) :=
  ∃ (q : Q) (z w : ∀i,D i), (∀j,j≠x→z j=w j) ∧ Winner M s z q x ∧
    s q x (z x)<s q x (w x)

theorem low_winner_relevant (M : Q→Set I) (s : ∀q i,D i→V q) (x : I)
    (h : LowWinnerWitness M s x) : x∈Relevant (MenusEq M s) := by
  obtain ⟨q,z,w,ho,hw,hlt⟩:=h
  refine ⟨z,w,ho,?_⟩
  intro he
  exact (ne_of_lt hlt) ((he q).2 x hw)

theorem relevant_low_winner (M : Q→Set I) (s : ∀q i,D i→V q) (x : I)
    (h : x∈Relevant (MenusEq M s)) : LowWinnerWitness M s x := by
  classical
  by_contra hn
  obtain ⟨z,w,ho,he⟩:=h
  apply he
  intro q
  by_cases hx : x∈M q
  · rcases lt_trichotomy (s q x (z x)) (s q x (w x)) with hlt|heq|hgt
    · have hnz : ¬Winner M s z q x := fun hw=>hn ⟨q,z,w,ho,hw,hlt⟩
      exact losing_increase_unchanged M s z w q x hx ho hlt.le hnz
    · apply row_eq_of_equal_scores
      intro i hi
      by_cases hx' : i=x
      · subst i; exact heq
      · rw [ho i hx']
    · have hnw : ¬Winner M s w q x :=
        fun hw=>hn ⟨q,w,z,fun j hj=>(ho j hj).symm,hw,hgt⟩
      exact row_eq_symm M s w z q (losing_increase_unchanged M s w z q x hx
        (fun j hj=>(ho j hj).symm) hgt.le hnw)
  · apply row_eq_of_equal_scores
    intro i hi
    have hne : i≠x := fun h=>hx (h▸hi)
    rw [ho i hne]

theorem exact_relevant_score_test (M : Q→Set I) (s : ∀q i,D i→V q) (x : I) :
    x∈Relevant (MenusEq M s)↔LowWinnerWitness M s x :=
  ⟨relevant_low_winner M s x,low_winner_relevant M s x⟩

theorem high_completion_pivotal (M : Q→Set I) (s : ∀q i,D i→V q)
    (x : I) (q : Q) (z w c : ∀i,D i)
    (hz : Winner M s z q x) (hlt : s q x (z x)<s q x (w x))
    (hdom : ∀i,s q i (z i)≤s q i (c i))
    (hhigh : s q x (w x)≤s q x (c x)) : Pivot (MenusEq M s) c x := by
  classical
  let c' := Function.update c x (z x)
  have ho : ∀j,j≠x→c' j=c j := fun j hj=>Function.update_of_ne hj _ _
  have hx : c' x=z x := Function.update_self _ _ _
  have hw : Winner M s c' q x := by
    refine ⟨hz.1,fun j hj=>?_⟩
    by_cases hjx : j=x
    · subst j; exact le_rfl
    · rw [hx,ho j hjx]
      exact (hz.2 j hj).trans (hdom j)
  refine ⟨c',fun j hj=>(ho j hj).symm,?_⟩
  intro he
  have hsame := (row_eq_symm M s c c' q (he q)).2 x hw
  rw [hx] at hsame
  exact (ne_of_lt (hlt.trans_le hhigh)) hsame

def JointUpper (s : ∀q i,D i→V q) :=
  ∀F : Finset (∀i,D i),∃c : ∀i,D i,∀z∈F,∀q i,s q i (z i)≤s q i (c i)

theorem simultaneous_menu_pivots [Fintype I]
    (M : Q→Set I) (s : ∀q i,D i→V q) (hup : JointUpper s) :
    ∃c : ∀i,D i,∀x∈Relevant (MenusEq M s),Pivot (MenusEq M s) c x := by
  classical
  let R := {x : I // x∈Relevant (MenusEq M s)}
  letI : Fintype R := Fintype.ofFinite R
  have h : ∀i : R, LowWinnerWitness M s i.val :=
    fun i=>relevant_low_winner M s i.val i.property
  unfold LowWinnerWitness at h
  choose q z w ho hz hlt using h
  let F : Finset (∀i,D i) := (Finset.univ.image z)∪(Finset.univ.image w)
  obtain ⟨c,hc⟩:=hup F
  have hzF : ∀i : R,z i∈F :=
    fun i=>Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  have hwF : ∀i : R,w i∈F :=
    fun i=>Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  refine ⟨c,fun x hx=>?_⟩
  let ix : R := ⟨x,hx⟩
  exact high_completion_pivotal M s x (q ix) (z ix) (w ix) c (hz ix) (hlt ix)
    (fun i=>hc (z ix) (hzF ix) (q ix) i) (hc (w ix) (hwF ix) (q ix) x)

theorem exact_menu_control [Fintype I]
    (M : Q→Set I) (s : ∀q i,D i→V q) :
    Controls (MenusEq M s) (Relevant (MenusEq M s)) :=
  relevant_controls (MenusEq M s) (menus_equivalence M s)

theorem local_upper_joint (s : ∀q i,D i→V q)
    (h : ∀i,∀F : Finset (D i),∃a : D i,∀b∈F,∀q,s q i b≤s q i a) :
    JointUpper s := by
  classical
  intro F
  have hs : ∀i,∃a : D i,∀z∈F,∀q,s q i (z i)≤s q i a := by
    intro i
    obtain ⟨a,ha⟩:=h i (F.image fun z=>z i)
    exact ⟨a,fun z hz q=>ha _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩) q⟩
  choose c hc using hs
  exact ⟨c,fun z hz q i=>hc i z hz q⟩

theorem exact_weighted_reconstruction [Fintype I]
    (M : Q→Set I) (s : ∀q i,D i→V q) (hup : JointUpper s)
    (w : I→ℝ) (hw : ∀i,0≤w i) :
    ∃R : Finset I, (↑R : Set I)=Relevant (MenusEq M s) ∧
      Controls (MenusEq M s) (↑R) ∧
      ∃z : ∀i,D i,∀S : Finset I,
        CertificateAt (MenusEq M s) (↑S) z→
        (∑i∈R,w i)≤∑i∈S,w i := by
  classical
  let R := Finset.univ.filter (fun i=>i∈Relevant (MenusEq M s))
  have hEq : (↑R : Set I)=Relevant (MenusEq M s) := by ext i; simp [R]
  obtain ⟨z,hz⟩:=simultaneous_menu_pivots M s hup
  refine ⟨R,hEq,?_,z,fun S hS=>?_⟩
  · rw [hEq]
    exact exact_menu_control M s
  · apply minimal_weighted_pivots (MenusEq M s) z R S _ hS w hw
    intro i hi
    exact hz i (by rw [←hEq]; exact hi)

end Menus
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section OldRows
variable {I Q : Type*}
def OldWinner (M : Q→Set I) (c : I→ℝ) (q : Q) (i : I) :=
  i∈M q ∧ ∀j∈M q,c i≤c j
def OldGrade (M W : Q→Set I) (v : Q→ℝ) (c : I→ℝ) :=
  ∀q,(∀i,OldWinner M c q i↔i∈W q) ∧ (∀i∈W q,c i=v q)
def LocalOldFiber (B : I→Set ℝ) (M W : Q→Set I) (v : Q→ℝ) (i : I) : Set ℝ :=
  {a∈B i | ∀q,i∈M q→(i∈W q→a=v q)∧(i∉W q→v q<a)}

theorem old_grade_exact_fibres (B : I→Set ℝ) (M W : Q→Set I) (v : Q→ℝ)
    (hsub : ∀q,W q⊆M q) (hne : ∀q,(W q).Nonempty)
    (c : I→ℝ) :
    ((∀i,c i∈B i)∧OldGrade M W v c) ↔
      ∀i,c i∈LocalOldFiber B M W v i := by
  constructor
  · rintro ⟨hB,hOld⟩ i
    refine ⟨hB i,fun q hi=>⟨fun hw=>(hOld q).2 i hw,fun hn=>?_⟩⟩
    obtain ⟨j,hj⟩:=hne q
    have hjw := ((hOld q).1 j).mpr hj
    have hlow := hjw.2 i hi
    rw [(hOld q).2 j hj] at hlow
    by_contra h
    have he : c i=v q := le_antisymm (le_of_not_gt h) hlow
    have hwin : OldWinner M c q i := by
      refine ⟨hi,fun k hk=>?_⟩
      rw [he,←(hOld q).2 j hj]
      exact hjw.2 k hk
    exact hn (((hOld q).1 i).mp hwin)
  · intro h
    refine ⟨fun i=>(h i).1,fun q=>⟨fun i=>?_,fun i hi=>?_⟩⟩
    · constructor
      · intro hw
        by_contra hnot
        obtain ⟨j,hj⟩:=hne q
        have hjv := ((h j).2 q (hsub q hj)).1 hj
        have hl := ((h i).2 q hw.1).2 hnot
        have hle := hw.2 j (hsub q hj)
        rw [hjv] at hle
        exact (not_lt_of_ge hle) hl
      · intro hi
        refine ⟨hsub q hi,fun j hj=>?_⟩
        rw [((h i).2 q (hsub q hi)).1 hi]
        by_cases hjw : j∈W q
        · rw [((h j).2 q hj).1 hjw]
        · exact (((h j).2 q hj).2 hjw).le
    · exact ((h i).2 q (hsub q hi)).1 hi

end OldRows
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section LinearEvidence
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
def LinearAgree (R : Submodule K (Module.Dual K X)) (x y : X) :=
  ∀f∈R,f x=f y
def LinearControls (M N : Submodule K (Module.Dual K X)) :=
  ∀x y : X,LinearAgree M x y→LinearAgree N x y

theorem linear_read_sufficient (M N : Submodule K (Module.Dual K X)) (h : N≤M) :
    LinearControls M N := fun _ _ h' f hf=>h' f (h hf)

theorem linear_read_necessary [FiniteDimensional K X]
    (M N : Submodule K (Module.Dual K X)) (h : LinearControls M N) : N≤M := by
  intro f hf
  have hm : f∈M.dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    have hzero : LinearAgree M x (0:X) := by
      intro g hg
      rw [map_zero]
      exact (Submodule.mem_dualCoannihilator x).mp hx g hg
    have h' := h x 0 hzero f hf
    simpa using h'
  rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hm

theorem linear_read_exact [FiniteDimensional K X]
    (M N : Submodule K (Module.Dual K X)) : LinearControls M N ↔ N≤M :=
  ⟨linear_read_necessary M N,linear_read_sufficient M N⟩

theorem linear_missing_witness [FiniteDimensional K X]
    (M N : Submodule K (Module.Dual K X)) (hn : ¬N≤M) :
    ∃x : X,LinearAgree M x 0 ∧ ¬LinearAgree N x 0 := by
  classical
  by_contra nh
  push_neg at nh
  apply hn
  intro f hf
  have hm : f∈M.dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    have hx' : LinearAgree M x 0 := by
      intro g hg
      rw [map_zero]
      exact (Submodule.mem_dualCoannihilator x).mp hx g hg
    simpa using nh x hx' f hf
  rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hm

theorem linear_probe_rank_lower [FiniteDimensional K X]
    (M N : Submodule K (Module.Dual K X)) (A : Finset (Module.Dual K X))
    (h : LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) N) :
    Module.finrank K ↥(M⊔N)-Module.finrank K ↥M≤A.card := by
  have hN := (linear_read_exact _ N).mp h
  let S := Submodule.span K (↑A:Set (Module.Dual K X))
  have hd := Submodule.finrank_mono (sup_le (le_sup_left : M≤M⊔S) hN)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq M S
  have hb := finrank_span_finset_le_card (R:=K) A
  change Module.finrank K ↥S≤A.card at hb
  omega

set_option synthInstance.maxHeartbeats 400000 in
theorem rank_basis_cover [FiniteDimensional K X]
    (M N : Submodule K (Module.Dual K X)) :
    ∃A : Finset (Module.Dual K X),
      LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) N ∧
      A.card=Module.finrank K ↥(M⊔N)-Module.finrank K ↥M := by
  classical
  let W := M⊔N
  letI : AddCommGroup ↥W := W.addCommGroup
  letI : Module K ↥W := W.module
  letI : FiniteDimensional K ↥W := Module.Finite.of_injective W.subtype W.subtype_injective
  let M' : Submodule K W := M.comap W.subtype
  have hm : M'.map W.subtype=M := by
    ext f
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hf
      exact ⟨⟨f,(le_sup_left : M≤W) hf⟩,hf,rfl⟩
  obtain ⟨C,hC⟩:=Submodule.exists_isCompl (K:=K) (V:=W) M'
  letI : AddCommGroup ↥C := C.addCommGroup
  letI : Module K ↥C := C.module
  letI : FiniteDimensional K ↥C := Module.Finite.of_injective C.subtype C.subtype_injective
  letI : Module.Free K ↥C := Module.Free.of_divisionRing K _
  letI : AddCommGroup ↥M' := M'.addCommGroup
  letI : Module K ↥M' := M'.module
  letI : FiniteDimensional K ↥M' := Module.Finite.of_injective M'.subtype M'.subtype_injective
  let CM := C.map W.subtype
  have hsup : M⊔CM=W := by
    rw [←hm,←Submodule.map_sup,hC.sup_eq_top,Submodule.map_subtype_top]
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=W) M' C
  rw [hC.sup_eq_top,hC.inf_eq_bot] at hrank
  have hdim : Module.finrank K ↥C=Module.finrank K ↥W-Module.finrank K ↥M := by
    have hmap:=Submodule.finrank_map_subtype_eq W M'
    rw [hm] at hmap
    rw [finrank_top,finrank_bot,add_zero] at hrank
    omega
  let b := Module.finBasis K C
  let g : Fin (Module.finrank K ↥C)→Module.Dual K X :=
    fun i=>W.subtype (C.subtype (b i))
  let A := Finset.univ.image g
  have hspan : Submodule.span K (↑A:Set (Module.Dual K X))=CM := by
    have hR : (↑A:Set (Module.Dual K X)) =
        (W.subtype ∘ C.subtype) '' (range b) := by
      ext a
      simp [A,g,Function.comp]
    rw [hR]
    change Submodule.span K ((W.subtype.comp C.subtype) '' (range b))=CM
    rw [←Submodule.map_span,b.span_eq,Submodule.map_comp,Submodule.map_subtype_top]
  have hcontrol : LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) N := by
    apply linear_read_sufficient
    rw [hspan,hsup]
    exact le_sup_right
  refine ⟨A,hcontrol,le_antisymm ?_ (linear_probe_rank_lower M N A hcontrol)⟩
  have hcard : A.card≤Fintype.card (Fin (Module.finrank K ↥C)) :=
    (Finset.card_image_le).trans (by simp)
  rw [Fintype.card_fin,hdim] at hcard
  exact hcard

end LinearEvidence
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section Recut
variable {A B : Type*} [DecidableEq B]
def GridCost (b0 : B) (x : A×B→Bool) (p : A×B) : ℝ :=
  if p.2=b0 then 0 else if x p then 2 else 1
def RowMenu (a : A) : Set (A×B) := {p|p.1=a}
def ColMenu (b : B) : Set (A×B) := {p|p.2=b}
def RowWinners (b0 : B) (a : A) : Set (A×B) := {(a,b0)}

theorem old_grid_all_true (b0 : B) (x : A×B→Bool) :
    OldGrade RowMenu (RowWinners b0) (fun _=>0) (GridCost b0 x) := by
  intro a
  refine ⟨fun p=>?_,?_⟩
  · constructor
    · intro h
      have hp : p.1=a := h.1
      have hle := h.2 (a,b0) rfl
      by_cases hb:p.2=b0
      · exact Set.mem_singleton_iff.mpr (Prod.ext hp hb)
      · unfold GridCost at hle
        simp only [hb,↓reduceIte] at hle
        have h0 : ¬(if x p then (2:ℝ) else 1)≤0 := by
          cases h:x p <;> norm_num
        exact False.elim (h0 hle)
    · intro h
      have hp : p=(a,b0) := h
      subst p
      refine ⟨rfl,fun q _=>?_⟩
      unfold GridCost
      simp only [↓reduceIte]
      by_cases hb : q.2=b0
      · simp [hb]
      · cases h:x q <;> norm_num [hb]
  · intro p hp
    have h : p=(a,b0) := hp
    subst p
    simp [GridCost]

theorem high_grid_cell_distinguishes [DecidableEq A]
    (b0 b : B) (hb : b≠b0) (a : A) :
    ∃x' : A×B→Bool, (∀p,p≠(a,b)→x' p=true) ∧
      GridCost b0 x' (a,b)=1 ∧
      (∀p : A×B,p∈ColMenu b→ GridCost b0 (fun _=>true) p=2) ∧
      OldWinner ColMenu (GridCost b0 x') b (a,b) := by
  let x' : A×B→Bool := Function.update (fun _=>true) (a,b) false
  refine ⟨x',fun p hp=>Function.update_of_ne hp _ _,?_,?_,?_⟩
  · simp [GridCost,hb,x']
  · intro p hp
    have hpb : p.2=b := hp
    simp [GridCost,hpb,hb]
  · refine ⟨rfl,fun p hp=>?_⟩
    have hpb : p.2=b := hp
    simp [GridCost,hb,hpb,x']
    by_cases h:p=(a,b)
    · subst p; simp
    · simp [h]

theorem grid_hidden_pivot [DecidableEq A]
    (b0 b : B) (hb : b≠b0) (a : A) :
    Pivot (MenusEq (ColMenu (A:=A)) (V:=fun _ : B=>ℝ)
      (D:=fun _ : A×B=>Bool)
      (fun _ p x=>GridCost b0 (fun _=>x) p)) (fun _=>true) (a,b) := by
  obtain ⟨x',ho,h1,h2,hw⟩ := high_grid_cell_distinguishes b0 b hb a
  refine ⟨x',fun p hp=>(ho p hp).symm,?_⟩
  intro he
  have hwin : Winner (ColMenu (A:=A)) (V:=fun _ : B=>ℝ)
      (D:=fun _ : A×B=>Bool) (fun _ p x=>GridCost b0 (fun _=>x) p) x' b (a,b) := by
    exact hw
  have hEq := (he b).2 (a,b) (((he b).1 (a,b)).mpr hwin)
  change GridCost b0 (fun _=>true) (a,b)=GridCost b0 x' (a,b) at hEq
  rw [h1,h2 _ rfl] at hEq
  norm_num at hEq

end Recut

section Approx
variable {I : Type*}
def LeastValue (c : I→ℝ) (m : ℝ) := (∃i,c i=m)∧∀i,m≤c i

theorem value_range_exact_bounds (l u c : I→ℝ) (L U v : ℝ)
    (hl : LeastValue l L) (hu : LeastValue u U) (hv : LeastValue c v)
    (hb : ∀i,l i≤c i∧c i≤u i) :
    L≤v∧v≤U := by
  obtain ⟨i,hi⟩:=hv.1
  obtain ⟨j,hj⟩:=hu.1
  exact ⟨by rw [←hi]; exact (hl.2 i).trans (hb i).1,
    by rw [←hj]; exact (hv.2 j).trans (hb j).2⟩

theorem midpoint_error_bound (L U v : ℝ) (hl : L≤v) (hu : v≤U) :
    |v-(L+U)/2|≤(U-L)/2 := by
  apply abs_le.mpr
  constructor <;> linarith

theorem midpoint_error_lower (L U z eps : ℝ)
    (hL : |L-z|≤eps) (hU : |U-z|≤eps) :
    (U-L)/2≤eps := by
  have hl: -eps≤L-z := (abs_le.mp hL).1
  have hu: U-z≤eps := (abs_le.mp hU).2
  linarith

theorem robust_selected_regret_iff [DecidableEq I]
    (l u : I→ℝ) (hl : ∀i,l i≤u i) (i : I) (eps : ℝ) (he : 0≤eps) :
    (∀c : I→ℝ,(∀j,l j≤c j∧c j≤u j)→∀j,c i-c j≤eps)↔
    ∀j,j≠i→u i-l j≤eps := by
  constructor
  · intro h j hj
    let c : I→ℝ := Function.update l i (u i)
    have hb : ∀k,l k≤c k∧c k≤u k := by
      intro k
      by_cases hk:k=i
      · subst k
        simp [c,hl i]
      · simp [c,hk,hl k]
    have h' := h c hb j
    simpa [c,hj] using h'
  · intro h c hc j
    by_cases hj:j=i
    · subst j
      simpa using he
    · linarith [(h j hj),(hc i).2,(hc j).1]

end Approx
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section Partition
variable {I : Type*}
def BinaryFeasible (R : I→I→Prop) (x : I→Bool) :=
  ∀i j,R i j→x i=x j
def ProductExact (P Q : I→I→Prop) :=
  ∀z : I→Bool,(∀i,∃x : I→Bool,BinaryFeasible P x∧∀j,Q i j→x j=z j)→
    BinaryFeasible P z

theorem binary_partition_factor_iff (P Q : I→I→Prop) (hQ : Equivalence Q) :
    ProductExact P Q ↔ ∀i j,P i j→Q i j := by
  classical
  constructor
  · intro h i j hp
    by_contra hn
    let z : I→Bool := fun k=>if Q i k then true else false
    have hlocal : ∀a,∃x : I→Bool,BinaryFeasible P x∧∀b,Q a b→x b=z b := by
      intro a
      refine ⟨fun _=>z a,fun _ _ _=>rfl,fun b hab=>?_⟩
      have he : Q i a↔Q i b :=
        ⟨fun h'=>hQ.trans h' hab,fun h'=>hQ.trans h' (hQ.symm hab)⟩
      by_cases ha : Q i a
      · simp [z,ha,he.mp ha]
      · have hb : ¬Q i b := fun h'=>ha (he.mpr h')
        simp [z,ha,hb]
    have he := h z hlocal i j hp
    simp [z,hQ.refl i,hn] at he
  · intro h z hz i j hp
    obtain ⟨x,hx,he⟩:=hz i
    rw [←he i (hQ.refl i),←he j (h i j hp)]
    exact hx i j hp

def TranscriptClosure (L N : I→I→Prop) := Relation.EqvGen (fun i j=>L i j∨N i j)

theorem transcript_closure_equiv (L N : I→I→Prop) :
    Equivalence (TranscriptClosure L N) :=
  ⟨Relation.EqvGen.refl,fun h=>Relation.EqvGen.symm _ _ h,
    fun h h'=>Relation.EqvGen.trans _ _ _ h h'⟩

theorem transcript_closure_upper (L N U : I→I→Prop) (hU : Equivalence U)
    (hL : ∀i j,L i j→U i j) (hN : ∀i j,N i j→U i j) :
    ∀i j,TranscriptClosure L N i j→U i j := by
  intro i j h
  induction h with
  | rel a b h =>
      exact h.elim (hL a b) (hN a b)
  | refl a => exact hU.refl a
  | symm _ _ _ h => exact hU.symm h
  | trans _ _ _ _ _ h h' => exact hU.trans h h'

theorem negative_transcript_realized (L N U : I→I→Prop)
    (hU : Equivalence U)
    (hL : ∀i j,L i j→U i j) (hN : ∀i j,N i j→U i j) :
    ProductExact (TranscriptClosure L N) U ∧
    (∀i j,L i j→TranscriptClosure L N i j) ∧
    (∀i j,N i j→TranscriptClosure L N i j) :=
  ⟨(binary_partition_factor_iff _ _ hU).mpr (transcript_closure_upper L N U hU hL hN),
    fun i j h=>Relation.EqvGen.rel i j (Or.inl h),
    fun i j h=>Relation.EqvGen.rel i j (Or.inr h)⟩

theorem transcript_lower_alternative (L N U : I→I→Prop) (hU : Equivalence U)
    (hL : ∀i j,L i j→U i j) (hN : ∀i j,N i j→U i j)
    (hd : ∃i j,U i j∧¬TranscriptClosure L N i j) :
    ProductExact (TranscriptClosure L N) U ∧
    ¬ProductExact U (TranscriptClosure L N) := by
  refine ⟨(negative_transcript_realized L N U hU hL hN).1,?_⟩
  intro h
  obtain ⟨i,j,hu,hn⟩:=hd
  exact hn ((binary_partition_factor_iff U _ (transcript_closure_equiv L N)).mp h i j hu)

end Partition

section ProofGrade
variable {I : Type*}
def DirectProofAvailable (pre : Bool) (b : I→Bool) (i : I) (d : Option Bool) :=
  (pre=true∧ d=none)∨d=some (b i)

theorem all_old_selected_proofs (b : I→Bool) (i : I) :
    DirectProofAvailable true b i none := Or.inl ⟨rfl,rfl⟩

theorem after_delete_conclusion_unchanged (b : I→Bool) (i : I) :
    ∃d,DirectProofAvailable false b i d := ⟨some (b i),Or.inr rfl⟩

theorem actual_after_proof_unique (b : I→Bool) (i : I) (d : Option Bool) :
    DirectProofAvailable false b i d ↔ d=some (b i) := by
  simp [DirectProofAvailable]

theorem full_after_proofs_identify (b c : I→Bool) :
    (∀i d,DirectProofAvailable false b i d↔DirectProofAvailable false c i d)↔ b=c := by
  constructor
  · intro h
    funext i
    have hm := (h i (some (b i))).mp (Or.inr rfl)
    exact Option.some.inj ((actual_after_proof_unique c i _).mp hm)
  · rintro rfl; simp

theorem all_proof_bits_pivotal [DecidableEq I] (b : I→Bool) (i : I) :
    Pivot (D:=fun _ : I=>Bool) (fun x y=>∀j d,
      DirectProofAvailable false x j d↔DirectProofAvailable false y j d) b i := by
  refine ⟨Function.update b i (!(b i)),fun j hj=> (Function.update_of_ne hj _ _).symm,?_⟩
  intro h
  have heq := (full_after_proofs_identify b _).mp h
  have he := congrFun heq i
  rw [Function.update_self] at he
  cases hb:b i <;> simp [hb] at he

end ProofGrade
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section JointRank
variable {K X T : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem simultaneous_linear_demands (R : Submodule K (Module.Dual K X))
    (N : T→Submodule K (Module.Dual K X)) :
    (∀t,LinearControls R (N t))↔LinearControls R (⨆t,N t) := by
  simp only [linear_read_exact, iSup_le_iff]

theorem sequence_evidence_lower (M : Submodule K (Module.Dual K X))
    (N : T→Submodule K (Module.Dual K X)) (A : Finset (Module.Dual K X))
    (h : ∀t,LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) (N t)) :
    Module.finrank K ↥(M⊔⨆t,N t)-Module.finrank K ↥M≤A.card :=
  linear_probe_rank_lower M _ A ((simultaneous_linear_demands _ N).mp h)

theorem sequence_evidence_exact (M : Submodule K (Module.Dual K X))
    (N : T→Submodule K (Module.Dual K X)) :
    ∃A : Finset (Module.Dual K X),
      (∀t,LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) (N t)) ∧
        A.card=Module.finrank K ↥(M⊔⨆t,N t)-Module.finrank K ↥M := by
  obtain ⟨A,h,hc⟩:=rank_basis_cover M (⨆t,N t)
  exact ⟨A,(simultaneous_linear_demands _ N).mpr h,hc⟩

theorem retention_two_demands (M N R : Submodule K (Module.Dual K X))
    (A : Finset (Module.Dual K X))
    (hN : LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) N)
    (hR : LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) R) :
    Module.finrank K ↥(M⊔N⊔R)-Module.finrank K ↥M≤A.card := by
  have h' : LinearControls (M⊔Submodule.span K (↑A:Set (Module.Dual K X))) (N⊔R) := by
    apply linear_read_sufficient
    exact sup_le (linear_read_necessary _ _ hN) (linear_read_necessary _ _ hR)
  rw [sup_assoc]
  exact linear_probe_rank_lower M (N⊔R) A h'

end JointRank

section HilbertRadius
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem symmetric_hidden_error_lower (T : E→L[ℝ] F) (x h : E) (v : F) (eps : ℝ)
    (ha : ‖T (x+h)-v‖≤eps) (hb : ‖T (x-h)-v‖≤eps) : ‖T h‖≤eps := by
  have hd : (T (x+h)-v)-(T (x-h)-v)= (2:ℝ)•T h := by
    rw [map_add,map_sub,two_smul]
    abel
  have hn := norm_sub_le (T (x+h)-v) (T (x-h)-v)
  rw [hd,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hn
  linarith

theorem actual_residual_projection_bound (T : E→L[ℝ] F)
    (K : Submodule ℝ E) (h : E) (z : K) (r : ℝ)
    (hz : ‖z‖≤r) :
    ‖T h-T (h-(z:E))‖≤‖T.comp K.subtypeL‖*r := by
  rw [map_sub,sub_sub_cancel]
  exact (ContinuousLinearMap.le_opNorm (T.comp K.subtypeL) z).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

theorem norm_radius_necessity (T : E→L[ℝ] F)
    (K : Submodule ℝ E) (r eps : ℝ) (hr : 0<r)
    (x : E) (v : F)
    (h : ∀u : K,‖u‖≤r→
      ‖T (x+(u:E))-v‖≤eps∧‖T (x-(u:E))-v‖≤eps) :
    ‖T.comp K.subtypeL‖≤eps/r := by
  have hnon : 0≤eps := (norm_nonneg _).trans (h 0 (by simpa using hr.le)).1
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hnon hr.le)
  intro u
  by_cases hu:u=0
  · subst u
    simp
  · have hpos : 0<‖u‖ := norm_pos_iff.mpr hu
    let w : K := (r/‖u‖)•u
    have hw : ‖w‖≤r := by
      change ‖(r/‖u‖) • u‖≤r
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.le hpos.le),
        div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hl := symmetric_hidden_error_lower T x (w:E) v eps (h w hw).1 (h w hw).2
    change ‖(T.comp K.subtypeL) w‖≤eps at hl
    rw [show w=(r/‖u‖)•u from rfl,map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr.le hpos.le)] at hl
    rw [div_mul_eq_mul_div] at hl
    have h1 := (div_le_iff₀ hpos).mp hl
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    linarith

end HilbertRadius
end IncrementalObstruction


namespace IncrementalObstruction
open Set
section IntervalRelevance
variable {I Q : Type*}
abbrev ClosedCost (l u : I→ℝ) (i : I) := {c : ℝ // l i≤c∧c≤u i}
def ShiftedScore (l u : I→ℝ) (δ : Q→I→ℝ) (q : Q) (i : I)
    (z : ClosedCost l u i) : ℝ := z.val+δ q i

theorem interval_upper_directed (l u : I→ℝ) (hlu : ∀i,l i≤u i)
    (δ : Q→I→ℝ) :
    JointUpper (V:=fun _ : Q=>ℝ) (ShiftedScore l u δ) := by
  intro F
  refine ⟨fun i=>⟨u i,hlu i,le_rfl⟩,fun z _ q i=>?_⟩
  change (z i).val+δ q i≤u i+δ q i
  linarith [(z i).property.2]

theorem interval_relevant_iff (l u : I→ℝ) (hlu : ∀i,l i≤u i)
    (M : Q→Set I) (δ : Q→I→ℝ) (i : I) :
    i∈Relevant (MenusEq (V:=fun _ : Q=>ℝ) M (ShiftedScore l u δ)) ↔
      l i<u i ∧ ∃q,i∈M q∧∀j∈M q,j≠i→l i+δ q i≤u j+δ q j := by
  classical
  rw [exact_relevant_score_test]
  constructor
  · rintro ⟨q,z,w,_,hw,hstrict⟩
    refine ⟨lt_of_le_of_lt (z i).property.1 ?_,q,hw.1,fun j hj hji=>?_⟩
    · have hh : (z i).val<(w i).val := by
        unfold ShiftedScore at hstrict
        linarith
      exact hh.trans_le (w i).property.2
    · have hh := hw.2 j hj
      unfold ShiftedScore at hh
      linarith [(z i).property.1,(z j).property.2]
  · rintro ⟨hh,q,hi,hb⟩
    let w : ∀i,ClosedCost l u i := fun j=>⟨u j,hlu j,le_rfl⟩
    let z := Function.update w i ⟨l i,le_rfl,hlu i⟩
    have hz : z i=⟨l i,le_rfl,hlu i⟩ := Function.update_self _ _ _
    have hoth : ∀j,j≠i→z j=w j := fun j hj=>Function.update_of_ne hj _ _
    refine ⟨q,z,w,hoth,⟨hi,fun j hj=>?_⟩,?_⟩
    · by_cases hji:j=i
      · subst j; exact le_rfl
      · rw [hz,hoth j hji]
        exact hb j hj hji
    · rw [hz]
      change l i+δ q i<u i+δ q i
      linarith

end IntervalRelevance
end IncrementalObstruction
