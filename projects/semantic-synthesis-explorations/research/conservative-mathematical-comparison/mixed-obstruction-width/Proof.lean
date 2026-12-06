import Mathlib

namespace MixedJunction
open Set Classical
open scoped BigOperators
noncomputable section

section Diamond
variable {k X:Type*} [Field k] [AddCommGroup X] [Module k X]

def bottomD (A B C:Submodule k X) : Submodule k X :=
  (A⊓B)⊔(B⊓C)⊔(C⊓A)
def topT (A B C:Submodule k X) : Submodule k X :=
  (A⊔B)⊓(B⊔C)⊓(C⊔A)
def chunkA (A B C:Submodule k X) : Submodule k X :=
  (A⊔bottomD A B C)⊓topT A B C
def chunkB (A B C:Submodule k X) : Submodule k X :=
  (B⊔bottomD A B C)⊓topT A B C
def chunkC (A B C:Submodule k X) : Submodule k X :=
  (C⊔bottomD A B C)⊓topT A B C

theorem bottom_le_top (A B C:Submodule k X) : bottomD A B C≤topT A B C := by
  unfold bottomD topT
  refine le_inf (le_inf ?_ ?_) ?_
  · exact sup_le (sup_le (le_trans inf_le_left le_sup_left)
        (le_trans inf_le_left le_sup_right)) (le_trans inf_le_right le_sup_left)
  · exact sup_le (sup_le (le_trans inf_le_right le_sup_left)
        (le_trans inf_le_left le_sup_left)) (le_trans inf_le_left le_sup_right)
  · exact sup_le (sup_le (le_trans inf_le_left le_sup_right)
        (le_trans inf_le_right le_sup_left)) (le_trans inf_le_left le_sup_left)

theorem bottom_lt_top_of_failure (A B C:Submodule k X) (z:X)
    (hz:z∈C⊓(A⊔B)) (hb:z∉(C⊓A)⊔(C⊓B)) :
    bottomD A B C<topT A B C := by
  refine lt_of_le_of_ne (bottom_le_top A B C) ?_
  intro h
  have ht : z∈topT A B C :=
    ⟨⟨hz.2,Submodule.mem_sup_right hz.1⟩,Submodule.mem_sup_left hz.1⟩
  have hd:z∈bottomD A B C := h.symm ▸ ht
  rcases Submodule.mem_sup.mp hd with ⟨p,hp,w,hw,hpw⟩
  rcases Submodule.mem_sup.mp hp with ⟨u,hu,v,hv,huv⟩
  have huC : u∈C := by
    have he:u=z-v-w := by rw [←hpw,←huv]; abel
    rw [he]
    exact C.sub_mem (C.sub_mem hz.1 hv.2) hw.1
  apply hb
  refine Submodule.mem_sup.mpr ⟨u+w,?_,v,⟨hv.2,hv.1⟩,?_⟩
  · exact ⟨C.add_mem huC hw.1,A.add_mem hu.1 hw.2⟩
  · rw [←hpw,←huv]; abel

theorem A_sup_bottom (A B C:Submodule k X) :
    A⊔bottomD A B C=A⊔(B⊓C) := by
  unfold bottomD
  apply le_antisymm
  · exact sup_le le_sup_left (sup_le
      (sup_le (le_trans inf_le_left le_sup_left) le_sup_right)
      (le_trans inf_le_right le_sup_left))
  · exact sup_le le_sup_left
      (le_trans (le_trans le_sup_right le_sup_left) le_sup_right)

theorem B_sup_bottom (A B C:Submodule k X) :
    B⊔bottomD A B C=B⊔(C⊓A) := by
  unfold bottomD
  apply le_antisymm
  · exact sup_le le_sup_left (sup_le
      (sup_le (le_trans inf_le_right le_sup_left)
        (le_trans inf_le_left le_sup_left)) le_sup_right)
  · exact sup_le le_sup_left (le_trans le_sup_right le_sup_right)

theorem expanded_pair_inter (A B C:Submodule k X) :
    (A⊔(B⊓C))⊓(B⊔(C⊓A))=bottomD A B C := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a,ha,v,hv,hav⟩:=Submodule.mem_sup.mp hz.1
    obtain ⟨b,hb,w,hw,hbw⟩:=Submodule.mem_sup.mp hz.2
    have he:a-w=b-v := by
      calc
        a-w=(a+v)-v-w := by abel
        _=(b+w)-v-w := by rw [hav,hbw]
        _=b-v := by abel
    have huA:a-w∈A:=A.sub_mem ha hw.2
    have huB:a-w∈B:=he.symm ▸ B.sub_mem hb hv.1
    apply Submodule.mem_sup.mpr
    refine ⟨(a-w)+v,Submodule.mem_sup.mpr ⟨a-w,⟨huA,huB⟩,v,hv,rfl⟩,w,hw,?_⟩
    rw [←hav]; abel
  · unfold bottomD
    refine sup_le (sup_le ?_ ?_) ?_
    · exact le_inf (le_trans inf_le_left le_sup_left)
        (le_trans inf_le_right le_sup_left)
    · exact le_inf le_sup_right (le_trans inf_le_left le_sup_left)
    · exact le_inf (le_trans inf_le_right le_sup_left) le_sup_right

theorem expanded_pair_inter_bottom (A B C:Submodule k X) :
    (A⊔bottomD A B C)⊓(B⊔bottomD A B C)=bottomD A B C := by
  rw [A_sup_bottom,B_sup_bottom,expanded_pair_inter]

theorem bottom_le_chunkA (A B C:Submodule k X) :
    bottomD A B C≤chunkA A B C :=
  le_inf le_sup_right (bottom_le_top A B C)
theorem bottom_le_chunkB (A B C:Submodule k X) :
    bottomD A B C≤chunkB A B C :=
  le_inf le_sup_right (bottom_le_top A B C)
theorem bottom_le_chunkC (A B C:Submodule k X) :
    bottomD A B C≤chunkC A B C :=
  le_inf le_sup_right (bottom_le_top A B C)

theorem chunkAB_inf (A B C:Submodule k X) :
    chunkA A B C⊓chunkB A B C=bottomD A B C := by
  apply le_antisymm
  · calc
      chunkA A B C⊓chunkB A B C≤
          (A⊔bottomD A B C)⊓(B⊔bottomD A B C) :=
        inf_le_inf inf_le_left inf_le_left
      _=bottomD A B C := expanded_pair_inter_bottom A B C
  · exact le_inf (bottom_le_chunkA A B C) (bottom_le_chunkB A B C)

theorem chunkAB_sup (A B C:Submodule k X) :
    chunkA A B C⊔chunkB A B C=topT A B C := by
  apply le_antisymm (sup_le inf_le_right inf_le_right)
  intro z hz
  obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hz.1.1
  have hat:a∈topT A B C := by
    refine ⟨⟨Submodule.mem_sup_left ha,?_⟩,Submodule.mem_sup_right ha⟩
    have he:a=z-b := by rw [←hab]; abel
    rw [he]
    exact (B⊔C).sub_mem hz.1.2 (Submodule.mem_sup_left hb)
  have hbt:b∈topT A B C := by
    refine ⟨⟨Submodule.mem_sup_right hb,Submodule.mem_sup_left hb⟩,?_⟩
    have he:b=z-a := by rw [←hab]; abel
    rw [he]
    exact (C⊔A).sub_mem hz.2 (Submodule.mem_sup_right ha)
  exact Submodule.mem_sup.mpr
    ⟨a,⟨Submodule.mem_sup_left ha,hat⟩,b,⟨Submodule.mem_sup_left hb,hbt⟩,hab⟩

theorem bottom_rotate (A B C:Submodule k X) :
    bottomD B C A=bottomD A B C := by
  unfold bottomD
  ac_rfl

theorem top_rotate (A B C:Submodule k X) :
    topT B C A=topT A B C := by
  unfold topT
  ac_rfl

theorem all_chunk_intersections (A B C:Submodule k X) :
    chunkA A B C⊓chunkB A B C=bottomD A B C ∧
    chunkB A B C⊓chunkC A B C=bottomD A B C ∧
    chunkC A B C⊓chunkA A B C=bottomD A B C := by
  refine ⟨chunkAB_inf A B C,?_,?_⟩
  · have h:=chunkAB_inf B C A
    simpa only [chunkA,chunkB,chunkC,bottom_rotate B C A,bottom_rotate A B C,
                top_rotate B C A,top_rotate A B C] using h
  · have h:=chunkAB_inf C A B
    have hd:= (bottom_rotate B C A).trans (bottom_rotate A B C)
    have ht:= (top_rotate B C A).trans (top_rotate A B C)
    simpa only [chunkA,chunkB,chunkC,hd,ht] using h

theorem all_chunk_sums (A B C:Submodule k X) :
    chunkA A B C⊔chunkB A B C=topT A B C ∧
    chunkB A B C⊔chunkC A B C=topT A B C ∧
    chunkC A B C⊔chunkA A B C=topT A B C := by
  refine ⟨chunkAB_sup A B C,?_,?_⟩
  · have h:=chunkAB_sup B C A
    simpa only [chunkA,chunkB,chunkC,bottom_rotate A B C,top_rotate A B C] using h
  · have h:=chunkAB_sup C A B
    have hd:= (bottom_rotate B C A).trans (bottom_rotate A B C)
    have ht:= (top_rotate B C A).trans (top_rotate A B C)
    simpa only [chunkA,chunkB,chunkC,hd,ht] using h

-- At a diamond junction any nonzero projected relation uses all three grades.
theorem diamond_local_one_zero (D A B C:Submodule k X)
    (hDB:D≤B) (hDC:D≤C) (hBC:B⊓C=D)
    (a b c:X) (ha:a∈D) (hb:b∈B) (hc:c∈C) (hs:a+b+c=0) :
    b∈D∧c∈D := by
  have hbC:b∈C := by
    have he:b=-a-c := by
      calc b=(a+b+c)-a-c := by abel
        _=-a-c := by rw [hs]; abel
    rw [he]
    exact C.sub_mem (C.neg_mem (hDC ha)) hc
  have hbD : b∈D := hBC ▸ (show b∈B⊓C from ⟨hb,hbC⟩)
  refine ⟨hbD,?_⟩
  have he:c=-a-b := by
    calc c=(a+b+c)-a-b := by abel
      _=-a-b := by rw [hs]; abel
  rw [he]
  exact D.sub_mem (D.neg_mem ha) hbD

theorem diamond_relation_all_nonzero (D A B C:Submodule k X)
    (hDA:D≤A) (hDB:D≤B) (hDC:D≤C)
    (hAB:A⊓B=D) (hBC:B⊓C=D) (hCA:C⊓A=D)
    (a b c:X) (ha:a∈A) (hb:b∈B) (hc:c∈C) (hs:a+b+c=0)
    (hn:a∉D∨b∉D∨c∉D) :
    a∉D∧b∉D∧c∉D := by
  have hbca:b+c+a=0 := by
    calc
      b+c+a=a+b+c := by abel
      _=0:=hs
  have hcab:c+a+b=0 := by
    calc
      c+a+b=a+b+c := by abel
      _=0:=hs
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨hb',hc'⟩:=diamond_local_one_zero D A B C hDB hDC hBC a b c h hb hc hs
    exact hn.elim (fun h'=>h' h) (fun h'=>h'.elim (fun h''=>h'' hb') (fun h''=>h'' hc'))
  · intro h
    obtain ⟨hc',ha'⟩:=diamond_local_one_zero D B C A hDC hDA hCA b c a h hc ha hbca
    exact hn.elim (fun h'=>h' ha') (fun h'=>h'.elim (fun h''=>h'' h) (fun h''=>h'' hc'))
  · intro h
    obtain ⟨ha',hb'⟩:=diamond_local_one_zero D C A B hDA hDB hAB c a b h ha hb hcab
    exact hn.elim (fun h'=>h' ha') (fun h'=>h'.elim (fun h''=>h'' hb') (fun h''=>h'' h))

theorem diamond_relation_exists (D T A B C:Submodule k X)
    (hDA:D≤A) (hDB:D≤B) (hAB:A⊔B=T) (hCT:C≤T)
    (hCA:C⊓A=D) (hBC:B⊓C=D) (z:X) (hz:z∈C) (hn:z∉D) :
    ∃a b, a∈A∧b∈B∧a+b+z=0∧a∉D∧b∉D := by
  have h:z∈A⊔B:=hAB ▸?_
  · obtain ⟨x,hx,y,hy,hxy⟩:=Submodule.mem_sup.mp h
    refine ⟨-x,-y,A.neg_mem hx,B.neg_mem hy,?_,?_,?_⟩
    · rw [←hxy]; abel
    · intro hh
      have hxD:x∈D:=by simpa using D.neg_mem hh
      have hzB:z∈B:=hxy ▸ B.add_mem (hDB hxD) hy
      exact hn (hBC ▸ (show z∈B⊓C from ⟨hzB,hz⟩))
    · intro hh
      have hyD:y∈D:=by simpa using D.neg_mem hh
      have hzA:z∈A:=hxy ▸ A.add_mem hx (hDA hyD)
      exact hn (hCA ▸ (show z∈C⊓A from ⟨hz,hzA⟩))
  · exact hCT hz

end Diamond

section Boundary
variable {k P Q W:Type*} [Field k]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup W] [Module k W]

-- Actual result of linear factor/extend, not an existential boundary-lift premise.
theorem exact_dual_factor (d:P→ₗ[k]Q) (l:P→ₗ[k]k) :
    (∀x,d x=0→l x=0) ↔ ∃f:Q→ₗ[k]k,f.comp d=l := by
  constructor
  · intro h
    have hk:d.ker≤l.ker:=fun x hx=>h x hx
    let f0 : (P⧸d.ker)→ₗ[k]k := d.ker.liftQ l hk
    let f1 : d.range→ₗ[k]k := f0.comp d.quotKerEquivRange.symm.toLinearMap
    obtain ⟨f,hf⟩:=LinearMap.exists_extend f1
    refine ⟨f,?_⟩
    ext x
    have hfx:=DFunLike.congr_fun hf (d.rangeRestrict x)
    change f (d x)=l x
    rw [show f (d x)=f1 (d.rangeRestrict x) from hfx]
    have he:d.quotKerEquivRange.symm (d.rangeRestrict x)=Submodule.Quotient.mk x := by
      apply d.quotKerEquivRange.injective
      simp only [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      exact (d.quotKerEquivRange_apply_mk x).symm
    change d.ker.liftQ l hk (d.quotKerEquivRange.symm (d.rangeRestrict x))=l x
    rw [he,Submodule.liftQ_apply]
  · rintro ⟨f,hf⟩ x hx
    have h:=DFunLike.congr_fun hf x
    change f (d x)=l x at h
    rw [hx,map_zero] at h
    exact h.symm

theorem boundary_functional_lift (d:P→ₗ[k]Q) (B:P→ₗ[k]W) (l:W→ₗ[k]k) :
    (∀x,d x=0→l (B x)=0) ↔ ∃f:Q→ₗ[k]k,f.comp d=l.comp B :=
  exact_dual_factor d (l.comp B)

theorem dual_separation (D:P→ₗ[k]Q) (b:Q) :
    b∈D.range ↔ ∀l:Q→ₗ[k]k,(∀x,l (D x)=0)→l b=0 := by
  constructor
  · rintro ⟨x,rfl⟩ l h
    exact h x
  · intro h
    by_contra hb
    let N:=D.range
    have hq:N.mkQ b≠0 := by
      rw [Submodule.mkQ_apply,ne_eq,Submodule.Quotient.mk_eq_zero]
      exact hb
    let B:=Module.Basis.ofVectorSpace k (Q⧸N)
    have hn:B.repr (N.mkQ b)≠0 := B.repr.map_ne_zero_iff.mpr hq
    obtain ⟨i,hi⟩:=Finsupp.ne_iff.mp hn
    let l : Q→ₗ[k]k := (Finsupp.lapply i).comp (B.repr.toLinearMap.comp N.mkQ)
    have hz:∀x,l (D x)=0 := by
      intro x
      have h':N.mkQ (D x)=0 := by
        rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact ⟨x,rfl⟩
      simp [l,h']
    exact hi (by simpa [l] using h l hz)

theorem separator_subspace (U:Submodule k Q) (b:Q) (hb:b∉U) :
    ∃l:Q→ₗ[k]k,(∀x∈U,l x=0)∧l b≠0 := by
  have h:b∉U.subtype.range:=by simpa using hb
  rw [dual_separation] at h
  push_neg at h
  obtain ⟨l,hl,hn⟩:=h
  exact ⟨l,fun x hx=>hl ⟨x,hx⟩,hn⟩

theorem label_extension_actual (Z:Submodule k Q) (f:Z→ₗ[k]k) :
    ∃l:Q→ₗ[k]k,∀z:Z,l z.1=f z := by
  obtain ⟨l,hl⟩:=LinearMap.exists_extend f
  exact ⟨l,fun z=>DFunLike.congr_fun hl z⟩

theorem boundary_quotient_surjective (P0:Submodule k P) (Q0:Submodule k Q)
    (f:P→ₗ[k]Q) (hf:Function.Surjective f) (h:P0≤Q0.comap f) :
    ∃g:(P⧸P0)→ₗ[k](Q⧸Q0),Function.Surjective g∧
      ∀x,g (P0.mkQ x)=Q0.mkQ (f x) := by
  have hk:P0≤(Q0.mkQ.comp f).ker:=by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero Q0).mpr (h hx)
  let g:=P0.liftQ (Q0.mkQ.comp f) hk
  refine ⟨g,?_,?_⟩
  · intro q
    obtain ⟨y,rfl⟩:=Q0.mkQ_surjective q
    obtain ⟨x,rfl⟩:=hf y
    exact ⟨P0.mkQ x,by simp [g]⟩
  · intro x; simp [g]

end Boundary

section Component
variable {V E C X:Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [AddCommGroup X]
def div (tail head:E→V) (l:E→X) (v:V) : X :=
  ∑e, ((if head e=v then l e else 0)-(if tail e=v then l e else 0))

theorem subset_div_sum (tail head:E→V) (l:E→X) (A:Finset V) :
    ∑v∈A,div tail head l v =
      ∑e,((if head e∈A then l e else 0)-(if tail e∈A then l e else 0)) := by
  unfold div
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq]

theorem total_div_zero (tail head:E→V) (l:E→X) :
    ∑v,div tail head l v=0 := by
  rw [subset_div_sum]
  simp

theorem component_sum_zero (tail head:E→V) (l:E→X) (A:Finset V)
    (h:∀e,head e∈A↔tail e∈A) :
    ∑v∈A,div tail head l v=0 := by
  rw [subset_div_sum]
  apply Finset.sum_eq_zero
  intro e he
  by_cases hh:head e∈A
  · simp [hh,(h e).mp hh]
  · have ht:tail e∉A:=fun ht=>hh ((h e).mpr ht)
    simp [hh,ht]

theorem boundary_opposite (tail head:E→V) (l:E→X) (s t:V) (hst:s≠t)
    (h:∀v,v≠s→v≠t→div tail head l v=0) :
    div tail head l s= -div tail head l t := by
  have he:∑v,div tail head l v=div tail head l s+div tail head l t := by
    rw [←Finset.sum_subset (show ({s,t}:Finset V)⊆Finset.univ from Finset.subset_univ _)]
    · simp [hst,hst.symm]
    · intro v hv hn
      have hh : v≠s∧v≠t := by simpa using hn
      exact h v hh.1 hh.2
  have hz:=total_div_zero tail head l
  rw [he] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem separated_component_boundary_zero (tail head:E→V) (l:E→X)
    (A:Finset V) (s t:V) (hs:s∈A) (ht:t∉A)
    (hc:∀e,head e∈A↔tail e∈A)
    (h:∀v,v≠s→v≠t→div tail head l v=0) :
    div tail head l s=0 := by
  have hz:=component_sum_zero tail head l A hc
  have he:∑v∈A,div tail head l v=div tail head l s := by
    apply Finset.sum_eq_single_of_mem s hs
    intro v hv hne
    exact h v hne (fun he'=>ht (he' ▸ hv))
  rw [he] at hz; exact hz

variable [Fintype C] [DecidableEq C]
def colorDiv (tail head:E→V) (c:E→C) (l:E→X) (v:V) (i:C) : X :=
  div tail head (fun e=>if c e=i then l e else 0) v

theorem color_div_sum (tail head:E→V) (c:E→C) (l:E→X) (v:V) :
    (∑i,colorDiv tail head c l v i)=div tail head l v := by
  unfold colorDiv div
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hh:head e=v <;> by_cases ht:tail e=v
  · simp [hh,ht]
  · simp [hh,ht,Finset.sum_ite_eq]
  · simp [hh,ht,Finset.sum_sub_distrib,Finset.sum_ite_eq]
  · simp [hh,ht]

-- A finite family of grade components with independently supplied
-- zero-sum flow lifts assembles exactly when its local relations balance.
theorem assemble_component_relation (tail head:E→V) (c:E→C)
    (t:V→C→X) (h:∀v,(∑i,t v i)=0)
    (l:E→X) (hl:∀v i,colorDiv tail head c l v i=t v i) :
    ∀v,div tail head l v=0 := by
  intro v
  rw [←color_div_sum tail head c l v]
  simp_rw [hl]
  exact h v

end Component

section LocalTransport
variable {k X I C:Type*} [Field k] [AddCommGroup X] [Module k X]
  [Fintype I] [Fintype C] [DecidableEq I]

-- The exact local argument: if no internal mixed relation is present,
-- each original color with nonzero boundary must fit in the effective grade.
-- A color not contained in the common intersection can then occur at
-- at most one adjacent gadget, hence has zero boundary at that vertex.
theorem local_no_mixing_forces_common
    (A:I→Submodule k X) (S:C→Submodule k X) (D:Submodule k X)
    (b:I→C→X) (hpair:∀i j,i≠j→A i⊓A j≤D)
    (hb:∀i c,b i c∈S c)
    (hcontain:∀i c,b i c≠0→S c≤A i)
    (hbal:∀c,(∑i,b i c)=0) :
    ∀i,(∑c,b i c)∈D := by
  intro i
  apply D.sum_mem
  intro c hc
  by_cases hs:S c≤D
  · exact hs (hb i c)
  · have hz:b i c=0 := by
      by_contra hn
      have hone:S c≤A i:=hcontain i c hn
      have hzero:∀j,j≠i→b j c=0 := by
        intro j hj
        by_contra hnj
        exact hs (le_trans (le_inf hone (hcontain j c hnj)) (hpair i j (Ne.symm hj)))
      have he:∑j,b j c=b i c := by
        apply Finset.sum_eq_single i
        · intro j hj hji; exact hzero j hji
        · simp
      exact hn (he ▸ hbal c)
    rw [hz]; exact D.zero_mem

theorem some_mixed_needed (A:I→Submodule k X) (S:C→Submodule k X)
    (D:Submodule k X) (b:I→C→X)
    (hpair:∀i j,i≠j→A i⊓A j≤D) (hb:∀i c,b i c∈S c)
    (hbad:∃i,(∑c,b i c)∉D) :
    (∃c,(∑i,b i c)≠0)∨∃i c,b i c≠0∧¬S c≤A i := by
  by_contra h
  push_neg at h
  obtain ⟨i,hi⟩:=hbad
  exact hi (local_no_mixing_forces_common A S D b hpair hb h.2 h.1 i)

end LocalTransport

section Support
variable {k V X Y:Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [Fintype V] [DecidableEq V]

def JSupport (t:V→X) : Finset V := Finset.univ.filter (fun v=>t v≠0)
theorem mem_junction_support (t:V→X) (v:V) :
    v∈JSupport t ↔ t v≠0 := by simp [JSupport]

theorem junction_support_zero : JSupport (0:V→X)=∅ := by
  ext v; simp [mem_junction_support]

theorem support_cancel_scalar (u v:V→k) (i:V)
    (hv:v i≠0) (hle:JSupport v⊆JSupport u) :
    JSupport (u-(u i/v i)•v) ⊂ JSupport u := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    rw [mem_junction_support] at hj ⊢
    intro h0
    have h1:v j=0 := by
      by_contra hn
      exact ((mem_junction_support u j).mp (hle ((mem_junction_support v j).mpr hn))) h0
    exact hj (by simp [h0,h1])
  · intro he
    have hi:i∈JSupport u:=hle ((mem_junction_support v i).mpr hv)
    have hh:i∈JSupport (u-(u i/v i)•v):=he.symm ▸ hi
    exact (mem_junction_support _ i).mp hh (by simp [div_mul_cancel₀ _ hv])

def SmallSet (K:Submodule k (V→X)) (s:Nat) : Set (V→X) :=
  {t|t∈K∧(JSupport t).card≤s}
def SmallSpan (K U:Submodule k (V→X)) (s:Nat) : Submodule k (V→X) :=
  U⊔Submodule.span k (SmallSet K s)

theorem small_span_le (K U:Submodule k (V→X)) (h:U≤K) (s:Nat) :
    SmallSpan K U s≤K :=
  sup_le h (Submodule.span_le.mpr (fun _ ht=>ht.1))

theorem small_span_mono (K U:Submodule k (V→X)) {s t:Nat} (h:s≤t) :
    SmallSpan K U s≤SmallSpan K U t := by
  apply sup_le_sup le_rfl
  apply Submodule.span_mono
  exact fun _ hx=>⟨hx.1,le_trans hx.2 h⟩

theorem kernel_contains_small_span_iff (K U:Submodule k (V→X))
    (f:(V→X)→ₗ[k]Y) (s:Nat) :
    SmallSpan K U s≤f.ker ↔ U≤f.ker∧
      ∀t∈K,(JSupport t).card≤s→f t=0 := by
  constructor
  · intro h
    refine ⟨le_trans le_sup_left h,?_⟩
    intro t ht hs
    exact h ((le_sup_right:Submodule.span k (SmallSet K s)≤SmallSpan K U s)
        (Submodule.subset_span (show t∈SmallSet K s from ⟨ht,hs⟩)))
  · rintro ⟨hU,h⟩
    apply sup_le hU
    apply Submodule.span_le.mpr
    exact fun t ht=>h t ht.1 ht.2

theorem all_small_tests_pass (K U:Submodule k (V→X)) (f:(V→X)→ₗ[k]Y)
    (s:Nat) (h:SmallSpan K U s=K) (hU:U≤f.ker)
    (hs:∀t∈K,(JSupport t).card≤s→f t=0) :
    ∀t∈K,f t=0 := by
  have hh:SmallSpan K U s≤f.ker :=
    (kernel_contains_small_span_iff K U f s).mpr ⟨hU,hs⟩
  rw [h] at hh
  exact fun t ht=>hh ht

theorem projection_forces_large_width (K U:Submodule k (V→X))
    (f:(V→X)→ₗ[k]Y) (s:Nat) (hU:U≤f.ker)
    (hs:∀t∈K,(JSupport t).card≤s→f t=0)
    (hbad:∃t∈K,f t≠0) :
    SmallSpan K U s≠K := by
  intro h
  obtain ⟨t,ht,hn⟩:=hbad
  exact hn (all_small_tests_pass K U f s h hU hs t ht)

theorem actual_label_for_proper_span (K U:Submodule k (V→X))
    (hU:U≤K) (s:Nat) (h:SmallSpan K U s≠K) :
    ∃f:(V→X)→ₗ[k]k,
       (∀u∈U,f u=0) ∧ (∀t∈K,(JSupport t).card≤s→f t=0) ∧
       ∃t∈K,f t≠0 := by
  have hl:SmallSpan K U s≤K:=small_span_le K U hU s
  have hn:¬K≤SmallSpan K U s:=fun hr=>h (le_antisymm hl hr)
  change ¬∀t∈K,t∈SmallSpan K U s at hn
  push_neg at hn
  obtain ⟨t,ht,hn⟩:=hn
  obtain ⟨f,hf,hbad⟩:=separator_subspace (SmallSpan K U s) t hn
  refine ⟨f,?_,?_,t,ht,hbad⟩
  · intro u hu
    exact hf u (Submodule.mem_sup_left hu)
  · intro x hx hs
    exact hf x (Submodule.mem_sup_right (Submodule.subset_span
                                     (show x∈SmallSet K s from ⟨hx,hs⟩)))

theorem weighted_component_support {J:Type*} (p:V→J) (σ:V→k) (z:J→k)
    (hσ:∀v,σ v≠0) :
    JSupport (fun v=>σ v*z (p v))=
                Finset.univ.filter (fun v=>z (p v)≠0) := by
  ext v
  simp [JSupport,mul_eq_zero,hσ v]

theorem duplicate_section_decomp {P Q O:Type*}
    [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    [AddCommGroup O] [Module k O]
    (q:P→ₗ[k]Q) (s:Q→ₗ[k]P) (B:Q→ₗ[k]O)
    (hs:∀x,q (s x)=x) (x:P) (hx:B (q x)=0) :
    x-s (q x)∈q.ker ∧ s (q x)∈(B.comp q).ker ∧
                          x=(x-s (q x))+s (q x) := by
  refine ⟨?_,?_,by abel⟩
  · change q (x-s (q x))=0
    rw [map_sub,hs,sub_self]
  · change B (q (s (q x)))=0
    rw [hs,hx]

end Support

section Counts
variable {V W:Type*} [DecidableEq V] [DecidableEq W]

theorem cover_count (S:Finset V) (T:Finset W) (cover:V→Finset W)
    (hc:∀x∈T,∃y∈S,x∈cover y)
    (hs:∀y∈S,(cover y).card≤2) :
    T.card≤2*S.card := by
  classical
  have hle:T⊆S.biUnion cover := by
    intro x hx
    obtain ⟨y,hy,hxy⟩:=hc x hx
    exact Finset.mem_biUnion.mpr ⟨y,hy,hxy⟩
  calc T.card≤(S.biUnion cover).card:=Finset.card_le_card hle
    _≤∑y∈S,(cover y).card:=Finset.card_biUnion_le
    _≤∑y∈S,2:=Finset.sum_le_sum hs
    _=2*S.card:=by simp [Nat.mul_comm]

inductive Reach {V:Type*} (R:V→V→Prop) (v:V) : V→Prop
  | root:Reach R v v
  | step {x y}:Reach R v x→R x y→Reach R v y

theorem connected_propagation {V:Type*} (R:V→V→Prop) (P:V→Prop) (r:V)
    (hroot:P r) (hstep:∀x y,R x y→P x→P y) (v:V)
    (h:Reach R r v) : P v := by
  induction h with
  | root=>exact hroot
  | step h hx ih=>exact hstep _ _ hx ih

theorem connected_sign_law {V k:Type*} [Field k]
    (R:V→V→Prop) (x:V→k) (r:V)
    (hx:∀u v,R u v→x v= -x u)
    (σ:V→k) (hr:σ r=1) (hσ:∀u v,R u v→σ v= -σ u)
    (v:V) (h:Reach R r v) :
    x v=σ v*x r := by
  apply connected_propagation R (fun v=>x v=σ v*x r) r
  · simp [hr]
  · intro u w hR h'
    rw [hx u w hR,hσ u w hR,h']
    ring
  · exact h

end Counts

end
end MixedJunction
