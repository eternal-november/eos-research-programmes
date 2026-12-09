import Mathlib
open Set
namespace NativeGlueObstruction
section Marks
variable {I U : Type*} {A : I→Type*}
def MarkSafe (e : ∀i,A i→U) (M : ∀i j,A i→A j→Prop) (r : U→U→Prop) :=
  ∀i j x y,r (e i x) (e j y)↔M i j x y

theorem actual_mark_quotient_exact (e : ∀i,A i→U) (M : ∀i j,A i→A j→Prop)
    (r : Setoid U) :
    MarkSafe e M r.r ↔
      ∀i j x y,(Quotient.mk r (e i x)=Quotient.mk r (e j y))↔M i j x y := by
  constructor
  · intro h i j x y
    exact ⟨fun he=>(h i j x y).mp (Quotient.exact he),
      fun hm=>Quotient.sound ((h i j x y).mpr hm)⟩
  · intro h i j x y
    exact ⟨fun hr=>(h i j x y).mp (Quotient.sound hr),
      fun hm=>Quotient.exact ((h i j x y).mpr hm)⟩

theorem quotient_cannot_repair_overlap (e : ∀i,A i→U) (M : ∀i j,A i→A j→Prop)
    (hforced : ∀i j x y,M i j x y→e i x=e j y)
    (r : Setoid U) (h : MarkSafe e M r.r) :
    MarkSafe e M Eq := by
  intro i j x y
  exact ⟨fun he=>(h i j x y).mp (he▸r.refl _),hforced i j x y⟩

theorem between_mark_safe (e : ∀i,A i→U) (M : ∀i j,A i→A j→Prop)
    (r s : U→U→Prop) (h : MarkSafe e M r)
    (hrs : ∀x y,s x y→ r x y)
    (hm : ∀i j x y,M i j x y→s (e i x) (e j y)) :
    MarkSafe e M s := fun i j x y=>⟨fun hs=>(h i j x y).mp (hrs _ _ hs),hm i j x y⟩

theorem quotient_readout_exact (r : Setoid U) {V : Type*} (f : U→V) :
    (∃g : Quotient r→V,∀u,g (Quotient.mk r u)=f u)↔
    ∀u v,r.r u v→f u=f v := by
  constructor
  · rintro ⟨g,hg⟩ u v hr
    rw [←hg u,←hg v,Quotient.sound hr]
  · intro h
    exact ⟨Quotient.lift f h,fun _=>rfl⟩

theorem actual_quotient_relation_exact (r s : Setoid U) :
    (∀x y,Quotient.mk r x=Quotient.mk r y↔Quotient.mk s x=Quotient.mk s y)↔
        ∀x y,r.r x y↔s.r x y := by
  constructor
  · intro h x y
    exact ⟨fun hr=>Quotient.exact ((h x y).mp (Quotient.sound hr)),
      fun hs=>Quotient.exact ((h x y).mpr (Quotient.sound hs))⟩
  · intro h x y
    exact ⟨fun hr=>Quotient.sound ((h x y).mp (Quotient.exact hr)),
      fun hs=>Quotient.sound ((h x y).mpr (Quotient.exact hs))⟩

end Marks
end NativeGlueObstruction


namespace NativeGlueObstruction
open Set
section KernelOrder
variable {K C R : Type*} [CompleteLattice K]
def SafeDown (S : Set K) := ∀a b,a≤b→b∈S→a∈S
def Optimizers (c : C→K) (r : R→K) (ok : C→R→Prop) (k : K) : Set C :=
  {a | c a≤k ∧ ∀b,r b≤k→ ok a b}
def PossibleOpt (S : Set K) (c : C→K) (r : R→K) (ok : C→R→Prop) : Set C :=
  {a | ∃k∈S,a∈Optimizers c r ok k}
def NecessaryOpt (S : Set K) (c : C→K) (r : R→K) (ok : C→R→Prop) : Set C :=
  {a | ∀k∈S,a∈Optimizers c r ok k}

theorem principle_possible (S : Set K) (hs : SafeDown S) (a : K) :
    (∃k∈S,a≤k)↔a∈S :=
  ⟨fun ⟨k,hk,ha⟩=>hs a k ha hk,fun ha=>⟨a,ha,le_rfl⟩⟩

theorem greatest_safe_classifier (S : Set K) :
    (∃g∈S,∀k∈S,k≤g)↔sSup S∈S := by
  constructor
  · rintro ⟨g,hg,hmax⟩
    have he : sSup S=g := le_antisymm (sSup_le hmax) (le_sSup hg)
    rwa [he]
  · intro hs
    exact ⟨sSup S,hs,fun k hk=>le_sSup hk⟩

theorem possible_optimizers_minimal (S : Set K) (hs : SafeDown S)
    (c : C→K) (r : R→K) (ok : C→R→Prop) (a : C) :
    a∈PossibleOpt S c r ok ↔ c a∈S ∧ ∀b,r b≤c a→ ok a b := by
  constructor
  · rintro ⟨k,hk,hc,hr⟩
    exact ⟨hs _ _ hc hk,fun b hb=>hr b (hb.trans hc)⟩
  · rintro ⟨hc,hr⟩
    exact ⟨c a,hc,le_rfl,hr⟩

theorem necessary_optimizers_all_rivals (S : Set K) (hs : SafeDown S)
    (hbot : (⊥:K)∈S) (c : C→K) (r : R→K) (ok : C→R→Prop) (a : C) :
    a∈NecessaryOpt S c r ok ↔ c a=⊥ ∧ ∀b,r b∈S→ ok a b := by
  constructor
  · intro h
    refine ⟨le_bot_iff.mp ((h ⊥ hbot).1),fun b hb=>?_⟩
    exact (h (r b) hb).2 b le_rfl
  · rintro ⟨hc,hr⟩ k hk
    refine ⟨by rw [hc]; exact bot_le,fun b hb=>hr b (hs _ _ hb hk)⟩

def JointReq (c : C→K) (W : Set C) : K := sSup (c '' W)

theorem joint_winners_classifier (S : Set K) (hs : SafeDown S)
    (c : C→K) (r : R→K) (ok : C→R→Prop) (W : Set C) :
    (∃k∈S,W⊆Optimizers c r ok k)↔
      JointReq c W∈S ∧ ∀a∈W,∀b,r b≤JointReq c W→ ok a b := by
  constructor
  · rintro ⟨k,hk,hW⟩
    have hjoin : JointReq c W≤k := by
      apply sSup_le
      rintro _ ⟨a,ha,rfl⟩
      exact (hW ha).1
    exact ⟨hs _ _ hjoin hk,fun a ha b hb=>(hW ha).2 b (hb.trans hjoin)⟩
  · rintro ⟨h,hr⟩
    refine ⟨JointReq c W,h,fun a ha=>⟨?_,hr a ha⟩⟩
    exact le_sSup ⟨a,ha,rfl⟩

def JoinedReq (c : C→K) (r : R→K) (W : Set C) (B : Set R) := JointReq c W ⊔ JointReq r B

def ExactOptCertificate (S : Set K) (c : C→K) (r : R→K) (ok : C→R→Prop) (W : Set C)
    (B : Set R) (X : Set C) :=
  let k := JoinedReq c r W B
  k∈S ∧ (∀a∈W,∀b,r b≤k→ ok a b) ∧
    (∀a∈X,¬c a≤k) ∧ (∀a∉W,a∈X∨∃b∈B,¬ok a b)

theorem exact_opt_certificate_sufficient (S : Set K) (c : C→K) (r : R→K)
    (ok : C→R→Prop) (W : Set C) (B : Set R) (X : Set C)
    (h : ExactOptCertificate S c r ok W B X) :
    ∃k∈S,Optimizers c r ok k=W := by
  let k := JoinedReq c r W B
  refine ⟨k,h.1,?_⟩
  ext a
  constructor
  · intro ha
    by_contra hn
    rcases h.2.2.2 a hn with hx|⟨b,hb,hbad⟩
    · exact h.2.2.1 a hx ha.1
    · have hr' : r b≤JointReq r B := le_sSup ⟨b,hb,rfl⟩
      have hr : r b≤k := hr'.trans le_sup_right
      exact hbad (ha.2 b hr)
  · intro ha
    have hreq : c a≤JointReq c W := le_sSup ⟨a,ha,rfl⟩
    exact ⟨hreq.trans le_sup_left,h.2.1 a ha⟩

theorem exact_opt_certificate_necessary (S : Set K) (hs : SafeDown S)
    (c : C→K) (r : R→K) (ok : C→R→Prop) (W : Set C)
    (k : K) (hk : k∈S) (hW : Optimizers c r ok k=W) :
    ∃B : Set R,∃X : Set C,ExactOptCertificate S c r ok W B X := by
  classical
  let B : Set R := {b|r b≤k}
  let X : Set C := {a|¬c a≤k}
  have hj1 : JointReq c W≤k := by
    apply sSup_le
    rintro _ ⟨a,ha,rfl⟩
    rw [←hW] at ha
    exact ha.1
  have hj2 : JointReq r B≤k := by
    apply sSup_le
    rintro _ ⟨b,hb,rfl⟩
    exact hb
  have hjoin : JoinedReq c r W B≤k := sup_le hj1 hj2
  refine ⟨B,X,hs _ _ hjoin hk,?_,?_,?_⟩
  · intro a ha b hb
    rw [←hW] at ha
    exact ha.2 b (hb.trans hjoin)
  · intro a ha hb
    exact ha (hb.trans hjoin)
  · intro a ha
    rw [←hW] at ha
    by_cases hca:c a≤k
    · right
      by_contra hn
      apply ha
      exact ⟨hca,fun b hb=>by by_contra hbad; exact hn ⟨b,hb,hbad⟩⟩
    · exact Or.inl hca

theorem exact_optimizer_set_classifier (S : Set K) (hs : SafeDown S)
    (c : C→K) (r : R→K) (ok : C→R→Prop) (W : Set C) :
    (∃k∈S,Optimizers c r ok k=W)↔
      ∃B : Set R,∃X : Set C,ExactOptCertificate S c r ok W B X := by
  constructor
  · rintro ⟨k,hk,he⟩
    exact exact_opt_certificate_necessary S hs c r ok W k hk he
  · rintro ⟨B,X,h⟩
    exact exact_opt_certificate_sufficient S c r ok W B X h

theorem invariant_optimizer_sets (S : Set K) (hS : S.Nonempty)
    (c : C→K) (r : R→K) (ok : C→R→Prop) :
    PossibleOpt S c r ok=NecessaryOpt S c r ok ↔
      ∀k∈S,∀j∈S,Optimizers c r ok k=Optimizers c r ok j := by
  constructor
  · intro h k hk j hj
    ext a
    constructor
    · intro ha
      have hp : a∈PossibleOpt S c r ok := ⟨k,hk,ha⟩
      rw [h] at hp
      exact hp j hj
    · intro ha
      have hp : a∈PossibleOpt S c r ok := ⟨j,hj,ha⟩
      rw [h] at hp
      exact hp k hk
  · intro h
    ext a
    constructor
    · rintro ⟨k,hk,ha⟩ j hj
      rw [←h k hk j hj]; exact ha
    · intro ha
      obtain ⟨k,hk⟩:=hS
      exact ⟨k,hk,ha k hk⟩

end KernelOrder
end NativeGlueObstruction


namespace NativeGlueObstruction
open Set
section Linear
variable {F P I : Type*} [Field F] [AddCommGroup P] [Module F P]
def LinearSafe (W : I→Submodule F P) (K : Submodule F P) :=
  ∀i,Disjoint K (W i)

theorem quotient_restriction_injective (K W : Submodule F P) :
    Disjoint K W ↔ Function.Injective (fun x : W=>K.mkQ (x:P)) := by
  constructor
  · intro hd u v he
    apply Subtype.ext
    have hk : (u:P)-(v:P)∈K := (Submodule.Quotient.eq K).mp he
    have hw : (u:P)-(v:P)∈W := W.sub_mem u.property v.property
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hd) _ hk hw)
  · intro hi
    apply Submodule.disjoint_def.mpr
    intro x hx hxw
    have he : K.mkQ x=K.mkQ 0 := by
      rw [map_zero]
      exact (Submodule.Quotient.mk_eq_zero K).mpr hx
    have h := hi (a₁:=⟨x,hxw⟩) (a₂:=0) he
    exact congrArg Subtype.val h

theorem protected_pair_overlap_exact (K A B : Submodule F P) :
    Disjoint K (A⊔B) ↔
      ∀x∈A,∀y∈B,K.mkQ x=K.mkQ y→x=y := by
  constructor
  · intro h x hx y hy he
    have hk : x-y∈K := (Submodule.Quotient.eq K).mp he
    have hw : x-y∈A⊔B := (A⊔B).sub_mem ((le_sup_left : A≤A⊔B) hx) ((le_sup_right : B≤A⊔B) hy)
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp h _ hk hw)
  · intro h
    apply Submodule.disjoint_def.mpr
    intro z hz hw
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hw
    have hxy : K.mkQ x=K.mkQ (-y) := by
      apply (Submodule.Quotient.eq K).mpr
      rw [sub_neg_eq_add,he]
      exact hz
    have h0 := h x hx (-y) (B.neg_mem hy) hxy
    rw [←he,h0,neg_add_cancel]

theorem linear_safe_down (W : I→Submodule F P) :
    SafeDown {K : Submodule F P|LinearSafe W K} := by
  intro K L hkl hl i
  exact (hl i).mono_left hkl

theorem safe_line_iff (W : I→Submodule F P) (x : P) (hx : x≠0) :
    LinearSafe W (F∙x) ↔ ∀i,x∉W i := by
  constructor
  · intro h i
    exact (Submodule.disjoint_span_singleton' hx).mp (h i).symm
  · intro h i
    exact ((Submodule.disjoint_span_singleton' hx).mpr (h i)).symm

theorem unique_linear_glue_iff (W : I→Submodule F P) :
    (∀K,LinearSafe W K→K=⊥) ↔ ∀x:P,x≠0→∃i,x∈W i := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    push_neg at hn
    have he := h (F∙x) ((safe_line_iff W x hx).mpr hn)
    have hm := Submodule.mem_span_singleton_self (R:=F) x
    rw [he] at hm
    exact hx hm
  · intro h K hk
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hn
    have hne : x≠0 := hn
    obtain ⟨i,hi⟩:=h x hne
    exact hne ((Submodule.disjoint_def.mp (hk i)) x hx hi)

theorem safe_greatest_elements (W : I→Submodule F P) (G : Submodule F P)
    (hG : LinearSafe W G) (hmax : ∀K,LinearSafe W K→K≤G) (x : P) :
    x∈G ↔ x=0∨∀i,x∉W i := by
  classical
  constructor
  · intro hx
    by_cases h0:x=0
    · exact Or.inl h0
    · exact Or.inr (fun i hi=>h0 ((Submodule.disjoint_def.mp (hG i)) x hx hi))
  · rintro (h0|h)
    · subst x; exact G.zero_mem
    · by_cases hx:x=0
      · subst x; exact G.zero_mem
      · exact hmax (F∙x) ((safe_line_iff W x hx).mpr h) (Submodule.mem_span_singleton_self x)

theorem safe_extension_line (W : I→Submodule F P) (K : Submodule F P) (hK : LinearSafe W K)
    (x : P) (hx : x∉K) :
    LinearSafe W (K⊔(F∙x)) ↔ ∀i,x∉K⊔W i := by
  constructor
  · intro h i hi
    obtain ⟨k,hk,w,hw,he⟩:=Submodule.mem_sup.mp hi
    have hmem : w∈K⊔(F∙x) := by
      have h1 : -k∈K := K.neg_mem hk
      have h2 : x∈F∙x := Submodule.mem_span_singleton_self x
      refine Submodule.mem_sup.mpr ⟨-k,h1,x,h2,?_⟩
      rw [←he,←add_assoc,neg_add_cancel,zero_add]
    have hw0 := Submodule.disjoint_def.mp (h i) w hmem hw
    rw [hw0,add_zero] at he
    exact hx (he▸hk)
  · intro h i
    apply Submodule.disjoint_def.mpr
    intro y hy hyW
    obtain ⟨k,hk,z,hz,he⟩:=Submodule.mem_sup.mp hy
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hz
    by_cases h0:a=0
    · rw [h0,zero_smul] at ha
      rw [←ha,add_zero] at he
      exact (Submodule.disjoint_def.mp (hK i)) y (he▸hk) hyW
    · have hax : a•x∈K⊔W i := by
        rw [ha]
        refine Submodule.mem_sup.mpr ⟨-k,K.neg_mem hk,y,hyW,?_⟩
        rw [←he,←add_assoc,neg_add_cancel,zero_add]
      have hsm := (K⊔W i).smul_mem a⁻¹ hax
      rw [smul_smul,inv_mul_cancel₀ h0,one_smul] at hsm
      exact False.elim (h i hsm)

theorem safe_rank_bound [FiniteDimensional F P] (W : I→Submodule F P)
    (K : Submodule F P) (hK : LinearSafe W K) (i : I) :
    Module.finrank F ↥K+Module.finrank F ↥(W i)≤Module.finrank F P := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq K (W i)
  rw [(hK i).eq_bot,finrank_bot,add_zero] at he
  rw [←he]
  simpa only [finrank_top] using Submodule.finrank_mono (le_top : K⊔W i≤⊤)

theorem safe_line_rank [FiniteDimensional F P] (K : Submodule F P) (x : P)
    (hx : x∉K) :
    Module.finrank F ↥(K⊔(F∙x))=Module.finrank F ↥K+1 := by
  have hne : x≠0 := fun he=>hx (he.symm▸K.zero_mem)
  have hd := (Submodule.disjoint_span_singleton' hne).mpr hx
  have he := Submodule.finrank_sup_add_finrank_inf_eq K (F∙x)
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hne] at he
  exact he

theorem dimension_extension [FiniteDimensional F P] [Finite I] [Nonempty I] [Infinite F]
    (W : I→Submodule F P) (K : Submodule F P) (hK : LinearSafe W K)
    (hlt : ∀i,Module.finrank F ↥K+Module.finrank F ↥(W i)<Module.finrank F P) :
    ∃L : Submodule F P, K<L ∧ LinearSafe W L ∧
      Module.finrank F ↥L=Module.finrank F ↥K+1 := by
  have htop : ∀i,K⊔W i≠⊤ := by
    intro i he
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq K (W i)
    rw [he,finrank_top,(hK i).eq_bot,finrank_bot,add_zero] at hdim
    exact (ne_of_lt (hlt i)) hdim.symm
  obtain ⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top (fun i=>K⊔W i) htop
  have hxK : x∉K := by
    intro hm
    obtain ⟨i⟩:=inferInstanceAs (Nonempty I)
    exact hx i ((le_sup_left : K≤K⊔W i) hm)
  refine ⟨K⊔(F∙x),lt_of_le_of_ne le_sup_left ?_,(safe_extension_line W K hK x hxK).mpr hx,
    safe_line_rank K x hxK⟩
  intro h
  have hm : x∈K⊔(F∙x) :=
    (le_sup_right : F∙x≤K⊔(F∙x)) (Submodule.mem_span_singleton_self x)
  exact hxK (h.symm▸hm)

def MaximalSafe (W : I→Submodule F P) (K : Submodule F P) :=
  LinearSafe W K ∧ ∀L,LinearSafe W L→K≤L→L=K

theorem maximal_safe_rank [FiniteDimensional F P] [Finite I] [Nonempty I] [Infinite F]
    (W : I→Submodule F P) (K : Submodule F P) (hK : MaximalSafe W K) :
    ∃i,Module.finrank F ↥K+Module.finrank F ↥(W i)=Module.finrank F P := by
  classical
  by_contra hn
  push_neg at hn
  have hlt : ∀i,Module.finrank F ↥K+Module.finrank F ↥(W i)<Module.finrank F P :=
    fun i=>lt_of_le_of_ne (safe_rank_bound W K hK.1 i) (hn i)
  obtain ⟨L,hlt',hs,_⟩:=dimension_extension W K hK.1 hlt
  exact (ne_of_lt hlt') (hK.2 L hs hlt'.le).symm

theorem greatest_safe_infinite_field [Finite I] [Infinite F]
    (W : I→Submodule F P) (hproper : ∀i,W i≠⊤)
    (hnonzero : ∃i,W i≠⊥) :
    ¬∃G : Submodule F P,LinearSafe W G∧∀K,LinearSafe W K→K≤G := by
  rintro ⟨G,hG,hmax⟩
  have hGproper : G≠⊤ := by
    intro he
    obtain ⟨i,hi⟩:=hnonzero
    apply hi
    apply le_antisymm _ bot_le
    intro x hx
    exact (Submodule.disjoint_def.mp (hG i)) x (by rw [he]; trivial) hx
  let W' : Option I→Submodule F P := fun i=>i.elim G W
  have hw : ∀i,W' i≠⊤ := by
    intro i
    cases i with
    | none => exact hGproper
    | some i => exact hproper i
  obtain ⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top W' hw
  have hnot : x∉G := hx none
  have h0 : x≠0 := fun he=>hnot (he.symm▸G.zero_mem)
  have hline : LinearSafe W (F∙x) := (safe_line_iff W x h0).mpr (fun i=>hx (some i))
  exact hnot (hmax _ hline (Submodule.mem_span_singleton_self x))

theorem maximal_safe_has_min_quotient_rank [FiniteDimensional F P] [Finite I] [Nonempty I] [Infinite F]
    (W : I→Submodule F P) (K L : Submodule F P) (hK : MaximalSafe W K)
    (hL : LinearSafe W L) :
    Module.finrank F (P ⧸ K)≤Module.finrank F (P ⧸ L) := by
  obtain ⟨i,hi⟩:=maximal_safe_rank W K hK
  have hbd := safe_rank_bound W L hL i
  have h1 := Submodule.finrank_quotient_add_finrank K
  have h2 := Submodule.finrank_quotient_add_finrank L
  omega

theorem safe_extends_maximal [FiniteDimensional F P] (W : I→Submodule F P)
    (K : Submodule F P) (hK : LinearSafe W K) :
    ∃L : Submodule F P,K≤L∧MaximalSafe W L := by
  classical
  let q : ℕ→Prop := fun n=>∃L : Submodule F P,K≤L∧LinearSafe W L∧Module.finrank F ↥L=n
  have hb : ∀L : Submodule F P,Module.finrank F ↥L≤Module.finrank F P := by
    intro L
    simpa only [finrank_top] using Submodule.finrank_mono (le_top : L≤⊤)
  have hn : q (Module.finrank F ↥K) := ⟨K,le_rfl,hK,rfl⟩
  obtain ⟨L,hl,hs,hr⟩:=Nat.findGreatest_spec (hb K) hn
  refine ⟨L,hl,hs,?_⟩
  intro J hj hle
  have hq : q (Module.finrank F ↥J) := ⟨J,hl.trans hle,hj,rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hr]; exact Nat.le_findGreatest (hb J) hq)).symm

end Linear
end NativeGlueObstruction


namespace NativeGlueObstruction
open Set
section QuotientGrades
variable {F P Z I : Type*} [Field F] [AddCommGroup P] [Module F P]
  [AddCommGroup Z] [Module F Z]

theorem linear_grade_descends_iff (K : Submodule F P) (f : P→ₗ[F] Z) :
    (∃g : (P⧸K)→ₗ[F] Z,g.comp K.mkQ=f)↔K≤f.ker := by
  constructor
  · rintro ⟨g,he⟩ x hx
    change f x=0
    rw [←he,LinearMap.comp_apply]
    have hq : K.mkQ x=0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
    rw [hq,map_zero]
  · intro h
    exact ⟨K.liftQ f h,K.liftQ_mkQ f h⟩

omit [AddCommGroup Z] [Module F Z] in
theorem safe_quotient_reduction (L K W : Submodule F P) (hLK : L≤K) (hL : Disjoint L W) :
    Disjoint K W ↔ Disjoint (K.map L.mkQ) (W.map L.mkQ) := by
  constructor
  · intro hd
    apply Submodule.disjoint_def.mpr
    rintro z ⟨k,hk,rfl⟩ ⟨w,hw,he⟩
    have hdiff : w-k∈L := (Submodule.Quotient.eq L).mp he
    have hwK : w∈K := by
      have h' := K.add_mem (hLK hdiff) hk
      rwa [sub_add_cancel] at h'
    have h0 := (Submodule.disjoint_def.mp hd) w hwK hw
    rw [←he,h0,map_zero]
  · intro hd
    apply Submodule.disjoint_def.mpr
    intro x hx hxw
    have h1 : L.mkQ x∈K.map L.mkQ := ⟨x,hx,rfl⟩
    have h2 : L.mkQ x∈W.map L.mkQ := ⟨x,hxw,rfl⟩
    have hz := (Submodule.disjoint_def.mp hd) (L.mkQ x) h1 h2
    exact (Submodule.disjoint_def.mp hL) x ((Submodule.Quotient.mk_eq_zero L).mp hz) hxw

omit [AddCommGroup Z] [Module F Z] in
theorem target_line_requirement (K : Submodule F P) (a p : P) :
    K.mkQ a=K.mkQ p↔(F∙(a-p))≤K := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    Submodule.span_singleton_le_iff_mem]

omit [AddCommGroup Z] [Module F Z] in
theorem possible_target_feasible (W : I→Submodule F P) (a p : P) :
    (∃K : Submodule F P,LinearSafe W K∧K.mkQ a=K.mkQ p)↔
     a=p∨∀i,a-p∉W i := by
  constructor
  · rintro ⟨K,hK,he⟩
    by_cases h:a=p
    · exact Or.inl h
    · right
      have hd : a-p∈K := (Submodule.Quotient.eq K).mp he
      intro i hi
      exact h (sub_eq_zero.mp ((Submodule.disjoint_def.mp (hK i)) _ hd hi))
  · rintro (he|hn)
    · subst a
      exact ⟨⊥,fun _=>disjoint_bot_left,rfl⟩
    · by_cases h:a=p
      · subst a
        exact ⟨⊥,fun _=>disjoint_bot_left,rfl⟩
      · exact ⟨F∙(a-p),(safe_line_iff W _ (sub_ne_zero.mpr h)).mpr hn,
          (Submodule.Quotient.eq _).mpr (Submodule.mem_span_singleton_self _)⟩

end QuotientGrades
end NativeGlueObstruction


namespace NativeGlueObstruction
open Set
section MixedDependence
variable {F C I : Type*} [Field F] [AddCommGroup C] [Module F C]
def CoreSubspace (J : Set I) : Submodule F (C×(I→F)) where
  carrier := {x | ∀i,i∉J→x.2 i=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    change x.2 i+y.2 i=0
    rw [hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro a x hx i hi
    change a*x.2 i=0
    rw [hx i hi,mul_zero]
def CircuitVector : C×(I→F) := (0,fun _=>1)
def ProperScopes (I : Type*) := {J : Set I // J≠univ}

theorem proper_scope_circuit_outside (J : Set I) (hJ : J≠univ) :
    CircuitVector (F:=F) (C:=C) (I:=I)∉CoreSubspace J := by
  intro h
  have hmiss : ∃i,i∉J := by
    by_contra hn
    push_neg at hn
    exact hJ (eq_univ_of_forall hn)
  obtain ⟨i,hi⟩:=hmiss
  have he := h i hi
  exact one_ne_zero he

theorem proper_scope_collapse_preserves_all [Nonempty I] :
    LinearSafe (fun j : ProperScopes I=>CoreSubspace (F:=F) (C:=C) j.val)
      (F∙CircuitVector (F:=F) (C:=C) (I:=I)) := by
  have hne : CircuitVector (F:=F) (C:=C) (I:=I)≠0 := by
    intro h
    obtain ⟨i⟩:=inferInstanceAs (Nonempty I)
    have he := congrFun (congrArg Prod.snd h) i
    exact one_ne_zero he
  apply (safe_line_iff _ _ hne).mpr
  intro j
  exact proper_scope_circuit_outside j.val j.property

theorem proper_scope_glues_distinct [Nonempty I] :
    ∃K : Submodule F (C×(I→F)),K≠⊥ ∧
    LinearSafe (fun j : ProperScopes I=>CoreSubspace (F:=F) (C:=C) j.val) K := by
  refine ⟨F∙CircuitVector (F:=F) (C:=C) (I:=I),?_,proper_scope_collapse_preserves_all⟩
  intro h
  have he := Submodule.mem_span_singleton_self (R:=F)
    (CircuitVector (F:=F) (C:=C) (I:=I))
  rw [h] at he
  obtain ⟨i⟩:=inferInstanceAs (Nonempty I)
  have hh := congrFun (congrArg Prod.snd (show CircuitVector (F:=F) (C:=C) (I:=I)=0 from he)) i
  exact one_ne_zero hh

theorem core_scope_overlap (J L : Set I) :
    CoreSubspace (F:=F) (C:=C) J ⊓ CoreSubspace L=CoreSubspace (J∩L) := by
  ext x
  constructor
  · rintro ⟨hJ,hL⟩ i hi
    by_cases hj:i∈J
    · exact hL i (fun hl=>hi ⟨hj,hl⟩)
    · exact hJ i hj
  · intro h
    exact ⟨fun i hi=>h i (fun he=>hi he.1),fun i hi=>h i (fun he=>hi he.2)⟩

end MixedDependence
end NativeGlueObstruction


namespace NativeGlueObstruction
open Set
open scoped InnerProductSpace
section Energy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def GlueEnergy (K : Submodule ℝ E) [K.HasOrthogonalProjection] (p : E) :=
  ‖p-K.starProjection p‖^2

theorem glue_energy_zero_iff (K : Submodule ℝ E) [K.HasOrthogonalProjection] (p : E) :
    GlueEnergy K p=0↔p∈K := by
  unfold GlueEnergy
  constructor
  · intro h
    have hn : ‖p-K.starProjection p‖=0 := by nlinarith
    have he := sub_eq_zero.mp (norm_eq_zero.mp hn)
    exact (Submodule.starProjection_eq_self_iff).mp he.symm
  · intro hp
    rw [(Submodule.starProjection_eq_self_iff).mpr hp,sub_self,norm_zero]
    norm_num

theorem glue_energy_minimum (K : Submodule ℝ E) [K.HasOrthogonalProjection] (p k : E)
    (hk : k∈K) :
    GlueEnergy K p≤‖p-k‖^2 := by
  let u := p-K.starProjection p
  let v := K.starProjection p-k
  have hu : u∈Kᗮ := Submodule.sub_starProjection_mem_orthogonal p
  have hv : v∈K := K.sub_mem (K.starProjection_apply_mem p) hk
  have hi : ⟪u,v⟫_ℝ=0 := (Submodule.mem_orthogonal' K u).mp hu v hv
  have he := (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero u v).mpr hi
  have hsum : u+v=p-k := by dsimp [u,v]; abel
  rw [hsum] at he
  unfold GlueEnergy
  change ‖u‖^2≤‖p-k‖^2
  nlinarith [sq_nonneg ‖v‖]

theorem glue_energy_unique_nearest (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (p k : E) (hk : k∈K) (h : ‖p-k‖^2=GlueEnergy K p) :
    k=K.starProjection p := by
  let u := p-K.starProjection p
  let v := K.starProjection p-k
  have hu : u∈Kᗮ := Submodule.sub_starProjection_mem_orthogonal p
  have hv : v∈K := K.sub_mem (K.starProjection_apply_mem p) hk
  have hi : ⟪u,v⟫_ℝ=0 := (Submodule.mem_orthogonal' K u).mp hu v hv
  have he := (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero u v).mpr hi
  have hsum : u+v=p-k := by dsimp [u,v]; abel
  rw [hsum] at he
  change ‖p-k‖^2=‖u‖^2 at h
  have hz : ‖v‖=0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem glue_energy_exact_attained (K : Submodule ℝ E) [K.HasOrthogonalProjection] (p : E) :
    (∀k∈K,GlueEnergy K p≤‖p-k‖^2)∧
      ∃!k:E,k∈K∧‖p-k‖^2=GlueEnergy K p := by
  refine ⟨fun k hk=>glue_energy_minimum K p k hk,K.starProjection p,
    ⟨K.starProjection_apply_mem p,rfl⟩,?_⟩
  intro y hy
  exact glue_energy_unique_nearest K p y hy.1 hy.2

theorem energy_identifies_glue (K L : Submodule ℝ E)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] :
    (∀p,GlueEnergy K p=GlueEnergy L p)↔K=L := by
  constructor
  · intro h
    ext p
    rw [←glue_energy_zero_iff K p,←glue_energy_zero_iff L p,h p]
  · rintro rfl
    intro p
    rfl

theorem residual_energy_polarization (K : Submodule ℝ E) [K.HasOrthogonalProjection] (p q : E) :
    GlueEnergy K (p+q)-GlueEnergy K p-GlueEnergy K q =
      2*⟪p-K.starProjection p,q-K.starProjection q⟫_ℝ := by
  unfold GlueEnergy
  rw [map_add]
  have he : p+q-(K.starProjection p+K.starProjection q)=
      (p-K.starProjection p)+(q-K.starProjection q) := by abel
  rw [he,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right,inner_add_right,real_inner_comm (q-K.starProjection q) (p-K.starProjection p)]
  ring

end Energy
end NativeGlueObstruction
