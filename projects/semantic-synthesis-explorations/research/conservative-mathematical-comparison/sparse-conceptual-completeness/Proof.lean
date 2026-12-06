import Mathlib
open Set
namespace SparseConceptual
universe u v w
section Factors
variable {L : Type u} {X : Type v} {Y : Type w}
def SameKernel (c : L → X) (g : L → Y) : Prop :=
  ∀ a b, c a = c b → g a = g b
noncomputable def descend (c : L → X) (g : L → Y) (hc : Function.Surjective c) :
    X → Y := fun x => g (Classical.choose (hc x))

theorem descend_chosen (c : L → X) (g : L → Y) (hc : Function.Surjective c)
    (h : SameKernel c g) (l : L) : descend c g hc (c l) = g l := by
  exact h _ l (Classical.choose_spec (hc (c l)))

theorem descend_unique (c : L → X) (g : L → Y) (hc : Function.Surjective c)
    (h : SameKernel c g) (f : X → Y) (hf : ∀ l, f (c l) = g l) :
    f = descend c g hc := by
  funext x
  obtain ⟨l,rfl⟩ := hc x
  exact (hf l).trans (descend_chosen c g hc h l).symm

theorem factor_iff_kernel (c : L → X) (g : L → Y) (hc : Function.Surjective c) :
    (∃ f : X → Y,∀ l,f (c l)=g l) ↔ SameKernel c g := by
  constructor
  · rintro ⟨f,hf⟩ a b h
    rw [← hf a,← hf b,h]
  · intro h
    exact ⟨descend c g hc,descend_chosen c g hc h⟩

theorem unique_factor_iff_kernel (c : L → X) (g : L → Y) (hc : Function.Surjective c) :
    (∃! f : X → Y,∀ l,f (c l)=g l) ↔ SameKernel c g := by
  constructor
  · rintro ⟨f,hf,_⟩
    exact (factor_iff_kernel c g hc).mp ⟨f,hf⟩
  · intro h
    exact ⟨descend c g hc,descend_chosen c g hc h,
      fun f hf => descend_unique c g hc h f hf⟩

theorem mono_factor_iff_range (r : X → Y) (g : L → Y) (hr : Function.Injective r) :
    (∃! f : L → X,∀ l,r (f l)=g l) ↔ Set.range g ⊆ Set.range r := by
  constructor
  · rintro ⟨f,hf,_⟩ y ⟨l,rfl⟩
    exact ⟨f l,hf l⟩
  · intro h
    have hpre (l : L) : ∃ x, r x = g l := h ⟨l,rfl⟩
    let f : L → X := fun l => Classical.choose (hpre l)
    refine ⟨f,fun l => Classical.choose_spec (hpre l),?_⟩
    intro f' hf'
    funext l
    exact hr ((hf' l).trans (Classical.choose_spec (hpre l)).symm)

theorem factor_identity_on_covered (c : L → X) (g : L → Y)
    (f f' : X → Y) (h : ∀ l, f (c l)=g l) (h' : ∀l,f' (c l)=g l) :
    ∀ x ∈ Set.range c,f x=f' x := by
  rintro x ⟨l,rfl⟩
  exact (h l).trans (h' l).symm

theorem factor_transport {L' X' Y' : Type*}
    (c : L→X) (g : L→Y) (c' : L'→X') (g' : L'→Y')
    (u : L→L') (v : X→X') (w : Y→Y')
    (f : X→Y) (f' : X'→Y') (hc : Function.Surjective c)
    (h1 : ∀ l,c' (u l)=v (c l)) (h2 : ∀ l,g' (u l)=w (g l))
    (hf : ∀ l,f (c l)=g l) (hf' : ∀l,f' (c' l)=g' l) :
    ∀ x,f' (v x)=w (f x) := by
  intro x
  obtain ⟨l,rfl⟩ := hc x
  rw [← h1,hf',h2,hf]

theorem tight_same_kernel (c : L→X) (r : X→Y) (k : L→Y)
    (h : ∀l,r (c l)=k l) (hr : Function.Injective r) :
    ∀a b,c a=c b ↔ k a=k b := by
  intro a b
  constructor
  · intro hh
    rw [← h a,← h b,hh]
  · intro hh
    apply hr
    rw [h,h,hh]

theorem factor_kernel_inclusion (c : L→X) (r : X→Y) (k : L→Y)
    (h : ∀l,r (c l)=k l) : SameKernel c k := by
  intro a b hh
  rw [← h a,← h b,hh]

theorem factor_image_inclusion (c : L→X) (r : X→Y) (k : L→Y)
    (h : ∀l,r (c l)=k l) : Set.range k ⊆ Set.range r := by
  rintro y ⟨l,rfl⟩
  exact ⟨c l,h l⟩

theorem tight_image_eq (c : L→X) (r : X→Y) (k : L→Y)
    (h : ∀l,r (c l)=k l) (hc : Function.Surjective c) :
    Set.range r = Set.range k := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,rfl⟩
    obtain ⟨l,rfl⟩ := hc x
    exact ⟨l,(h l).symm⟩
  · exact factor_image_inclusion c r k h

def genImage (k : L→Y) (l : L) : Set.range k := ⟨k l,l,rfl⟩

theorem genImage_surj (k : L→Y) : Function.Surjective (genImage k) := by
  rintro ⟨y,⟨l,hl⟩⟩
  exact ⟨l,Subtype.ext hl⟩

theorem genImage_kernel (k : L→Y) (a b : L) :
    genImage k a = genImage k b ↔ k a=k b :=
  ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

noncomputable def tightEquiv (c : L→X) (r : X→Y) (k : L→Y)
    (h : ∀l,r (c l)=k l) (hc : Function.Surjective c) (hr : Function.Injective r) :
    X ≃ Set.range k := Equiv.ofBijective
      (fun x => ⟨r x, by
        have hx : r x ∈ Set.range r := ⟨x,rfl⟩
        rw [tight_image_eq c r k h hc] at hx
        exact hx⟩)
      (by constructor
          · intro a b hh
            exact hr (congrArg Subtype.val hh)
          · rintro ⟨y,⟨l,hl⟩⟩
            exact ⟨c l,Subtype.ext ((h l).trans hl)⟩)

theorem tight_image_factors (c : L→X) (r : X→Y) (k : L→Y)
    (h : ∀l,r (c l)=k l) (hc : Function.Surjective c) (hr : Function.Injective r) (l : L) :
    tightEquiv c r k h hc hr (c l) = genImage k l :=
  Subtype.ext (h l)

theorem retract_surj_iso {A B : Type*} (f : A→B) (g : B→A)
    (h : Function.LeftInverse g f) (hf : Function.Surjective f) :
    Function.RightInverse g f := by
  intro b
  obtain ⟨a,rfl⟩ := hf b
  rw [h a]

theorem retract_inj_iso {A B : Type*} (f : A→B) (g : B→A)
    (h : Function.LeftInverse g f) (hg : Function.Injective g) :
    Function.RightInverse g f := by
  intro b
  apply hg
  exact h (g b)

section Generated
variable (s : Setoid L) (k : L→Y)
variable (h : ∀a b,s.r a b→k a=k b)
def quotientTo : Quotient s→Y := Quotient.lift k (fun a b hab => h a b hab)

theorem quotientTo_comm (a : L) : quotientTo s k h (Quotient.mk s a)=k a := rfl

theorem quotient_relation_exact (a b : L) :
    Quotient.mk s a=Quotient.mk s b ↔ s.r a b :=
  ⟨Quotient.exact,Quotient.sound⟩

theorem quotientTo_range : Set.range (quotientTo s k h)=Set.range k := by
  apply Set.Subset.antisymm
  · rintro y ⟨q,rfl⟩
    induction q using Quotient.inductionOn with
    | _ a => exact ⟨a,rfl⟩
  · rintro y ⟨a,rfl⟩
    exact ⟨Quotient.mk s a,rfl⟩

theorem quotientTo_injective_iff :
    Function.Injective (quotientTo s k h) ↔ ∀a b,k a=k b→s.r a b := by
  constructor
  · intro hi a b hab
    exact Quotient.exact (hi (show quotientTo s k h (Quotient.mk s a) =
        quotientTo s k h (Quotient.mk s b) from hab))
  · intro hp a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro hh
        exact Quotient.sound (hp a b hh)

end Generated

def separatedFactor (k : L→Y) (S : Set Y) (h : Set.range k⊆S) : L→S :=
  fun l => ⟨k l,h ⟨l,rfl⟩⟩

theorem separated_factor_comm (k : L→Y) (S : Set Y) (h : Set.range k⊆S)
    (l : L) : (separatedFactor k S h l).val=k l := rfl

theorem separated_factor_surj_iff (k : L→Y) (S : Set Y) (h : Set.range k⊆S) :
    Function.Surjective (separatedFactor k S h) ↔ S=Set.range k := by
  constructor
  · intro hs
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨l,hl⟩ := hs ⟨y,hy⟩
      exact ⟨l,congrArg Subtype.val hl⟩
    · exact h
  · intro hs y
    have hy : y.val∈Set.range k := hs ▸ y.property
    obtain ⟨l,hl⟩ := hy
    exact ⟨l,Subtype.ext hl⟩
end Factors

section Tests
variable {I : Type u} {A : Type v} {B : Type w} {Z : I→Type*}
def JointSep (F : (i:I)→B→Z i) : Prop :=
  ∀a b, (∀ i,F i a=F i b)→a=b

theorem jointly_separating_kernel {L X : Type*} (F : (i:I)→B→Z i)
    (hF : JointSep F) (c : L→X) (g : L→B)
    (h : ∀ a b,c a=c b→∀ i,F i (g a)=F i (g b)) : SameKernel c g := by
  intro a b hab
  exact hF _ _ (h a b hab)

theorem sandwich_factor {L X : Type*} (F : (i:I)→B→Z i)
    (hF : JointSep F) (c : L→X) (g : L→B) (hc : Function.Surjective c)
    (h : ∀ a b,c a=c b→∀ i,F i (g a)=F i (g b)) :
    ∃! f : X→B,∀ l,f (c l)=g l :=
  (unique_factor_iff_kernel c g hc).mpr (jointly_separating_kernel F hF c g h)

theorem covered_maps_equal {L X Y : Type*} (c : L→X) (hc : Function.Surjective c)
    (f g : X→Y) (h : ∀l,f (c l)=g (c l)) : f=g := by
  funext x
  obtain ⟨l,rfl⟩ := hc x
  exact h l

theorem separated_maps_equal {X Y : Type*} (r : X→Y) (hr : Function.Injective r)
    {L : Type*} (f g : L→X) (h : ∀l,r (f l)=r (g l)) : f=g := by
  funext l
  exact hr (h l)

theorem recover_from_named_test {Native : Type*} (ev : Native→(i:I)→A→B)
    (i0 : I) (x0 : A) (decode : B→Native)
    (h : ∀f,decode (ev f i0 x0)=f) : Function.Injective ev := by
  intro f g hf
  have hh : ev f i0 x0=ev g i0 x0 := congrFun (congrFun hf i0) x0
  rw [←h f,←h g,hh]

theorem retrieve_all_outputs {Native : Type*} (ev : Native→(i:I)→A→B)
    (θ : (i:I)→A→B) (i0 : I) (x0 : A) (decode : B→Native)
    (trans : (i:I)→A→B→B)
    (hθ : ∀ i a,θ i a=trans i a (θ i0 x0))
    (hNative : ∀ y i a, ev (decode y) i a=trans i a y) :
    ev (decode (θ i0 x0))=θ := by
  funext i a
  exact (hNative _ i a).trans (hθ i a).symm

theorem commutes_all_endos_eq_id (f : A→A)
    (h : ∀g : A→A, Function.comp f g = Function.comp g f) : f=id := by
  funext x
  have hh := congrFun (h (fun _=>x)) x
  exact hh

theorem no_separation_by_same_records {F : Type*} (ev : F→(i:I)→A→B)
    {f g : F} (hne : f≠g) (h : ∀i a,ev f i a=ev g i a) :
    ¬Function.Injective ev := by
  intro hi
  apply hne
  apply hi
  funext i a
  exact h i a
end Tests

section ConstraintRepair
variable {X : Type u} {I : Type v}
def compatible (C : I→Set X) (J : Set I) : Set X := {x | ∀ i∈J,x∈C i}

theorem repair_antitone (C : I→Set X) {J K : Set I} (h : J⊆K) :
    compatible C K ⊆ compatible C J :=
  fun x hx i hi => hx i (h hi)

theorem repair_native_retained (C : I→Set X) (N : Set X)
    (h : ∀i,N⊆C i) (J : Set I) : N⊆compatible C J :=
  fun x hx i _ => h i hx

theorem repair_iff_hits (C : I→Set X) (N : Set X) (J : Set I)
    (h : ∀i∈J,N⊆C i) :
    compatible C J=N ↔ ∀ x∉N,∃ i∈J,x∉C i := by
  constructor
  · intro he x hx
    by_contra! hn
    exact hx (he ▸ (show x∈compatible C J from hn))
  · intro hh
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hn
      obtain ⟨i,hi,hbad⟩ := hh x hn
      exact hbad (hx i hi)
    · exact fun x hx i hi => h i hi hx

theorem no_morphism_only_repair (C : I→Set X) (N : Set X)
    (x : X) (hx : x∉N) (h : ∀i,x∈C i) :
    ∀ J,compatible C J≠N := by
  intro J he
  have hh : x∈compatible C J := fun i _ => h i
  exact hx (he ▸ hh)

section Topology
variable [TopologicalSpace X]
theorem closed_constraints_keep_closure (C : I→Set X) (N : Set X)
    (hC : ∀i,IsClosed (C i)) (hN : ∀i,N⊆C i) :
    closure N⊆⋂i,C i := by
  intro x hx
  apply Set.mem_iInter.mpr
  intro i
  exact (closure_minimal (hN i) (hC i)) hx

theorem closed_full_adequacy (C : I→Set X) (N : Set X)
    (hC : ∀i,IsClosed (C i)) (h : N=⋂i,C i) : IsClosed N := by
  rw [h]
  exact isClosed_iInter hC

theorem finite_constraints_open (C : I→Set X) (N : Set X)
    (hC : ∀i,IsOpen (C i)) (F : Finset I) (h : N=⋂i∈F,C i) :
    IsOpen N := by
  rw [h]
  exact isOpen_biInter_finset (fun i _ => hC i)

theorem finite_repair_iff_open [CompactSpace X] (C : I→Set X) (N : Set X)
    (hC : ∀i,IsClopen (C i)) (h : N=⋂i,C i) :
    (∃ F : Finset I,N=⋂i∈F,C i) ↔ IsOpen N := by
  constructor
  · rintro ⟨F,hF⟩
    exact finite_constraints_open C N (fun i => (hC i).2) F hF
  · intro ho
    have hc : IsCompact Nᶜ := ho.isClosed_compl.isCompact
    have hcover : Nᶜ⊆⋃i,(C i)ᶜ := by
      intro x hx
      by_contra hn
      apply hx
      rw [h]
      apply Set.mem_iInter.mpr
      intro i
      by_contra hxi
      exact hn (Set.mem_iUnion.mpr ⟨i,hxi⟩)
    obtain ⟨F,hF⟩ := hc.elim_finite_subcover (fun i => (C i)ᶜ)
      (fun i => (hC i).1.isOpen_compl) hcover
    refine ⟨F,Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      apply Set.mem_iInter.mpr
      intro i
      apply Set.mem_iInter.mpr
      intro _
      rw [h] at hx
      exact Set.mem_iInter.mp hx i
    · intro x hx
      by_contra hn
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hF hn)
      obtain ⟨hiF,hxi⟩ := Set.mem_iUnion.mp hi
      exact hxi (Set.mem_iInter.mp (Set.mem_iInter.mp hx i) hiF)

theorem finite_repair_clopen [CompactSpace X] (C : I→Set X) (N : Set X)
    (hC : ∀i,IsClopen (C i)) (h : N=⋂i,C i) :
    (∃ F : Finset I,N=⋂i∈F,C i) ↔ IsClopen N := by
  rw [finite_repair_iff_open C N hC h]
  exact ⟨fun ho => ⟨closed_full_adequacy C N (fun i => (hC i).1) h,ho⟩,fun hc => hc.2⟩
end Topology
end ConstraintRepair

section DualPairing
variable {I : Type u} {J : Type v} (M : I→J→Type w)
variable (P : I→Type*) (U : J→Type*)
def Dual (j : J) := (i : I)→P i→M i j
def RightDualRecord (i : I) := (j : J)→U j→M i j

def transpose : ((i : I) → P i → RightDualRecord M U i) ≃ ((j : J) → U j → Dual M P j) where
  toFun f := fun j u i p => f i p j u
  invFun g := fun i p j u => g j u i p
  left_inv _ := rfl
  right_inv _ := rfl

def evalDouble (i : I) (p : P i) : (j:J)→Dual M P j→ M i j :=
  fun j d => d i p

theorem evalDouble_inj_iff (i : I) :
    Function.Injective (evalDouble M P i) ↔
      ∀a b : P i,(∀j (d : Dual M P j),d i a=d i b)→a=b := by
  constructor
  · intro h a b he
    apply h
    funext j d
    exact he j d
  · intro h a b he
    apply h
    intro j d
    exact congrFun (congrFun he j) d

theorem evalDouble_surj_iff (i : I) :
    Function.Surjective (evalDouble M P i) ↔
      ∀ f : (j:J)→Dual M P j→M i j,∃ p : P i,∀ j d,f j d=d i p := by
  constructor
  · intro h f
    obtain ⟨p,he⟩ := h f
    exact ⟨p,fun j d => (congrFun (congrFun he j) d).symm⟩
  · intro h f
    obtain ⟨p,hp⟩ := h f
    refine ⟨p,?_⟩
    funext j d
    exact (hp j d).symm

theorem evalDouble_actual_record (i : I) (h : Function.Bijective (evalDouble M P i))
    (f : (j:J)→Dual M P j→M i j) :
    ∃! p : P i,∀ j d,f j d=d i p := by
  obtain ⟨p,hp⟩ := (evalDouble_surj_iff M P i).mp h.2 f
  refine ⟨p,hp,?_⟩
  intro q hq
  apply h.1
  funext j d
  exact (hq j d).symm.trans (hp j d)

section GraphNaturality
variable {EI EJ : Type*}
variable (isrc itgt : EI→I) (jsrc jtgt : EJ→J)
variable (mapI : (e:EI)→P (isrc e)→P (itgt e))
variable (mapJ : (e:EJ)→U (jsrc e)→U (jtgt e))
variable (row : (e:EI)→(j:J)→M (isrc e) j→M (itgt e) j)
variable (col : (e:EJ)→(i:I)→M i (jsrc e)→M i (jtgt e))

def LeftCompatible (f : (i:I)→P i→RightDualRecord M U i) : Prop :=
  (∀ e j p u, row e j (f (isrc e) p j u) =
                       f (itgt e) (mapI e p) j u) ∧
  (∀ e i p u, col e i (f i p (jsrc e) u) =
                       f i p (jtgt e) (mapJ e u))

def RightCompatible (g : (j:J)→U j→Dual M P j) : Prop :=
  (∀ e j p u, row e j (g j u (isrc e) p) =
                       g j u (itgt e) (mapI e p)) ∧
  (∀ e i p u, col e i (g (jsrc e) u i p) =
                       g (jtgt e) (mapJ e u) i p)

theorem transpose_preserves_constraints (f : (i:I)→P i→RightDualRecord M U i) :
    LeftCompatible M P U isrc itgt jsrc jtgt mapI mapJ row col f ↔
    RightCompatible M P U isrc itgt jsrc jtgt mapI mapJ row col (transpose M P U f) := by
  rfl

def compatibleTranspose :
    {f : (i:I)→P i→RightDualRecord M U i //
      LeftCompatible M P U isrc itgt jsrc jtgt mapI mapJ row col f}
    ≃ {g : (j:J)→U j→Dual M P j //
      RightCompatible M P U isrc itgt jsrc jtgt mapI mapJ row col g} where
  toFun f := ⟨transpose M P U f.val, (transpose_preserves_constraints M P U
    isrc itgt jsrc jtgt mapI mapJ row col f.val).mp f.property⟩
  invFun g := ⟨(transpose M P U).symm g.val, by exact g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem compatible_transpose_bijective :
    Function.Bijective (compatibleTranspose M P U isrc itgt jsrc jtgt mapI mapJ row col) :=
  (compatibleTranspose M P U isrc itgt jsrc jtgt mapI mapJ row col).bijective
end GraphNaturality
end DualPairing

section Examples
theorem bool_eval_has_nontrivial_native_gap :
    ¬Function.Surjective (fun _ : Unit => (id : Bool→Bool)) := by
  intro h
  obtain ⟨_,he⟩ := h (fun _=>false)
  have hf := congrFun he true
  contradiction

theorem unit_double_dual_collapses_bool :
    ¬Function.Injective (fun (_:Bool) => ()) := by
  intro h
  exact Bool.noConfusion (h rfl : true=false)

theorem terminal_test_not_full : ∃ f : Bool→Bool,f≠id := by
  refine ⟨fun _=>false,?_⟩
  intro h
  have hh := congrFun h true
  contradiction

theorem tight_two_factor_comparisons {L X Y Z : Type*} (c:L→X)(r:X→Z)
    (c':L→Y)(r':Y→Z) (h:∀l,r (c l)=r' (c' l)) 
    (hc:Function.Surjective c)(hc':Function.Surjective c')
    (hr:Function.Injective r)(hr':Function.Injective r') :
    ∃! f : X→Y,∀ l,f (c l)=c' l := by
  apply (unique_factor_iff_kernel c c' hc).mpr
  intro a b hab
  apply hr'
  rw [←h a,←h b,hab]

end Examples
end SparseConceptual
