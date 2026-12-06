import Mathlib
namespace NativeRecognition
open Classical
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

section Presentation
variable {X Y Z : Type*}

theorem normalized_equation (N:X→Y) (K:Y→Z) (hK:Function.Injective K) (x:X) (b:Y) :
    K (N x)=K b ↔ N x=b := hK.eq_iff

theorem normalized_witnesses (N:X→Y) (K:Y→Z) (hK:Function.Injective K)
    (b:Y) (bounds:X→Prop) :
    {x:X | K (N x)=K b ∧ bounds x}={x:X | N x=b ∧ bounds x} := by
  ext x; simp only [Set.mem_setOf_eq,normalized_equation N K hK]

theorem no_consistent_rhs (N:X→Y) (K:Y→Z) (b:Z)
    (hb:b∉Set.range K) : ∀ x, K (N x)≠b := by
  intro x h; exact hb ⟨N x,h⟩

end Presentation

section ProofGrade
variable {U V A U' W:Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup A] [AddCommGroup U'] [AddCommGroup W]
variable (f:U→+V) (N:V→+A)

def cert (P:U→+A) (a:A) := {u:U // P u=a}

theorem original_admitted_iff (hN:Function.Injective N) (v:V) :
    (∃ u, N (f u)=N v) ↔ v∈AddMonoidHom.range f := by
  constructor
  · rintro ⟨u,hu⟩; exact ⟨u,hN hu⟩
  · rintro ⟨u,hu⟩; exact ⟨u,congrArg N hu⟩

theorem source_eq_same_iff (hN:Function.Injective N) (u u':U) :
    N (f u)=N (f u') ↔ u-u'∈f.ker := by
  rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero,hN.eq_iff]

theorem all_native_proofs_iff (hN:Function.Injective N) :
    (∀ v:V,∃ u, N (f u)=N v) ↔ Function.Surjective f := by
  constructor
  · intro h v; obtain ⟨u,hu⟩:=h v; exact ⟨u,hN hu⟩
  · intro hf v; obtain ⟨u,hu⟩:=hf v; exact ⟨u,congrArg N hu⟩

theorem source_certs_same (hN:Function.Injective N) (v:V) :
    {u:U | (N.comp f) u=N v}={u:U | f u=v} := by
  ext u; simp [hN.eq_iff]

variable (s:V→+U) (hs:∀ v, f (s v)=v)

def splitPair (u:U) : V×f.ker :=
  (f u,⟨u-s (f u),by rw [AddMonoidHom.mem_ker,map_sub,hs,sub_self]⟩)

def joinPair (v:V×f.ker) : U := s v.1+v.2.val

include hs in
theorem split_join (v:V×f.ker) : splitPair f s hs (joinPair f s v)=v := by
  have hk : f v.2.val=0 := v.2.property
  have hv : f (joinPair f s v)=v.1 := by simp [joinPair,hk,hs]
  apply Prod.ext
  · exact hv
  · apply Subtype.ext
    change joinPair f s v-s (f (joinPair f s v))=v.2.val
    rw [hv]; unfold joinPair; abel

include hs in
theorem join_split (u:U) : joinPair f s (splitPair f s hs u)=u := by
  change s (f u)+(u-s (f u))=u; abel

def splitEquiv : U ≃+ V×f.ker where
  toFun:=splitPair f s hs
  invFun:=joinPair f s
  left_inv:=join_split f s hs
  right_inv:=split_join f s hs
  map_add' u v := by
    apply Prod.ext
    · exact map_add f u v
    · apply Subtype.ext
      change u+v-s (f (u+v))=(u-s (f u))+(v-s (f v))
      rw [map_add,map_add]; abel

theorem split_commutes (u:U) : (splitEquiv f s hs u).1=f u := rfl

variable (f':U'→+V) (s':V→+U') (hs':∀ v,f' (s' v)=v) (e:f.ker≃+f'.ker)

def compareEquiv : U≃+U' :=
  (splitEquiv f s hs).trans ((AddEquiv.prodCongr (AddEquiv.refl V) e).trans (splitEquiv f' s' hs').symm)

theorem compare_commutes (u:U) : f' (compareEquiv f s hs f' s' hs' e u)=f u := by
  have he := (splitEquiv f' s' hs').apply_symm_apply ((AddEquiv.prodCongr (AddEquiv.refl V) e) (splitEquiv f s hs u))
  exact congrArg Prod.fst he

theorem compare_source (u:U) :
    N (f' (compareEquiv f s hs f' s' hs' e u))=N (f u) := by
  rw [compare_commutes f s hs f' s' hs' e]

def nativeFiberEquiv (v:V) : {u:U // f u=v} ≃ f.ker where
  toFun u := ⟨u.val-s v,by rw [AddMonoidHom.mem_ker,map_sub,u.property,hs,sub_self]⟩
  invFun w := ⟨s v+w.val,by rw [map_add,hs,w.property,add_zero]⟩
  left_inv u := Subtype.ext (by change s v+(u.val-s v)=u.val; abel)
  right_inv w := Subtype.ext (by change s v+w.val-s v=w.val; abel)

theorem fiber_difference {v:V} (u u':{u:U // f u=v}) :
    (nativeFiberEquiv f s hs v u).val-(nativeFiberEquiv f s hs v u').val=u.val-u'.val := by
  change (u.val-s v)-(u'.val-s v)=u.val-u'.val
  abel

include hs in
theorem section_change (t:V→+U) (ht:∀ v,f (t v)=v) (v:V) :
    s v-t v∈f.ker := by rw [AddMonoidHom.mem_ker,map_sub,hs,ht,sub_self]

theorem section_cocycle (t r:V→+U) (v:V) :
    (s v-t v)+(t v-r v)=s v-r v := by abel

-- The original native scalar pairing factors through the actual multiplier map.
variable (beta:V→+W)
theorem actual_scalar_grade (u:U) : (beta.comp f) u=beta (f u) := rfl

theorem retained_grade_exact {H:Type*} (P:V→H→Prop) (v:V)
    (hN:Function.Injective N) (u:U) (h:H) :
    N (f u)=N v ∧ P (f u) h ↔ f u=v ∧ P v h := by
  rw [hN.eq_iff]; constructor
  · rintro ⟨he,hp⟩; exact ⟨he,he ▸ hp⟩
  · rintro ⟨he,hp⟩; exact ⟨he,he.symm ▸ hp⟩

end ProofGrade

section Incidence
variable {V:Type*} [DecidableEq V]

def edge (u v:V) : V→ℤ := Pi.single v 1-Pi.single u 1

@[simp] theorem edge_loop (v:V) : edge v v=0 := by simp [edge]

theorem edge_reverse (u v:V) : edge v u= -edge u v := by
  unfold edge; abel

theorem edge_concat (u v w:V) : edge u v+edge v w=edge u w := by
  unfold edge; abel

theorem edge_ne {u v:V} (h:u≠v) : edge u v≠0 := by
  intro he
  have hh:=congrFun he v
  simp [edge,Ne.symm h] at hh

theorem edge_zero_iff (u v:V) : edge u v=0 ↔ u=v := by
  constructor
  · intro he; by_contra hn; exact edge_ne hn he
  · rintro rfl; exact edge_loop _

def pathSum : V→List V→V→ℤ
  | _,[] => 0
  | u,v::l => edge u v+pathSum v l

def pathEnd : V→List V→V
  | u,[] => u
  | _,v::l => pathEnd v l

theorem path_telescopes (u:V) (l:List V) : pathSum u l=edge u (pathEnd u l) := by
  induction l generalizing u with
  | nil => simp [pathSum,pathEnd]
  | cons v l ih => simp only [pathSum,pathEnd,ih]; exact edge_concat _ _ _

theorem incidence_balanced [Fintype V] (u v:V) : ∑ i:V,edge u v i=0 := by
  simp [edge,Pi.sub_apply,Finset.sum_sub_distrib,Finset.sum_pi_single']

theorem reduced_agreement [Fintype V] (root:V) (x y:V→ℤ)
    (hx:∑ v:V,x v=0) (hy:∑ v:V,y v=0)
    (he:∀ v≠root,x v=y v) : x=y := by
  funext v
  by_cases hv:v=root
  · subst v
    have hh: (∑ v∈Finset.univ.erase root,x v)=∑ v∈Finset.univ.erase root,y v := by
      apply Finset.sum_congr rfl
      intro i hi; exact he i (Finset.mem_erase.mp hi).1
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ root)] at hx hy
    rw [hh] at hx
    exact add_left_cancel (hx.trans hy.symm)
  · exact he v hv

theorem star_expansion [Fintype V] (root:V) (x:V→ℤ) (hx:∑ v:V,x v=0) :
    (∑ v∈Finset.univ.erase root,x v • edge root v)=x := by
  apply reduced_agreement root
  · simp only [Finset.sum_apply,zsmul_eq_mul,Pi.mul_apply]
    rw [Finset.sum_comm]
    simp [←Finset.mul_sum,incidence_balanced]
  · exact hx
  · intro i hi
    simp only [Finset.sum_apply,zsmul_eq_mul,Pi.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp [edge,hi]
    · intro j _ hji; simp [edge,hi,Ne.symm hji]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)).elim

end Incidence

section DifferenceIsolation
variable {V G T : Type*} [AddCommGroup V] [AddCommGroup G] [AddCommGroup T]

def diff (h:V) (f:V→G) (x:V) : G := f (x+h)-f x

def diffs : List V→(V→G)→V→G
  | [],f=>f
  | h::ts,f=>diff h (diffs ts f)

theorem diff_comm (h k:V) (f:V→G) : diff h (diff k f)=diff k (diff h f) := by
  funext x
  unfold diff
  rw [add_right_comm x h k]
  abel

theorem diff_zero (f:V→G) : diff 0 f=(fun _=>0) := by
  funext x; simp [diff]

theorem diff_zero_fn (h:V) : diff h (fun _:V=>(0:G))=(fun _=>0) := by
  funext x; simp [diff]

theorem diffs_zero_fn (s:List V) : diffs s (fun _:V=>(0:G))=(fun _=>0) := by
  induction s with
  | nil => rfl
  | cons h s ih => rw [diffs,ih,diff_zero_fn]

theorem diffs_zero_shift (s:List V) (f:V→G) (h:(0:V)∈s) :
    diffs s f=(fun _=>0) := by
  induction s with
  | nil => simp at h
  | cons t s ih =>
      rcases List.mem_cons.mp h with he|hm
      · subst t; simp only [diffs]; exact diff_zero _
      · rw [diffs,ih hm,diff_zero_fn]

theorem diff_ridge (L:V→+T) (g:T→G) (h:V) :
    diff h (fun x=>g (L x))=(fun x=>diff (L h) g (L x)) := by
  funext x; simp [diff,map_add]

theorem diffs_ridge (L:V→+T) (g:T→G) (s:List V) :
    diffs s (fun x=>g (L x))=(fun x=>diffs (s.map L) g (L x)) := by
  induction s with
  | nil => rfl
  | cons h s ih =>
      rw [diffs,List.map_cons,diffs,ih,diff_ridge]

theorem diffs_killed_ridge (L:V→+T) (g:T→G) (s:List V) (h:∃ t∈s,L t=0) :
    diffs s (fun x=>g (L x))=(fun _=>0) := by
  obtain ⟨t,ht,hz⟩:=h
  have he:(0:T)∈s.map L := List.mem_map.mpr ⟨t,ht,hz⟩
  rw [diffs_ridge,diffs_zero_shift _ _ he]

variable {I:Type*}

theorem diff_sum (S:Finset I) (g:I→V→G) (h:V) :
    diff h (fun x=>∑ i∈S,g i x)=(fun x=>∑ i∈S,diff h (g i) x) := by
  funext x; simp [diff,Finset.sum_sub_distrib]

theorem diffs_sum (S:Finset I) (g:I→V→G) (s:List V) :
    diffs s (fun x=>∑ i∈S,g i x)=(fun x=>∑ i∈S,diffs s (g i) x) := by
  induction s with
  | nil => rfl
  | cons h s ih => simp only [diffs,ih,diff_sum]

def corners : List V→V→Set V
  | [],x=>{x}
  | h::s,x=>corners s (x+h) ∪ corners s x

theorem diffs_congr_corners (s:List V) (f g:V→G) (x:V)
    (h:∀ y∈corners s x,f y=g y) :
    diffs s f x=diffs s g x := by
  induction s generalizing x with
  | nil => exact h x (by simp [corners])
  | cons t s ih =>
      have h1:=ih (x+t) (fun y hy=>h y (Or.inl hy))
      have h2:=ih x (fun y hy=>h y (Or.inr hy))
      simp only [diffs,diff,h1,h2]

theorem isolate_ridge (S:Finset I) (L:I→V→+T) (g:I→T→G)
    (p:V→G) (s:List V) (x:V) (i:I) (hi:i∈S)
    (kill:∀ j∈S,j≠i→∃ t∈s,L j t=0)
    (hp:∀ y∈corners s x,p y=∑ j∈S,g j (L j y)) :
    diffs s p x=diffs (s.map (L i)) (g i) (L i x) := by
  classical
  calc
    diffs s p x=diffs s (fun y=>∑ j∈S,g j (L j y)) x :=
      diffs_congr_corners s p _ x hp
    _ = ∑ j∈S,diffs s (fun x=>g j (L j x)) x := congrFun (diffs_sum S _ s) x
    _ = diffs s (fun x=>g i (L i x)) x := by
      apply Finset.sum_eq_single i
      · intro j hj hn
        rw [diffs_killed_ridge (L j) (g j) s (kill j hj hn)]
      · intro h; exact (h hi).elim
    _ = _ := congrFun (diffs_ridge (L i) (g i) s) x

end DifferenceIsolation

section DifferenceSequences
variable {G:Type*} [AddCommGroup G]

def forwardDelta (g:ℕ→G) (n:ℕ) := g (n+1)-g n

def deltaN : ℕ→(ℕ→G)→ℕ→G
  | 0,g=>g
  | k+1,g=>deltaN k (forwardDelta g)

theorem deltaN_zero_fn (k:ℕ) : deltaN k (fun _=>(0:G))=(fun _=>0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [deltaN]
      have he:forwardDelta (fun _=>(0:G))=(fun _=>0) := by funext n; simp [forwardDelta]
      rw [he,ih]

theorem deltaN_sub (k:ℕ) (g h:ℕ→G) :
    deltaN k (fun n=>g n-h n)=(fun n=>deltaN k g n-deltaN k h n) := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih =>
      have he: forwardDelta (fun n=>g n-h n)=(fun n=>forwardDelta g n-forwardDelta h n) := by
        funext n
        change (g (n+1)-h (n+1))-(g n-h n)=(g (n+1)-g n)-(h (n+1)-h n)
        abel
      simp only [deltaN,he,ih]

theorem constant_from_delta (g:ℕ→G) (h:∀ n,forwardDelta g n=0) (n:ℕ) :
    g n=g 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (sub_eq_zero.mp (h n)).trans ih

theorem zero_from_initial_diffs (k:ℕ) (g:ℕ→G)
    (h:∀ n,deltaN k g n=0) (hinit:∀ n<k,g n=0) :
    ∀ n,g n=0 := by
  induction k generalizing g with
  | zero => exact h
  | succ k ih =>
      have hh:∀ n,deltaN k (forwardDelta g) n=0 := h
      have hi:∀ n<k,forwardDelta g n=0 := by
        intro n hn; unfold forwardDelta
        rw [hinit _ (by omega),hinit _ (by omega),sub_self]
      have hc:=ih (forwardDelta g) hh hi
      intro n
      exact (constant_from_delta g hc n).trans (hinit 0 (by omega))

theorem recurrence_unique (k:ℕ) (g h:ℕ→G)
    (he:∀ n,deltaN k g n=deltaN k h n) (hi:∀ n<k,g n=h n) :
    g=h := by
  funext n
  apply sub_eq_zero.mp
  apply zero_from_initial_diffs k (fun i=>g i-h i) _ _ n
  · intro j; rw [deltaN_sub]; change deltaN k g j-deltaN k h j=0; rw [he,sub_self]
  · intro j hj; change g j-h j=0; rw [hi j hj,sub_self]

end DifferenceSequences

section FiniteObstruct
variable {K V W:Type*} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

theorem descent_kernel (L:V→ₗ[K] W) (c:V→ₗ[K] K) :
    (∃ g:W→ₗ[K] K,∀ x,g (L x)=c x) ↔ L.ker≤c.ker := by
  constructor
  · rintro ⟨g,hg⟩ x hx
    change L x=0 at hx
    change c x=0
    rw [←hg,hx,map_zero]
  · intro h
    have heq (x y:V) (he:L x=L y): c x=c y := by
      have hz:x-y∈L.ker := by change L (x-y)=0; rw [map_sub,he,sub_self]
      have hc:=h hz
      change c (x-y)=0 at hc
      rw [map_sub,sub_eq_zero] at hc
      exact hc
    let pick (w:L.range):V := w.property.choose
    have hp (w:L.range):L (pick w)=w.val := w.property.choose_spec
    let f:L.range→ₗ[K] K := {
      toFun:=fun w=>c (pick w)
      map_add' := fun x y=>by
        change c (pick (x+y))=c (pick x)+c (pick y)
        rw [←map_add]
        apply heq; rw [hp,map_add,hp,hp]; rfl
      map_smul' := fun a x=>by
        change c (pick (a • x))=a • c (pick x)
        rw [←map_smul]
        apply heq; rw [hp,map_smul,hp]; rfl
    }
    obtain ⟨g,hg⟩ := LinearMap.exists_extend f
    refine ⟨g,?_⟩
    intro x
    let w:L.range := ⟨L x,⟨x,rfl⟩⟩
    have hh:=congrArg (fun h: L.range→ₗ[K] K=>h w) hg
    change g (L x)=c (pick w) at hh
    exact hh.trans (heq (pick w) x (hp w))

theorem concrete_kernel_obstruct (L:V→ₗ[K] W) (c:V→ₗ[K] K)
    (h:¬∃ g:W→ₗ[K] K,∀ x,g (L x)=c x) :
    ∃ x,L x=0∧c x≠0 := by
  have hn:¬L.ker≤c.ker := fun hh=>h ((descent_kernel L c).2 hh)
  by_contra hh
  apply hn
  intro x hx
  change c x=0
  by_contra hc
  exact hh ⟨x,hx,hc⟩

end FiniteObstruct

section FiniteNativeTest
variable {K I X Y:Type*} [Field K]

def marginal (S:Finset I) (p:I→X→Y) : (X→₀K)→ₗ[K](I×Y→₀K) :=
  Finsupp.linearCombination K (fun x=>∑ i∈S,Finsupp.single (i,p i x) (1:K))

def scalar (c:X→K) : (X→₀K)→ₗ[K]K := Finsupp.linearCombination K c

theorem marginal_single (S:Finset I) (p:I→X→Y) (x:X) (a:K) :
    marginal S p (Finsupp.single x a)=a • (∑ i∈S,Finsupp.single (i,p i x) (1:K)) := by
  exact Finsupp.linearCombination_single _ _ _

theorem scalar_single (c:X→K) (x:X) (a:K) :
    scalar c (Finsupp.single x a)=a • c x := by
  exact Finsupp.linearCombination_single _ _ _

theorem native_kernel_iff (S:Finset I) (p:I→X→Y) (c:X→K) :
    (∃ g:I→Y→K,∀ x,c x=∑ i∈S,g i (p i x)) ↔
      (marginal (K:=K) S p).ker≤(scalar c).ker := by
  rw [←descent_kernel]
  constructor
  · rintro ⟨g,hg⟩
    let h:(I×Y→₀K)→ₗ[K]K := Finsupp.linearCombination K (fun y=>g y.1 y.2)
    refine ⟨h,?_⟩
    have he:h.comp (marginal S p)=scalar c := by
      apply Finsupp.lhom_ext
      intro x a
      change h (marginal S p (Finsupp.single x a))=scalar c (Finsupp.single x a)
      rw [marginal_single,scalar_single,map_smul,map_sum,hg]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi; unfold h; rw [Finsupp.linearCombination_single,one_smul]
    exact fun w=>congrArg (fun f:(X→₀K)→ₗ[K]K=>f w) he
  · rintro ⟨h,hh⟩
    refine ⟨fun i y=>h (Finsupp.single (i,y) 1),?_⟩
    intro x
    have he:=hh (Finsupp.single x 1)
    rw [marginal_single,scalar_single,one_smul,one_smul,map_sum] at he
    exact he.symm

theorem native_finite_obstruction (S:Finset I) (p:I→X→Y) (c:X→K)
    (h:¬∃ g:I→Y→K,∀ x,c x=∑ i∈S,g i (p i x)) :
    ∃ w:X→₀K,marginal S p w=0∧scalar c w≠0 := by
  apply concrete_kernel_obstruct (marginal S p) (scalar c)
  intro he
  exact h ((native_kernel_iff S p c).2 ((descent_kernel _ _).1 he))

end FiniteNativeTest

end
end NativeRecognition
