import Mathlib
open CategoryTheory Opposite
namespace NativeCoherence

section Balance
variable {C : Type*} [Category C] (A:C⥤Type*) (B:Cᵒᵖ⥤Type*)
abbrev Raw := Σ c:C,A.obj c × B.obj (op c)
def Step (r s:Raw A B): Prop :=
  ∃ (c d:C) (f:c⟶d) (a:A.obj c) (b:B.obj (op d)),
    r=⟨c,a,B.map f.op b⟩ ∧ s=⟨d,A.map f a,b⟩

def Coend := Quotient (⟨Relation.EqvGen (Step A B), Relation.EqvGen.is_equivalence _⟩ :
  Setoid (Raw A B))

theorem eqvgen_eq {X Y:Type*} {R:X→X→Prop} (e:X→Y)
    (he:∀x y,R x y→e x=e y) {x y:X} (h:Relation.EqvGen R x y) : e x=e y := by
  induction h with
  | rel x y h => exact he x y h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

variable {T:Type*} (e:Raw A B→T)
    (he:∀c d (f:c⟶d) (a:A.obj c) (b:B.obj (op d)),
      e ⟨c,a,B.map f.op b⟩=e ⟨d,A.map f a,b⟩)

include he in
theorem balanced_step {r s:Raw A B} (h:Step A B r s) : e r=e s := by
  rcases h with ⟨c,d,f,a,b,rfl,rfl⟩
  exact he c d f a b
def induced : Coend A B→T :=
  Quotient.lift e (fun _ _ h=>eqvgen_eq e (fun _ _=>balanced_step A B e he) h)
theorem induced_mk (r:Raw A B) :
    induced A B e he (Quotient.mk _ r)=e r := rfl
theorem induced_surj_iff :
    Function.Surjective (induced A B e he) ↔ Function.Surjective e := by
  constructor
  · intro h t
    obtain ⟨q,hq⟩:=h t
    obtain ⟨r,rfl⟩:=Quotient.exists_rep q
    exact ⟨r,hq⟩
  · intro h t
    obtain ⟨r,hr⟩:=h t
    exact ⟨Quotient.mk _ r,hr⟩
theorem induced_inj_iff :
    Function.Injective (induced A B e he) ↔
    ∀r s,e r=e s→Relation.EqvGen (Step A B) r s := by
  constructor
  · intro h r s hrs
    have hh:(Quotient.mk _ r:Coend A B)=Quotient.mk _ s:=h hrs
    exact Quotient.exact hh
  · intro h q q' hq
    obtain ⟨r,rfl⟩:=Quotient.exists_rep q
    obtain ⟨s,rfl⟩:=Quotient.exists_rep q'
    exact Quotient.sound (h r s hq)
theorem induced_bijective_iff :
    Function.Bijective (induced A B e he) ↔
    Function.Surjective e ∧
      (∀r s,e r=e s→Relation.EqvGen (Step A B) r s) := by
  change (_ ∧ _) ↔ _
  rw [induced_inj_iff,induced_surj_iff,and_comm]
end Balance

section CoYoneda
variable {C : Type*} [Category C] (A:C⥤Type*) (q:C)
abbrev YRaw := Σ c:C,A.obj c × (c⟶q)
def yStep (r s:YRaw A q): Prop :=
  ∃ (c d:C) (f:c⟶d) (a:A.obj c) (b:d⟶q),
    r=⟨c,a,f≫b⟩ ∧ s=⟨d,A.map f a,b⟩
def yEv (r:YRaw A q):A.obj q := A.map r.2.2 r.2.1
def yCanon (a:A.obj q):YRaw A q := ⟨q,a,𝟙 q⟩
theorem yEvCanon (a:A.obj q):yEv A q (yCanon A q a)=a := by simp [yEv,yCanon]
theorem yEvBalanced {r s:YRaw A q}(h:yStep A q r s):yEv A q r=yEv A q s := by
  rcases h with ⟨c,d,f,a,b,rfl,rfl⟩
  simp [yEv]
theorem yNormalize (r:YRaw A q):yStep A q r (yCanon A q (yEv A q r)) := by
  rcases r with ⟨c,a,f⟩
  exact ⟨c,q,f,a,𝟙 q,by simp, rfl⟩
theorem yEqvgen_iff (r s:YRaw A q):
    Relation.EqvGen (yStep A q) r s ↔ yEv A q r=yEv A q s := by
  constructor
  · exact eqvgen_eq (yEv A q) (fun _ _=>yEvBalanced A q)
  · intro h
    have hr:=Relation.EqvGen.rel _ _ (yNormalize A q r)
    have hs:=Relation.EqvGen.rel _ _ (yNormalize A q s)
    rw [h] at hr
    exact Relation.EqvGen.trans _ _ _ hr (Relation.EqvGen.symm _ _ hs)
theorem yEv_surj : Function.Surjective (yEv A q) :=
  fun a=>⟨yCanon A q a,yEvCanon A q a⟩

def YCoend := Quotient (⟨Relation.EqvGen (yStep A q),Relation.EqvGen.is_equivalence _⟩:
  Setoid (YRaw A q))
def yCoendEquiv : YCoend A q ≃ A.obj q where
  toFun := Quotient.lift (yEv A q) (fun r s h=>(yEqvgen_iff A q r s).1 h)
  invFun a := Quotient.mk _ (yCanon A q a)
  left_inv := by
    intro x
    obtain ⟨r,rfl⟩:=Quotient.exists_rep x
    exact Quotient.sound (.symm _ _ (.rel _ _ (yNormalize A q r)))
  right_inv := yEvCanon A q
end CoYoneda

section Param
variable {C D : Type*} [Category C] [Category D]
variable (Q:D→C) (P:D→Cᵒᵖ⥤Type*) 
variable (z:∀x,(P x).obj (op (Q x)))
variable (rep:∀x c,Function.Bijective (fun f:c⟶Q x=>(P x).map f.op (z x)))
variable (act:∀{x y:D},(x⟶y)→((P x)⟶(P y)))
variable (hactid:∀x,act (𝟙 x)=𝟙 (P x))
variable (hactcomp:∀{x y t:D}(f:x⟶y)(g:y⟶t),act (f≫g)=act f≫act g)
noncomputable def lift {x y:D}(f:x⟶y):Q x⟶Q y :=
  Classical.choose ((rep y (Q x)).2 ((act f).app (op (Q x)) (z x)))
theorem lift_record {x y:D}(f:x⟶y) :
    (P y).map (lift Q P z rep act f).op (z y)=(act f).app (op (Q x)) (z x) :=
  Classical.choose_spec ((rep y (Q x)).2 _)
theorem lift_unique {x y:D}(f:x⟶y)(g:Q x⟶Q y)
    (hg:(P y).map g.op (z y)=(act f).app (op (Q x)) (z x)) :
    g=lift Q P z rep act f :=
  (rep y (Q x)).1 (hg.trans (lift_record Q P z rep act f).symm)
include hactid in
theorem lift_id (x:D):lift Q P z rep act (𝟙 x)=𝟙 (Q x) := by
  symm
  apply lift_unique Q P z rep act
  simp [hactid]
include hactcomp in
theorem lift_comp {x y t:D}(f:x⟶y)(g:y⟶t):
    lift Q P z rep act (f≫g)=lift Q P z rep act f≫lift Q P z rep act g := by
  symm
  apply lift_unique Q P z rep act
  have hn := congrFun ((act g).naturality (lift Q P z rep act f).op) (z y)
  simp only [op_comp,Functor.map_comp,types_comp_apply,lift_record] 
  simp only [types_comp_apply] at hn
  rw [←hn]
  simp [lift_record,hactcomp]
end Param

section Generator
variable {X Y:Type*} (f:X→Y) (g:Y→X)
theorem inverse_if_generates {C:Type*}(a:C→X)(b:C→Y)
    (ha:Function.Surjective a)(hb:Function.Surjective b)
    (h₁:∀c,g (f (a c))=a c)(h₂:∀c,f (g (b c))=b c):
    Function.Bijective f := by
  refine ⟨?_,?_⟩
  · intro x y h
    obtain ⟨c,rfl⟩:=ha x
    obtain ⟨d,rfl⟩:=ha y
    simpa [h₁] using congrArg g h
  · intro y
    obtain ⟨c,rfl⟩:=hb y
    exact ⟨g (b c),h₂ c⟩
end Generator


section ActualBalance
variable {C E D:Type*} [Category C] [Category E] [Category D]
variable (J:C⥤E) (A:E⥤D) {u:E} {v y:D} (a:A.obj u⟶v)
theorem actual_cone_balanced {c d:C} (h:c⟶d)
    (f:y⟶A.obj (J.obj c)) (g:J.obj d⟶u) :
    f≫A.map (J.map h≫g)≫a = (f≫A.map (J.map h))≫A.map g≫a := by
  simp [Functor.map_comp,Category.assoc]

theorem actual_cone_identity {c:C} (f:y⟶A.obj (J.obj c)) :
    f≫A.map (𝟙 (J.obj c))=f := by simp

end ActualBalance

section Products
variable {I:Type*} {A B:I→Type*} (f:∀i,A i→B i)
def prodMap (x:∀i,A i) :∀i,B i := fun i=>f i (x i)
theorem prod_surj_of_all (h:∀i,Function.Surjective (f i)) :
    Function.Surjective (prodMap f) := by
  classical
  intro y
  choose x hx using fun i=>h i (y i)
  exact ⟨x,funext hx⟩
theorem prod_inj_of_all (h:∀i,Function.Injective (f i)) :
    Function.Injective (prodMap f) := by
  intro x y he
  exact funext (fun i=>h i (congrFun he i))
theorem prod_surj_to_components (hn:∀i,Nonempty (B i))
    (hs:Function.Surjective (prodMap f)) :
    ∀i,Function.Surjective (f i) := by
  classical
  intro i b
  let y:=fun i=>Classical.choice (hn i)
  let y':=Function.update y i b
  obtain ⟨x,hx⟩:=hs y'
  exact ⟨x i,by simpa [prodMap,y'] using congrFun hx i⟩
theorem prod_inj_to_components (hn:∀i,Nonempty (A i))
    (hs:Function.Injective (prodMap f)) :
    ∀i,Function.Injective (f i) := by
  classical
  intro i a b he
  let x:=fun i=>Classical.choice (hn i)
  let x₁:=Function.update x i a
  let x₂:=Function.update x i b
  have hh:prodMap f x₁=prodMap f x₂:=by
    funext j
    by_cases h:j=i
    · subst j;simpa [prodMap,x₁,x₂] using he
    · simp [prodMap,x₁,x₂,h]
  simpa [x₁,x₂] using congrFun (hs hh) i
theorem nonempty_source_of_surj (hn:∀i,Nonempty (B i))
    (hs:Function.Surjective (prodMap f)) : ∀i,Nonempty (A i) := by
  classical
  obtain ⟨x,_⟩:=hs (fun i=>Classical.choice (hn i))
  exact fun i=>⟨x i⟩
theorem bijective_on_viable :
    Function.Bijective (prodMap f) ↔
      ((∀i,Nonempty (B i)) → ∀i,Function.Bijective (f i)) := by
  constructor
  · intro h hn i
    exact ⟨prod_inj_to_components f (nonempty_source_of_surj f hn h.2) h.1 i,
      prod_surj_to_components f hn h.2 i⟩
  · intro h
    by_cases hn:∀i,Nonempty (B i)
    · exact ⟨prod_inj_of_all f (fun i=>(h hn i).1),
       prod_surj_of_all f (fun i=>(h hn i).2)⟩
    · have neB:¬Nonempty (∀i,B i):=fun ⟨x⟩=>hn (fun i=>⟨x i⟩)
      have neA:¬Nonempty (∀i,A i):=fun ⟨x⟩=>neB ⟨prodMap f x⟩
      exact ⟨fun x _ _=>False.elim (neA ⟨x⟩),fun y=>False.elim (neB ⟨y⟩)⟩
end Products

section Whole
variable {S I:Type*} {A B:S→I→Type*} (f:∀s i,A s i→B s i)
def wholeMap (x:Σs:S,∀i,A s i):Σs:S,∀i,B s i :=⟨x.1,prodMap (f x.1) x.2⟩
theorem whole_bijective_iff :
    Function.Bijective (wholeMap f) ↔ ∀s,Function.Bijective (prodMap (f s)) := by
  constructor
  · intro h s
    constructor
    · intro x y hh
      have he:wholeMap f ⟨s,x⟩=wholeMap f ⟨s,y⟩:=by simp [wholeMap,hh]
      simpa using h.1 he
    · intro y
      obtain ⟨⟨s',x⟩,he⟩:=h.2 ⟨s,y⟩
      have hs:s'=s:=congrArg Sigma.fst he
      subst s'
      exact ⟨x,by simpa [wholeMap] using he⟩
  · intro h
    constructor
    · rintro ⟨s,x⟩ ⟨s',y⟩ he
      have hs:s=s':=congrArg Sigma.fst he
      subst s'
      have hh:prodMap (f s) x=prodMap (f s) y:=by simpa [wholeMap] using he
      simp [(h s).1 hh]
    · rintro ⟨s,y⟩
      obtain ⟨x,hx⟩:=(h s).2 y
      exact ⟨⟨s,x⟩,by simp [wholeMap,hx]⟩
theorem whole_viable_iff :
    Function.Bijective (wholeMap f) ↔
      ∀s, (∀i,Nonempty (B s i)) → ∀i,Function.Bijective (f s i) := by
  rw [whole_bijective_iff]
  exact forall_congr' (fun s=>bijective_on_viable (f s))
end Whole

section Tag
variable {I:Type*} (V:I→Prop)
def Tag := {b:Bool // b=false ∨ ∀i,V i}
def CTag := Σ b:Bool,∀i:I,{t:Bool//(t=false∨V i) ∧ t=b}
def toTag (b:CTag V):Tag V := ⟨b.1,by
  cases hb:b.1 with
  | false => exact Or.inl rfl
  | true =>
    apply Or.inr
    intro i
    have hi: ((b.2 i).1=false∨V i) := (b.2 i).2.1
    rcases hi with h|h
    · have e:=((b.2 i).2.2).symm.trans h
      simp [hb] at e
    · exact h⟩
def fromTag (b:Tag V):CTag V :=
  ⟨b.1,fun i=>⟨b.1, b.2.elim Or.inl (fun h=>Or.inr (h i)),rfl⟩⟩
theorem tag_left (b:Tag V):toTag V (fromTag V b)=b := by
  apply Subtype.ext
  rfl
theorem tag_right (c:CTag V):fromTag V (toTag V c)=c := by
  rcases c with ⟨b,f⟩
  change (⟨b,_⟩:CTag V)=⟨b,f⟩
  apply congrArg (Sigma.mk b)
  funext i
  apply Subtype.ext
  exact (f i).2.2.symm
def tagEquiv : CTag V ≃ Tag V :=⟨toTag V,fromTag V,tag_right V,tag_left V⟩
def zeroTag :Tag V :=⟨false,Or.inl rfl⟩
theorem tag_singleton_iff :
    Subsingleton (Tag V) ↔ ¬ ∀i,V i := by
  constructor
  · intro h hv
    have he:zeroTag V=⟨true,Or.inr hv⟩:=h.elim _ _
    have hh:=congrArg Subtype.val he
    contradiction
  · intro h
    constructor
    intro a b
    have ha:a.1=false:=a.2.elim id (fun hv=>False.elim (h hv))
    have hb:b.1=false:=b.2.elim id (fun hv=>False.elim (h hv))
    exact Subtype.ext (ha.trans hb.symm)
theorem all_proper_fail_to_see (h:∃i,¬V i) :
    Subsingleton (CTag V) := by
  have hh:¬∀i,V i := fun hv=>let ⟨i,hi⟩:=h;hi (hv i)
  let inst:Subsingleton (Tag V):=(tag_singleton_iff V).2 hh
  exact ⟨fun x y=>(tagEquiv V).injective (Subsingleton.elim _ _)⟩
theorem all_upgrade_distinct (h:∀i,V i) : ¬Subsingleton (CTag V) := by
  intro hs
  have ht:Subsingleton (Tag V):=⟨fun x y=>(tagEquiv V).symm.injective (hs.elim _ _)⟩
  exact ((tag_singleton_iff V).1 ht) h
theorem proper_upgrade_map_exact (h:∃i,¬V i) :
    Function.Bijective (fun _:Unit=>fromTag V (zeroTag V)) := by
  have hs:=all_proper_fail_to_see V h
  exact ⟨fun x y _=>Subsingleton.elim _ _,fun c=>⟨(),hs.elim _ _⟩⟩
theorem joint_upgrade_map_not_exact (h:∀i,V i) :
    ¬Function.Surjective (fun _:Unit=>fromTag V (zeroTag V)) := by
  intro hs
  have hsub:Subsingleton (CTag V):=⟨fun x y=>by
    obtain ⟨a,ha⟩:=hs x
    obtain ⟨b,hb⟩:=hs y
    exact ha.symm.trans hb⟩
  exact all_upgrade_distinct V h hsub
end Tag

section Associator
def omega (a b c:ZMod 2):ZMod 2 := a*b*c
theorem omega_normalized (a b:ZMod 2):
    omega 0 a b=0 ∧ omega a 0 b=0 ∧ omega a b 0=0 := by simp [omega]
theorem omega_cocycle (a b c d:ZMod 2):
    omega b c d - omega (a+b) c d + omega a (b+c) d -
      omega a b (c+d) + omega a b c=0 := by
  unfold omega
  ring
theorem no_normalized_primitive (β:ZMod 2→ZMod 2→ZMod 2)
    (h₀:∀a,β 0 a=0) (h₁:∀a,β a 0=0) :
    ¬∀a b c,β b c - β (a+b) c + β a (b+c) - β a b=omega a b c := by
  intro h
  have ht:=h 1 1 1
  have he:(1:ZMod 2)+1=0:=by decide
  rw [he,h₀,h₁] at ht
  simp [omega] at ht
end Associator


section NatGenerators
universe w
variable {C:Type*} [Category C] {P Q:Cᵒᵖ⥤Type w}
variable {I:Type*} (G:I→C) (x:∀i,P.obj (op (G i)))
variable (cv:∀(c:C)(z:P.obj (op c)),∃(i:I)(h:c⟶G i),P.map h.op (x i)=z)

include cv in
theorem nat_eq_on_generators (u v:P⟶Q)
    (he:∀i,u.app (op (G i)) (x i)=v.app (op (G i)) (x i)) :
    ∀c (z:P.obj (op c)),u.app (op c) z=v.app (op c) z := by
  intro c z
  obtain ⟨i,h,hh⟩:=cv c z
  rw [←hh]
  have hu:=congrFun (u.naturality h.op) (x i)
  have hv:=congrFun (v.naturality h.op) (x i)
  simp only [types_comp_apply] at hu hv
  rw [hu,hv,he i]

include cv in
theorem nat_eq_of_generators (u v:P⟶Q)
    (he:∀i,u.app (op (G i)) (x i)=v.app (op (G i)) (x i)) : u=v := by
  ext c z
  exact nat_eq_on_generators G x cv u v he (unop c) z

variable {J:Type*} (H:J→C) (y:∀j,Q.obj (op (H j)))
variable (cw:∀(c:C)(z:Q.obj (op c)),∃(i:J)(h:c⟶H i),Q.map h.op (y i)=z)

include cv cw in
theorem inverse_gen_test (u:P⟶Q)(v:Q⟶P)
    (he:∀i,v.app (op (G i)) (u.app (op (G i)) (x i))=x i)
    (hf:∀j,u.app (op (H j)) (v.app (op (H j)) (y j))=y j):
    u≫v=𝟙 P ∧ v≫u=𝟙 Q := by
  constructor
  · apply nat_eq_of_generators G x cv
    intro i
    exact he i
  · apply nat_eq_of_generators H y cw
    intro j
    exact hf j
end NatGenerators

section Family
variable {C:Type*} [Category C] {I J K:Type*}
variable {G:I→C} {H:J→C} {V:K→C}
abbrev FamTerm (G:I→C)(c:C):=Σ i,c⟶G i
def famMap (σ:I→J)(u:∀i,G i⟶H (σ i))(c:C)(x:FamTerm G c):FamTerm H c :=
  ⟨σ x.1,x.2≫u x.1⟩
theorem fam_identity (c:C)(x:FamTerm G c):
    famMap (H:=G) id (fun i=>𝟙 (G i)) c x=x := by
  rcases x with ⟨i,h⟩
  simp [famMap]
theorem fam_composition (σ:I→J)(τ:J→K)
    (u:∀i,G i⟶H (σ i))(v:∀j,H j⟶V (τ j))(c:C)(x:FamTerm G c):
    famMap τ v c (famMap σ u c x)=famMap (τ∘σ) (fun i=>u i≫v (σ i)) c x := by
  simp [famMap,Category.assoc]
theorem fam_pointwise_surj_indices (σ:I→J)(u:∀i,G i⟶H (σ i))
    (hs:∀c,Function.Surjective (famMap σ u c)) : Function.Surjective σ := by
  intro j
  obtain ⟨⟨i,f⟩,he⟩:=hs (H j) ⟨j,𝟙 (H j)⟩
  exact ⟨i,congrArg Sigma.fst he⟩
theorem fam_inverse_indices (σ:I→J)(τ:J→I)
    (u:∀i,G i⟶H (σ i))(v:∀j,H j⟶G (τ j))
    (h:∀c x,famMap τ v c (famMap σ u c x)=x)
    (hh:∀c x,famMap σ u c (famMap τ v c x)=x):
    Function.Bijective σ := by
  have le:Function.LeftInverse τ σ:=fun i=>congrArg Sigma.fst (h (G i) ⟨i,𝟙 (G i)⟩)
  have ri:Function.RightInverse τ σ:=fun j=>congrArg Sigma.fst (hh (H j) ⟨j,𝟙 (H j)⟩)
  exact ⟨le.injective,ri.surjective⟩
end Family

section Unit
def nativeUnit {X A:Type*}(x:X):A→X×A:=fun a=>(x,a)
theorem native_unit_not_surj (x:Unit) :
    ¬Function.Surjective (nativeUnit (X:=Unit) (A:=Bool)) := by
  intro h
  obtain ⟨z,hz⟩:=h (fun _=>(x,false))
  have e:=congrFun (congrArg id hz) true
  have e': true=false:=congrArg Prod.snd e
  contradiction
end Unit
end NativeCoherence
