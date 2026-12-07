import Mathlib
open CategoryTheory
namespace LawReconstruction

section CoRepresented
variable {C:Type*} [Category C] {P Q R:C}
variable (op:∀X:C,(P⟶X)→(Q⟶X))
variable (hn:∀{X Y:C}(f:X⟶Y)(g:P⟶X),op Y (g≫f)=op X g≫f)
def definingArrow : Q⟶P := op P (𝟙 P)
include hn in
theorem operation_is_term {X:C}(g:P⟶X):
    op X g=definingArrow op≫g := by
  simpa [definingArrow] using hn g (𝟙 P)
theorem term_unique (a b:Q⟶P)
    (h:∀X:C,∀g:P⟶X,a≫g=b≫g):a=b := by
  simpa using h P (𝟙 P)
theorem term_equality_iff (a b:Q⟶P):
    (∀X:C,∀g:P⟶X,a≫g=b≫g)↔a=b :=
  ⟨term_unique a b,fun he _ _=>by rw [he]⟩
theorem term_comp (a:Q⟶P)(b:R⟶Q){X:C}(g:P⟶X):
    b≫(a≫g)=(b≫a)≫g := by simp [Category.assoc]
theorem term_identity {X:C}(g:P⟶X):(𝟙 P)≫g=g := by simp

variable (v:∀X:C,(Q⟶X)→(P⟶X))
variable (hv:∀{X Y:C}(f:X⟶Y)(g:Q⟶X),v Y (g≫f)=v X g≫f)
include hn hv in
theorem represented_inverse
    (h:∀X g,v X (op X g)=g)
    (h':∀X g,op X (v X g)=g) :
    definingArrow v≫definingArrow op=𝟙 P ∧
      definingArrow op≫definingArrow v=𝟙 Q := by
  constructor
  · have hh:=h P (𝟙 P)
    rw [operation_is_term op hn,operation_is_term v hv] at hh
    simpa [Category.assoc] using hh
  · have hh:=h' Q (𝟙 Q)
    rw [operation_is_term v hv,operation_is_term op hn] at hh
    simpa [Category.assoc] using hh
end CoRepresented

section UnitGuard
variable {A B:Type*} [Category A] [Category B]
variable {L:A⥤B} {R:B⥤A} (adj:L⊣R)
theorem unit_map_homEquiv {X Y:A}(f:X⟶Y):
    adj.homEquiv X (L.obj Y) (L.map f)=f≫adj.unit.app Y := by
  rw [Adjunction.homEquiv_unit]
  exact (adj.unit.naturality f).symm
theorem map_equal_iff_unit {X Y:A}(f g:X⟶Y):
    L.map f=L.map g ↔ f≫adj.unit.app Y=g≫adj.unit.app Y := by
  constructor
  · intro h
    simpa only [unit_map_homEquiv adj] using congrArg (adj.homEquiv X (L.obj Y)) h
  · intro h
    apply (adj.homEquiv X (L.obj Y)).injective
    simpa only [unit_map_homEquiv adj] using h
theorem map_inj_iff_unit {X Y:A}:
    Function.Injective (fun f:X⟶Y=>L.map f) ↔
    Function.Injective (fun f:X⟶Y=>f≫adj.unit.app Y) := by
  constructor
  · intro h f g he
    exact h ((map_equal_iff_unit adj f g).2 he)
  · intro h f g he
    exact h ((map_equal_iff_unit adj f g).1 he)
theorem map_surj_iff_unit {X Y:A}:
    Function.Surjective (fun f:X⟶Y=>L.map f) ↔
    Function.Surjective (fun f:X⟶Y=>f≫adj.unit.app Y) := by
  constructor
  · intro h g
    obtain ⟨f,hf⟩:=h ((adj.homEquiv X (L.obj Y)).symm g)
    refine ⟨f,?_⟩
    change L.map f=(adj.homEquiv X (L.obj Y)).symm g at hf
    change f≫adj.unit.app Y=g
    rw [←unit_map_homEquiv adj f,hf,Equiv.apply_symm_apply]
  · intro h g
    obtain ⟨f,hf⟩:=h (adj.homEquiv X (L.obj Y) g)
    refine ⟨f,(adj.homEquiv X (L.obj Y)).injective ?_⟩
    change f≫adj.unit.app Y=adj.homEquiv X (L.obj Y) g at hf
    rw [unit_map_homEquiv adj f,hf]
theorem map_bij_iff_unit {X Y:A}:
    Function.Bijective (fun f:X⟶Y=>L.map f) ↔
    Function.Bijective (fun f:X⟶Y=>f≫adj.unit.app Y) :=
  and_congr (map_inj_iff_unit adj) (map_surj_iff_unit adj)
theorem faithful_unit_iff :
    (∀(X Y:A),Function.Injective (fun f:X⟶Y=>L.map f)) ↔
      (∀(Y:A),Mono (adj.unit.app Y)) := by
  constructor
  · intro h Y
    exact ⟨fun f g e=>(map_inj_iff_unit adj).1 (h _ Y) e⟩
  · intro h X Y
    letI : Mono (adj.unit.app Y) :=h Y
    exact (map_inj_iff_unit adj).2 (fun f g e=>(cancel_mono _).1 e)
end UnitGuard

section Fix
variable {A B:Type*} (e:A→A) (f:B→B)
def Fix (e:A→A):Type _ := {a:A//e a=a}
variable (he:∀a,e (e a)=e a) (hf:∀b,f (f b)=f b)
def proj (a:A):Fix e:=⟨e a,he a⟩
theorem proj_fixed (a:Fix e):proj e he a.1=a:=Subtype.ext a.2
include he in
theorem fixed_image (a:A):(∃b,e b=a)↔e a=a := by
  constructor
  · rintro ⟨b,rfl⟩;exact he b
  · intro h;exact ⟨a,h⟩
def Compatible (u:A→B):Prop:=∀a,f (u a)=u a ∧ u (e a)=u a
def toFixMap (u:A→B)(hu:Compatible e f u):Fix e→Fix f :=
  fun a=>⟨u a.1,(hu a.1).1⟩
def fromFixMap (v:Fix e→Fix f):A→B:=fun a=>(v (proj e he a)).1
theorem lift_compatible (v:Fix e→Fix f):
    Compatible e f (fromFixMap e f he v) := by
  intro a
  constructor
  · exact (v (proj e he a)).2
  · unfold fromFixMap
    have h:proj e he (e a)=proj e he a:=Subtype.ext (he a)
    rw [h]
theorem restrict_lift (v:Fix e→Fix f):
    toFixMap e f (fromFixMap e f he v) (lift_compatible e f he v)=v := by
  funext a
  apply Subtype.ext
  simp [toFixMap,fromFixMap,proj_fixed e he a]
theorem lift_restrict (u:A→B)(hu:Compatible e f u):
    fromFixMap e f he (toFixMap e f u hu)=u := by
  funext a
  exact (hu a).2
def fixedMapEquiv : {u:A→B//Compatible e f u}≃(Fix e→Fix f) where
  toFun t:=toFixMap e f t.1 t.2
  invFun v:=⟨fromFixMap e f he v,lift_compatible e f he v⟩
  left_inv t:=Subtype.ext (lift_restrict e f he t.1 t.2)
  right_inv:=restrict_lift e f he

include he in
theorem fixed_mark_unique (u v:A→B)(hu:Compatible e f u)(hv:Compatible e f v)
    (h:toFixMap e f u hu=toFixMap e f v hv):u=v := by
  have hh:=congrArg (fromFixMap e f he) h
  simpa only [lift_restrict] using hh
end Fix


section ProCounter
def EventuallyBase {X:Type*}(f:ℕ→X):Prop := ∃N,∀n≥N,f n=f 0
def Bounded (X:Type*) := {f:ℕ→X//EventuallyBase f}
def bMap {X Y:Type*}(g:X→Y)(f:Bounded X):Bounded Y :=
  ⟨g∘f.1,by
    obtain ⟨N,hN⟩:=f.2
    exact ⟨N,fun n hn=>congrArg g (hN n hn)⟩⟩
theorem bMap_comp {X Y Z:Type*}(f:X→Y)(g:Y→Z)(x:Bounded X):
    bMap g (bMap f x)=bMap (g∘f) x := rfl
theorem bMap_identity {X:Type*}(x:Bounded X):bMap id x=x:=rfl
def bConst {X:Type*}(x:X):Bounded X:=⟨fun _=>x,⟨0,fun _ _=>rfl⟩⟩
theorem bConst_inj {X:Type*}:Function.Injective (@bConst X) := by
  intro x y h
  exact congrFun (congrArg Subtype.val h) 0

def bPair {X Y:Type*}(a:Bounded X)(b:Bounded Y):Bounded (X×Y) :=
  ⟨fun n=>(a.1 n,b.1 n),by
    obtain ⟨N,hN⟩:=a.2
    obtain ⟨M,hM⟩:=b.2
    exact ⟨max N M,fun n hn=>by
      change (a.1 n,b.1 n)=(a.1 0,b.1 0)
      rw [hN n (le_trans (le_max_left _ _) hn),hM n (le_trans (le_max_right _ _) hn)]⟩⟩
theorem bPair_fst {X Y:Type*}(a:Bounded X)(b:Bounded Y):
    bMap Prod.fst (bPair a b)=a:=rfl
theorem bPair_snd {X Y:Type*}(a:Bounded X)(b:Bounded Y):
    bMap Prod.snd (bPair a b)=b:=rfl
theorem bPair_eta {X Y:Type*}(z:Bounded (X×Y)):
    bPair (bMap Prod.fst z) (bMap Prod.snd z)=z:=rfl
def bProductEquiv {X Y:Type*}:Bounded (X×Y)≃Bounded X×Bounded Y where
  toFun z:=(bMap Prod.fst z,bMap Prod.snd z)
  invFun z:=bPair z.1 z.2
  left_inv:=bPair_eta
  right_inv:=by rintro ⟨a,b⟩;rfl

theorem bTerminal : Subsingleton (Bounded Unit):=⟨fun _ _=>Subtype.ext (funext fun _=>Subsingleton.elim _ _)⟩

def EqCarrier {X Y:Type*}(f g:X→Y):= {x:X//f x=g x}
def bEqualizer {X Y:Type*}(f g:X→Y)(x:Bounded X)(h:bMap f x=bMap g x):
    Bounded (EqCarrier f g):=
  ⟨fun n=>⟨x.1 n,congrFun (congrArg Subtype.val h) n⟩,by
    obtain ⟨N,hN⟩:=x.2
    exact ⟨N,fun n hn=>Subtype.ext (hN n hn)⟩⟩
theorem bEqualizer_val {X Y:Type*}(f g:X→Y)(x:Bounded X)(h:bMap f x=bMap g x):
    bMap Subtype.val (bEqualizer f g x h)=x:=rfl
theorem bEqualizer_reflect {X Y:Type*}(f g:X→Y)(x:Bounded (EqCarrier f g)):
    bMap f (bMap Subtype.val x)=bMap g (bMap Subtype.val x) := by
  apply Subtype.ext
  exact funext (fun n=>(x.1 n).2)
def bEqEquiv {X Y:Type*}(f g:X→Y):
    Bounded (EqCarrier f g)≃{x:Bounded X//bMap f x=bMap g x} where
  toFun x:=⟨bMap Subtype.val x,bEqualizer_reflect f g x⟩
  invFun x:=bEqualizer f g x.1 x.2
  left_inv:=by intro x; rfl
  right_inv:=by intro x; rfl

def spike (k:ℕ):Bounded Bool :=
  ⟨fun n=>n==k+1,by
    refine ⟨k+2,?_⟩
    intro n hn
    have ha:¬n=k+1:=by omega
    simp [ha]⟩
theorem spike_base (k:ℕ):(spike k).1 0=false:=by simp [spike]
theorem spike_peak (k:ℕ):(spike k).1 (k+1)=true:=by simp [spike]
def bCountableMap (z:Bounded (ℕ→Bool)):ℕ→Bounded Bool :=
  fun k=>bMap (fun a=>a k) z
theorem bCountable_missing : ¬Function.Surjective bCountableMap := by
  intro h
  obtain ⟨z,hz⟩:=h spike
  obtain ⟨N,hN⟩:=z.2
  have hN' := congrFun (hN (N+1) (by omega)) N
  have he:=congrArg Subtype.val (congrFun hz N)
  have h1:=congrFun he (N+1)
  have h0:=congrFun he 0
  have hb : (spike N).1 (N+1)=(spike N).1 0:=h1.symm.trans (hN'.trans h0)
  rw [spike_peak,spike_base] at hb
  contradiction

theorem bNoRepresenter {P:Type u}
    (rep:∀X:Type,(P→X)≃Bounded X)
    (hn:∀(X Y:Type)(f:X→Y)(g:P→X),rep Y (f∘g)=bMap f (rep X g)):False := by
  apply bCountable_missing
  intro seq
  let t: P→ℕ→Bool:=fun p k=>(rep Bool).symm (seq k) p
  refine ⟨rep (ℕ→Bool) t,?_⟩
  funext k
  change bMap (fun a:ℕ→Bool=>a k) (rep (ℕ→Bool) t)=seq k
  rw [←hn]
  change rep Bool ((rep Bool).symm (seq k))=seq k
  simp

end ProCounter

section Scalar
variable {K:Type*} [Field K] (σ τ:K≃+*K)
variable (f:K→K)
variable (hlin:∀a x,f (σ a*x)=τ a*f x)
variable (hnat:∀a x,f (a*x)=a*f x)
include hnat in
theorem scalar_map_formula (x:K):f x=x*f 1 := by
  simpa using hnat x 1
include hlin hnat in
theorem twist_equal_of_nonzero (h:f 1≠0):σ=τ := by
  ext a
  have he:f (σ a)=τ a*f 1:=by simpa only [mul_one] using hlin a 1
  rw [scalar_map_formula f hnat (σ a)] at he
  exact mul_right_cancel₀ h he
include hlin hnat in
theorem twist_compare_zero (h:σ≠τ):∀x,f x=0 := by
  have h0:f 1=0:=by
    by_contra hf
    exact h (twist_equal_of_nonzero σ τ f hlin hnat hf)
  intro x
  rw [scalar_map_formula f hnat x,h0,mul_zero]
include hlin hnat in
theorem twist_compare_nonbijective (h:σ≠τ):¬Function.Bijective f := by
  intro hb
  have hz:=twist_compare_zero σ τ f hlin hnat h
  have e: (0:K)=1:=hb.1 ((hz 0).trans (hz 1).symm)
  exact zero_ne_one e
include hnat in
theorem anchored_scalar_map (h:f 1=1):f=id := by
  funext x
  change f x=x
  rw [scalar_map_formula f hnat x,h,mul_one]
theorem fixed_scalar_anchor (D:Set K)
    (h:∀d∈D,σ d=τ d) (d:K)(hd:d∈D):σ d=τ d := h d hd
theorem scalar_composition_formula (a b:K)(h:∀x,f x=x*a)
    (g:K→K)(hg:∀x,g x=x*b)(x:K):
    g (f x)=x*(a*b) := by simp [h,hg,mul_assoc]
end Scalar

section Torsion
theorem torsion_two_map_zero (f:ZMod 2→+ℚ)(x:ZMod 2):f x=0 := by
  have h2:(2:ZMod 2)=0:=by decide
  have hx:x+x=0:=by
    calc
      x+x=2*x:=by ring
      _=0:=by rw [h2,zero_mul]
  have hh:f x+f x=0:=by rw [←map_add,hx,map_zero]
  linarith
theorem torsion_two_map_not_inj (f:ZMod 2→+ℚ):¬Function.Injective f := by
  intro h
  have he:(0:ZMod 2)=1:=h ((torsion_two_map_zero f 0).trans (torsion_two_map_zero f 1).symm)
  exact zero_ne_one he
theorem integer_generator_reflect (a b:ℤ)(h:(a:ℚ)=(b:ℚ)):a=b:=by exact_mod_cast h
theorem law_coeff_reflection {ι:Type*} [Fintype ι] [DecidableEq ι]
    (a b:ι→ℤ)(h:∀x:ι→ℚ,∑i,(a i:ℚ)*x i=∑i,(b i:ℚ)*x i):a=b := by
  funext i
  have hh:=h (fun j=>if j=i then 1 else 0)
  simp [mul_ite] at hh
  exact hh
end Torsion


section ProbeGuard
variable {A B:Type*} [Category A] [Category B] {L:A⥤B} {R:B⥤A} (adj:L⊣R)
variable {I:Type*} (G:I→A)
variable (sep:∀(X Y:A)(u v:X⟶Y),(∀i(f:G i⟶X),f≫u=f≫v)→u=v)
include sep in
theorem faithfulness_probe (h:∀(i:I)(Y:A),Function.Injective (fun f:G i⟶Y=>L.map f)) :
    ∀(X Y:A),Function.Injective (fun f:X⟶Y=>L.map f) := by
  intro X Y u v he
  apply sep X Y u v
  intro i f
  apply h i Y
  simp [he]
include sep in
theorem unit_guard_probe
    (h:∀(i:I)(Y:A),Function.Injective (fun f:G i⟶Y=>f≫adj.unit.app Y)) :
    ∀Y:A,Mono (adj.unit.app Y) := by
  apply (faithful_unit_iff adj).1
  apply faithfulness_probe G sep
  intro i Y
  exact (map_inj_iff_unit adj).2 (h i Y)

theorem actual_unit_inj_to_map {X Y:A}
    (h:Function.Injective (fun f:X⟶Y=>f≫adj.unit.app Y)) :
    ∀f g:X⟶Y,L.map f=L.map g→f=g :=
  fun _ _ he=>(map_inj_iff_unit adj).2 h he

theorem unit_context_records {X Y:A} :
    Function.Bijective (fun f:X⟶Y=>f≫adj.unit.app Y) ↔
    Function.Bijective (fun f:X⟶Y=>L.map f) := (map_bij_iff_unit adj).symm
end ProbeGuard

section Comp
variable {C D E:Type*} [Category C] [Category D] [Category E]
variable {L:C⥤D} {R:D⥤C} {L':D⥤E} {R':E⥤D}
variable (adj:L⊣R) (adj':L'⊣R')
def composedRepresenter (P:C)(X:E) :
    (L'.obj (L.obj P)⟶X)≃(P⟶R.obj (R'.obj X)) :=
  (adj'.homEquiv _ _).trans (adj.homEquiv _ _)
theorem composed_rep_value {P:C}{X:E}(x:L'.obj (L.obj P)⟶X) :
    composedRepresenter adj adj' P X x=adj.homEquiv _ _ (adj'.homEquiv _ _ x):=rfl
theorem composed_rep_inverse {P:C}{X:E}(x:P⟶R.obj (R'.obj X)) :
    (composedRepresenter adj adj' P X).symm x=
      (adj'.homEquiv _ _).symm ((adj.homEquiv _ _).symm x):=rfl
end Comp

section FixedComposition
variable {A B C:Type*} (e:A→A)(f:B→B)(g:C→C)
theorem compatible_comp (u:A→B)(v:B→C)
    (hu:Compatible e f u)(hv:Compatible f g v) : Compatible e g (v∘u) :=
  fun a=>⟨(hv (u a)).1,by change v (u (e a))=v (u a);rw [(hu a).2]⟩
theorem fixed_comp (u:A→B)(v:B→C)(hu:Compatible e f u)(hv:Compatible f g v) :
    toFixMap e g (v∘u) (compatible_comp e f g u v hu hv)=
      toFixMap f g v hv∘toFixMap e f u hu := rfl
end FixedComposition

end LawReconstruction
