import Mathlib
open CategoryTheory
namespace SharedPresentation
universe u v w z
section Grade
variable {O : Type u} {V : Type v} [CompleteLattice V]
variable (mul : V → V → V) (e : V)
variable (R : O → O → V)
def Profile (z : O → V) : Prop :=
  ∀ x y, mul (R x y) (z y) ≤ z x
def Sharp (N : Set (O → V)) : Set (O → V) :=
  {z | z ∈ N ∧ Profile mul R z}
def Col (y : O) : O → V := fun x => R x y
def delta (y : O) [DecidableEq O] : O → V := fun x => if x = y then e else ⊥
def J (D : Set (O → V)) (z : O → V) : O → V := sInf {w | w ∈ D ∧ z ≤ w}
theorem profile_of_col
    (htrans : ∀ x y z, mul (R x y) (R y z) ≤ R x z) (z : O) :
    Profile mul R (Col R z) := fun x y => htrans x y z
theorem sharp_of_col (N : Set (O → V))
    (htrans : ∀ x y z, mul (R x y) (R y z) ≤ R x z)
    (hn : ∀ z, Col R z ∈ N) (z : O) :
    Col R z ∈ Sharp mul R N := ⟨hn z,profile_of_col mul R htrans z⟩
theorem profile_iInf {I : Type w} (f : I → O → V)
    (hm : ∀ a : V, Monotone (mul a))
    (hf : ∀ i, Profile mul R (f i)) : Profile mul R (⨅ i, f i) := by
  intro x y
  simp only [iInf_apply]
  apply le_iInf
  intro i
  exact (hm _ (iInf_le _ i)).trans (hf i x y)
theorem profile_cotensor (res : V → V → V)
    (hAdj : ∀ a, GaloisConnection (mul a) (res a))
    (hcomm : ∀ a b t, mul a (mul b t) = mul b (mul a t))
    {z : O → V} (hz : Profile mul R z) (q : V) :
    Profile mul R (fun x => res q (z x)) := by
  intro x y
  apply (hAdj q _ _).1
  rw [hcomm]
  have hh : mul q (res q (z y)) ≤ z y := (hAdj q _ _).2 le_rfl
  exact ((hAdj (R x y)).monotone_l hh).trans (hz x y)
theorem sharp_iInf {I : Type w} (N : Set (O → V)) (f : I → O → V)
    (hm : ∀ a : V, Monotone (mul a))
    (hn : (∀ i, f i ∈ N) → (⨅ i, f i) ∈ N)
    (hf : ∀ i, f i ∈ Sharp mul R N) :
    (⨅ i, f i) ∈ Sharp mul R N :=
  ⟨hn (fun i => (hf i).1),profile_iInf mul R f hm (fun i => (hf i).2)⟩
theorem sharp_cotensor (N : Set (O → V)) (res : V → V → V)
    (hAdj : ∀ a, GaloisConnection (mul a) (res a))
    (hcomm : ∀ a b t, mul a (mul b t) = mul b (mul a t))
    {z : O → V} (hz : z ∈ Sharp mul R N)
    (q : V) (hn : (fun x => res q (z x)) ∈ N) :
    (fun x => res q (z x)) ∈ Sharp mul R N :=
  ⟨hn,profile_cotensor mul R res hAdj hcomm hz.2 q⟩
theorem sharp_antitone {R' : O → O → V} (N : Set (O → V))
    (hm : ∀ z, Monotone (fun q => mul q z))
    (h : ∀ x y, R x y ≤ R' x y) :
    Sharp mul R' N ⊆ Sharp mul R N := by
  intro z hz
  exact ⟨hz.1,fun x y => (hm _ (h x y)).trans (hz.2 x y)⟩
theorem delta_below_column [DecidableEq O] (hrefl : ∀ x, e ≤ R x x) (y : O) :
    delta e y ≤ Col R y := by
  intro x
  by_cases h : x=y
  · subst x
    simpa [delta,Col] using hrefl y
  · simp [delta,Col,h]
theorem profile_above_unit (hu : ∀ q, mul q e = q)
    (hm : ∀ a, Monotone (mul a)) {y : O} {z : O → V}
    (hz : Profile mul R z) (hy : e ≤ z y) :
    Col R y ≤ z := by
  intro x
  have hh := hm (R x y) hy
  rw [hu] at hh
  exact hh.trans (hz x y)
theorem named_column_exact [DecidableEq O] (N D : Set (O → V))
    (hrefl : ∀ x, e ≤ R x x) (hu : ∀ q, mul q e = q)
    (hm : ∀ a, Monotone (mul a))
    (hc : ∀ y, Col R y ∈ D) (hd : D ⊆ Sharp mul R N) (y : O) :
    J D (delta e y) = Col R y := by
  apply le_antisymm
  · exact sInf_le ⟨hc y,delta_below_column e R hrefl y⟩
  · apply le_sInf
    intro z hz
    have hy : e ≤ z y := by simpa [delta] using hz.2 y
    exact profile_above_unit mul e R hu hm (hd hz.1).2 hy
theorem columns_distinct (hrefl : ∀ x, e ≤ R x x)
    (hsep : ∀ x y, e ≤ R x y → e ≤ R y x → x=y)
    {x y : O} (h : Col R x = Col R y) : x=y := by
  apply hsep
  · have h' := congrFun h x
    change R x x = R x y at h'
    rw [← h']
    exact hrefl x
  · have h' := congrFun h y
    change R y x = R y y at h'
    rw [h']
    exact hrefl y
end Grade

section Mixed
variable {A : Type u} {B : Type v} {C : Type w}
theorem factor_injective (f : A→B) (g : B→C) (h : A→C)
    (hc : ∀ a, g (f a)=h a) (hi : Function.Injective h) : Function.Injective f := by
  intro a b hab
  apply hi
  rw [← hc a,← hc b,hab]
theorem singleton_factor_obstruction [Subsingleton B] {a b : A} (hab : a≠b)
    (f : A→B) (g : B→C) (h : A→C) (hc : ∀ x, g (f x)=h x)
    (hi : Function.Injective h) : False :=
  hab (factor_injective f g h hc hi (Subsingleton.elim _ _))
theorem incompatible_return {H : Type z} {h0 h1 : H} (hne : h0 ≠ h1)
    (r : H) (p q : H→Bool)
    (hval : r=h0 ∨ r=h1) (hp0 : p h0=true) (hp1 : p h1=false)
    (hq0 : q h0=false) (hq1 : q h1=true) :
    ¬ (p r=true ∧ q r=true) := by
  rintro ⟨hp,hq⟩
  rcases hval with rfl|rfl
  · rw [hq0] at hq
    contradiction
  · rw [hp1] at hp
    contradiction
theorem swap_no_fixed (p : Bool) : (!p) ≠ p := by cases p <;> decide
theorem compatible_flip_empty (p : Bool) (h : (!p)=p) : False := swap_no_fixed p h
theorem two_arrow_records_connected (r : Bool→Bool→Prop)
    (hrefl : ∀ x, r x x) (hstep : ∀ x, r x (!x)) : ∀ x y, r x y := by
  intro x y
  cases x <;> cases y <;> first | exact hrefl _ | exact hstep _
end Mixed

section Records
variable {C : Type u} [Category.{v} C]
structure RecordData (C : Type u) [Category.{v} C] where
  obj : C → Type w
  act : ∀ {x y : C}, (x ⟶ y) → obj y → obj x
  id_act : ∀ x (p : obj x), act (𝟙 x) p = p
  comp_act : ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (p : obj z),
    act (f ≫ g) p = act f (act g p)

variable (P : RecordData C)
variable {I : Type z} (g : I→C) (u : ∀ i, P.obj (g i))
def Repr (x : C) := Σ i : I, (x ⟶ g i)
def eval {x : C} (r : Repr g x) : P.obj x := P.act r.2 (u r.1)
def pre {x y : C} (f : x ⟶ y) (r : Repr g y) : Repr g x := ⟨r.1,f ≫ r.2⟩
theorem eval_pre {x y : C} (f : x ⟶ y) (r : Repr g y) :
    eval P g u (pre g f r) = P.act f (eval P g u r) := P.comp_act f r.2 (u r.1)
theorem eval_generator (i : I) : eval P g u (⟨i,𝟙 (g i)⟩ : Repr g (g i))=u i :=
  P.id_act _ _
inductive GenPath (E : ∀ {x y : C}, (x ⟶ y)→Prop) : ∀ {x y : C}, (x ⟶ y)→Prop
| id (x : C) : GenPath E (𝟙 x)
| cons {x y z : C} (f : x ⟶ y) (r : y ⟶ z) :
    E f → GenPath E r → GenPath E (f≫r)

variable (chooseR : ∀ x : C, P.obj x → Repr g x)
variable (hchoose : ∀ x (p : P.obj x), eval P g u (chooseR x p) = p)
variable (E : ∀ {x y : C}, (x ⟶ y)→Prop)
variable (rel : ∀ x : C, Repr g x → Repr g x → Prop)
variable (hrel : ∀ x, Equivalence (rel x))
variable (hpre : ∀ {x y} (f : x⟶y) (a b : Repr g y),
    rel y a b → rel x (pre g f a) (pre g f b))
variable (hbase : ∀ i, rel (g i) ⟨i,𝟙 (g i)⟩ (chooseR (g i) (u i)))
variable (hstep : ∀ {x y} (f : x⟶y), E f → ∀ p : P.obj y,
    rel x (pre g f (chooseR y p)) (chooseR x (P.act f p)))
include hrel hpre hbase hstep in
theorem generator_reduce {x y : C} (f : x⟶y) (h : GenPath E f) :
    ∀ i : I, ∀ hy : y = g i,
       rel x (⟨i,hy ▸ f⟩ : Repr g x) (chooseR x (P.act (hy ▸ f) (u i))) := by
  induction h with
  | id x =>
    intro i hy
    subst x
    rw [P.id_act]
    exact hbase i
  | @cons x y z f r hf hr ih =>
    intro i hy
    subst z
    have hpre' := hpre f (⟨i,r⟩ : Repr g y) (chooseR y (P.act r (u i)))
      (ih i rfl)
    have hs := hstep f hf (P.act r (u i))
    rw [P.comp_act]
    exact (hrel x).trans hpre' hs
include hrel hpre hbase hstep in
theorem all_reduce (gen : ∀ {x y} (f : x⟶y), GenPath E f)
    (x : C) (r : Repr g x) :
    rel x r (chooseR x (eval P g u r)) := by
  obtain ⟨i,f⟩ := r
  exact generator_reduce P g u chooseR E rel hrel hpre hbase hstep f (gen f) i rfl
include hrel hpre hbase hstep in
theorem exact_presentation (gen : ∀ {x y} (f : x⟶y), GenPath E f)
    (sound : ∀ x a b, rel x a b → eval P g u a = eval P g u b)
    (x : C) (a b : Repr g x) :
    rel x a b ↔ eval P g u a=eval P g u b := by
  refine ⟨sound x a b,?_⟩
  intro heq
  have ha := all_reduce P g u chooseR E rel hrel hpre hbase hstep gen x a
  have hb := all_reduce P g u chooseR E rel hrel hpre hbase hstep gen x b
  rw [heq] at ha
  exact (hrel x).trans ha ((hrel x).symm hb)

variable {Q : RecordData C}
def Natural (F : ∀ x : C, P.obj x → Q.obj x) : Prop :=
  ∀ {x y} (f : x⟶y) p, F x (P.act f p) = Q.act f (F y p)
include hchoose in
theorem natural_ext_generators (F G : ∀ x : C, P.obj x → Q.obj x)
    (hF : Natural P F) (hG : Natural P G)
    (h : ∀ i, F (g i) (u i) = G (g i) (u i)) :
    ∀ x p, F x p=G x p := by
  intro x p
  have hp := hchoose x p
  let r := chooseR x p
  change P.act r.2 (u r.1) = p at hp
  rw [← hp,hF r.2,hG r.2,h r.1]
theorem natural_comp {S : RecordData C}
    (F : ∀ x : C, P.obj x → Q.obj x)
    (G : ∀ x : C, Q.obj x → S.obj x)
    (hF : Natural P F) (hG : Natural Q G) :
    Natural P (fun x p => G x (F x p)) := by
  intro x y f p
  change G x (F x (P.act f p)) = S.act f (G y (F y p))
  rw [hF f,hG f]
theorem natural_id : Natural (Q:=P) P (fun _ p => p) := by
  intro x y f p
  rfl
include hchoose in
theorem left_inverse_by_generators
    (F : ∀ x : C, P.obj x → Q.obj x)
    (G : ∀ x : C, Q.obj x → P.obj x)
    (hF : Natural P F) (hG : Natural Q G)
    (h : ∀ i, G (g i) (F (g i) (u i))=u i) :
    ∀ x, Function.LeftInverse (G x) (F x) :=
  natural_ext_generators P g u chooseR hchoose (fun x p => G x (F x p))
    (fun _ p => p) (natural_comp P F G hF hG) (natural_id P) h

def Normalize {mu : I} (k : ∀ i : I, (g i ⟶ g mu)) (x : C) (p : P.obj x) :
    x ⟶ g mu := (chooseR x p).2 ≫ k (chooseR x p).1
include hchoose in
theorem normalized_retraction {mu : I} (k : ∀ i : I, (g i ⟶ g mu))
    (hk : ∀ i, P.act (k i) (u mu)=u i) (x : C) (p : P.obj x) :
    P.act (Normalize P g chooseR k x p) (u mu)=p := by
  unfold Normalize
  rw [P.comp_act,hk]
  exact hchoose x p
theorem normalized_generators_natural {mu : I} (k : ∀ i : I, (g i ⟶ g mu))
    (hstepK : ∀ {x y} (a : x⟶y), E a → ∀ p : P.obj y,
       Normalize P g chooseR k x (P.act a p)=a ≫ Normalize P g chooseR k y p)
    {x y : C} (a : x⟶y) (ha : GenPath E a) :
    ∀ p : P.obj y, Normalize P g chooseR k x (P.act a p)=a ≫ Normalize P g chooseR k y p := by
  induction ha with
  | id x => intro p; rw [P.id_act,Category.id_comp]
  | @cons x y z a r he hg ih =>
    intro p
    rw [P.comp_act,hstepK a he,ih,Category.assoc]
theorem normalize_at_generator {G : C} (pG : P.obj G)
    (s : ∀ x : C, P.obj x → (x⟶G))
    (hs : ∀ x p, P.act (s x p) pG=p)
    (mu : I) (a : G⟶g mu) (hp : P.act a (u mu)=pG) :
    ∀ x p, P.act (s x p ≫ a) (u mu)=p := by
  intro x p
  rw [P.comp_act,hp,hs]
theorem norm_retract_idempotent {G : C} (p : P.obj G)
    (s : ∀ x : C, P.obj x → (x⟶G))
    (hnat : ∀ {x y} (a : x⟶y) q, s x (P.act a q)=a ≫ s y q)
    (hretract : ∀ x q, P.act (s x q) p=q) :
    s G p ≫ s G p = s G p := by
  have h := hnat (s G p) p
  rw [hretract] at h
  exact h.symm
theorem split_fixed_encode {G H x : C} (r : G⟶H) (i : H⟶G)
    (h : i ≫ r=𝟙 H) (f : x⟶H) : (f ≫ i) ≫ (r≫i)=f≫i := by
  simp only [Category.assoc,← Category.assoc i r i,h,Category.id_comp]
theorem split_fixed_decode {G H x : C} (r : G⟶H) (i : H⟶G)
    (f : x⟶G) (h : f≫(r≫i)=f) :
    (f≫r)≫i=f := by rwa [Category.assoc]
end Records

section Branches
variable {I : Type u} {J : Type v} {P : Type w}
variable (tag : I→J) (ev : I→P)
theorem tag_descends (hs : Function.Surjective ev)
    (h : ∀ i j, ev i=ev j → tag i=tag j) :
    ∃ t : P→J, ∀ i, t (ev i)=tag i := by
  classical
  choose c hc using hs
  refine ⟨fun p => tag (c p),?_⟩
  intro i
  exact h _ _ (hc (ev i))
theorem tag_unique (hs : Function.Surjective ev) (f g : P→J)
    (h : ∀ i, f (ev i)=g (ev i)) : f=g := by
  funext p
  obtain ⟨i,rfl⟩ := hs p
  exact h i
end Branches

section ClosureTags
variable {A : Type u} {K : Type v}
inductive EqClosure (R : A → A → Prop) : A → A → Prop
| refl (a) : EqClosure R a a
| edge {a b} : R a b → EqClosure R a b
| symm {a b} : EqClosure R a b → EqClosure R b a
| trans {a b c} : EqClosure R a b → EqClosure R b c → EqClosure R a c
theorem tags_for_relation {R : A→A→Prop} (tag : A→K)
    (h : ∀ a b, R a b → tag a=tag b) {a b}
    (hr : EqClosure R a b) : tag a=tag b := by
  induction hr with
  | refl a => rfl
  | @edge a b hr => exact h a b hr
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem sound_closure {R : A→A→Prop} (out : A→K)
    (h : ∀ a b, R a b → out a=out b) {a b}
    (hr : EqClosure R a b) : out a=out b :=
  tags_for_relation out h hr
end ClosureTags

section ExactDescent
variable {I : Type u} {E : Type v}
variable {A : I→Type w} {B : I→Type z}
variable (s t : E→I)
variable {L : E→Type w} {M : E→Type z}
variable (l : ∀ i : E, A (s i)→L i) (r : ∀ i : E, A (t i)→L i)
variable (l' : ∀ i : E, B (s i)→M i) (r' : ∀ i : E, B (t i)→M i)
variable (q : ∀ i, A i ≃ B i) (qE : ∀ i, L i ≃ M i)
variable (hl : ∀ i a, qE i (l i a) = l' i (q (s i) a))
variable (hr : ∀ i a, qE i (r i a) = r' i (q (t i) a))
def Compatible (p : ∀ i, A i) : Prop := ∀ e, l e (p (s e))=r e (p (t e))
include hl hr in
theorem compatible_iff (p : ∀ i, A i) :
    Compatible s t l r p ↔ Compatible s t l' r' (fun i => q i (p i)) := by
  constructor
  · intro h e
    rw [← hl,← hr,h e]
  · intro h e
    apply (qE e).injective
    rw [hl,hr]
    exact h e
include hl hr in
theorem compatible_inverse (p : ∀ i, B i) (hp : Compatible s t l' r' p) :
    Compatible s t l r (fun i => (q i).symm (p i)) := by
  apply (compatible_iff s t l r l' r' q qE hl hr _).2
  simpa only [Equiv.apply_symm_apply] using hp
include hl hr in
def descentEquiv :
    {p : ∀ i, A i // Compatible s t l r p} ≃
    {p : ∀ i, B i // Compatible s t l' r' p} where
  toFun p := ⟨fun i => q i (p.val i),(compatible_iff s t l r l' r' q qE hl hr _).1 p.property⟩
  invFun p := ⟨fun i => (q i).symm (p.val i),compatible_inverse s t l r l' r' q qE hl hr _ p.property⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    exact (q i).symm_apply_apply _
  right_inv p := by
    apply Subtype.ext
    funext i
    exact (q i).apply_symm_apply _
end ExactDescent

section WeightEnvelope
variable {W : Type u} {V : Type v} [CompleteLattice V]
variable (w : W→V) (rel : W→W→Prop)
def env (p : W) : V := sSup {z | ∃ p', rel p p' ∧ z=w p'}
theorem envelope_exact_old (p : W) (hself : rel p p)
    (h : ∀ p', rel p p' → w p'≤w p) : env w rel p = w p := by
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨p',hp,rfl⟩
    exact h p' hp
  · exact le_sSup ⟨p,hself,rfl⟩
theorem weighted_composite_return {G : Type w} (ret : W→G) (native : G→V)
    (eval : W→G) (hret : ∀ p, eval p=ret p)
    (hbound : ∀ p, w p≤native (ret p))
    (p q : W) (h : eval p=eval q) : w p≤native (ret q) := by
  have he : ret p=ret q := (hret p).symm.trans (h.trans (hret q))
  rw [← he]
  exact hbound p
end WeightEnvelope

end SharedPresentation