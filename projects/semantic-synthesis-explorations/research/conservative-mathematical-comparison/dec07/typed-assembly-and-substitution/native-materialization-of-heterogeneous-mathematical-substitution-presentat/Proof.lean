import Mathlib
open CategoryTheory Opposite
namespace NativeMaterialization

section
universe u v w
variable {C : Type u} [Category.{v} C]
variable {F : Cᵒᵖ ⥤ Type w}
variable {I J : Type*}
variable (G : I → C) (x : ∀ i, F.obj (op (G i)))
variable (R : J → C) (a b : J → I)
variable (l : ∀ j, R j ⟶ G (a j)) (r : ∀ j, R j ⟶ G (b j))

abbrev Term (c : C) := Σ i, c ⟶ G i
def ev (c : C) (t : Term G c) : F.obj (op c) :=
  F.map t.2.op (x t.1)
def step (c : C) (s t : Term G c) : Prop :=
  ∃ (j:J) (h:c ⟶ R j), s=⟨a j,h≫l j⟩ ∧ t=⟨b j,h≫r j⟩

variable {G x R a b l r}
theorem ev_precomp {c d:C} (h:c⟶d) (t:Term G d) :
    ev G x c ⟨t.1,h≫t.2⟩ = F.map h.op (ev G x d t) := by
  simp [ev]
theorem ev_step {c:C} (he:∀j, F.map (l j).op (x (a j)) = F.map (r j).op (x (b j)))
    {s t:Term G c} (h:step G R a b l r c s t) :
    ev G x c s=ev G x c t := by
  rcases h with ⟨j,h,rfl,rfl⟩
  simp [ev,he j]
theorem eqvgen_congr {A B:Type*} {P:A→A→Prop} (f:A→B)
    (h:∀x y,P x y→f x=f y) (x y:A) :
    Relation.EqvGen P x y → f x=f y := by
  intro he
  induction he with
  | rel x y hh => exact h x y hh
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂
theorem ev_eqvgen {c:C} (he:∀j, F.map (l j).op (x (a j)) = F.map (r j).op (x (b j)))
    {s t:Term G c} (h:Relation.EqvGen (step G R a b l r c) s t) :
    ev G x c s=ev G x c t :=
  eqvgen_congr (ev G x c) (fun _ _=>ev_step he) _ _ h

variable (k:I) (α:∀i,G i⟶G k)
def norm (c:C) (t:Term G c) : c⟶G k := t.2≫α t.1
theorem norm_comp {c d:C} (h:c⟶d) (t:Term G d) :
    norm k α c ⟨t.1,h≫t.2⟩=h≫norm k α d t := by
  simp [norm,Category.assoc]
theorem norm_step (he:∀j,l j≫α (a j)=r j≫α (b j))
    {c:C} {s t:Term G c} (h:step G R a b l r c s t) :
    norm k α c s=norm k α c t := by
  rcases h with ⟨j,h,rfl,rfl⟩
  simp [norm,Category.assoc,he j]
theorem norm_eqvgen (he:∀j,l j≫α (a j)=r j≫α (b j))
    {c:C} {s t:Term G c} (h:Relation.EqvGen (step G R a b l r c) s t) :
    norm k α c s=norm k α c t :=
  eqvgen_congr (norm k α c) (fun _ _=>norm_step k α he) _ _ h
theorem norm_preserves_record (hα:∀i,F.map (α i).op (x k)=x i)
    (c:C) (t:Term G c) : F.map (norm k α c t).op (x k)=ev G x c t := by
  simp [norm,ev,hα]
theorem norm_resolves (he:∀j,l j≫α (a j)=r j≫α (b j))
    (hK:∀c (s t:Term G c),ev G x c s=ev G x c t →
      Relation.EqvGen (step G R a b l r c) s t)
    {c:C} {s t:Term G c} (h:ev G x c s=ev G x c t) :
    norm k α c s=norm k α c t := norm_eqvgen k α he (hK c s t h)
theorem resolving_idempotent (hα:∀i,F.map (α i).op (x k)=x i)
    (he:∀j,l j≫α (a j)=r j≫α (b j))
    (hK:∀c (s t:Term G c),ev G x c s=ev G x c t →
      Relation.EqvGen (step G R a b l r c) s t) :
    α k≫α k=α k := by
  have hh:ev G x (G k) ⟨k,α k⟩=ev G x (G k) ⟨k,𝟙 (G k)⟩:=by
    simp [ev,hα]
  have h:=norm_resolves (x:=x) k α he hK hh
  simpa [norm] using h

variable (surj:∀c,Function.Surjective (ev G x c))
noncomputable def sectionMap (c:C) (z:F.obj (op c)) : c⟶G k :=
  norm k α c (Classical.choose (surj c z))
theorem section_eval (hα:∀i,F.map (α i).op (x k)=x i)
    (c:C) (z:F.obj (op c)) :
    F.map (sectionMap k α surj c z).op (x k)=z := by
  unfold sectionMap
  rw [norm_preserves_record k α hα]
  exact Classical.choose_spec (surj c z)
theorem section_on_term
    (he:∀j,l j≫α (a j)=r j≫α (b j))
    (hK:∀c (s t:Term G c),ev G x c s=ev G x c t →
      Relation.EqvGen (step G R a b l r c) s t)
    (c:C) (t:Term G c) :
    sectionMap k α surj c (ev G x c t)=norm k α c t := by
  exact norm_resolves k α he hK (Classical.choose_spec (surj c (ev G x c t)))
theorem section_natural (he:∀j,l j≫α (a j)=r j≫α (b j))
    (hK:∀c (s t:Term G c),ev G x c s=ev G x c t →
      Relation.EqvGen (step G R a b l r c) s t)
    {c d:C} (h:c⟶d) (z:F.obj (op d)) :
    sectionMap k α surj c (F.map h.op z)=h≫sectionMap k α surj d z := by
  let t:=Classical.choose (surj d z)
  have ht:ev G x d t=z:=Classical.choose_spec (surj d z)
  rw [←ht,←ev_precomp (G:=G) (x:=x) h t,
    section_on_term k α surj he hK,section_on_term k α surj he hK,norm_comp]
theorem section_fixed (hα:∀i,F.map (α i).op (x k)=x i)
    (he:∀j,l j≫α (a j)=r j≫α (b j))
    (hK:∀c (s t:Term G c),ev G x c s=ev G x c t →
      Relation.EqvGen (step G R a b l r c) s t)
    (c:C) (z:F.obj (op c)) :
    sectionMap k α surj c z≫α k=sectionMap k α surj c z := by
  let t:=Classical.choose (surj c z)
  have hh:ev G x c ⟨k,norm k α c t⟩=ev G x c t:=norm_preserves_record k α hα c t
  have hh':norm k α c ⟨k,norm k α c t⟩=norm k α c t:=norm_resolves k α he hK hh
  exact hh'
include surj in
theorem split_bijective
    (hα:∀i,F.map (α i).op (x k)=x i)
    (he:∀j,l j≫α (a j)=r j≫α (b j))
    (hK:∀c (s t:Term G c),ev G x c s=ev G x c t →
      Relation.EqvGen (step G R a b l r c) s t)
    {Q:C} (p:G k⟶Q) (i:Q⟶G k)
    (hpi:p≫i=α k) (hip:i≫p=𝟙 Q) (c:C) :
    Function.Bijective (fun f:c⟶Q => F.map (f≫i).op (x k)) := by
  constructor
  · intro f g h
    have hh:ev G x c ⟨k,f≫i⟩=ev G x c ⟨k,g≫i⟩:=h
    have hnorm:=norm_resolves k α he hK hh
    have hi:i≫α k=i:=by rw [←hpi,←Category.assoc,hip,Category.id_comp]
    have hh':f≫i=g≫i:=by simpa [norm,Category.assoc,hi] using hnorm
    have h'':=congrArg (fun a:c⟶G k=>a≫p) hh'
    simpa [Category.assoc,hip] using h''
  · intro z
    refine ⟨sectionMap k α surj c z≫p,?_⟩
    change F.map ((sectionMap k α surj c z ≫ p)≫i).op (x k)=z
    rw [Category.assoc,hpi,section_fixed k α surj hα he hK]
    exact section_eval k α surj hα c z


include surj in
theorem represented_resolver
    (he:∀j, F.map (l j).op (x (a j)) = F.map (r j).op (x (b j)))
    {Q:C} (z:F.obj (op Q))
    (hQ:∀c, Function.Bijective (fun f:c⟶Q=>F.map f.op z)) :
    ∃(k:I) (α:∀i,G i⟶G k) (p:G k⟶Q) (i:Q⟶G k),
      (∀a,F.map (α a).op (x k)=x a) ∧
      (∀j,l j≫α (a j)=r j≫α (b j)) ∧
      p≫i=α k ∧ i≫p=𝟙 Q := by
  rcases surj Q z with ⟨⟨k,t⟩,ht⟩
  change F.map t.op (x k)=z at ht
  choose f hf using fun a=> (hQ (G a)).2 (x a)
  refine ⟨k,fun a=>f a≫t,f k,t,?_,?_,rfl,?_⟩
  · intro a
    simp [ht,hf]
  · intro j
    have h : l j≫f (a j)=r j≫f (b j) := by
      apply (hQ (R j)).1
      simpa [hf] using he j
    simpa [←Category.assoc] using congrArg (fun h:R j⟶Q=>h≫t) h
  · apply (hQ Q).1
    simp [hf,ht]

def edge (i i':I):Prop:=∃j,a j=i ∧ b j=i'

theorem step_edge {c:C} {s t:Term G c}
    (h:step G R a b l r c s t) :
    edge (a:=a) (b:=b) s.1 t.1 := by
  rcases h with ⟨j,f,rfl,rfl⟩
  exact ⟨j,rfl,rfl⟩
theorem terms_same_branch {c:C} {s t:Term G c}
    (h:Relation.EqvGen (step G R a b l r c) s t) :
    Relation.EqvGen (edge (a:=a) (b:=b)) s.1 t.1 := by
  induction h with
  | rel x y h => exact .rel _ _ (step_edge h)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

end

section Unique
variable {C : Type*} [Category C] {F:Cᵒᵖ⥤Type*}
variable {P Q:C} (x:F.obj (op P)) (y:F.obj (op Q))
variable (hP:∀c,Function.Bijective (fun f:c⟶P=>F.map f.op x))
variable (hQ:∀c,Function.Bijective (fun f:c⟶Q=>F.map f.op y))
include hQ in
theorem unique_marked_arrow :
    ∃!f:P⟶Q,F.map f.op y=x := by
  obtain ⟨f,hf⟩:=(hQ P).2 x
  exact ⟨f,hf,fun g hg=>(hQ P).1 (hg.trans hf.symm)⟩
include hP hQ in
theorem marked_representers_iso :
    ∃f:P⟶Q,∃g:Q⟶P,F.map f.op y=x ∧ F.map g.op x=y ∧
      f≫g=𝟙 P ∧ g≫f=𝟙 Q := by
  obtain ⟨f,hf⟩:=(hQ P).2 x
  obtain ⟨g,hg⟩:=(hP Q).2 y
  refine ⟨f,g,hf,hg,?_,?_⟩
  · apply (hP P).1
    simp [hg,hf]
  · apply (hQ Q).1
    simp [hg,hf]

theorem local_absorber_idem {g:C} (x:F.obj (op g)) (e:g⟶g)
    (he:F.map e.op x=x)
    (h:∀(c:C)(f f':c⟶g),F.map f.op x=F.map f'.op x→f≫e=f'≫e) :
    e≫e=e := by
  simpa using h g e (𝟙 g) (by simpa using he)

theorem compare_fixed {g:C} (x:F.obj (op g)) (e:g⟶g)
    (he:F.map e.op x=x)
    (h:∀(c:C)(f f':c⟶g),F.map f.op x=F.map f'.op x→f≫e=f'≫e)
    {c:C}(f:c⟶g) : (f≫e)≫e=f≫e := by
  rw [Category.assoc,local_absorber_idem x e he h]

end Unique

section Powers
variable {I A B :Type*} [Nonempty I] (f:A→B)
theorem power_inj_iff :
    Function.Injective (fun x:I→A=>f∘x) ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    let x:I→A:=fun _=>a
    let y:I→A:=fun _=>b
    have hh:f∘x=f∘y:=funext (fun _=>hab)
    exact congrFun (h hh) (Classical.choice inferInstance)
  · intro h a b hab
    exact funext (fun i=>h (congrFun hab i))
theorem power_surj_iff :
    Function.Surjective (fun x:I→A=>f∘x) ↔ Function.Surjective f := by
  classical
  constructor
  · intro h b
    obtain ⟨a,ha⟩:=h (fun _=>b)
    exact ⟨a (Classical.choice inferInstance),congrFun ha (Classical.choice inferInstance)⟩
  · intro h b
    choose a ha using fun i=>h (b i)
    exact ⟨a,funext ha⟩
theorem power_bijective_iff :
    Function.Bijective (fun x:I→A=>f∘x) ↔ Function.Bijective f := by
  exact and_congr (power_inj_iff f) (power_surj_iff f)
end Powers

section Orbit
variable {G : Type*} [Group G]
def twoOrbit (w:G) (p:Bool×G):Bool×G :=
  if p.1 then (true,w*p.2) else p
theorem first_orbit_fixed (w g:G) : twoOrbit w (false,g)=(false,g) := by
  simp [twoOrbit]
theorem second_orbit_fixed_iff (w g:G) :
    twoOrbit w (true,g)=(true,g) ↔ w=1 := by
  change (true,w*g)=(true,g) ↔ w=1
  simp
theorem match_orbits (w:G) (p:Bool×G) :
    twoOrbit w p=p ↔ p.1=false ∨ w=1 := by
  rcases p with ⟨i,g⟩
  cases i <;> simp [first_orbit_fixed,second_orbit_fixed_iff]
theorem match_nonempty (w:G):∃p:Bool×G,twoOrbit w p=p :=
  ⟨(false,1),first_orbit_fixed w 1⟩
theorem all_orbits_iff (w:G) :
    (∀p:Bool×G,twoOrbit w p=p) ↔ w=1 := by
  constructor
  · intro h
    exact (second_orbit_fixed_iff w 1).1 (h (true,1))
  · intro h p
    exact (match_orbits w p).2 (Or.inr h)

theorem equivariant_one_two_not_surj (f:G→Bool×G)
    (h:∀g t,(f (g*t)).1=(f g).1) : ¬Function.Surjective f := by
  intro hs
  have hconst:∀g,(f g).1=(f 1).1:=by
    intro g
    simpa using h 1 g
  obtain ⟨a,ha⟩:=hs (false,1)
  obtain ⟨b,hb⟩:=hs (true,1)
  have e:(f a).1=(f b).1:=(hconst a).trans (hconst b).symm
  rw [ha,hb] at e
  contradiction
theorem equivariant_two_one_not_inj (f:Bool×G→G)
    (h:∀i g t,f (i,g*t)=f (i,g)*t) : ¬Function.Injective f := by
  intro hf
  let t: G:=(f (true,1))⁻¹*(f (false,1))
  have he:f (true,t)=f (false,1):=by
    have hh:=h true 1 t
    simpa [t,mul_assoc] using hh
  have hn: (true,t)=(false,1):=hf he
  have hfalse :=congrArg Prod.fst hn
  contradiction
end Orbit

section Factorization
variable {A B D : Type*} (f:A→B) (g:B→D) (h: Function.Bijective (g∘f))
include h in
theorem inner_injective : Function.Injective f := fun _ _ e=>h.1 (congrArg g e)
include h in
theorem outer_surjective : Function.Surjective g := by
  intro d
  obtain ⟨a,ha⟩:=h.2 d
  exact ⟨f a,ha⟩
include h in
theorem middle_guard_iff : Function.Surjective f ↔ Function.Injective g := by
  constructor
  · intro hf b b' e
    obtain ⟨a,ha⟩:=hf b
    obtain ⟨a',ha'⟩:=hf b'
    have ee:(g∘f) a=(g∘f) a':=by simpa [ha,ha',Function.comp_def] using e
    simpa [ha,ha'] using congrArg f (h.1 ee)
  · intro hg b
    obtain ⟨a,ha⟩:=h.2 (g b)
    exact ⟨a,hg ha⟩
end Factorization

section Absorber
variable {C : Type*} [Category C] {F:Cᵒᵖ⥤Type*} {G:C} (x:F.obj (op G))
variable (z:Σ d:C,(d⟶G)×(d⟶G))
def Stable (e:G⟶G) : Prop := F.map e.op x=x
def Kills (e:G⟶G) : Prop := z.2.1≫e=z.2.2≫e
def Valid : Prop := F.map z.2.1.op x=F.map z.2.2.op x

theorem stable_id : Stable x (𝟙 G) := by simp [Stable]
theorem stable_comp {e e':G⟶G} (he:Stable x e) (he':Stable x e') :
    Stable x (e≫e') := by
  simp only [Stable] at he he' ⊢
  simp [he',he]
theorem kill_comp {e e':G⟶G} (he:Kills z e) : Kills z (e≫e') := by
  simp only [Kills] at he ⊢
  rw [←Category.assoc,←Category.assoc,he]

theorem finite_absorber
    (hs:∀ z:Σ d:C,(d⟶G)×(d⟶G),Valid x z→∃e:G⟶G, Stable x e ∧ Kills z e)
    (L:List (Σ d:C,(d⟶G)×(d⟶G))) (hv:∀z∈L,Valid x z) :
    ∃e:G⟶G,Stable x e ∧ ∀z∈L,Kills z e := by
  induction L with
  | nil => exact ⟨𝟙 G,stable_id x,by simp⟩
  | cons b L ih =>
    obtain ⟨e,he,hL⟩:=ih (fun z hz=>hv z (List.mem_cons_of_mem b hz))
    let b':Σ d:C,(d⟶G)×(d⟶G):=⟨b.1,b.2.1≫e,b.2.2≫e⟩
    have hb:=hv b (List.mem_cons_self)
    have hb':Valid x b':=by
      simp only [Valid] at hb ⊢
      simpa [b',show F.map e.op x=x from he] using hb
    obtain ⟨e',he',hb'⟩:=hs b' hb'
    refine ⟨e≫e',stable_comp x he he',?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      simpa [Kills,b',Category.assoc] using hb'
    · exact kill_comp z (hL z hz)

theorem resolvers_absorb_each_other (e e':G⟶G)
    (he:Stable x e) (he':Stable x e')
    (h:∀ z:Σ d:C,(d⟶G)×(d⟶G),Valid x z→Kills z e')
    (hh:∀ z:Σ d:C,(d⟶G)×(d⟶G),Valid x z→Kills z e) :
    e≫e'=e' ∧ e'≫e=e := by
  have h₁:=h ⟨G,e,𝟙 G⟩ (by simpa [Valid,Stable] using he)
  have h₂:=hh ⟨G,e',𝟙 G⟩ (by simpa [Valid,Stable] using he')
  exact ⟨by simpa [Kills] using h₁,by simpa [Kills] using h₂⟩

end Absorber
end NativeMaterialization
