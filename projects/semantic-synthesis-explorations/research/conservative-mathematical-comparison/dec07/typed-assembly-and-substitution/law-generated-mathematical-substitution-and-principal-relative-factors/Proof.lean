import Mathlib
open CategoryTheory
namespace LawCutBridge

section Orthogonality
variable {C:Type*} [Category C]
def ExactLift {B P A D:C} (e:B⟶P) (u:A⟶D) : Prop :=
  ∀ (b:B⟶A) (v:P⟶D), b≫u=e≫v →
    ∃! t:P⟶A, e≫t=b ∧ t≫u=v

theorem unique_of_lift {B P A D:C} {e:B⟶P} {u:A⟶D}
    (h:ExactLift e u) {b:B⟶A} {v:P⟶D} {t t':P⟶A}
    (h1:e≫t=b) (h2:t≫u=v) (h3:e≫t'=b) (h4:t'≫u=v) : t=t' := by
  obtain ⟨z,_,hz⟩:=h b v (by rw [←h1,Category.assoc,h2])
  exact (hz _ ⟨h1,h2⟩).trans (hz _ ⟨h3,h4⟩).symm

theorem exact_identity_left {B A D:C} (u:A⟶D):ExactLift (𝟙 B) u := by
  intro b v h
  refine ⟨b,⟨by simp,by simpa using h⟩,?_⟩
  intro t ht;simpa using ht.1

theorem exact_identity_right {B P A:C} (e:B⟶P):ExactLift e (𝟙 A) := by
  intro b v h
  refine ⟨v,⟨by simpa using h.symm,by simp⟩,?_⟩
  intro t ht;simpa using ht.2

theorem exact_composite_left {B P Q A D:C} {e:B⟶P} {f:P⟶Q} {u:A⟶D}
    (he:ExactLift e u) (hf:ExactLift f u):ExactLift (e≫f) u := by
  intro b v h
  obtain ⟨p,hp,hpu⟩:=he b (f≫v) (by simpa [Category.assoc] using h)
  obtain ⟨q,hq,hqu⟩:=hf p v hp.2
  refine ⟨q,⟨by rw [Category.assoc,hq.1,hp.1],hq.2⟩,?_⟩
  intro q' hq'
  have hfp:p=f≫q' := (hpu _ ⟨by simpa [Category.assoc] using hq'.1,by rw [Category.assoc,hq'.2]⟩).symm
  exact hqu _ ⟨hfp.symm,hq'.2⟩

theorem exact_composite_right {B P A D E:C} {e:B⟶P} {u:A⟶D} {v:D⟶E}
    (hu:ExactLift e u) (hv:ExactLift e v):ExactLift e (u≫v) := by
  intro b w h
  obtain ⟨d,hd,hdu⟩:=hv (b≫u) w (by simpa [Category.assoc] using h)
  obtain ⟨a,ha,hau⟩:=hu b d hd.1.symm
  refine ⟨a,⟨ha.1,by rw [←Category.assoc,ha.2,hd.2]⟩,?_⟩
  intro a' ha'
  have hda:a'≫u=d:=hdu _ ⟨by rw [←Category.assoc,ha'.1],by simpa [Category.assoc] using ha'.2⟩
  exact hau _ ⟨ha'.1,hda⟩

theorem exact_right_cancel {B P A D E:C} {e:B⟶P} {u:A⟶D} {v:D⟶E}
    (huv:ExactLift e (u≫v)) (hv:ExactLift e v):ExactLift e u := by
  intro b d h
  obtain ⟨a,ha,hau⟩:=huv b (d≫v) (by rw [←Category.assoc,h,Category.assoc])
  have hdu:a≫u=d := unique_of_lift hv
    (by rw [←Category.assoc,ha.1]) (by simpa [Category.assoc] using ha.2) h.symm rfl
  refine ⟨a,⟨ha.1,hdu⟩,?_⟩
  intro a' h';exact hau _ ⟨h'.1,by rw [←Category.assoc,h'.2]⟩

theorem exact_left_postcancel {B P Q A D:C} {e:B⟶P} {f:P⟶Q} {u:A⟶D}
    (hef:ExactLift (e≫f) u) (he:ExactLift e u):ExactLift f u := by
  intro p v h
  obtain ⟨q,hq,hqu⟩:=hef (e≫p) v (by rw [Category.assoc,h,←Category.assoc])
  have hp:f≫q=p:=unique_of_lift he
    (by simpa [Category.assoc] using hq.1) (by rw [Category.assoc,hq.2]) rfl h
  refine ⟨q,⟨hp,hq.2⟩,?_⟩
  intro q' h'
  exact hqu _ ⟨by rw [Category.assoc,h'.1],h'.2⟩

def PushoutLaw {B P Q R:C} (e:B⟶P) (a:B⟶Q) (b:P⟶R) (f:Q⟶R):Prop :=
  e≫b=a≫f ∧
  ∀ (X:C) (p:P⟶X) (q:Q⟶X), e≫p=a≫q →
    ∃! t:R⟶X,b≫t=p ∧ f≫t=q

theorem po_maps_equal {B P Q R X:C} {e:B⟶P}{a:B⟶Q}{b:P⟶R}{f:Q⟶R}
    (h:PushoutLaw e a b f) (k k':R⟶X)
    (hp:b≫k=b≫k') (hq:f≫k=f≫k'):k=k' := by
  obtain ⟨t,_,ht⟩:=h.2 X (b≫k) (f≫k) (by rw [←Category.assoc,h.1,Category.assoc])
  exact (ht _ ⟨rfl,rfl⟩).trans (ht _ ⟨hp.symm,hq.symm⟩).symm

theorem exact_pushout {B P Q R A D:C} {e:B⟶P}{a:B⟶Q}{b:P⟶R}{f:Q⟶R}{u:A⟶D}
    (h:PushoutLaw e a b f) (he:ExactLift e u):ExactLift f u := by
  intro q v hv
  obtain ⟨p,hp,hpu⟩:=he (a≫q) (b≫v) (by rw [Category.assoc,hv,←Category.assoc,←h.1,Category.assoc])
  obtain ⟨t,ht,htu⟩:=h.2 A p q hp.1
  have htu':t≫u=v := po_maps_equal h _ _
    (by rw [←Category.assoc,ht.1,hp.2])
    (by rw [←Category.assoc,ht.2,hv])
  refine ⟨t,⟨ht.2,htu'⟩,?_⟩
  intro t' ht'
  have hpb:b≫t'=p:=hpu _ ⟨by rw [←Category.assoc,h.1,Category.assoc,ht'.1],
    by rw [Category.assoc,ht'.2]⟩
  exact htu _ ⟨hpb,ht'.1⟩

theorem exact_fold {B P R A D:C} {e:B⟶P}{b c:P⟶R}{u:A⟶D}
    (h:PushoutLaw e e b c) (he:ExactLift e u) (d:R⟶P)
    (hb:b≫d=𝟙 P) (hc:c≫d=𝟙 P):ExactLift d u := by
  intro r p hv
  have h1:(b≫r)≫u=p := by rw [Category.assoc,hv,←Category.assoc,hb,Category.id_comp]
  have h2:(c≫r)≫u=p := by rw [Category.assoc,hv,←Category.assoc,hc,Category.id_comp]
  have hbc:b≫r=c≫r := unique_of_lift he rfl h1 (by rw [←Category.assoc,←h.1,Category.assoc]) h2
  refine ⟨b≫r,⟨po_maps_equal h _ _ ?_ ?_,h1⟩,?_⟩
  · rw [←Category.assoc,hb,Category.id_comp]
  · rw [←Category.assoc,hc,Category.id_comp,hbc]
  · intro a ha
    rw [←ha.1,←Category.assoc,hb,Category.id_comp]

theorem exact_retract_left {B P B' P' A D:C} {e:B⟶P}{e':B'⟶P'}{u:A⟶D}
    (he':ExactLift e' u) (i:B⟶B') (j:P⟶P') (r:B'⟶B) (s:P'⟶P)
    (hi:i≫e'=e≫j) (hr:r≫e=e'≫s)
    (hir:i≫r=𝟙 B) (hjs:j≫s=𝟙 P):ExactLift e u := by
  intro b v h
  obtain ⟨t,ht,htu⟩:=he' (r≫b) (s≫v) (by rw [Category.assoc,h,←Category.assoc,hr,Category.assoc])
  refine ⟨j≫t,⟨by rw [←Category.assoc,←hi,Category.assoc,ht.1,←Category.assoc,hir,Category.id_comp],
    by rw [Category.assoc,ht.2,←Category.assoc,hjs,Category.id_comp]⟩,?_⟩
  intro t' ht'
  have hs:s≫t'=t := htu _ ⟨by rw [←Category.assoc,←hr,Category.assoc,ht'.1],by rw [Category.assoc,ht'.2]⟩
  rw [←hs,←Category.assoc,hjs,Category.id_comp]

theorem exact_iso_left {B P A D:C} (e:B⟶P) (r:P⟶B) (u:A⟶D)
    (he:e≫r=𝟙 B) (hr:r≫e=𝟙 P):ExactLift e u := by
  intro b v h
  refine ⟨r≫b,⟨by rw [←Category.assoc,he,Category.id_comp],by rw [Category.assoc,h,←Category.assoc,hr,Category.id_comp]⟩,?_⟩
  intro t ht
  rw [←ht.1,←Category.assoc,hr,Category.id_comp]

theorem compare_factor {B P Q R:C} {e:B⟶P} (l:B⟶Q)(r:Q⟶P)
    (h:l≫r=e) (l':B⟶R)(r':R⟶P)(h':l'≫r'=e)
    (ho:ExactLift l' r):
    ∃! f:R⟶Q,l'≫f=l∧f≫r=r' :=
  ho l r' (h.trans h'.symm)

theorem orth_self_iso {B P:C} {e:B⟶P} (h:ExactLift e e):
    ∃ r:P⟶B,e≫r=𝟙 B ∧ r≫e=𝟙 P := by
  obtain ⟨r,hr,_⟩:=h (𝟙 B) (𝟙 P) (by simp)
  exact ⟨r,hr⟩
end Orthogonality

section YonedaDecoder
variable {C:Type*} [Category C] {B P:C} (e:B⟶P)
theorem coverage_split_iff:
    (∀ A:C,Function.Surjective (fun t:P⟶A=>e≫t))↔
      ∃ r:P⟶B,e≫r=𝟙 B := by
  constructor
  · exact fun h=>h B (𝟙 B)
  · rintro ⟨r,hr⟩ A b
    exact ⟨r≫b,by change e≫(r≫b)=b;rw [←Category.assoc,hr,Category.id_comp]⟩
theorem uniqueness_epi_iff:
    (∀ A:C,Function.Injective (fun t:P⟶A=>e≫t))↔Epi e := by
  constructor
  · intro h;exact ⟨fun f g eq=>h _ eq⟩
  · intro h A f g eq
    letI:Epi e:=h
    exact (cancel_epi e).1 eq
theorem bijective_decoder_iff:
    (∀ A:C,Function.Bijective (fun t:P⟶A=>e≫t))↔
      ∃ r:P⟶B,e≫r=𝟙 B∧r≫e=𝟙 P := by
  constructor
  · intro h
    obtain ⟨r,hr⟩:=(coverage_split_iff e).1 (fun A=>(h A).2)
    refine ⟨r,hr,(h P).1 ?_⟩
    change e≫(r≫e)=e≫𝟙 P
    rw [←Category.assoc,hr,Category.id_comp,Category.comp_id]
  · rintro ⟨r,hr,he⟩ A
    refine ⟨?_,(coverage_split_iff e).2 ⟨r,hr⟩ A⟩
    intro p q h
    have hv:=congrArg (fun t:B⟶A=>r≫t) h
    simpa only [←Category.assoc,he,Category.id_comp] using hv

theorem exact_and_target_bij {A D:C} {u:A⟶D}
    (h:ExactLift e u) (hs:Function.Bijective (fun t:P⟶D=>e≫t)):
    Function.Bijective (fun t:P⟶A=>e≫t) := by
  constructor
  · intro p q hpq
    change e≫p=e≫q at hpq
    have huv:p≫u=q≫u:=hs.1 (by change e≫(p≫u)=e≫(q≫u);rw [←Category.assoc,←Category.assoc,hpq])
    exact unique_of_lift h hpq rfl rfl huv.symm
  · intro b
    obtain ⟨v,hv⟩:=hs.2 (b≫u)
    obtain ⟨t,ht,_⟩:=h b v hv.symm
    exact ⟨t,ht.1⟩

theorem exact_target_bij_iff_on_old {A D:C} {u:A⟶D}
    (h:ExactLift e u) (b:B⟶A):
    Nonempty {p:P⟶A//e≫p=b} ↔
      Nonempty {q:P⟶D//e≫q=b≫u} := by
  constructor
  · rintro ⟨p⟩
    exact ⟨⟨p.1≫u,by rw [←Category.assoc,p.2]⟩⟩
  · rintro ⟨q⟩
    obtain ⟨p,hp,_⟩:=h b q.1 q.2.symm
    exact ⟨⟨p,hp.1⟩⟩
end YonedaDecoder

section AdjunctionExact
variable {C D:Type*} [Category C] [Category D] {L:C⥤D} {I:D⥤C} (adj:L⊣I)
theorem hom_map_unit {X A:C}(b:X⟶A):
    adj.homEquiv X (L.obj A) (L.map b)=b≫adj.unit.app A := by
  rw [Adjunction.homEquiv_unit]
  exact (adj.unit.naturality b).symm

theorem hom_compare_comp {B P A:C}(e:B⟶P)(f:L.obj P⟶L.obj A):
    adj.homEquiv B (L.obj A) (L.map e≫f)=
      e≫adj.homEquiv P (L.obj A) f := by
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,Functor.map_comp]
  have hn:e≫adj.unit.app P=adj.unit.app B≫I.map (L.map e):=adj.unit.naturality e
  rw [←Category.assoc,←hn,Category.assoc]

theorem exact_translated_iff {B P A:C}(e:B⟶P):
    ExactLift e (adj.unit.app A) ↔
      ∀ (b:B⟶A)(v:L.obj P⟶L.obj A), L.map b=L.map e≫v →
        ∃! t:P⟶A,e≫t=b∧L.map t=v := by
  constructor
  · intro h b v hv
    have hc:b≫adj.unit.app A=e≫adj.homEquiv P (L.obj A) v := by
      rw [←hom_map_unit adj,←hom_compare_comp adj,hv]
    obtain ⟨t,ht,hu⟩:=h b _ hc
    refine ⟨t,⟨ht.1,?_⟩,?_⟩
    · apply (adj.homEquiv P (L.obj A)).injective
      rw [hom_map_unit adj,ht.2]
    · intro t' h'
      apply hu _ ⟨h'.1,?_⟩
      rw [←hom_map_unit adj t',h'.2]
  · intro h b v hv
    let v':L.obj P⟶L.obj A:=(adj.homEquiv P (L.obj A)).symm v
    have hv':adj.homEquiv P (L.obj A) v'=v:=Equiv.apply_symm_apply _ _
    have hc:L.map b=L.map e≫v':= (adj.homEquiv B (L.obj A)).injective (by rw [hom_map_unit adj,hom_compare_comp adj,hv',hv])
    obtain ⟨t,ht,hu⟩:=h b v' hc
    refine ⟨t,⟨ht.1,?_⟩,?_⟩
    · rw [←hom_map_unit adj t,ht.2,hv']
    · intro t' h'
      apply hu _ ⟨h'.1,?_⟩
      apply (adj.homEquiv P (L.obj A)).injective
      rw [hom_map_unit adj,h'.2,hv']
end AdjunctionExact

section ActualBoundary
variable {X R S X' R' S':Type*} (f:X→R) (g:X→S)
variable (f':X'→R') (g':X'→S') (u:X→X') (v:R→R') (w:S→S')
def FibreExact {X R X' R':Type*}(f:X→R)(f':X'→R')(u:X→X')(v:R→R'):Prop :=
  ∀ r x',f' x'=v r→∃! x,f x=r∧u x=x'
variable (hf:∀x,f' (u x)=v (f x)) (hg:∀x,g' (u x)=w (g x))
include hf hg in
theorem root_exact_add_leaf_iff
    (he:FibreExact f f' u v):
    FibreExact (fun x=>(f x,g x)) (fun x'=>(f' x',g' x')) u
      (fun b=>(v b.1,w b.2)) ↔
        ∀ (x:X)(s:S),w (g x)=w s → g x=s := by
  constructor
  · intro h x s hs
    obtain ⟨y,hy,_⟩:=h (f x,s) (u x) (Prod.ext (hf x) ((hg x).trans hs))
    have h1:f y=f x:=congrArg Prod.fst hy.1
    have h2:g y=s:=congrArg Prod.snd hy.1
    obtain ⟨z,_,hz⟩:=he (f x) (u x) (hf x)
    have hxy:x=y:=(hz x ⟨rfl,rfl⟩).trans (hz y ⟨h1,hy.2⟩).symm
    exact (congrArg g hxy).trans h2
  · intro h b x' hb
    obtain ⟨x,hx,hu⟩:=he b.1 x' (congrArg Prod.fst hb)
    have hgs:g x=b.2:=h x b.2 (by rw [←hg x,hx.2];exact congrArg Prod.snd hb)
    refine ⟨x,⟨Prod.ext hx.1 hgs,hx.2⟩,?_⟩
    intro y hy
    exact hu y ⟨congrArg Prod.fst hy.1,hy.2⟩

include hf hg in
theorem root_exact_injective_leaf
    (he:FibreExact f f' u v)(hw:Function.Injective w):
    FibreExact (fun x=>(f x,g x)) (fun x'=>(f' x',g' x')) u
      (fun b=>(v b.1,w b.2)) :=
  (root_exact_add_leaf_iff f g f' g' u v w hf hg he).2 (fun _ _ h=>hw h)

theorem fibre_exact_right_paste {X Y R T U V:Type*}
    (f₁:X→R)(f₂:Y→T)(f₃:U→V)(u₁:X→Y)(v₁:R→T)(u₂:Y→U)(v₂:T→V)
    (h₁:FibreExact f₁ f₂ u₁ v₁)(h₂:FibreExact f₂ f₃ u₂ v₂)
    (hc:∀x,f₂ (u₁ x)=v₁ (f₁ x)):
    FibreExact f₁ f₃ (u₂∘u₁) (v₂∘v₁) := by
  intro r z hz
  obtain ⟨y,hy,hyu⟩:=h₂ (v₁ r) z hz
  obtain ⟨x,hx,hxu⟩:=h₁ r y hy.1
  refine ⟨x,⟨hx.1,by change u₂ (u₁ x)=z;rw [hx.2,hy.2]⟩,?_⟩
  intro x' hx'
  have hcomm: f₂ (u₁ x')=v₁ r := by rw [hc,hx'.1]
  apply hxu _ ⟨hx'.1,hyu _ ⟨hcomm,hx'.2⟩⟩
end ActualBoundary

section SetUnit
variable {B P:Type*} (e:B→P)
def SetExact {A D:Type*}(u:A→D):Prop :=
  ∀ (b:B→A)(v:P→D),(∀ x,u (b x)=v (e x))→
    ∃! t:P→A,(∀ x,t (e x)=b x)∧(∀ p,u (t p)=v p)
theorem diagonal_surj {A:Type*}(he:Function.Surjective e):
    SetExact e (fun a:A=>(a,a)) := by
  intro b v h
  refine ⟨fun p=>(v p).1,⟨fun x=>?_,fun p=>?_⟩,?_⟩
  · exact (congrArg Prod.fst (h x)).symm
  · obtain ⟨x,rfl⟩:=he p
    change ((v (e x)).1,(v (e x)).1)=v (e x)
    rw [←h x]
  · intro t ht
    funext p
    exact congrArg Prod.fst (ht.2 p)
theorem diagonal_detect_surj :
    SetExact e (fun a:Bool=>(a,a))→Function.Surjective e := by
  classical
  intro h p
  by_contra hn
  let v:P→Bool×Bool:=fun x=>if x=p then (false,true) else (false,false)
  have hc:∀ x: B,(false,false)=v (e x) := by
    intro x
    have hne:e x≠p:=fun h=>hn ⟨x,h⟩
    simp [v,hne]
  obtain ⟨t,ht,_⟩:=h (fun _=>false) v hc
  have hp:=ht.2 p
  change (t p,t p)=v p at hp
  simp [v] at hp
theorem diagonal_exact_iff :
    SetExact e (fun a:Bool=>(a,a))↔Function.Surjective e :=
  ⟨diagonal_detect_surj e,diagonal_surj e⟩
theorem identity_set_exact {A:Type*}:SetExact e (id:A→A) := by
  intro b v h
  exact ⟨v,⟨fun x=>(h x).symm,fun _=>rfl⟩,fun t ht=>funext ht.2⟩
theorem endpoint_exact_intermediate_fails :
    SetExact (fun x : Empty => (Empty.elim x : Unit)) (id:Bool→Bool) ∧
      ¬ SetExact (fun x : Empty => (Empty.elim x : Unit)) (fun a:Bool=>(a,a)) := by
  refine ⟨identity_set_exact _,?_⟩
  intro h
  obtain ⟨x,_⟩:=(diagonal_detect_surj _ h) ()
  exact nomatch x
end SetUnit

section AbstractDiagonal
variable {C:Type*} [Category C] {B P:C} (e:B⟶P)
variable (D:C→C) (fst:∀A:C,D A⟶A) (snd:∀A:C,D A⟶A)
variable (delta:∀A:C,A⟶D A)
variable (pair:∀{X A:C},(X⟶A)→(X⟶A)→(X⟶D A))
variable (p1:∀{X A:C}(f g:X⟶A),pair f g≫fst A=f)
variable (p2:∀{X A:C}(f g:X⟶A),pair f g≫snd A=g)
variable (d1:∀A,delta A≫fst A=𝟙 A) (d2:∀A,delta A≫snd A=𝟙 A)
variable (ext:∀{X A:C}(u v:X⟶D A),u≫fst A=v≫fst A→u≫snd A=v≫snd A→u=v)
include p1 p2 d1 d2 ext in
theorem categorical_diagonal_iff_epi :
    (∀A,ExactLift e (delta A))↔Epi e := by
  constructor
  · intro h
    refine ⟨?_⟩
    intro A f g eq
    have hc:e≫f≫delta A=e≫pair f g:=ext _ _
      (by rw [Category.assoc,Category.assoc,d1,Category.comp_id,Category.assoc,p1])
      (by rw [Category.assoc,Category.assoc,d2,Category.comp_id,Category.assoc,p2,eq])
    obtain ⟨t,ht,_⟩:=h A (e≫f) (pair f g) (by simpa [Category.assoc] using hc)
    have h1:t=f := by
      have hv:=congrArg (fun u:P⟶D A=>u≫fst A) ht.2
      change (t≫delta A)≫fst A=pair f g≫fst A at hv
      rwa [Category.assoc,d1,Category.comp_id,p1] at hv
    have h2:t=g := by
      have hv:=congrArg (fun u:P⟶D A=>u≫snd A) ht.2
      change (t≫delta A)≫snd A=pair f g≫snd A at hv
      rwa [Category.assoc,d2,Category.comp_id,p2] at hv
    exact h1.symm.trans h2
  · intro h A b v hv
    letI:Epi e:=h
    have h1:e≫(v≫fst A)=b:=by rw [←Category.assoc,←hv,Category.assoc,d1,Category.comp_id]
    have h2:e≫(v≫snd A)=b:=by rw [←Category.assoc,←hv,Category.assoc,d2,Category.comp_id]
    have heq:v≫fst A=v≫snd A:=(cancel_epi e).1 (h1.trans h2.symm)
    refine ⟨v≫fst A,⟨h1,ext _ _ ?_ ?_⟩,?_⟩
    · rw [Category.assoc,d1,Category.comp_id]
    · rw [Category.assoc,d2,Category.comp_id,heq]
    · intro t ht
      exact (cancel_epi e).1 (ht.1.trans h1.symm)
end AbstractDiagonal
end LawCutBridge
