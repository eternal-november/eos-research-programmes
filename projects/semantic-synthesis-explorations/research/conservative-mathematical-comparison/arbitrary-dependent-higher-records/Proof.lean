import Mathlib
namespace DependentHigherRecords
universe u v w x

section DependentSections
variable {A : Type u} {B : Type v}
variable {F : B → Type w}
def Compatible (p : A → B) (s : (a : A) → F (p a)) : Prop :=
  ∀ a a' (h : p a = p a'), h ▸ s a = s a'

theorem transport_eq_path {b c : B} (h h' : b = c) (z : F b) :
    h ▸ z = h' ▸ z := by
  subst c
  rfl

theorem dependent_transport_apply (s : (b : B) → F b) (b c : B) (h : b = c) :
    h ▸ s b = s c := by
  subst c
  rfl

theorem compatible_restriction (p : A → B) (s : (b : B) → F b) :
    Compatible p (fun a => s (p a)) := by
  intro a a' h
  exact dependent_transport_apply _ _ _ h

noncomputable def descend (p : A → B) (hp : Function.Surjective p)
    (s : (a : A) → F (p a)) : (b : B) → F b :=
  fun b => (Classical.choose_spec (hp b)) ▸ s (Classical.choose (hp b))

theorem descend_rec (p : A → B) (hp : Function.Surjective p)
    (s : (a : A) → F (p a)) (hs : Compatible p s) (a : A) :
    descend p hp s (p a) = s a := by
  exact hs _ _ (Classical.choose_spec (hp (p a)))

theorem dependent_restrict_injective (p : A → B) (hp : Function.Surjective p)
    {s t : (b : B) → F b} (h : ∀ a, s (p a) = t (p a)) : s = t := by
  funext b
  obtain ⟨a,rfl⟩ := hp b
  exact h a

theorem dependent_descent (p : A → B) (hp : Function.Surjective p)
    (s : (a : A) → F (p a)) :
    Compatible p s ↔ ∃! t : (b : B) → F b, ∀ a, t (p a) = s a := by
  constructor
  · intro h
    refine ⟨descend p hp s,descend_rec p hp s h,?_⟩
    intro t ht
    apply dependent_restrict_injective p hp
    intro a
    rw [ht a,descend_rec p hp s h a]
  · rintro ⟨t,ht,_⟩ a a' h
    rw [← ht a,← ht a']
    exact dependent_transport_apply _ _ _ h

variable {E : Type u} {X Y : E → Type v}
def UnionSection (U V : E → Prop) (s : (e : E) → U e → X e)
    (t : (e : E) → V e → X e) : Prop :=
  ∀ e (hu : U e) (hv : V e), s e hu = t e hv

noncomputable def patch (U V : E → Prop) (s : (e : E) → U e → X e)
    (t : (e : E) → V e → X e) (e : E) (h : U e ∨ V e) : X e :=
  by
    classical
    exact if hu : U e then s e hu else t e (h.resolve_left hu)

theorem patch_left (U V : E → Prop) (s : (e : E) → U e → X e)
    (t : (e : E) → V e → X e) (e : E) (hu : U e) :
    patch U V s t e (.inl hu) = s e hu := by
  classical
  simp [patch,hu]

theorem patch_right (U V : E → Prop) (s : (e : E) → U e → X e)
    (t : (e : E) → V e → X e) (h : UnionSection U V s t)
    (e : E) (hv : V e) : patch U V s t e (.inr hv) = t e hv := by
  classical
  by_cases hu : U e
  · simpa [patch,hu] using h e hu hv
  · simp [patch,hu]

theorem union_section_unique (U V : E → Prop)
    (s : (e : E) → U e → X e) (t : (e : E) → V e → X e)
    {w w' : (e : E) → U e ∨ V e → X e}
    (h1 : ∀ e hu, w e (.inl hu) = s e hu)
    (h2 : ∀ e hv, w e (.inr hv) = t e hv)
    (h3 : ∀ e hu, w' e (.inl hu) = s e hu)
    (h4 : ∀ e hv, w' e (.inr hv) = t e hv) : w = w' := by
  funext e h
  cases h with
  | inl hu => exact (h1 e hu).trans (h3 e hu).symm
  | inr hv => exact (h2 e hv).trans (h4 e hv).symm

theorem union_section_iff (U V : E → Prop)
    (s : (e : E) → U e → X e) (t : (e : E) → V e → X e) :
    UnionSection U V s t ↔
    ∃! w : (e : E) → U e ∨ V e → X e,
      (∀ e hu, w e (.inl hu) = s e hu) ∧ (∀ e hv, w e (.inr hv) = t e hv) := by
  constructor
  · intro h
    use patch U V s t
    constructor
    · exact ⟨patch_left U V s t, patch_right U V s t h⟩
    · intro w hw
      exact union_section_unique U V s t hw.1 hw.2 (patch_left U V s t)
        (patch_right U V s t h)
  · rintro ⟨w,⟨hw1,hw2⟩,_⟩ e hu hv
    exact (hw1 e hu).symm.trans (hw2 e hv)

def RelativeLift (q : (e : E) → X e → Y e) (K : E → Prop)
    (y : (e : E) → Y e) (old : (e : E) → K e → X e) : Prop :=
  ∃ s : (e : E) → X e, (∀ e, q e (s e) = y e) ∧ (∀ e he, s e = old e he)

theorem relative_lift_necessary (q : (e : E) → X e → Y e) (K : E → Prop)
    (y : (e : E) → Y e) (old : (e : E) → K e → X e)
    (h : RelativeLift q K y old) :
    (∀ e he, q e (old e he) = y e) ∧ (∀ e, ¬ K e → ∃ x, q e x = y e) := by
  obtain ⟨s,hs,hm⟩ := h
  constructor
  · intro e he
    rw [← hm e he,hs e]
  · intro e _
    exact ⟨s e,hs e⟩

theorem relative_lift_sufficient (q : (e : E) → X e → Y e) (K : E → Prop)
    (y : (e : E) → Y e) (old : (e : E) → K e → X e)
    (h : (∀ e he, q e (old e he) = y e) ∧ (∀ e, ¬ K e → ∃ x, q e x = y e)) :
    RelativeLift q K y old := by
  classical
  let s : (e : E) → X e := fun e => if he : K e then old e he else Classical.choose (h.2 e he)
  refine ⟨s,?_,?_⟩
  · intro e
    by_cases he : K e
    · simpa [s,he] using h.1 e he
    · simpa [s,he] using Classical.choose_spec (h.2 e he)
  · intro e he
    simp [s,he]

theorem relative_lift_iff (q : (e : E) → X e → Y e) (K : E → Prop)
    (y : (e : E) → Y e) (old : (e : E) → K e → X e) :
    RelativeLift q K y old ↔
      (∀ e he, q e (old e he) = y e) ∧ (∀ e, ¬ K e → ∃ x, q e x = y e) :=
  ⟨relative_lift_necessary q K y old,relative_lift_sufficient q K y old⟩

theorem relative_lift_of_surjective (q : (e : E) → X e → Y e)
    (hq : ∀ e, Function.Surjective (q e)) (K : E → Prop)
    (y : (e : E) → Y e) (old : (e : E) → K e → X e)
    (h : ∀ e he, q e (old e he) = y e) : RelativeLift q K y old :=
  relative_lift_sufficient q K y old ⟨h,fun e _ => hq e (y e)⟩

end DependentSections

section ActualDegeneracy
variable {E : Type u} {E' : Type v} {I : Type w}
def NewPair (K : E → Prop) (D : E → I → Prop) (T : I → Prop) (e : E) : Prop :=
  ¬ K e ∧ ∀ i, T i → ¬ D e i

def MarkReflect (K : E → Prop) (K' : E' → Prop) (f : E → E') : Prop :=
  ∀ e, ¬ K e → ¬ K' (f e)

def RelativeDegReflect (K : E → Prop) (D : E → I → Prop) (D' : E' → I → Prop)
    (BD : E → I → Prop) (f : E → E') : Prop :=
  ∀ e i, ¬ K e → BD e i → D' (f e) i → D e i

def NewPairStable (K : E → Prop) (K' : E' → Prop)
    (D : E → I → Prop) (D' : E' → I → Prop) (BD : E → I → Prop)
    (f : E → E') : Prop :=
  ∀ e (T : I → Prop), (∀ i, T i → BD e i) → NewPair K D T e →
    NewPair K' D' T (f e)

theorem newpair_empty (K : E → Prop) (D : E → I → Prop) (e : E) :
    NewPair K D (fun _ => False) e ↔ ¬ K e := by
  simp [NewPair]

theorem newpair_singleton (K : E → Prop) (D : E → I → Prop) (e : E) (i : I) :
    NewPair K D (fun j => j=i) e ↔ ¬ K e ∧ ¬ D e i := by
  constructor
  · intro h
    exact ⟨h.1,h.2 i rfl⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1,fun j hj => hj.symm ▸ h2⟩

theorem stable_implies_mark (K : E → Prop) (K' : E' → Prop)
    (D : E → I → Prop) (D' : E' → I → Prop) (BD : E → I → Prop)
    (f : E → E') (h : NewPairStable K K' D D' BD f) : MarkReflect K K' f := by
  intro e he
  exact (h e (fun _ => False) (fun _ hf => hf.elim)
    ((newpair_empty K D e).mpr he)).1

theorem stable_implies_relative_degeneracy (K : E → Prop) (K' : E' → Prop)
    (D : E → I → Prop) (D' : E' → I → Prop) (BD : E → I → Prop)
    (f : E → E') (h : NewPairStable K K' D D' BD f) :
    RelativeDegReflect K D D' BD f := by
  intro e i he hb hd
  by_contra hh
  have H := h e (fun j => j=i) (fun j hj => hj.symm ▸ hb)
    ((newpair_singleton K D e i).mpr ⟨he,hh⟩)
  exact H.2 i rfl hd

theorem newpair_stable_of_two (K : E → Prop) (K' : E' → Prop)
    (D : E → I → Prop) (D' : E' → I → Prop) (BD : E → I → Prop)
    (f : E → E') (hm : MarkReflect K K' f)
    (hd : RelativeDegReflect K D D' BD f) : NewPairStable K K' D D' BD f := by
  intro e T hT hn
  exact ⟨hm e hn.1,fun i hi hi' => hn.2 i hi (hd e i hn.1 (hT i hi) hi')⟩

theorem exact_new_pair_criterion (K : E → Prop) (K' : E' → Prop)
    (D : E → I → Prop) (D' : E' → I → Prop) (BD : E → I → Prop)
    (f : E → E') :
    NewPairStable K K' D D' BD f ↔
      MarkReflect K K' f ∧ RelativeDegReflect K D D' BD f :=
  ⟨fun h => ⟨stable_implies_mark K K' D D' BD f h,
    stable_implies_relative_degeneracy K K' D D' BD f h⟩,
    fun h => newpair_stable_of_two K K' D D' BD f h.1 h.2⟩

theorem newpair_refine (K : E → Prop) (D : E → I → Prop)
    (T S : I → Prop) (h : ∀ i, T i → S i) (e : E)
    (hn : NewPair K D S e) : NewPair K D T e :=
  ⟨hn.1,fun i hi => hn.2 i (h i hi)⟩

theorem oldpair_stable (K : E → Prop) (K' : E' → Prop)
    (D : E → I → Prop) (D' : E' → I → Prop) (T : I → Prop)
    (f : E → E') (hm : ∀ e, K e → K' (f e))
    (hd : ∀ e i, D e i → D' (f e) i)
    (e : E) (h : ¬ NewPair K D T e) : ¬ NewPair K' D' T (f e) := by
  intro hn
  exact h ⟨fun hk => hn.1 (hm e hk),fun i hi hdi => hn.2 i hi (hd e i hdi)⟩

theorem newpair_iff_transport (K : E → Prop) (K' : E' → Prop)
    (D : E → I → Prop) (D' : E' → I → Prop) (BD : E → I → Prop)
    (f : E → E') (hm : ∀ e, K e → K' (f e))
    (hd : ∀ e i, D e i → D' (f e) i)
    (hs : NewPairStable K K' D D' BD f)
    (e : E) (T : I → Prop) (hT : ∀ i, T i → BD e i) :
    NewPair K D T e ↔ NewPair K' D' T (f e) := by
  constructor
  · exact hs e T hT
  · intro hn
    by_contra h
    exact oldpair_stable K K' D D' T f hm hd e h hn

theorem marks_reflect_comp {E'' : Type x} (K : E → Prop) (K' : E' → Prop)
    (K'' : E'' → Prop) (f : E → E') (g : E' → E'')
    (hf : MarkReflect K K' f) (hg : MarkReflect K' K'' g) :
    MarkReflect K K'' (g ∘ f) := fun e he => hg (f e) (hf e he)

theorem degeneracy_reflect_comp {E'' : Type x}
    (K : E → Prop) (K' : E' → Prop) (D : E → I → Prop) (D' : E' → I → Prop)
    (D'' : E'' → I → Prop) (BD : E → I → Prop) (BD' : E' → I → Prop)
    (f : E → E') (g : E' → E'') (hm : MarkReflect K K' f)
    (hb : ∀ e i, BD e i → BD' (f e) i)
    (hf : RelativeDegReflect K D D' BD f) (hg : RelativeDegReflect K' D' D'' BD' g) :
    RelativeDegReflect K D D'' BD (g ∘ f) :=
  fun e i he hbi hdi => hf e i he hbi (hg (f e) i (hm e he) (hb e i hbi) hdi)

theorem degree_zero_mark_only {E : Type u} {E' : Type v}
    (K : E → Prop) (K' : E' → Prop) (f : E → E') :
    NewPairStable K K' (fun _ (_ : Empty) => False) (fun _ _ => False)
      (fun _ _ => False) f ↔ MarkReflect K K' f := by
  rw [exact_new_pair_criterion]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,fun _ i => i.elim⟩

theorem degeneracy_reflect_vacuous (K : E → Prop) (D : E → I → Prop)
    (D' : E' → I → Prop) (f : E → E') :
    RelativeDegReflect K D D' (fun _ _ => False) f :=
  fun _ _ _ h _ => h.elim

theorem mark_and_deg_independent_1 :
    MarkReflect (fun _ : Unit => False) (fun _ : Unit => False) id ∧
      ¬ RelativeDegReflect (fun _ : Unit => False) (fun _ (_ : Unit) => False)
        (fun _ _ => True) (fun _ _ => True) id := by
  constructor
  · simp [MarkReflect]
  · intro h
    exact h () () (by simp) trivial trivial

theorem mark_and_deg_independent_2 :
    ¬ MarkReflect (fun _ : Unit => False) (fun _ : Unit => True) id ∧
      RelativeDegReflect (fun _ : Unit => False) (fun _ (_ : Unit) => False)
        (fun _ _ => True) (fun _ _ => False) id := by
  constructor
  · intro h
    exact h () (by simp) trivial
  · exact degeneracy_reflect_vacuous _ _ _ _

theorem collapsing_pair_creates_degeneracy :
    ¬ (fun (x : Bool × Bool) => x.1=x.2) (false,true) ∧
      (fun (x : Bool × Bool) => x.1=x.2) ((fun _ : Bool × Bool => (false,false)) (false,true)) := by
  decide

end ActualDegeneracy

section DiagramProjectivity
variable {I : Type u} {H : I → I → Type v}

structure Dia (I : Type u) (H : I → I → Type v) where
  obj : I → Type w
  act : {i j : I} → H i j → obj i → obj j

structure DMap (F G : Dia.{u,v,w} I H) where
  app : (i : I) → F.obj i → G.obj i
  nat : ∀ {i j} (h : H i j) (x : F.obj i), app j (F.act h x) = G.act h (app i x)

def dId (F : Dia.{u,v,w} I H) : DMap F F where
  app := fun _ x => x
  nat := by intros; rfl

def dComp {F G K : Dia.{u,v,w} I H} (f : DMap F G) (g : DMap G K) :
    DMap F K where
  app := fun i x => g.app i (f.app i x)
  nat := by intro i j h x; rw [f.nat,g.nat]

def dSurj {F G : Dia.{u,v,w} I H} (f : DMap F G) : Prop :=
  ∀ i, Function.Surjective (f.app i)

def Projective (F : Dia.{u,v,w} I H) : Prop :=
  ∀ (Y Z : Dia.{u,v,w} I H) (q : DMap Y Z), dSurj q →
    ∀ f : DMap F Z, ∃ l : DMap F Y, ∀ i x, q.app i (l.app i x) = f.app i x

theorem projective_retract {F G : Dia.{u,v,w} I H}
    (s : DMap F G) (r : DMap G F)
    (hr : ∀ i x, r.app i (s.app i x) = x) (hG : Projective G) : Projective F := by
  intro Y Z q hq f
  obtain ⟨l,hl⟩ := hG Y Z q hq (dComp r f)
  refine ⟨dComp s l,?_⟩
  intro i x
  simpa [dComp,hr] using hl i (s.app i x)

def dPlus (F G : Dia.{u,v,w} I H) : Dia.{u,v,w} I H where
  obj i := F.obj i ⊕ G.obj i
  act h := Sum.map (F.act h) (G.act h)

def plusMap {F G F' G' : Dia.{u,v,w} I H}
    (f : DMap F F') (g : DMap G G') : DMap (dPlus F G) (dPlus F' G') where
  app i := Sum.map (f.app i) (g.app i)
  nat := by
    intro i j h x
    cases x with
    | inl x => simp only [dPlus,Sum.map_inl,f.nat]
    | inr x => simp only [dPlus,Sum.map_inr,g.nat]

theorem plus_surj {F G F' G' : Dia.{u,v,w} I H}
    (f : DMap F F') (g : DMap G G') (hf : dSurj f) (hg : dSurj g) :
    dSurj (plusMap f g) := by
  intro i x
  cases x with
  | inl x =>
    obtain ⟨y,hy⟩ := hf i x
    exact ⟨Sum.inl y,by simp [plusMap,hy]⟩
  | inr x =>
    obtain ⟨y,hy⟩ := hg i x
    exact ⟨Sum.inr y,by simp [plusMap,hy]⟩

theorem dId_surj (F : Dia.{u,v,w} I H) : dSurj (dId F) :=
  fun _ x => ⟨x,rfl⟩

theorem projective_plus {F G : Dia.{u,v,w} I H}
    (hF : Projective F) (hG : Projective G) : Projective (dPlus F G) := by
  intro Y Z q hq f
  let fF : DMap F Z := ⟨fun i x => f.app i (.inl x),fun h x => f.nat h (.inl x)⟩
  let fG : DMap G Z := ⟨fun i x => f.app i (.inr x),fun h x => f.nat h (.inr x)⟩
  obtain ⟨l,hl⟩ := hF Y Z q hq fF
  obtain ⟨r,hr⟩ := hG Y Z q hq fG
  let k : DMap (dPlus F G) Y :=
    ⟨fun i x => Sum.elim (l.app i) (r.app i) x,by
      intro i j h x
      cases x with
      | inl x => exact l.nat h x
      | inr x => exact r.nat h x⟩
  refine ⟨k,?_⟩
  intro i x
  cases x with
  | inl x => exact hl i x
  | inr x => exact hr i x

theorem projective_summand_left {F G : Dia.{u,v,w} I H}
    (h : Projective (dPlus F G)) : Projective F := by
  intro Y Z q hq f
  obtain ⟨v,hv⟩ := h (dPlus Y G) (dPlus Z G) (plusMap q (dId G))
    (plus_surj q (dId G) hq (dId_surj G)) (plusMap f (dId G))
  have hv' (i : I) (x : F.obj i) :
      ∃ y : Y.obj i, v.app i (Sum.inl x) = Sum.inl y ∧ q.app i y = f.app i x := by
    have h0 := hv i (Sum.inl x)
    cases heq : v.app i (Sum.inl x) with
    | inl y =>
      refine ⟨y,rfl,?_⟩
      rw [heq] at h0
      change Sum.inl (q.app i y) = Sum.inl (f.app i x) at h0
      exact Sum.inl.inj h0
    | inr y => simp [plusMap,heq] at h0
  classical
  let lapp (i : I) (x : F.obj i) : Y.obj i := Classical.choose (hv' i x)
  have hleft (i : I) (x : F.obj i) :
      v.app i (.inl x) = .inl (lapp i x) := (Classical.choose_spec (hv' i x)).1
  let l : DMap F Y :=
    ⟨lapp,by
      intro i j a x
      have h0 := v.nat a (Sum.inl x)
      change v.app j (.inl (F.act a x)) = Sum.map (Y.act a) (G.act a) (v.app i (.inl x)) at h0
      rw [hleft,hleft] at h0
      exact Sum.inl.inj h0⟩
  exact ⟨l,fun i x => (Classical.choose_spec (hv' i x)).2⟩

theorem projective_summand_right {F G : Dia.{u,v,w} I H}
    (h : Projective (dPlus F G)) : Projective G := by
  let s : DMap (dPlus G F) (dPlus F G) := ⟨fun _ x => x.swap,by
    intro i j a x; cases x <;> rfl⟩
  let r : DMap (dPlus F G) (dPlus G F) := ⟨fun _ x => x.swap,by
    intro i j a x; cases x <;> rfl⟩
  have h' : Projective (dPlus G F) :=
    projective_retract s r (by intro i x; cases x <;> rfl) h
  exact projective_summand_left h'

def Stable (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop) : Prop :=
  ∀ {i j} (h : H i j) (x : F.obj i), P i x → P j (F.act h x)

def subD (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop) (hP : Stable F P) :
    Dia.{u,v,w} I H where
  obj i := {x : F.obj i // P i x}
  act h x := ⟨F.act h x.1,hP h x.1 x.2⟩

def subJoin (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop)
    (hP : Stable F P) (hN : Stable F (fun i x => ¬ P i x)) :
    DMap (dPlus (subD F P hP) (subD F (fun i x => ¬ P i x) hN)) F :=
  ⟨fun _ x => Sum.elim Subtype.val Subtype.val x,by
    intro i j a x
    cases x <;> rfl⟩

noncomputable def subSplit (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop)
    (hP : Stable F P) (hN : Stable F (fun i x => ¬ P i x)) :
    DMap F (dPlus (subD F P hP) (subD F (fun i x => ¬ P i x) hN)) := by
  classical
  refine ⟨fun i x => if hp : P i x then Sum.inl ⟨x,hp⟩ else Sum.inr ⟨x,hp⟩,?_⟩
  intro i j a x
  by_cases hp : P i x
  · simp [hp,hP a x hp,dPlus,subD]
  · simp [hp,hN a x hp,dPlus,subD]

theorem subJoin_split (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop)
    (hP : Stable F P) (hN : Stable F (fun i x => ¬ P i x)) (i : I) (x : F.obj i) :
    (subJoin F P hP hN).app i ((subSplit F P hP hN).app i x) = x := by
  classical
  by_cases h : P i x <;> simp [subJoin,subSplit,h]

theorem subSplit_join (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop)
    (hP : Stable F P) (hN : Stable F (fun i x => ¬ P i x))
    (i : I) (x : (dPlus (subD F P hP) (subD F (fun i x => ¬ P i x) hN)).obj i) :
    (subSplit F P hP hN).app i ((subJoin F P hP hN).app i x) = x := by
  classical
  cases x with
  | inl x => simp [subJoin,subSplit,x.2]
  | inr x => simp [subJoin,subSplit,x.2]

theorem split_predicate_projective (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop)
    (hP : Stable F P) (hN : Stable F (fun i x => ¬ P i x))
    (hF : Projective F) : Projective (subD F P hP) := by
  apply projective_summand_left (G:=subD F (fun i x => ¬ P i x) hN)
  exact projective_retract (subJoin F P hP hN) (subSplit F P hP hN)
    (subSplit_join F P hP hN) hF

theorem split_complement_projective (F : Dia.{u,v,w} I H) (P : (i : I) → F.obj i → Prop)
    (hP : Stable F P) (hN : Stable F (fun i x => ¬ P i x))
    (hF : Projective F) : Projective (subD F (fun i x => ¬ P i x) hN) := by
  apply projective_summand_right (F:=subD F P hP)
  exact projective_retract (subJoin F P hP hN) (subSplit F P hP hN)
    (subSplit_join F P hP hN) hF

theorem relative_complement_stable_projective (F : Dia.{u,v,w} I H)
    (P : (i : I) → F.obj i → Prop)
    (hP : Stable F P) (hN : Stable F (fun i x => ¬ P i x))
    (hF : Projective F) :
    Projective (subD F P hP) ∧ Projective (subD F (fun i x => ¬ P i x) hN) :=
  ⟨split_predicate_projective F P hP hN hF,split_complement_projective F P hP hN hF⟩

end DiagramProjectivity

section ArrowProjectivity
variable {X Y : Type u}

def Square {X Y U V : Type u} (f : X → Y) (g : U → V)
    (a : X → U) (b : Y → V) : Prop := ∀ x, b (f x) = g (a x)

def ArrowProjective (f : X → Y) : Prop :=
  ∀ (U V U' V' : Type u) (g : U → V) (g' : U' → V')
    (q : U → U') (r : V → V'), Function.Surjective q → Function.Surjective r →
    Square g g' q r → ∀ (a : X → U') (b : Y → V'), Square f g' a b →
      ∃ c : X → U, ∃ d : Y → V, Square f g c d ∧
        (∀ x, q (c x) = a x) ∧ (∀ y, r (d y) = b y)

theorem arrow_projective_injective (f : X → Y) (h : ArrowProjective f) :
    Function.Injective f := by
  let g : X → X ⊕ Y := Sum.inl
  let r : X ⊕ Y → Y := Sum.elim f id
  have hr : Function.Surjective r := fun y => ⟨Sum.inr y,rfl⟩
  obtain ⟨c,d,hs,hc,_⟩ := h X (X ⊕ Y) X Y g f id r
    (fun x => ⟨x,rfl⟩) hr (fun _ => rfl) id id (fun _ => rfl)
  intro x x' hxx
  have h1 := hs x
  have h2 := hs x'
  change d (f x) = Sum.inl (c x) at h1
  change d (f x') = Sum.inl (c x') at h2
  have he : c x = c x' := Sum.inl.inj (h1.symm.trans ((congrArg d hxx).trans h2))
  have cx : c x = x := hc x
  have cx' : c x' = x' := hc x'
  exact cx.symm.trans (he.trans cx')

theorem injective_arrow_projective (f : X → Y) (hf : Function.Injective f) :
    ArrowProjective f := by
  classical
  intro U V U' V' g g' q r hq hr hsq a b hs
  let c : X → U := fun x => Classical.choose (hq (a x))
  have hc (x : X) : q (c x) = a x := Classical.choose_spec (hq (a x))
  let d : Y → V := fun y => if hy : ∃ x, f x = y
    then g (c (Classical.choose hy)) else Classical.choose (hr (b y))
  have hd (x : X) : d (f x) = g (c x) := by
    have h : ∃ x', f x' = f x := ⟨x,rfl⟩
    have e := hf (Classical.choose_spec h)
    simp [d, h,e]
  refine ⟨c,d,hd,hc,?_⟩
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := hy
    rw [hd,hsq (c x),hc x,hs x]
  · simpa [d,hy] using Classical.choose_spec (hr (b y))

theorem arrow_projective_iff (f : X → Y) :
    ArrowProjective f ↔ Function.Injective f :=
  ⟨arrow_projective_injective f,injective_arrow_projective f⟩

theorem merging_arrow_not_projective :
    ¬ ArrowProjective (fun _ : Bool => ()) := by
  intro h
  have x : false=true := (arrow_projective_injective _ h) rfl
  cases x

end ArrowProjectivity

section NewSubdiagrams
variable {J : Type u} {H : J → J → Type v} {I : Type x}

theorem stable_unmarked (F : Dia.{u,v,w} J H) (K : (j : J) → F.obj j → Prop)
    (h : ∀ {j j'} (a : H j j'), MarkReflect (K j) (K j') (F.act a)) :
    Stable F (fun j x => ¬ K j x) :=
  fun a x hx => h a x hx

theorem stable_newpair_diagram (F : Dia.{u,v,w} J H)
    (K : (j : J) → F.obj j → Prop) (D BD : (j : J) → F.obj j → I → Prop)
    (T : I → Prop)
    (hT : ∀ j e i, T i → BD j e i)
    (hm : ∀ {j j'} (a : H j j'), MarkReflect (K j) (K j') (F.act a))
    (hd : ∀ {j j'} (a : H j j'), RelativeDegReflect (K j) (D j) (D j') (BD j) (F.act a)) :
    Stable F (fun j e => NewPair (K j) (D j) T e) := by
  intro j j' a e h
  exact (newpair_stable_of_two _ _ _ _ _ _ (hm a) (hd a)) e T (hT j e) h

theorem stable_oldpair_diagram (F : Dia.{u,v,w} J H)
    (K : (j : J) → F.obj j → Prop) (D : (j : J) → F.obj j → I → Prop)
    (T : I → Prop)
    (hm : Stable F K)
    (hd : ∀ {j j'} (a : H j j') e i, D j e i → D j' (F.act a e) i) :
    Stable F (fun j e => ¬ NewPair (K j) (D j) T e) := by
  intro j j' a e h
  exact oldpair_stable _ _ _ _ _ _ (hm a) (hd a) e h

theorem newpart_projective_of_unmarked
    (F : Dia.{u,v,w} J H) (K : (j : J) → F.obj j → Prop)
    (D BD : (j : J) → F.obj j → I → Prop) (T : I → Prop)
    (hT : ∀ j e i, T i → BD j e i)
    (hm : ∀ {j j'} (a : H j j'), MarkReflect (K j) (K j') (F.act a))
    (hdr : ∀ {j j'} (a : H j j'), RelativeDegReflect (K j) (D j) (D j') (BD j) (F.act a))
    (hdp : ∀ {j j'} (a : H j j') e i, D j e i → D j' (F.act a e) i)
    (hproj : Projective (subD F (fun j e => ¬ K j e) (stable_unmarked F K hm))) :
    ∃ hs : Stable F (fun j e => NewPair (K j) (D j) T e),
      Projective (subD F (fun j e => NewPair (K j) (D j) T e) hs) := by
  let U := subD F (fun j e => ¬ K j e) (stable_unmarked F K hm)
  let P : (j : J) → U.obj j → Prop := fun j e => ∀ i, T i → ¬ D j e.1 i
  have hp : Stable U P := by
    intro j j' a e he h hi hdi
    exact he h hi (hdr a e.1 h e.2 (hT j e.1 h hi) hdi)
  have hn : Stable U (fun j e => ¬ P j e) := by
    intro j j' a e he h
    exact he (fun i hi hdi => h i hi (hdp a e.1 i hdi))
  have hPP : Projective (subD U P hp) := split_predicate_projective U P hp hn hproj
  let hs : Stable F (fun j e => NewPair (K j) (D j) T e) :=
    by intro j j' a e he; exact stable_newpair_diagram F K D BD T hT hm hdr a e he
  let N := subD F (fun j e => NewPair (K j) (D j) T e) hs
  let i : DMap N (subD U P hp) := ⟨fun _ e => ⟨⟨e.1,e.2.1⟩,e.2.2⟩,by
    intro a b g e; rfl⟩
  let r : DMap (subD U P hp) N := ⟨fun _ e => ⟨e.1.1,⟨e.1.2,e.2⟩⟩,by
    intro a b g e; rfl⟩
  exact ⟨hs,projective_retract i r (by intro j e; rfl) hPP⟩

end NewSubdiagrams

section RelativeRetracts
variable {I : Type u} {H : I → I → Type v}

theorem reflect_old_of_split {F G : Dia.{u,v,w} I H}
    (s : DMap F G) (r : DMap G F) (hr : ∀ j x, r.app j (s.app j x) = x)
    (P : (j : I) → F.obj j → Prop) (Q : (j : I) → G.obj j → Prop)
    (hs : ∀ j x, P j x → Q j (s.app j x))
    (hR : ∀ j y, Q j y → P j (r.app j y)) (j : I) (x : F.obj j) :
    P j x ↔ Q j (s.app j x) := by
  constructor
  · exact hs j x
  · intro h
    simpa [hr] using hR j (s.app j x) h

theorem retract_complement_stable {F G : Dia.{u,v,w} I H}
    (s : DMap F G) (r : DMap G F) (hr : ∀ j x, r.app j (s.app j x) = x)
    (P : (j : I) → F.obj j → Prop) (Q : (j : I) → G.obj j → Prop)
    (hs : ∀ j x, P j x → Q j (s.app j x))
    (hR : ∀ j y, Q j y → P j (r.app j y))
    (hN : Stable G (fun j y => ¬ Q j y)) :
    Stable F (fun j x => ¬ P j x) := by
  intro j j' a x h hx
  have h1 : ¬ Q j (s.app j x) := fun hq =>
    h ((reflect_old_of_split s r hr P Q hs hR j x).mpr hq)
  have h2 := hN a (s.app j x) h1
  rw [← s.nat] at h2
  exact h2 (hs j' (F.act a x) hx)

theorem relative_old_retract_projective {F G : Dia.{u,v,w} I H}
    (s : DMap F G) (r : DMap G F) (hr : ∀ j x, r.app j (s.app j x) = x)
    (P : (j : I) → F.obj j → Prop) (Q : (j : I) → G.obj j → Prop)
    (hs : ∀ j x, P j x → Q j (s.app j x))
    (hR : ∀ j y, Q j y → P j (r.app j y))
    (hp : Stable F P)
    (hN : Stable G (fun j y => ¬ Q j y))
    (hproj : Projective (subD G (fun j y => ¬ Q j y) hN)) :
    ∃ hNF : Stable F (fun j x => ¬ P j x),
      Projective (subD F (fun j x => ¬ P j x) hNF) := by
  let GN := subD G (fun j y => ¬ Q j y) hN
  let hNF : Stable F (fun j x => ¬ P j x) :=
    by intro j j' a x hx; exact retract_complement_stable s r hr P Q hs hR hN a x hx
  let FN := subD F (fun j x => ¬ P j x) hNF
  let V : (j : I) → GN.obj j → Prop := fun j y => ¬ P j (r.app j y.1)
  have hv : Stable GN V := by
    intro j j' a y hy
    change ¬ P j' (r.app j' (G.act a y.1))
    rw [r.nat]
    exact hNF a _ hy
  have hvc : Stable GN (fun j y => ¬ V j y) := by
    intro j j' a y hy hnew
    have hpy : P j (r.app j y.1) := Classical.not_not.mp hy
    apply hnew
    change P j' (r.app j' (G.act a y.1))
    rw [r.nat]
    exact hp a _ hpy
  let W := subD GN V hv
  have hWP : Projective W := split_predicate_projective GN V hv hvc hproj
  let i : DMap FN W :=
    ⟨fun j x => ⟨⟨s.app j x.1,fun hq => x.2 ((reflect_old_of_split s r hr P Q hs hR j x.1).mpr hq)⟩,
      by simpa [V,hr] using x.2⟩,by
      intro j j' a x
      apply Subtype.ext
      apply Subtype.ext
      exact s.nat a x.1⟩
  let rr : DMap W FN := ⟨fun j y => ⟨r.app j y.1.1,y.2⟩,by
    intro j j' a y
    apply Subtype.ext
    exact r.nat a y.1.1⟩
  refine ⟨hNF,projective_retract i rr ?_ hWP⟩
  intro j x
  apply Subtype.ext
  exact hr j x.1

end RelativeRetracts

section FlatAtomObstruction
inductive Flat (A : Type u) where
  | bottom
  | atom : A → Flat A
  | top
deriving DecidableEq
variable {A : Type u}
def below : Flat A → Flat A → Prop
  | .bottom, _ => True
  | _, .top => True
  | .atom a, .atom b => a = b
  | _, _ => False

def joinFlat [DecidableEq A] : Flat A → Flat A → Flat A
  | .bottom, y => y
  | x, .bottom => x
  | .atom a,.atom b => if a=b then .atom a else .top
  | _,_ => .top

theorem atom_below_atom (a b : A) : below (Flat.atom a) (Flat.atom b) ↔ a=b :=
  Iff.rfl

theorem below_atom_cases (a : A) (x : Flat A) :
    below x (.atom a) ↔ x = .bottom ∨ x = .atom a := by
  cases x <;> simp [below]

theorem joining_atom_test [DecidableEq A] (b c : A) (h : b≠c) (x : Flat A) :
    below (.atom c) (joinFlat (.atom b) x) ↔
      x = .top ∨ ∃ a, a≠b ∧ x=.atom a := by
  cases x with
  | bottom => simp [joinFlat,below,Ne.symm h]
  | atom a =>
    by_cases ha : b=a
    · subst a
      simp [joinFlat,below,Ne.symm h]
    · simp [joinFlat,below,ha,Ne.symm ha]
  | top => simp [joinFlat,below]

theorem good_atom_minimal [DecidableEq A] (b c a : A) (hbc : b≠c)
    (x : Flat A) (hx : below x (.atom a))
    (hg : below (.atom c) (joinFlat (.atom b) x)) : x = .atom a := by
  rcases (below_atom_cases a x).mp hx with h | h
  · subst x
    have h' := (joining_atom_test b c hbc (.bottom)).mp hg
    simp at h'
  · exact h

theorem generator_contains_every_good_atom [DecidableEq A] (b c : A) (hbc : b≠c)
    (G : Set (Flat A))
    (hgood : ∀ g ∈ G, below (.atom c) (joinFlat (.atom b) g))
    (hcover : ∀ x, below (.atom c) (joinFlat (.atom b) x) →
      ∃ g ∈ G, below g x) (a : A) (ha : a≠b) :
    Flat.atom a ∈ G := by
  have h := (joining_atom_test b c hbc (.atom a)).mpr (Or.inr ⟨a,ha,rfl⟩)
  obtain ⟨g,hg,hga⟩ := hcover (.atom a) h
  have eq := good_atom_minimal b c a hbc g hga (hgood g hg)
  simpa [eq] using hg

end FlatAtomObstruction

end DependentHigherRecords
