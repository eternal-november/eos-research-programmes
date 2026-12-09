import Mathlib
namespace NativeReuse
universe u v w z
structure Contexts where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  comp_id : ∀ {a b} (f : Hom a b), comp f (id a) = f
  id_comp : ∀ {a b} (f : Hom a b), comp (id b) f = f
  assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)
structure Family (C : Contexts.{u,v}) where
  Val : C.Obj → Type w
  act : {a b : C.Obj} → C.Hom a b → Val b → Val a
  act_id : ∀ c (x : Val c), act (C.id c) x = x
  act_comp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) (x : Val c),
    act (C.comp g f) x = act f (act g x)
structure NatMap {C : Contexts.{u,v}} (A : Family.{u,v,w} C) (B : Family.{u,v,z} C) where
  app : (c : C.Obj) → A.Val c → B.Val c
  natural : ∀ {a b} (f : C.Hom a b) (x : A.Val b),
    app a (A.act f x) = B.act f (app b x)
variable {C : Contexts.{u,v}}
def Onto {A : Family.{u,v,w} C} {W : Family.{u,v,z} C} (p : NatMap W A) : Prop :=
  ∀ c (x : A.Val c), ∃ y : W.Val c, p.app c y = x
def Section {A : Family.{u,v,w} C} {W : Family.{u,v,z} C}
    (p : NatMap W A) (s : NatMap A W) : Prop :=
  ∀ c x, p.app c (s.app c x)=x
def compose {A : Family.{u,v,w} C} {B : Family.{u,v,z} C}
    {D : Family C} (g : NatMap B D) (f : NatMap A B) : NatMap A D where
  app c x := g.app c (f.app c x)
  natural h x := by rw [f.natural,g.natural]
def Cover (A : Family.{u,v,w} C) : Family.{u,v,max u v w} C where
  Val d := Σ c : C.Obj, A.Val c × C.Hom d c
  act h x := ⟨x.1,x.2.1,C.comp x.2.2 h⟩
  act_id d x := by
    rcases x with ⟨c,a,f⟩
    simp only [C.comp_id]
  act_comp g f x := by
    rcases x with ⟨c,a,h⟩
    simp only [C.assoc]
def pi (A : Family.{u,v,w} C) : NatMap (Cover A) A where
  app _ x := A.act x.2.2 x.2.1
  natural f x := A.act_comp x.2.2 f x.2.1
theorem cover_onto (A : Family.{u,v,w} C) : Onto (pi A) := by
  intro c a
  exact ⟨⟨c,a,C.id c⟩,A.act_id c a⟩
def coverMap {A : Family.{u,v,w} C} {W : Family.{u,v,z} C}
    (lift : ∀ c, A.Val c → W.Val c) : NatMap (Cover A) W where
  app _ x := W.act x.2.2 (lift x.1 x.2.1)
  natural f x := W.act_comp x.2.2 f (lift x.1 x.2.1)
theorem coverMap_over {A : Family.{u,v,w} C} {W : Family.{u,v,z} C}
    (p : NatMap W A) (lift : ∀ c, A.Val c→W.Val c)
    (hl : ∀ c a, p.app c (lift c a)=a) :
    ∀ d x, p.app d ((coverMap lift).app d x)=(pi A).app d x := by
  intro d x
  change p.app d (W.act x.2.2 (lift x.1 x.2.1))=A.act x.2.2 x.2.1
  rw [p.natural,hl]
theorem lift_from_cover_section {A : Family.{u,v,w} C} {W : Family.{u,v,z} C}
    (p : NatMap W A) (hp : Onto p) (s : NatMap A (Cover A)) (hs : Section (pi A) s) :
    ∃ t : NatMap A W, Section p t := by
  classical
  choose lift hl using hp
  refine ⟨compose (coverMap lift) s,?_⟩
  intro c a
  change p.app c ((coverMap lift).app c (s.app c a))=a
  rw [coverMap_over p lift hl,hs]
def Tag {A : Family.{u,v,w} C} {d : C.Obj} (x : (Cover A).Val d) : Σ c, A.Val c :=
  ⟨x.1,x.2.1⟩
theorem selected_tag_natural {A : Family.{u,v,w} C}
    (s : NatMap A (Cover A)) {d c : C.Obj} (f : C.Hom d c) (a : A.Val c) :
    Tag (s.app d (A.act f a)) = Tag (s.app c a) := by
  rw [s.natural]
  rfl
theorem supplier_tag_via_arrow {A : Family.{u,v,w} C}
    (s : NatMap A (Cover A)) (hs : Section (pi A) s)
    {d c : C.Obj} {b : A.Val d} {a : A.Val c} {f : C.Hom d c}
    (h : s.app d b = ⟨c,a,f⟩) : A.act f a=b ∧ Tag (s.app c a)=⟨c,a⟩ := by
  have hp := hs d b
  rw [h] at hp
  change A.act f a=b at hp
  refine ⟨hp,?_⟩
  have he := selected_tag_natural s f a
  rw [hp,h] at he
  exact he.symm
theorem same_tag_arrow_eq {A : Family.{u,v,w} C} {d c : C.Obj}
    {a : A.Val c} {f g : C.Hom d c}
    (h : (⟨c,a,f⟩ : (Cover A).Val d)=⟨c,a,g⟩) : f=g := by
  have he := (Sigma.mk.inj_iff.mp h).2
  exact congrArg Prod.snd (eq_of_heq he)
theorem generic_selected_idempotent {A : Family.{u,v,w} C}
    (s : NatMap A (Cover A)) (hs : Section (pi A) s)
    (c : C.Obj) (a : A.Val c) (e : C.Hom c c)
    (hg : s.app c a=⟨c,a,e⟩) :
    A.act e a=a ∧ C.comp e e=e := by
  have ha := hs c a
  rw [hg] at ha
  change A.act e a=a at ha
  refine ⟨ha,?_⟩
  have he := s.natural e a
  rw [ha,hg] at he
  exact (same_tag_arrow_eq he).symm
theorem selected_arrow_is_fixed {A : Family.{u,v,w} C}
    (s : NatMap A (Cover A)) (hs : Section (pi A) s)
    (c : C.Obj) (a : A.Val c) (e : C.Hom c c)
    (hg : s.app c a=⟨c,a,e⟩)
    {d : C.Obj} {b : A.Val d} {f : C.Hom d c}
    (hf : s.app d b=⟨c,a,f⟩) :
    A.act f a=b ∧ C.comp e f=f := by
  have ha := hs d b
  rw [hf] at ha
  change A.act f a=b at ha
  refine ⟨ha,?_⟩
  have he := s.natural f a
  rw [ha,hf,hg] at he
  exact (same_tag_arrow_eq he).symm
theorem fixed_arrow_unique {A : Family.{u,v,w} C}
    (s : NatMap A (Cover A))
    (c : C.Obj) (a : A.Val c) (e : C.Hom c c)
    (hg : s.app c a=⟨c,a,e⟩)
    {d : C.Obj} {b : A.Val d} {f g : C.Hom d c}
    (hf : s.app d b=⟨c,a,f⟩) (hg1 : A.act g a=b) (hg2 : C.comp e g=g) :
    g=f := by
  have he := s.natural g a
  rw [hg1,hf,hg] at he
  change (⟨c,a,f⟩ : (Cover A).Val d)=⟨c,a,C.comp e g⟩ at he
  rw [hg2] at he
  exact (same_tag_arrow_eq he).symm
theorem fixed_generic_lift {A : Family.{u,v,w} C} {W : Family.{u,v,z} C}
    (p : NatMap W A) {c : C.Obj} {a : A.Val c} {e : C.Hom c c}
    {y : W.Val c} (hy : p.app c y=a)
    (ha : A.act e a=a) (he : C.comp e e=e) :
    p.app c (W.act e y)=a ∧ W.act e (W.act e y)=W.act e y := by
  constructor
  · rw [p.natural,hy,ha]
  · rw [← W.act_comp,he]
end NativeReuse

namespace NativeReuse
universe u v w z t
variable {C : Contexts.{u,v}}
structure Lengths (C : Contexts.{u,v}) where
  length : {a b : C.Obj} → C.Hom a b → ℕ
  ident : ∀ c, length (C.id c)=0
  comp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b),
    length (C.comp g f) ≤ length g + length f
structure Grade (L : Lengths C) (A : Family.{u,v,w} C) where
  cost : (c : C.Obj) → A.Val c → ℕ
  action_bound : ∀ {a b} (f : C.Hom a b) (x : A.Val b),
    cost a (A.act f x) ≤ cost b x + L.length f
def Shift {A : Family.{u,v,w} C} {B : Family.{u,v,z} C} {L : Lengths C}
    (μ : Grade L A) (ν : Grade L B) (s : NatMap A B) (δ : ℕ) : Prop :=
  ∀ c x, ν.cost c (s.app c x) ≤ μ.cost c x + δ
def GradeOnto {A : Family.{u,v,w} C} {W : Family.{u,v,z} C} {L : Lengths C}
    (μ : Grade L A) (nu : Grade L W) (p : NatMap W A) : Prop :=
  Shift nu μ p 0 ∧ ∀ c x, ∃ y, p.app c y=x ∧ nu.cost c y≤μ.cost c x
def coverGrade {A : Family.{u,v,w} C} {L : Lengths C} (μ : Grade L A) :
    Grade L (Cover A) where
  cost _ x := μ.cost x.1 x.2.1 + L.length x.2.2
  action_bound f x := by
    change μ.cost x.1 x.2.1 + L.length (C.comp x.2.2 f) ≤
      μ.cost x.1 x.2.1 + L.length x.2.2 + L.length f
    have hl := L.comp x.2.2 f
    omega
theorem weighted_cover_onto {A : Family.{u,v,w} C} {L : Lengths C} (μ : Grade L A) :
    GradeOnto μ (coverGrade μ) (pi A) := by
  constructor
  · intro c x
    simpa [coverGrade,pi] using μ.action_bound x.2.2 x.2.1
  · intro c x
    refine ⟨⟨c,x,C.id c⟩,A.act_id c x,?_⟩
    simp [coverGrade,L.ident]
theorem weighted_lifts_nonexpansive {A : Family.{u,v,w} C}
    {W : Family.{u,v,z} C} {L : Lengths C} (μ : Grade L A) (nu : Grade L W)
    (lift : ∀ c,A.Val c→W.Val c)
    (hl : ∀ c a, nu.cost c (lift c a)≤μ.cost c a) :
    Shift (coverGrade μ) nu (coverMap lift) 0 := by
  intro d x
  have hb := nu.action_bound x.2.2 (lift x.1 x.2.1)
  change nu.cost d (W.act x.2.2 (lift x.1 x.2.1)) ≤
    μ.cost x.1 x.2.1 + L.length x.2.2 + 0
  have hh := hl x.1 x.2.1
  omega
theorem shift_comp {A : Family.{u,v,w} C} {B : Family.{u,v,z} C}
    {D : Family.{u,v,t} C} {L : Lengths C}
    (μ : Grade L A) (ν : Grade L B) (ξ : Grade L D)
    (f : NatMap A B) (g : NatMap B D) {δ ε : ℕ}
    (hf : Shift μ ν f δ) (hg : Shift ν ξ g ε) :
    Shift μ ξ (compose g f) (δ+ε) := by
  intro c x
  change ξ.cost c (g.app c (f.app c x)) ≤ μ.cost c x + (δ+ε)
  have h1 := hf c x
  have h2 := hg c (f.app c x)
  omega
theorem universal_weighted_lift {A : Family.{u,v,w} C}
    {W : Family.{u,v,z} C} {L : Lengths C} (μ : Grade L A) (nu : Grade L W)
    (p : NatMap W A) (hp : GradeOnto μ nu p)
    (s : NatMap A (Cover A)) (hs : Section (pi A) s) {δ : ℕ}
    (hδ : Shift μ (coverGrade μ) s δ) :
    ∃ t : NatMap A W, Section p t ∧ Shift μ nu t δ := by
  classical
  choose lift hl using hp.2
  let T := coverMap lift
  have hT : Shift (coverGrade μ) nu T 0 :=
    weighted_lifts_nonexpansive μ nu lift (fun c a => (hl c a).2)
  refine ⟨compose T s,?_,?_⟩
  · intro c a
    change p.app c ((coverMap lift).app c (s.app c a))=a
    rw [coverMap_over p lift (fun c a => (hl c a).1),hs]
  · simpa using shift_comp μ (coverGrade μ) nu s T hδ hT
theorem cover_shift_exact_selected {A : Family.{u,v,w} C} {L : Lengths C} (μ : Grade L A)
    (s : NatMap A (Cover A)) {δ : ℕ} :
    Shift μ (coverGrade μ) s δ ↔
      ∀ d (b : A.Val d) c (a : A.Val c) (f : C.Hom d c),
        s.app d b=⟨c,a,f⟩ → μ.cost c a+L.length f ≤ μ.cost d b+δ := by
  constructor
  · intro h d b c a f hf
    have he := h d b
    rw [hf] at he
    exact he
  · intro h d b
    rcases he : s.app d b with ⟨c,a,f⟩
    exact h d b c a f he
theorem zero_shift_idempotent_cost {A : Family.{u,v,w} C} {L : Lengths C}
    (μ : Grade L A) (s : NatMap A (Cover A)) (h0 : Shift μ (coverGrade μ) s 0)
    {c : C.Obj} {a : A.Val c} {e : C.Hom c c} (h : s.app c a=⟨c,a,e⟩) :
    L.length e=0 := by
  have he := (cover_shift_exact_selected μ s).1 h0 c a c a e h
  omega
theorem zero_shift_grade_equality {A : Family.{u,v,w} C} {L : Lengths C}
    (μ : Grade L A) (s : NatMap A (Cover A)) (hs : Section (pi A) s)
    (h0 : Shift μ (coverGrade μ) s 0)
    {c d : C.Obj} {a : A.Val c} {b : A.Val d} {f : C.Hom d c}
    (h : s.app d b=⟨c,a,f⟩) : μ.cost d b=μ.cost c a+L.length f := by
  have he := (cover_shift_exact_selected μ s).1 h0 d b c a f h
  have hb := (supplier_tag_via_arrow s hs h).1
  have ha := μ.action_bound f a
  rw [hb] at ha
  omega
theorem fixed_generic_grade {A : Family.{u,v,w} C} {W : Family.{u,v,z} C}
    {L : Lengths C} (μ : Grade L A) (nu : Grade L W)
    (p : NatMap W A) {c : C.Obj} {a : A.Val c} {e : C.Hom c c}
    {y : W.Val c} (hy : p.app c y=a) (hcost : nu.cost c y≤μ.cost c a)
    (ha : A.act e a=a) (he : C.comp e e=e) :
    p.app c (W.act e y)=a ∧ W.act e (W.act e y)=W.act e y ∧
      nu.cost c (W.act e y)≤μ.cost c a+L.length e := by
  obtain ⟨hp,hf⟩ := fixed_generic_lift p hy ha he
  have h1 := nu.action_bound e y
  exact ⟨hp,hf,by omega⟩
end NativeReuse

namespace NativeReuse
universe u v w z t q
variable {C : Contexts.{u,v}}
structure Presentation (A : Family.{u,v,w} C) where
  Gen : Type t
  obj : Gen→C.Obj
  gen : (g : Gen) → A.Val (obj g)
  covers : ∀ d (a : A.Val d), ∃ (g : Gen) (f : C.Hom d (obj g)), A.act f (gen g)=a
def Free {A : Family.{u,v,w} C} (P : Presentation.{u,v,w,t} A) : Family.{u,v,max v t} C where
  Val d := Σ g : P.Gen, C.Hom d (P.obj g)
  act f x := ⟨x.1,C.comp x.2 f⟩
  act_id _ x := by rcases x with ⟨g,h⟩; simp [C.comp_id]
  act_comp g f x := by rcases x with ⟨i,h⟩; simp [C.assoc]
def eval {A : Family.{u,v,w} C} (P : Presentation.{u,v,w,t} A) : NatMap (Free P) A where
  app _ x := A.act x.2 (P.gen x.1)
  natural h x := A.act_comp x.2 h (P.gen x.1)
theorem eval_onto {A : Family.{u,v,w} C} (P : Presentation.{u,v,w,t} A) :
    Onto (eval P) := by
  intro d a
  obtain ⟨g,f,hf⟩ := P.covers d a
  exact ⟨⟨g,f⟩,hf⟩
def genMap {A : Family.{u,v,w} C} {W : Family.{u,v,z} C}
    (P : Presentation.{u,v,w,t} A) (L : (g:P.Gen)→W.Val (P.obj g)) : NatMap (Free P) W where
  app _ x := W.act x.2 (L x.1)
  natural h x := W.act_comp x.2 h (L x.1)
theorem genMap_over {A : Family.{u,v,w} C} {U : Family.{u,v,q} C}
    {W : Family.{u,v,z} C} (P : Presentation.{u,v,q,t} U) (r : NatMap U A) (p : NatMap W A)
    (L : (g:P.Gen)→W.Val (P.obj g)) (hL : ∀ g, p.app (P.obj g) (L g)=r.app (P.obj g) (P.gen g)) :
    ∀ d x, p.app d ((genMap P L).app d x)=r.app d ((eval P).app d x) := by
  intro d x
  change p.app d (W.act x.2 (L x.1))=r.app d (U.act x.2 (P.gen x.1))
  rw [p.natural,r.natural,hL]
def RespectKernel {A : Family.{u,v,w} C} {B : Family.{u,v,z} C}
    {D : Family.{u,v,q} C} (p : NatMap A B) (f : NatMap A D) : Prop :=
  ∀ c x y, p.app c x=p.app c y → f.app c x=f.app c y
noncomputable def descend {A : Family.{u,v,w} C} {B : Family.{u,v,z} C}
    {D : Family.{u,v,q} C} (p : NatMap A B) (f : NatMap A D)
    (hp : Onto p) (hf : RespectKernel p f) : NatMap B D where
  app c b := f.app c (Classical.choose (hp c b))
  natural h b := by
    rw [← f.natural]
    apply hf
    rw [Classical.choose_spec (hp _ _),p.natural,Classical.choose_spec (hp _ _)]
theorem descend_eval {A : Family.{u,v,w} C} {B : Family.{u,v,z} C}
    {D : Family.{u,v,q} C} (p : NatMap A B) (f : NatMap A D)
    (hp : Onto p) (hf : RespectKernel p f) (c : C.Obj) (x : A.Val c) :
    (descend p f hp hf).app c (p.app c x)=f.app c x := by
  apply hf
  exact Classical.choose_spec (hp c (p.app c x))
inductive GeneratedEq (A : Family.{u,v,w} C)
    (R : (d:C.Obj)→A.Val d→A.Val d→Prop) :
    (d:C.Obj)→A.Val d→A.Val d→Prop
| base {d x y} : R d x y → GeneratedEq A R d x y
| refl (d x) : GeneratedEq A R d x x
| symm {d x y} : GeneratedEq A R d x y → GeneratedEq A R d y x
| trans {d x y z} : GeneratedEq A R d x y → GeneratedEq A R d y z → GeneratedEq A R d x z
| action {d c} (f : C.Hom d c) {x y} : GeneratedEq A R c x y →
    GeneratedEq A R d (A.act f x) (A.act f y)
theorem respects_generated {A : Family.{u,v,w} C} {B : Family.{u,v,z} C}
    (R : (d:C.Obj)→A.Val d→A.Val d→Prop) (f : NatMap A B)
    (h : ∀ d x y, R d x y → f.app d x=f.app d y)
    {d x y} (he : GeneratedEq A R d x y) : f.app d x=f.app d y := by
  induction he with
  | base hh => exact h _ _ _ hh
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | action g _ ih => rw [f.natural,f.natural,ih]
theorem exact_template_transport {A : Family.{u,v,w} C} {U : Family.{u,v,q} C}
    {W : Family.{u,v,z} C} (P : Presentation.{u,v,q,t} U) (r : NatMap U A) (p : NatMap W A)
    (R : (d:C.Obj)→(Free P).Val d→(Free P).Val d→Prop)
    (hk : ∀ d x y, (eval P).app d x=(eval P).app d y ↔ GeneratedEq (Free P) R d x y) :
    (∃ s : NatMap U W, ∀ d u, p.app d (s.app d u)=r.app d u) ↔
    (∃ L : (g:P.Gen)→W.Val (P.obj g),
      (∀ g, p.app (P.obj g) (L g)=r.app (P.obj g) (P.gen g)) ∧
      ∀ d x y, R d x y → (genMap P L).app d x=(genMap P L).app d y) := by
  constructor
  · rintro ⟨s,hs⟩
    let L : (g:P.Gen)→W.Val (P.obj g) := fun g => s.app (P.obj g) (P.gen g)
    refine ⟨L,fun g => hs _ _,?_⟩
    intro d x y hR
    have he := (hk d x y).2 (GeneratedEq.base hR)
    change W.act x.2 (L x.1)=W.act y.2 (L y.1)
    calc
      W.act x.2 (L x.1) = s.app d ((eval P).app d x) := (s.natural _ _).symm
      _ = s.app d ((eval P).app d y) := congrArg (s.app d) he
      _ = W.act y.2 (L y.1) := s.natural _ _
  · rintro ⟨L,hL,hR⟩
    have he : RespectKernel (eval P) (genMap P L) :=
      fun d x y h => respects_generated R (genMap P L) hR ((hk d x y).1 h)
    let s := descend (eval P) (genMap P L) (eval_onto P) he
    refine ⟨s,?_⟩
    intro d u
    obtain ⟨x,hx⟩ := eval_onto P d u
    rw [← hx,descend_eval]
    exact genMap_over P r p L hL d x
theorem generator_shift_necessity {U : Family.{u,v,q} C} {W : Family.{u,v,z} C}
    {L : Lengths C} (μ : Grade L U) (ν : Grade L W) (P : Presentation.{u,v,q,t} U)
    (charge : P.Gen→ℕ) (hc : ∀ g, μ.cost (P.obj g) (P.gen g)≤charge g)
    (s : NatMap U W) {δ : ℕ} (hs : Shift μ ν s δ) :
    ∀ g, ν.cost _ (s.app _ (P.gen g))≤charge g+δ := by
  intro g
  have hb := hs _ (P.gen g)
  have hg := hc g
  omega
theorem generator_shift_sufficiency {U : Family.{u,v,q} C} {W : Family.{u,v,z} C}
    {L : Lengths C} (μ : Grade L U) (ν : Grade L W) (P : Presentation.{u,v,q,t} U)
    (charge : P.Gen→ℕ)
    (hmin : ∀ d u, ∃ (g : P.Gen) (f : C.Hom d (P.obj g)),
      U.act f (P.gen g)=u ∧ μ.cost d u=charge g+L.length f)
    (s : NatMap U W) {δ : ℕ}
    (hs : ∀ g, ν.cost _ (s.app _ (P.gen g))≤charge g+δ) :
    Shift μ ν s δ := by
  intro d u
  obtain ⟨g,f,hf,hcost⟩ := hmin d u
  have hb := ν.action_bound f (s.app _ (P.gen g))
  have hc := hs g
  rw [← hf,s.natural] 
  rw [hf]
  omega
end NativeReuse

namespace NativeReuse
universe u v w t
variable {C : Contexts.{u,v}}
abbrev Elem (A : Family.{u,v,w} C) := Σ c : C.Obj, A.Val c
def ElemArrow (A : Family.{u,v,w} C) (x y : Elem A) : Prop :=
  ∃ f : C.Hom x.1 y.1, A.act f y.2=x.2
def Connected (A : Family.{u,v,w} C) := Relation.EqvGen (ElemArrow A)
def ChosenTag {A : Family.{u,v,w} C} (s : NatMap A (Cover A)) (x : Elem A) : Elem A :=
  Tag (s.app x.1 x.2)
theorem tags_connected {A : Family.{u,v,w} C} (s : NatMap A (Cover A))
    {x y : Elem A} (h : Connected A x y) : ChosenTag s x=ChosenTag s y := by
  induction h with
  | rel x y h =>
    obtain ⟨f,hf⟩ := h
    have he := selected_tag_natural s f y.2
    rw [hf] at he
    exact he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
theorem same_tag_extract {A : Family.{u,v,w} C} {d c : C.Obj}
    (x : (Cover A).Val d) (a : A.Val c) (h : Tag x=⟨c,a⟩) :
    ∃ f : C.Hom d c, x=⟨c,a,f⟩ := by
  rcases x with ⟨d',a',f⟩
  change (⟨d',a'⟩ : Elem A)=⟨c,a⟩ at h
  have h1 := (Sigma.mk.inj_iff.mp h).1
  subst d'
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst a'
  exact ⟨f,rfl⟩
theorem generic_from_actual_section {A : Family.{u,v,w} C}
    (s : NatMap A (Cover A)) (hs : Section (pi A) s) (x : Elem A) :
    ∃ (c : C.Obj) (a : A.Val c) (e : C.Hom c c),
      Connected A x ⟨c,a⟩ ∧ A.act e a=a ∧ C.comp e e=e ∧
      ∀ y : Elem A, Connected A x y →
        ∃! f : C.Hom y.1 c, C.comp e f=f ∧ A.act f a=y.2 := by
  rcases hx : s.app x.1 x.2 with ⟨c,a,f⟩
  obtain ⟨ha,ht⟩ := supplier_tag_via_arrow s hs hx
  have hcon : Connected A x ⟨c,a⟩ := Relation.EqvGen.rel _ _ ⟨f,ha⟩
  obtain ⟨e,he⟩ := same_tag_extract (s.app c a) a ht
  obtain ⟨hei,hee⟩ := generic_selected_idempotent s hs c a e he
  refine ⟨c,a,e,hcon,hei,hee,?_⟩
  intro y hy
  have htag := tags_connected s hy
  change Tag (s.app x.1 x.2)=Tag (s.app y.1 y.2) at htag
  rw [hx] at htag
  obtain ⟨g,hg⟩ := same_tag_extract (s.app y.1 y.2) a htag.symm
  obtain ⟨hga,hgf⟩ := selected_arrow_is_fixed s hs c a e he hg
  exact ⟨g,⟨hgf,hga⟩,fun j hj => fixed_arrow_unique s c a e he hg hj.2 hj.1⟩
def FixedTerm {A : Family.{u,v,w} C} (P : Presentation.{u,v,w,t} A)
    (e : (g:P.Gen)→C.Hom (P.obj g) (P.obj g)) {d : C.Obj} (x : (Free P).Val d) : Prop :=
  C.comp (e x.1) x.2=x.2
theorem fixedTerm_act {A : Family.{u,v,w} C} (P : Presentation.{u,v,w,t} A)
    (e : (g:P.Gen)→C.Hom (P.obj g) (P.obj g)) {d c : C.Obj}
    (f : C.Hom d c) {x : (Free P).Val c} (hx : FixedTerm P e x) :
    FixedTerm P e ((Free P).act f x) := by
  change C.comp (e x.1) (C.comp x.2 f)=C.comp x.2 f
  rw [← C.assoc]
  exact congrArg (fun h => C.comp h f) hx
noncomputable def sectionOfFixedGenerators {A : Family.{u,v,w} C}
    (P : Presentation.{u,v,w,t} A) (e : (g:P.Gen)→C.Hom (P.obj g) (P.obj g))
    (H : ∀ d (a:A.Val d), ∃! x : (Free P).Val d, FixedTerm P e x ∧ (eval P).app d x=a) :
    NatMap A (Free P) where
  app d a := Classical.choose (H d a)
  natural f a := by
    have hx := Classical.choose_spec (H _ a)
    have h1 := hx.1
    have h2 := fixedTerm_act P e f h1.1
    have h3 : (eval P).app _ ((Free P).act f (Classical.choose (H _ a)))=A.act f a := by
      rw [(eval P).natural,hx.1.2]
    exact ((Classical.choose_spec (H _ (A.act f a))).2 _ ⟨h2,h3⟩).symm
theorem fixed_generator_section {A : Family.{u,v,w} C}
    (P : Presentation.{u,v,w,t} A) (e : (g:P.Gen)→C.Hom (P.obj g) (P.obj g))
    (H : ∀ d (a:A.Val d), ∃! x : (Free P).Val d, FixedTerm P e x ∧ (eval P).app d x=a) :
    Section (eval P) (sectionOfFixedGenerators P e H) := by
  intro d a
  exact (Classical.choose_spec (H d a)).1.2
end NativeReuse

namespace RegularReuse
variable {G : Type*} [Group G]
def Exact (s : G→G×G) : Prop := ∀ x, (s x).1*(s x).2=x
def Coherent (s : G→G×G) : Prop := ∀ x g, s (x*g)=((s x).1,(s x).2*g)
theorem coherent_tag_constant (s : G→G×G) (h : Coherent s) (x y : G) :
    (s x).1=(s y).1 := by
  have he := congrArg Prod.fst (h x (x⁻¹*y))
  simpa [← mul_assoc] using he.symm
theorem coherent_exact_uses_every_arrow (s : G→G×G) (hs : Exact s) (hc : Coherent s) (g : G) :
    ∃ x, (s x).2=g := by
  let a := (s 1).1
  refine ⟨a*g,?_⟩
  have ht := coherent_tag_constant s hc 1 (a*g)
  have he := hs (a*g)
  change a=(s (a*g)).1 at ht
  rw [← ht] at he
  exact mul_left_cancel he
theorem exact_regular_shift (length : G→ℕ) (δ : ℕ) :
    (∃ s : G→G×G, Exact s ∧ Coherent s ∧ ∀ x,length (s x).2≤δ) ↔
      ∀ g,length g≤δ := by
  constructor
  · rintro ⟨s,hs,hc,hδ⟩ g
    obtain ⟨x,hx⟩ := coherent_exact_uses_every_arrow s hs hc g
    simpa [hx] using hδ x
  · intro h
    refine ⟨fun x=>(1,x),?_,?_,fun x=>h x⟩
    · intro x; simp
    · intro x g; rfl
theorem fixed_regular_implies_identity {g h : G} (he : g*h=g) : h=1 := by
  exact mul_left_cancel (he.trans (mul_one g).symm)
theorem stable_instance_obstructs_regular_section {X : Type*} (act : X→G→X)
    (s : X→G) (hs : ∀ x g,s (act x g)=s x*g)
    {x : X} {g : G} (hfix : act x g=x) : g=1 := by
  have he := hs x g
  rw [hfix] at he
  exact fixed_regular_implies_identity he.symm
theorem integer_unbounded_resource (δ : ℕ) :
    ¬∃ s : Multiplicative ℤ→Multiplicative ℤ×Multiplicative ℤ,
      Exact s ∧ Coherent s ∧ ∀ x, Int.natAbs (Multiplicative.toAdd ((s x).2))≤δ := by
  intro h
  have hall := (exact_regular_shift (G:=Multiplicative ℤ)
    (fun g=>Int.natAbs (Multiplicative.toAdd g)) δ).1 h
  have he := hall (Multiplicative.ofAdd ((δ+1:ℕ):ℤ))
  have hval : (Multiplicative.toAdd (Multiplicative.ofAdd ((δ+1:ℕ):ℤ))).natAbs = δ+1 := by
    change Int.natAbs (Int.ofNat (δ+1))=δ+1
    rfl
  rw [hval] at he
  omega
end RegularReuse

namespace NativeReuse
def UnitFam (C : Contexts) : Family C where
  Val _ := Unit
  act _ _ := ()
  act_id _ x := by cases x; rfl
  act_comp _ _ _ := rfl

namespace ForkExample
inductive Node
| root | left | right
deriving DecidableEq
def Below (a b : Node) : Prop := a=Node.root ∨ a=b
theorem below_refl (a : Node) : Below a a := Or.inr rfl
theorem below_trans {a b c : Node} (h1 : Below a b) (h2 : Below b c) : Below a c := by
  rcases h1 with hr|he
  · exact Or.inl hr
  · simpa [he] using h2
def ctx : Contexts where
  Obj := Node
  Hom a b := PLift (Below a b)
  id a := ⟨below_refl a⟩
  comp g f := ⟨below_trans f.down g.down⟩
  comp_id _ := Subsingleton.elim _ _
  id_comp _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
def Branch : Family ctx where
  Val a := {k : Node // k≠Node.root ∧ Below a k}
  act f x := ⟨x.1,x.2.1,below_trans f.down x.2.2⟩
  act_id _ _ := Subtype.ext rfl
  act_comp _ _ _ := Subtype.ext rfl
def p : NatMap Branch (UnitFam ctx) where
  app _ _ := ()
  natural _ _ := rfl
theorem fork_pointwise_onto : Onto p := by
  intro d a
  cases a
  cases d
  · exact ⟨⟨Node.left,by decide,Or.inl rfl⟩,rfl⟩
  · exact ⟨⟨Node.left,by decide,Or.inr rfl⟩,rfl⟩
  · exact ⟨⟨Node.right,by decide,Or.inr rfl⟩,rfl⟩
def toLeft : ctx.Hom Node.root Node.left := ⟨Or.inl rfl⟩
def toRight : ctx.Hom Node.root Node.right := ⟨Or.inl rfl⟩
theorem fork_no_natural_choice : ¬∃ s : NatMap (UnitFam ctx) Branch, Section p s := by
  rintro ⟨s,_⟩
  have hL : (s.app Node.left ()).1=Node.left := by
    rcases (s.app Node.left ()).2.2 with hc|hc
    · contradiction
    · exact hc.symm
  have hR : (s.app Node.right ()).1=Node.right := by
    rcases (s.app Node.right ()).2.2 with hc|hc
    · contradiction
    · exact hc.symm
  have hl := congrArg Subtype.val (s.natural toLeft ())
  have hr := congrArg Subtype.val (s.natural toRight ())
  change (s.app Node.root ()).1=(s.app Node.left ()).1 at hl
  change (s.app Node.root ()).1=(s.app Node.right ()).1 at hr
  have he : Node.left=Node.right := hL.symm.trans (hl.symm.trans (hr.trans hR))
  contradiction
theorem fork_canonical_cover_not_split :
    ¬∃ s : NatMap (UnitFam ctx) (Cover (UnitFam ctx)), Section (pi (UnitFam ctx)) s := by
  rintro ⟨s,hs⟩
  exact fork_no_natural_choice (lift_from_cover_section p fork_pointwise_onto s hs)
end ForkExample

namespace IdempotentCost
def ctx : Contexts where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp g f := g && f
  comp_id f := by cases f <;> rfl
  id_comp f := by cases f <;> rfl
  assoc h g f := by cases h <;> cases g <;> cases f <;> rfl
def lengths (M : ℕ) : Lengths ctx where
  length f := if (show Bool from f) then 0 else M
  ident _ := rfl
  comp g f := by cases g <;> cases f <;> simp [ctx]
def zeroGrade (M : ℕ) : Grade (lengths M) (UnitFam ctx) where
  cost _ _ := 0
  action_bound _ _ := Nat.zero_le _
def choiceE : NatMap (UnitFam ctx) (Cover (UnitFam ctx)) where
  app _ _ := ⟨(),(),false⟩
  natural f _ := by cases f <;> rfl
theorem choiceE_section : Section (pi (UnitFam ctx)) choiceE := by
  intro c a
  cases a
  rfl
theorem all_sections_use_e (s : NatMap (UnitFam ctx) (Cover (UnitFam ctx))) :
    (s.app () ()).2.2=false := by
  have h := s.natural (a:=()) (b:=()) false ()
  have he := congrArg (fun x : (Cover (UnitFam ctx)).Val () => x.2.2) h
  change (s.app () ()).2.2=((s.app () ()).2.2 && false) at he
  simpa using he
theorem exact_idempotent_shift (M δ : ℕ) :
    (∃ s : NatMap (UnitFam ctx) (Cover (UnitFam ctx)),
      Section (pi (UnitFam ctx)) s ∧ Shift (zeroGrade M) (coverGrade (zeroGrade M)) s δ) ↔ M≤δ := by
  constructor
  · rintro ⟨s,_,h⟩
    have hb := h () ()
    change 0+(if (show Bool from (s.app () ()).2.2) then 0 else M)≤0+δ at hb
    rw [all_sections_use_e s] at hb
    simpa using hb
  · intro h
    refine ⟨choiceE,choiceE_section,?_⟩
    intro c x
    cases c
    cases x
    change 0+(if false then 0 else M)≤0+δ
    simpa using h
end IdempotentCost
end NativeReuse

namespace CoherenceComplexity
variable {V E : Type*}
def EdgeColors := {ab : Fin 3 × Fin 3 // ab.1≠ab.2}
theorem edge_witnesses_iff_coloring (first second : E→V) :
    (∃ c : V→Fin 3, ∃ p : E→EdgeColors,
      ∀ e,(p e).1.1=c (first e) ∧ (p e).1.2=c (second e)) ↔
      ∃ c : V→Fin 3, ∀ e,c (first e)≠c (second e) := by
  constructor
  · rintro ⟨c,p,h⟩
    refine ⟨c,?_⟩
    intro e
    have he := (p e).2
    rw [(h e).1,(h e).2] at he
    exact he
  · rintro ⟨c,h⟩
    exact ⟨c,fun e=>⟨(c (first e),c (second e)),h e⟩,fun _=>⟨rfl,rfl⟩⟩
theorem all_finite_bound_tags (N : ℕ) :
    ∃ t : ℕ→ℕ, (∀ n≤N,n≤t n) ∧ ∀ m n,m≤n→n≤N→t m=t n := by
  exact ⟨fun _=>N,fun _ h=>h,fun _ _ _ _=>rfl⟩
theorem no_global_bound_tag (t : ℕ→ℕ) (hb : ∀ n,n≤t n)
    (hc : ∀ m n,m≤n→t m=t n) : False := by
  have he := hc 0 (t 0+1) (Nat.zero_le _)
  have hh := hb (t 0+1)
  omega
end CoherenceComplexity

namespace ProofCollapse
def flip (x : Bool×Bool) : Bool×Bool := (x.1,!x.2)
def E0 (x y : Bool×Bool) : Prop := x=y ∨ (x.1=false ∧ y.1=false)
def E1 (x y : Bool×Bool) : Prop := x=y ∨ (x.1=true ∧ y.1=true)
theorem E0_equiv : Equivalence E0 := by
  refine ⟨fun _=>Or.inl rfl,?_,?_⟩
  · rintro x y (rfl|h)
    · exact Or.inl rfl
    · exact Or.inr ⟨h.2,h.1⟩
  · rintro x y z (rfl|h1) (rfl|h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr ⟨h1.1,h2.2⟩
theorem E1_equiv : Equivalence E1 := by
  refine ⟨fun _=>Or.inl rfl,?_,?_⟩
  · rintro x y (rfl|h)
    · exact Or.inl rfl
    · exact Or.inr ⟨h.2,h.1⟩
  · rintro x y z (rfl|h1) (rfl|h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr ⟨h1.1,h2.2⟩
theorem E0_flip (x y : Bool×Bool) (h : E0 x y) : E0 (flip x) (flip y) := by
  rcases h with rfl|h
  · exact Or.inl rfl
  · exact Or.inr h
theorem E1_flip (x y : Bool×Bool) (h : E1 x y) : E1 (flip x) (flip y) := by
  rcases h with rfl|h
  · exact Or.inl rfl
  · exact Or.inr h
theorem separate_feasible_corrections :
    (∃ x,E0 x (flip x)) ∧ (∃ x,E1 x (flip x)) := by
  exact ⟨⟨(false,false),Or.inr ⟨rfl,rfl⟩⟩,⟨(true,false),Or.inr ⟨rfl,rfl⟩⟩⟩
theorem no_common_smaller_correction (R : (Bool×Bool)→(Bool×Bool)→Prop)
    (h0 : ∀ x y,R x y→E0 x y) (h1 : ∀ x y,R x y→E1 x y) :
    ¬∃ x,R x (flip x) := by
  rintro ⟨x,h⟩
  have he0 := h0 _ _ h
  have he1 := h1 _ _ h
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> simp [E0,E1,flip] at he0 he1
end ProofCollapse
