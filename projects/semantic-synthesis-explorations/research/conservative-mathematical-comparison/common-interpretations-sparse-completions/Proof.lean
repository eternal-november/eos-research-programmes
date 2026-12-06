import Mathlib
namespace TightProbeCompletion
universe u v w x

structure ProbeCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (i : Obj) → Hom i i
  comp : {i j k : Obj} → Hom j k → Hom i j → Hom i k
  id_left : ∀ {i j} (a : Hom i j), comp (id j) a = a
  id_right : ∀ {i j} (a : Hom i j), comp a (id i) = a
  assoc : ∀ {i j k l} (c : Hom k l) (b : Hom j k) (a : Hom i j),
    comp c (comp b a) = comp (comp c b) a

variable (C : ProbeCat.{u,v})

structure ProbePairing where
  Inc : C.Obj → Type w
  Out : C.Obj → Type w
  pre : {i j : C.Obj} → C.Hom i j → Inc j → Inc i
  pair : {i j : C.Obj} → Out j → Inc i → C.Hom i j
  post : {j k : C.Obj} → C.Hom j k → Out j → Out k
  pair_post : ∀ {i j k} (b : C.Hom j k) (g : Out j) (f : Inc i),
    pair (post b g) f = C.comp b (pair g f)
  pair_pre : ∀ {i j k} (g : Out k) (a : C.Hom i j) (f : Inc j),
    pair g (pre a f) = C.comp (pair g f) a

structure RecordFunctor where
  val : C.Obj → Type x
  map : {i j : C.Obj} → C.Hom i j → val i → val j
  map_id : ∀ (i : C.Obj) (z : val i), map (C.id i) z = z
  map_comp : ∀ {i j k} (b : C.Hom j k) (a : C.Hom i j) (z : val i),
    map (C.comp b a) z = map b (map a z)

namespace ProbePairing
variable {C} (D : ProbePairing.{u,v,w} C)
abbrev Tag := Σ i : C.Obj, D.Inc i
def Agree (f g : D.Tag) (h : D.Tag) : Prop :=
  ∃ (a : C.Hom f.1 h.1) (b : C.Hom g.1 h.1),
    (∀ j (r : D.Out j), C.comp (D.pair r h.2) a = D.pair r f.2) ∧
    (∀ j (r : D.Out j), C.comp (D.pair r h.2) b = D.pair r g.2)
def Round (h : D.Tag) (g : D.Out h.1) (f : D.Tag) : Prop :=
  ∀ j (r : D.Out j), C.comp (D.pair r h.2) (D.pair g f.2) = D.pair r f.2
def Covers (h : D.Tag) (f : D.Tag) : Prop :=
  ∃ a : C.Hom f.1 h.1, ∀ j (r : D.Out j),
    C.comp (D.pair r h.2) a = D.pair r f.2

theorem covers_self (f : D.Tag) : D.Covers f f := by
  exact ⟨C.id f.1,fun j r => C.id_right _⟩

theorem covers_trans {f g h : D.Tag} (a : D.Covers g f) (b : D.Covers h g) :
    D.Covers h f := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨C.comp y x,fun j r => ?_⟩
  rw [C.assoc,hy j r,hx j r]

theorem round_covers {h f : D.Tag} {g : D.Out h.1} (H : D.Round h g f) :
    D.Covers h f :=
  ⟨D.pair g f.2,H⟩

theorem agree_covers_left {f g h : D.Tag} (H : D.Agree f g h) : D.Covers h f := by
  obtain ⟨a,b,ha,hb⟩ := H
  exact ⟨a,ha⟩

theorem agree_covers_right {f g h : D.Tag} (H : D.Agree f g h) : D.Covers h g := by
  obtain ⟨a,b,ha,hb⟩ := H
  exact ⟨b,hb⟩

theorem round_of_covers {h f k : D.Tag} {g : D.Out k.1}
    (hf : D.Covers h f) (hr : D.Round k g h) : D.Round k g f := by
  obtain ⟨a,ha⟩ := hf
  intro j r
  rw [← ha k.1 g,C.assoc,hr j r,ha j r]

theorem common_covers_of_pairs (hne : Nonempty D.Tag)
    (H : ∀ f g : D.Tag, ∃ h, D.Agree f g h) (l : List D.Tag) :
    ∃ h : D.Tag, ∀ f ∈ l, D.Covers h f := by
  induction l with
  | nil =>
    obtain ⟨h⟩ := hne
    exact ⟨h,by simp⟩
  | cons f fs ih =>
    obtain ⟨h,hH⟩ := ih
    obtain ⟨k,hk⟩ := H f h
    refine ⟨k,fun a ha => ?_⟩
    simp only [List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact D.agree_covers_left hk
    · exact D.covers_trans (hH a ha) (D.agree_covers_right hk)

theorem finite_roundtrip_of_separate
    (hne : Nonempty D.Tag) (H : ∀ f g : D.Tag, ∃ h, D.Agree f g h)
    (G : ∀ f : D.Tag, ∃ (h : D.Tag) (g : D.Out h.1), D.Round h g f)
    (l : List D.Tag) : ∃ (h : D.Tag) (g : D.Out h.1), ∀ f ∈ l, D.Round h g f := by
  obtain ⟨k,hk⟩ := D.common_covers_of_pairs hne H l
  obtain ⟨h,g,hg⟩ := G k
  exact ⟨h,g,fun f hf => D.round_of_covers (hk f hf) hg⟩

theorem finite_roundtrip_implies_nonempty
    (H : ∀ l : List D.Tag, ∃ (h : D.Tag) (g : D.Out h.1), ∀ f ∈ l, D.Round h g f) :
    ∃ h : D.Tag, Nonempty (D.Out h.1) := by
  obtain ⟨h,g,hg⟩ := H []
  exact ⟨h,⟨g⟩⟩

theorem finite_roundtrip_implies_pairs
    (H : ∀ l : List D.Tag, ∃ (h : D.Tag) (g : D.Out h.1), ∀ f ∈ l, D.Round h g f)
    (f f' : D.Tag) : ∃ h, D.Agree f f' h := by
  obtain ⟨h,g,hg⟩ := H [f,f']
  exact ⟨h,D.pair g f.2,D.pair g f'.2,hg f (by simp),hg f' (by simp)⟩

theorem finite_roundtrip_implies_single
    (H : ∀ l : List D.Tag, ∃ (h : D.Tag) (g : D.Out h.1), ∀ f ∈ l, D.Round h g f)
    (f : D.Tag) : ∃ (h : D.Tag) (g : D.Out h.1), D.Round h g f := by
  obtain ⟨h,g,hg⟩ := H [f]
  exact ⟨h,g,hg f (by simp)⟩

variable (P : RecordFunctor.{u,v,x} C)
abbrev Rec := Σ f : D.Tag, P.val f.1
def probe (z : D.Rec P) {j : C.Obj} (r : D.Out j) : P.val j :=
  P.map (D.pair r z.1.2) z.2
def Same (z z' : D.Rec P) : Prop := ∀ j (r : D.Out j), D.probe P z r = D.probe P z' r

theorem same_refl (z : D.Rec P) : D.Same P z z := fun _ _ => rfl
theorem same_symm {z z' : D.Rec P} : D.Same P z z' → D.Same P z' z :=
  fun h j r => (h j r).symm
theorem same_trans {z z' z'' : D.Rec P} :
    D.Same P z z' → D.Same P z' z'' → D.Same P z z'' :=
  fun h k j r => (h j r).trans (k j r)
def profSetoid : Setoid (D.Rec P) where
  r := D.Same P
  iseqv := ⟨D.same_refl P, D.same_symm P, D.same_trans P⟩

def move (h : D.Tag) (g : D.Out h.1) (z : D.Rec P) : D.Rec P :=
  ⟨h,D.probe P z g⟩

theorem move_same (h : D.Tag) (g : D.Out h.1) (z : D.Rec P)
    (R : D.Round h g z.1) : D.Same P (D.move P h g z) z := by
  intro j r
  change P.map (D.pair r h.2) (P.map (D.pair g z.1.2) z.2) =
    P.map (D.pair r z.1.2) z.2
  rw [← P.map_comp,R j r]

theorem common_move_equality (h : D.Tag) (g : D.Out h.1) (z z' : D.Rec P)
    (R : D.Round h g z.1) (R' : D.Round h g z'.1) :
    D.Same P z z' ↔ D.probe P z g = D.probe P z' g := by
  constructor
  · intro H
    exact H _ g
  · intro H
    have hm : D.move P h g z = D.move P h g z' := by
      simp [move,H]
    exact D.same_trans P (D.same_symm P (D.move_same P h g z R))
      (hm ▸ D.move_same P h g z' R')

theorem equalizer_move {Q : RecordFunctor.{u,v,x} C}
    (a b : (i : C.Obj) → P.val i → Q.val i)
    (na : ∀ {i j} (f : C.Hom i j) (x : P.val i), a j (P.map f x) = Q.map f (a i x))
    (nb : ∀ {i j} (f : C.Hom i j) (x : P.val i), b j (P.map f x) = Q.map f (b i x))
    (z : D.Rec P) (h : D.Tag) (g : D.Out h.1)
    (heq : ∀ j (r : D.Out j), Q.map (D.pair r z.1.2) (a z.1.1 z.2) =
      Q.map (D.pair r z.1.2) (b z.1.1 z.2)) :
    a h.1 (D.probe P z g) = b h.1 (D.probe P z g) := by
  rw [probe,na,nb]
  exact heq _ g

theorem pre_move_same (h : D.Tag) (i : C.Obj) (a : C.Hom i h.1) (z : P.val i) :
    D.Same P ⟨⟨i,D.pre a h.2⟩,z⟩ ⟨h,P.map a z⟩ := by
  intro j r
  simp only [probe,D.pair_pre,P.map_comp]

def IncEq {i : C.Obj} (f f' : D.Inc i) : Prop :=
  ∀ j (r : D.Out j), D.pair r f = D.pair r f'

theorem incEq_refl {i : C.Obj} (f : D.Inc i) : D.IncEq f f := fun _ _ => rfl
theorem incEq_pre {i j : C.Obj} (a : C.Hom i j) {f f' : D.Inc j}
    (h : D.IncEq f f') : D.IncEq (D.pre a f) (D.pre a f') := by
  intro k r
  rw [D.pair_pre,D.pair_pre,h k r]

inductive BasicStep : D.Rec P → D.Rec P → Prop
  | eqInc {i : C.Obj} (f f' : D.Inc i) (z : P.val i) (h : D.IncEq f f') :
      BasicStep ⟨⟨i,f⟩,z⟩ ⟨⟨i,f'⟩,z⟩
  | pre {i j : C.Obj} (a : C.Hom i j) (f : D.Inc j) (z : P.val i) :
      BasicStep ⟨⟨i,D.pre a f⟩,z⟩ ⟨⟨j,f⟩,P.map a z⟩

theorem basic_preserves {z z' : D.Rec P} (s : D.BasicStep P z z') : D.Same P z z' := by
  cases s with
  | eqInc f f' z h =>
    intro j r
    simp only [probe,h j r]
  | pre a f z =>
    exact D.pre_move_same P ⟨_,f⟩ _ a z

theorem eqvgen_preserves {z z' : D.Rec P} (s : Relation.EqvGen (D.BasicStep P) z z') :
    D.Same P z z' := by
  induction s with
  | rel _ _ h => exact D.basic_preserves P h
  | refl => exact D.same_refl P _
  | symm _ _ _ ih => exact D.same_symm P ih
  | trans _ _ _ _ _ ih ih' => exact D.same_trans P ih ih'

theorem round_gives_basic_path (h : D.Tag) (g : D.Out h.1) (z : D.Rec P)
    (R : D.Round h g z.1) : Relation.EqvGen (D.BasicStep P) z (D.move P h g z) := by
  obtain ⟨⟨i,f⟩,x⟩ := z
  let a := D.pair g f
  have H : D.IncEq f (D.pre a h.2) := by
    intro j r
    rw [D.pair_pre]
    exact (R j r).symm
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (.eqInc f _ x H))
    (Relation.EqvGen.rel _ _ (.pre a h.2 x))

theorem profile_is_coend (H : ∀ l : List D.Tag, ∃ (h : D.Tag) (g : D.Out h.1),
    ∀ f ∈ l, D.Round h g f) (z z' : D.Rec P) :
    D.Same P z z' ↔ Relation.EqvGen (D.BasicStep P) z z' := by
  constructor
  · intro hs
    obtain ⟨h,g,hg⟩ := H [z.1,z'.1]
    have h1 := D.round_gives_basic_path P h g z (hg _ (by simp))
    have h2 := D.round_gives_basic_path P h g z' (hg _ (by simp))
    have he : D.move P h g z = D.move P h g z' := by
      simp [move,hs _ g]
    exact Relation.EqvGen.trans _ _ _ h1 (he ▸ Relation.EqvGen.symm _ _ h2)
  · exact D.eqvgen_preserves P

theorem uniform_idempotent (h : D.Tag) (g : D.Out h.1)
    (R : ∀ f : D.Tag, D.Round h g f) :
    C.comp (D.pair g h.2) (D.pair g h.2) = D.pair g h.2 :=
  R h h.1 g

theorem uniform_idempotent_record (h : D.Tag) (g : D.Out h.1)
    (R : ∀ f : D.Tag, D.Round h g f) (x : P.val h.1) :
    P.map (D.pair g h.2) (P.map (D.pair g h.2) x) = P.map (D.pair g h.2) x := by
  rw [← P.map_comp,D.uniform_idempotent h g R]

theorem uniform_probe_fixed (h : D.Tag) (g : D.Out h.1)
    (R : ∀ f : D.Tag, D.Round h g f) (z : D.Rec P) :
    P.map (D.pair g h.2) (D.probe P z g) = D.probe P z g := by
  change P.map (D.pair g h.2) (P.map (D.pair g z.1.2) z.2) = _
  rw [← P.map_comp,R z.1 h.1 g]
  rfl

def Tight := Quotient (D.profSetoid P)

def tight_mk (z : D.Rec P) : D.Tight P := Quotient.mk _ z

def tightProbe {j : C.Obj} (g : D.Out j) : D.Tight P → P.val j :=
  Quotient.lift (fun z => D.probe P z g) (fun _ _ h => h j g)

theorem tight_mk_eq (z z' : D.Rec P) :
    D.tight_mk P z = D.tight_mk P z' ↔ D.Same P z z' :=
  by
    constructor
    · exact Quotient.exact
    · intro h
      apply Quotient.sound
      exact h

theorem tight_mk_surj : Function.Surjective (D.tight_mk P) := by
  intro t
  refine Quotient.inductionOn t ?_
  intro a
  exact ⟨a,rfl⟩

theorem tightProbe_mk {j : C.Obj} (g : D.Out j) (z : D.Rec P) :
    D.tightProbe P g (D.tight_mk P z) = D.probe P z g := rfl

theorem uniform_fixed (h : D.Tag) (g : D.Out h.1)
    (R : ∀ f : D.Tag, D.Round h g f) (z : D.Tight P) :
    P.map (D.pair g h.2) (D.tightProbe P g z) = D.tightProbe P g z := by
  refine Quotient.inductionOn z ?_
  intro a
  exact D.uniform_probe_fixed P h g R a

def uniformEquiv (h : D.Tag) (g : D.Out h.1)
    (R : ∀ f : D.Tag, D.Round h g f) :
    D.Tight P ≃ {x : P.val h.1 // P.map (D.pair g h.2) x = x} where
  toFun z := ⟨D.tightProbe P g z,D.uniform_fixed P h g R z⟩
  invFun x := D.tight_mk P ⟨h,x.1⟩
  left_inv z := by
    refine Quotient.inductionOn z ?_
    intro a
    apply Quotient.sound
    exact D.move_same P h g a (R a.1)
  right_inv x := by
    apply Subtype.ext
    exact x.2

theorem uniform_fixed_eq_image (h : D.Tag) (g : D.Out h.1)
    (R : ∀ f : D.Tag, D.Round h g f) (x : P.val h.1) :
    P.map (D.pair g h.2) x = x ↔ ∃ y, P.map (D.pair g h.2) y = x := by
  constructor
  · intro H
    exact ⟨x,H⟩
  · rintro ⟨y,rfl⟩
    exact D.uniform_idempotent_record P h g R y

theorem generic_product_forces_agree (f f' h : D.Tag)
    (a : C.Hom f.1 h.1) (b : C.Hom f'.1 h.1)
    (ha : ∀ j (r : D.Out j), C.comp (D.pair r h.2) a =
        C.comp (D.pair r f.2) (C.id f.1))
    (hb : ∀ j (r : D.Out j), C.comp (D.pair r h.2) b =
        C.comp (D.pair r f'.2) (C.id f'.1)) :
    D.Agree f f' h := by
  refine ⟨a,b,?_,?_⟩
  · intro j r
    rw [ha,C.id_right]
  · intro j r
    rw [hb,C.id_right]

def OutCosieve (f : D.Tag) {k : C.Obj} (a : C.Hom f.1 k) : Prop :=
  ∃ g : D.Out k, D.pair g f.2 = a

theorem cosieve_witness_roundtrip (f h : D.Tag) (a : C.Hom f.1 h.1)
    (ha : D.OutCosieve f a)
    (H : ∀ j (r : D.Out j), C.comp (D.pair r h.2) a = D.pair r f.2) :
    ∃ g : D.Out h.1, D.Round h g f := by
  obtain ⟨g,rfl⟩ := ha
  exact ⟨g,H⟩


theorem cosieve_post (f : D.Tag) {k l : C.Obj} (a : C.Hom f.1 k) (b : C.Hom k l)
    (H : D.OutCosieve f a) : D.OutCosieve f (C.comp b a) := by
  obtain ⟨g,rfl⟩ := H
  exact ⟨D.post b g, D.pair_post b g f.2⟩

def DoubleRel (f : D.Tag) (k : C.Obj) (a b : C.Hom f.1 k × Bool) : Prop :=
  a.1 = b.1 ∧ (a.2 = b.2 ∨ D.OutCosieve f a.1)

theorem doubleRel_refl (f : D.Tag) (k : C.Obj) (a : C.Hom f.1 k × Bool) :
    D.DoubleRel f k a a := ⟨rfl,Or.inl rfl⟩

theorem doubleRel_symm (f : D.Tag) (k : C.Obj) {a b : C.Hom f.1 k × Bool}
    (H : D.DoubleRel f k a b) : D.DoubleRel f k b a := by
  refine ⟨H.1.symm,?_⟩
  rcases H.2 with h|h
  · exact Or.inl h.symm
  · exact Or.inr (H.1 ▸ h)

theorem doubleRel_trans (f : D.Tag) (k : C.Obj) {a b c : C.Hom f.1 k × Bool}
    (H : D.DoubleRel f k a b) (G : D.DoubleRel f k b c) :
    D.DoubleRel f k a c := by
  refine ⟨H.1.trans G.1,?_⟩
  rcases H.2 with h|h
  · rcases G.2 with g|g
    · exact Or.inl (h.trans g)
    · exact Or.inr (H.1.symm ▸ g)
  · exact Or.inr h

def doubleSetoid (f : D.Tag) (k : C.Obj) : Setoid (C.Hom f.1 k × Bool) where
  r := D.DoubleRel f k
  iseqv := ⟨D.doubleRel_refl f k, D.doubleRel_symm f k, D.doubleRel_trans f k⟩

def doubleVal (f : D.Tag) (k : C.Obj) := Quotient (D.doubleSetoid f k)

def copy (f : D.Tag) (k : C.Obj) (a : C.Hom f.1 k) (t : Bool) :
    D.doubleVal f k := Quotient.mk _ (a,t)

theorem copy_agree_iff_cosieve (f : D.Tag) (k : C.Obj) (a : C.Hom f.1 k) :
    D.copy f k a false = D.copy f k a true ↔ D.OutCosieve f a := by
  constructor
  · intro h
    have h' : D.DoubleRel f k (a,false) (a,true) := Quotient.exact h
    rcases h'.2 with e|e
    · contradiction
    · exact e
  · intro h
    apply Quotient.sound
    exact ⟨rfl,Or.inr h⟩

theorem doubleRel_post (f : D.Tag) {k l : C.Obj} (b : C.Hom k l)
    {p q : C.Hom f.1 k × Bool} (h : D.DoubleRel f k p q) :
    D.DoubleRel f l (C.comp b p.1,p.2) (C.comp b q.1,q.2) := by
  refine ⟨congrArg (C.comp b) h.1,?_⟩
  rcases h.2 with h|h
  · exact Or.inl h
  · exact Or.inr (D.cosieve_post f p.1 b h)

def doubleMap (f : D.Tag) {k l : C.Obj} (b : C.Hom k l) :
    D.doubleVal f k → D.doubleVal f l :=
  Quotient.map (fun p => (C.comp b p.1,p.2)) (fun _ _ h => D.doubleRel_post f b h)

def doubled (f : D.Tag) : RecordFunctor.{u,v,v} C where
  val := D.doubleVal f
  map := D.doubleMap f
  map_id k z := by
    refine Quotient.inductionOn z ?_
    rintro ⟨a,t⟩
    change D.copy f k (C.comp (C.id k) a) t = D.copy f k a t
    rw [C.id_left]
  map_comp b a z := by
    refine Quotient.inductionOn z ?_
    rintro ⟨c,t⟩
    change D.copy f _ (C.comp (C.comp b a) c) t =
      D.copy f _ (C.comp b (C.comp a c)) t
    rw [C.assoc]

theorem doubleMap_copy (f : D.Tag) {k l : C.Obj} (b : C.Hom k l)
    (a : C.Hom f.1 k) (t : Bool) :
    (D.doubled f).map b (D.copy f k a t) = D.copy f l (C.comp b a) t := rfl

theorem doubled_outgoing_agree (f : D.Tag) :
    D.Same (D.doubled f) ⟨f,D.copy f f.1 (C.id f.1) false⟩
        ⟨f,D.copy f f.1 (C.id f.1) true⟩ := by
  intro j r
  change D.copy f j (C.comp (D.pair r f.2) (C.id f.1)) false =
    D.copy f j (C.comp (D.pair r f.2) (C.id f.1)) true
  rw [C.id_right]
  exact (D.copy_agree_iff_cosieve f j _).2 ⟨r,rfl⟩

theorem generic_equalizer_forces_roundtrip (f h : D.Tag) (a : C.Hom f.1 h.1)
    (heq : D.copy f h.1 a false = D.copy f h.1 a true)
    (H : ∀ j (r : D.Out j), C.comp (D.pair r h.2) a = D.pair r f.2) :
    ∃ g : D.Out h.1, D.Round h g f :=
  D.cosieve_witness_roundtrip f h a ((D.copy_agree_iff_cosieve f h.1 a).1 heq) H

end ProbePairing

section Transport
variable {L F R L' R' : Type*}

def Coverage (k : L → R) (a : L' → L) : Prop :=
  ∀ l, ∃ l', k (a l') = k l
def Separation (k : L → R) (a : L' → L) (b : R → R') : Prop :=
  ∀ x y, b (k (a x)) = b (k (a y)) → k (a x) = k (a y)

theorem local_coverage (a : L → F) (b : F → R) (α : L' → L)
    (h : Function.Surjective (a ∘ α)) : Coverage (b ∘ a) α := by
  intro l
  obtain ⟨l',hl'⟩ := h (a l)
  exact ⟨l', congrArg b hl'⟩

theorem local_separation (a : L → F) (b : F → R) (α : L' → L)
    (β : R → R') (h : Function.Injective (β ∘ b)) :
    Separation (b ∘ a) α β := by
  intro x y H
  exact congrArg b (h H)

theorem local_generated (a : L → F) (α : L' → L)
    (h : Function.Surjective (a ∘ α)) : Function.Surjective a := by
  intro x
  obtain ⟨l,hl⟩ := h x
  exact ⟨α l,hl⟩

theorem local_separated (b : F → R) (β : R → R')
    (h : Function.Injective (β ∘ b)) : Function.Injective b := by
  intro x y H
  exact h (congrArg β H)

theorem restriction_generated (a : L → F) (b : F → R) (α : L' → L)
    (ha : Function.Surjective a) (hb : Function.Injective b)
    (h : Coverage (b ∘ a) α) : Function.Surjective (a ∘ α) := by
  intro x
  obtain ⟨l,rfl⟩ := ha x
  obtain ⟨l',hl'⟩ := h l
  exact ⟨l',hb hl'⟩

theorem restriction_separated (a : L → F) (b : F → R) (α : L' → L) (β : R → R')
    (ha : Function.Surjective (a ∘ α)) (hb : Function.Injective b)
    (h : Separation (b ∘ a) α β) : Function.Injective (β ∘ b) := by
  intro x y H
  obtain ⟨l,rfl⟩ := ha x
  obtain ⟨m,rfl⟩ := ha y
  exact hb (h l m H)

theorem upstairs_tight_iff (a : L → F) (b : F → R)
    (α : L' → L) (β : R → R') :
    (Function.Surjective (a ∘ α) ∧ Function.Injective (β ∘ b)) ↔
    (Function.Surjective a ∧ Function.Injective b ∧ Coverage (b ∘ a) α ∧
      Separation (b ∘ a) α β) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨local_generated a α h,local_separated b β k,
      local_coverage a b α h,local_separation a b α β k⟩
  · rintro ⟨ha,hb,hc,hd⟩
    have H := restriction_generated a b α ha hb hc
    exact ⟨H,restriction_separated a b α β H hb hd⟩

theorem coverage_image_iff (k : L → R) (α : L' → L) :
    Coverage k α ↔ Set.range (k ∘ α) = Set.range k := by
  constructor
  · intro h
    ext x
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨α l,rfl⟩
    · rintro ⟨l,rfl⟩
      exact h l
  · intro H l
    have h : k l ∈ Set.range k := ⟨l,rfl⟩
    rwa [← H] at h

theorem separation_restricted_iff (k : L → R) (α : L' → L) (β : R → R') :
    Separation k α β ↔ Set.InjOn β (Set.range (k ∘ α)) := by
  constructor
  · intro H x hx y hy h
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨m,rfl⟩ := hy
    exact H l m h
  · intro H x y h
    exact H ⟨x,rfl⟩ ⟨y,rfl⟩ h

theorem profile_transport_surj (k : L → R) (α : L' → L) (β : R → R') :
    Function.Surjective (fun z : Set.range (k ∘ α) =>
      (⟨β z.1,by obtain ⟨x,h⟩ := z.2; exact ⟨x,congrArg β h⟩⟩ :
        Set.range (β ∘ k ∘ α))) := by
  rintro ⟨y,x,rfl⟩
  exact ⟨⟨k (α x),⟨x,rfl⟩⟩,rfl⟩

theorem image_equiv_of_transport (k : L → R) (α : L' → L) (β : R → R')
    (hc : Coverage k α) (hs : Separation k α β) :
    ∃ e : Set.range k ≃ Set.range (β ∘ k ∘ α),
      ∀ x : Set.range k, (e x).1 = β x.1 := by
  have he := (coverage_image_iff k α).1 hc
  let f : Set.range k → Set.range (β ∘ k ∘ α) := fun z =>
    ⟨β z.1,by
      have h : z.1 ∈ Set.range (k ∘ α) := by
        rw [he]
        exact z.2
      obtain ⟨x,hx⟩ := h
      exact ⟨x, congrArg β hx⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply (separation_restricted_iff k α β).1 hs
    · rw [he]
      exact x.2
    · rw [he]
      exact y.2
    · exact congrArg Subtype.val h
  have hsurj : Function.Surjective f := by
    rintro ⟨y,l,rfl⟩
    exact ⟨⟨k (α l),⟨α l,rfl⟩⟩,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun z => rfl⟩

theorem no_upstairs_if_coverage_fails (a : L → F) (b : F → R) (α : L' → L)
    (β : R → R') (h : ¬ Coverage (b ∘ a) α) :
    ¬ (Function.Surjective (a ∘ α) ∧ Function.Injective (β ∘ b)) := by
  intro H
  exact h (local_coverage a b α H.1)

theorem no_upstairs_if_separation_fails (a : L → F) (b : F → R) (α : L' → L)
    (β : R → R') (h : ¬ Separation (b ∘ a) α β) :
    ¬ (Function.Surjective (a ∘ α) ∧ Function.Injective (β ∘ b)) := by
  intro H
  exact h (local_separation a b α β H.2)

end Transport

section DependentGeneration
variable {X Y Z R L : Type*}

theorem map_descends_if_profiles_agree (q : X → Z) (f : X → Y)
    (observed : Y → R) (sep : Function.Injective observed)
    (h : ∀ x x', q x = q x' → observed (f x) = observed (f x')) :
    ∀ x x', q x = q x' → f x = f x' :=
  fun x x' e => sep (h x x' e)

theorem descending_map_unique (q : X → Z) (hq : Function.Surjective q) (f : X → Y)
    (h : ∀ x x', q x = q x' → f x = f x') :
    ∃! g : Z → Y, ∀ x, g (q x) = f x := by
  classical
  let g : Z → Y := fun z => f (Classical.choose (hq z))
  have hg : ∀ x, g (q x) = f x := by
    intro x
    exact h _ _ (Classical.choose_spec (hq (q x)))
  refine ⟨g,hg,?_⟩
  intro g' hg'
  funext z
  obtain ⟨x,rfl⟩ := hq z
  exact (hg' x).trans (hg x).symm

theorem dependent_comparison_inj (e : X → Y) (px : X → R) (py : Y → R)
    (sep : Function.Injective px) (h : py ∘ e = px) :
    Function.Injective e := by
  intro x x' E
  apply sep
  rw [← h]
  exact congrArg py E

theorem dependent_comparison_image (e : X → Y) (a : L → X) (b : L → Y)
    (gen : Function.Surjective a) (h : e ∘ a = b) :
    Set.range e = Set.range b := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨l,rfl⟩ := gen x
    exact ⟨l,(congrFun h l).symm⟩
  · rintro ⟨l,rfl⟩
    exact ⟨a l,congrFun h l⟩

theorem dependent_comparison_surj_iff_generation (e : X → Y) (a : L → X) (b : L → Y)
    (gen : Function.Surjective a) (h : e ∘ a = b) :
    Function.Surjective e ↔ Function.Surjective b := by
  rw [← Set.range_eq_univ, ← Set.range_eq_univ, dependent_comparison_image e a b gen h]

theorem dependent_comparison_bij_iff_generation
    (e : X → Y) (a : L → X) (b : L → Y) (px : X → R) (py : Y → R)
    (gen : Function.Surjective a) (sep : Function.Injective px)
    (h : e ∘ a = b) (hp : py ∘ e = px) :
    Function.Bijective e ↔ Function.Surjective b := by
  constructor
  · intro H
    exact (dependent_comparison_surj_iff_generation e a b gen h).1 H.2
  · intro H
    exact ⟨dependent_comparison_inj e px py sep hp,
      (dependent_comparison_surj_iff_generation e a b gen h).2 H⟩

theorem paired_kernel_equiv (a : X → Y) (b : X → Z)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (k : ∀ x x', a x = a x' ↔ b x = b x') :
    ∃ e : Y ≃ Z, ∀ x, e (a x) = b x := by
  obtain ⟨f,hf,hu⟩ := descending_map_unique a ha b (fun x x' h => (k x x').1 h)
  have hinj : Function.Injective f := by
    intro y y' h
    obtain ⟨x,rfl⟩ := ha y
    obtain ⟨x',rfl⟩ := ha y'
    apply (k x x').2
    rw [← hf x,← hf x']
    exact h
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := hb z
    exact ⟨a x,hf x⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hf⟩

theorem kernel_equiv_converse (a : X → Y) (b : X → Z)
    (e : Y ≃ Z) (h : ∀ x, e (a x) = b x) :
    ∀ x x', a x = a x' ↔ b x = b x' := by
  intro x x'
  rw [← h x,← h x']
  exact e.apply_eq_iff_eq.symm

theorem restricted_mark_torsor (p : X → Prop) (f g : X ≃ Y)
    (h : ∀ x, p x → f x = g x) :
    ∃! e : Y ≃ Y, (∀ x, p x → e (f x) = f x) ∧
        (∀ x, e (f x) = g x) := by
  let e := f.symm.trans g
  have he : ∀ x, e (f x) = g x := by
    intro x
    simp [e]
  refine ⟨e,⟨fun x hx => (he x).trans (h x hx).symm,he⟩,?_⟩
  intro e' h'
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  exact (h'.2 x).trans (he x).symm

theorem mark_kernel_action (p : X → Prop) (f : X ≃ Y) (e : Y ≃ Y)
    (h : ∀ x, p x → e (f x) = f x) :
    ∀ x, p x → f.trans e x = f x :=
  h

theorem two_slot_witness_not_constant :
    ∃ s : Fin 2 → Fin 2, ¬ ∃ x : Fin 2, ∀ i, s i = x := by
  refine ⟨id,?_⟩
  rintro ⟨x,h⟩
  have h0 := h 0
  have h1 := h 1
  have H : (0 : Fin 2) = 1 := h0.trans h1.symm
  exact (by decide : (0 : Fin 2) ≠ 1) H

theorem two_slot_card : Fintype.card (Fin 2 → Fin 2) = 4 := by decide

theorem single_slot_card : Fintype.card (Fin 1 → Fin 2) = 2 := by decide

end DependentGeneration
end TightProbeCompletion
