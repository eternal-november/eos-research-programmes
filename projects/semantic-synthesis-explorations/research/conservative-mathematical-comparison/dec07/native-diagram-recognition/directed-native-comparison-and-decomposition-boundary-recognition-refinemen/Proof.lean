import Mathlib
set_option autoImplicit false

namespace DirectedSeams

section Slides
variable {M : Type*} [Monoid M] (J : Submonoid M)

def Slide (a b c d : M) : Prop :=
  ∃ j ∈ J, c = a*j ∧ b = j*d

theorem slide_product {a b c d : M} (h : Slide J a b c d) : a*b = c*d := by
  obtain ⟨j,hj,rfl,rfl⟩ := h
  exact (mul_assoc a j d).symm

theorem slide_refl (a b : M) : Slide J a b a b := by
  exact ⟨1,J.one_mem,by simp,by simp⟩

theorem slide_trans {a b c d e f : M} (h : Slide J a b c d) (k : Slide J c d e f) :
    Slide J a b e f := by
  obtain ⟨g,hg,ec,eb⟩ := h
  obtain ⟨j,hj,ee,ed⟩ := k
  exact ⟨g*j,J.mul_mem hg hj,by rw [ee,ec,mul_assoc],by rw [eb,ed,mul_assoc]⟩

def ReflectSeam : Prop :=
  (∀ a j, j ∈ J → a*j ∈ J → a ∈ J) ∧
  (∀ a j, j ∈ J → j*a ∈ J → a ∈ J)

theorem reflect_along_slide (hr : ReflectSeam J) {a b c d : M} (h : Slide J a b c d) :
    (a ∈ J ↔ c ∈ J) ∧ (b ∈ J ↔ d ∈ J) := by
  obtain ⟨j,hj,rfl,rfl⟩ := h
  exact ⟨⟨fun ha => J.mul_mem ha hj,fun h' => hr.1 _ _ hj h'⟩,
    ⟨fun h' => hr.2 _ _ hj h',fun hd => J.mul_mem hj hd⟩⟩

def PairSlide (p q : M × M) : Prop := Slide J p.1 p.2 q.1 q.2

theorem reflect_zigzag (hr : ReflectSeam J) {p q : M × M}
    (h : Relation.EqvGen (PairSlide J) p q) :
    (p.1 ∈ J ↔ q.1 ∈ J) ∧ (p.2 ∈ J ↔ q.2 ∈ J) := by
  induction h with
  | rel x y e => exact reflect_along_slide J hr e
  | refl x => exact ⟨Iff.rfl,Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ h1 h2 => exact ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩

def TriCompare (a b c x y z : M) (g h : M) : Prop :=
   g ∈ J ∧ h ∈ J ∧ a*g=x ∧ b*h=g*y ∧ c=h*z

theorem tri_compare_preserves_product {a b c x y z g h : M}
    (e : TriCompare J a b c x y z g h) : (a*b)*c = (x*y)*z := by
  rcases e with ⟨hg,hh,e1,e2,e3⟩
  rw [←e1,e3,mul_assoc a b,←mul_assoc b,e2]
  simp [mul_assoc]

theorem tri_right_to_left {a b c x y z g h : M} (e : TriCompare J a b c x y z g h) :
    ∃ middle : M, Slide J b c middle z ∧ Slide J a middle x y := by
  exact ⟨b*h,⟨h,e.2.1,rfl,e.2.2.2.2⟩,⟨g,e.1,e.2.2.1.symm,e.2.2.2.1⟩⟩

theorem tri_interchange {a b c x y z g h : M}
    (hg : g ∈ J) (hh : h ∈ J)
    (h1 : x = a*g) (h2 : b = g*y) (h3 : c=h*z) :
    Slide J b c (b*h) z ∧ Slide J a (b*h) x (y*h) := by
  exact ⟨⟨h,hh,rfl,h3⟩,⟨g,hg,h1,by rw [h2,mul_assoc]⟩⟩

theorem middle_restriction {A : Submonoid M} (inc : J ≤ A)
    {b c : M} (hb : b ∈ A) (hc : c ∈ J) : b*c ∈ A :=
  A.mul_mem hb (inc hc)

def QuadCompare (a b c d x y z t p q r : M) : Prop :=
  p ∈ J ∧ q ∈ J ∧ r ∈ J ∧ a*p=x ∧ b*q=p*y ∧ c*r=q*z ∧ d=r*t

theorem compress_middle {a b c d x y z t p q r : M}
    (h : QuadCompare J a b c d x y z t p q r) :
    Slide J (a*b) (c*d) (x*y) (z*t) := by
  rcases h with ⟨hp,hq,hr,e1,e2,e3,e4⟩
  refine ⟨q,hq,?_,?_⟩
  · rw [mul_assoc,e2,←mul_assoc,e1]
  · rw [e4,←mul_assoc,e3,mul_assoc]

end Slides

section Components
variable {X Y : Type*} (r : X → X → Prop) (p : X → Y)

def Projected (y z : Y) : Prop := ∃ a b : X, p a = y ∧ p b = z ∧ r a b

theorem paths_project {x z : X} (h : Relation.EqvGen r x z) :
    Relation.EqvGen (Projected r p) (p x) (p z) := by
  induction h with
  | rel x y e => exact Relation.EqvGen.rel _ _ ⟨x,y,rfl,rfl,e⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans _ _ _ k

theorem paths_lift (surj : Function.Surjective p) (same : ∀ x z, p x = p z → Relation.EqvGen r x z)
    {x z : X} (h : Relation.EqvGen (Projected r p) (p x) (p z)) :
    Relation.EqvGen r x z := by
  have go : ∀ y z, Relation.EqvGen (Projected r p) y z →
      ∀ a b : X, p a = y → p b = z → Relation.EqvGen r a b := by
    intro y z e
    induction e with
    | rel y z h =>
      intro a b ha hb
      obtain ⟨c,d,hc,hd,hr⟩ := h
      exact (same a c (ha.trans hc.symm)).trans a c b ((Relation.EqvGen.rel c d hr).trans c d b (same d b (hd.trans hb.symm)))
    | refl y =>
      intro a b ha hb
      exact same a b (ha.trans hb.symm)
    | symm y z _ ih =>
      intro a b ha hb
      exact (ih b a hb ha).symm b a
    | trans y v z h1 h2 ih1 ih2 =>
      intro a b ha hb
      obtain ⟨c,hc⟩ := surj v
      exact (ih1 a c ha hc).trans a c b (ih2 c b hc hb)
  exact go _ _ h x z rfl rfl
end Components

section Compression
variable {M : Type*} [Monoid M] (J : Submonoid M)

theorem quad_membership {a b c d x y z t p q r : M}
    (hr : ReflectSeam J) (h : QuadCompare J a b c d x y z t p q r) :
    (a ∈ J ↔ x ∈ J) ∧ (b ∈ J ↔ y ∈ J) ∧ (c ∈ J ↔ z ∈ J) ∧ (d ∈ J ↔ t ∈ J) := by
  rcases h with ⟨hp,hq,hs,e1,e2,e3,e4⟩
  have rhs : ∀ u v, v ∈ J → (u ∈ J ↔ u*v ∈ J) :=
    fun u v hv => ⟨fun hu => J.mul_mem hu hv,fun hu => hr.1 u v hv hu⟩
  have lhs : ∀ u v, v ∈ J → (u ∈ J ↔ v*u ∈ J) :=
    fun u v hv => ⟨fun hu => J.mul_mem hv hu,fun hu => hr.2 u v hv hu⟩
  exact ⟨e1 ▸ rhs a p hp,
    (rhs b q hq).trans (e2 ▸ (lhs y p hp).symm),
    (rhs c r hs).trans (e3 ▸ (lhs z q hq).symm),
    e4 ▸ (lhs t r hs).symm⟩

theorem suffix_compression_arrow {l a b r : M} (hr : r ∈ J) :
    QuadCompare J l a b r l a (b*r) 1 1 1 r := by
  exact ⟨J.one_mem,J.one_mem,hr,by simp,by simp,by simp,by simp⟩

theorem prefix_compression_arrow {l a b r : M} (hl : l ∈ J) :
    QuadCompare J 1 (l*a) (b*r) 1 l a (b*r) 1 l 1 1 := by
  exact ⟨hl,J.one_mem,J.one_mem,by simp,by simp,by simp,by simp⟩

theorem suffix_functor {l a b r l' a' b' r' p q k : M}
    (h : QuadCompare J l a b r l' a' b' r' p q k) :
    QuadCompare J l a (b*r) 1 l' a' (b'*r') 1 p q 1 := by
  rcases h with ⟨hp,hq,hk,h1,h2,h3,h4⟩
  refine ⟨hp,hq,J.one_mem,h1,h2,?_,by simp⟩
  rw [mul_one,h4,←mul_assoc,h3,mul_assoc]

theorem compression_naturality {l a b r l' a' b' r' p q k : M}
    (h : QuadCompare J l a b r l' a' b' r' p q k) :
    k*r' = r ∧ l*p = l' := ⟨h.2.2.2.2.2.2.symm,h.2.2.2.1⟩

end Compression

section MarkSafe
variable {M V : Type*} [Monoid M]

def MarkSeams (w : M → M → V) : Submonoid M where
  carrier := {j | ∀ a b, w a (j*b) = w (a*j) b}
  one_mem' := by intro a b; simp
  mul_mem' := by
    intro j k hj hk a b
    rw [mul_assoc,hj,hk,mul_assoc]

theorem greatest_mark_submonoid (w : M → M → V) (S : Submonoid M)
    (safe : ∀ j ∈ S, ∀ a b, w a (j*b) = w (a*j) b) :
    S ≤ MarkSeams w := by
  intro j hj
  exact safe j hj

theorem accumulated_slide_iff {W : Type*} [Monoid W]
    (p q : M →* W) (J : Submonoid M) :
    (∀ j ∈ J, ∀ a b : M, p a * q (j*b) = p (a*j) * q b) ↔
      ∀ j ∈ J, p j = q j := by
  constructor
  · intro h j hj
    exact (by simpa using h j hj 1 1 : q j = p j).symm
  · intro h j hj a b
    rw [map_mul,map_mul,h j hj,mul_assoc]

end MarkSafe
section Dominion
variable {M : Type*} [Monoid M] (J : Submonoid M)

theorem eqv_map_pair {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop}
    (F : X → Y) (pres : ∀ a b, r a b → s (F a) (F b)) {a b : X}
    (h : Relation.EqvGen r a b) : Relation.EqvGen s (F a) (F b) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (pres _ _ h)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem pad_whisker (a b : M) {x y : M × M}
    (h : Relation.EqvGen (PairSlide J) x y) :
    Relation.EqvGen (PairSlide J) (a*x.1,x.2*b) (a*y.1,y.2*b) := by
  apply eqv_map_pair (fun p : M × M => (a*p.1,p.2*b)) _ h
  intro p q e
  obtain ⟨j,hj,e1,e2⟩ := e
  exact ⟨j,hj,by simp only [e1,mul_assoc],by simp only [e2,mul_assoc]⟩

def Dominated (f : M) : Prop :=
  Relation.EqvGen (PairSlide J) (f,1) (1,f)

theorem seam_dominated (j : M) (hj : j ∈ J) : Dominated J j := by
  exact (Relation.EqvGen.rel (1,j) (j,1) (⟨j,hj,by simp,by simp⟩ : PairSlide J (1,j) (j,1))).symm

theorem dominated_mul {f g : M} (hf : Dominated J f) (hg : Dominated J g) :
    Dominated J (f*g) := by
  have h1 : Relation.EqvGen (PairSlide J) (f*g,1) (f,g) := by
    simpa using pad_whisker J f 1 hg
  have h2 : Relation.EqvGen (PairSlide J) (f,g) (1,f*g) := by
    simpa using pad_whisker J 1 g hf
  exact h1.trans _ _ _ h2

def Dominion : Submonoid M where
  carrier := {f | Dominated J f}
  one_mem' := seam_dominated J 1 J.one_mem
  mul_mem' := dominated_mul J

theorem seam_le_dominion : J ≤ Dominion J := by
  intro j hj
  exact seam_dominated J j hj

theorem added_slide_redundant {x y : M × M} (h : PairSlide (Dominion J) x y) :
    Relation.EqvGen (PairSlide J) x y := by
  obtain ⟨j,hj,e1,e2⟩ := h
  have w := (pad_whisker J x.1 y.2 hj).symm
  simpa only [mul_one,one_mul,← e1,← e2] using w

theorem same_balanced_relation {x y : M × M} :
    Relation.EqvGen (PairSlide (Dominion J)) x y ↔ Relation.EqvGen (PairSlide J) x y := by
  constructor
  · intro h
    induction h with
    | rel a b e => exact added_slide_redundant J e
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  · intro h
    exact eqv_map_pair (fun p : M × M => p) (by
      intro p q e
      obtain ⟨j,hj,e1,e2⟩ := e
      exact ⟨j,seam_dominated J j hj,e1,e2⟩) h

theorem dominion_idempotent : Dominion (Dominion J) = Dominion J := by
  ext f
  exact same_balanced_relation J

theorem split_inverse_dominated {j h : M} (hj : j ∈ J) (eq : j*h = 1) (hj' : h*j ∈ J) :
    Dominated J h := by
  have h1 : PairSlide J (h,1) (h*j,h) := ⟨j,hj,rfl,eq.symm⟩
  have h2 : PairSlide J (1,h) (h*j,h) := ⟨h*j,hj',by simp,by rw [mul_assoc,eq,mul_one]⟩
  exact (Relation.EqvGen.rel _ _ h1).trans _ _ _ (Relation.EqvGen.rel _ _ h2).symm

end Dominion

section Boundary
variable {M : Type*} [Monoid M] (J : Submonoid M)

theorem boundary_slide_lift {a b c d j : M} (hj : j ∈ J) :
    QuadCompare J a b (j*c) d a (b*j) c d 1 j 1 := by
  exact ⟨J.one_mem,hj,J.one_mem,by simp,by simp,by simp,by simp⟩

theorem row_surj_sup {A B P Q : Set M}
    (outer : ∀ x : M, ∃ a ∈ A, ∃ b ∈ B, a*b=x)
    (rowA : ∀ x ∈ A, ∃ p ∈ A ∩ P, ∃ q ∈ A ∩ Q, p*q=x)
    (rowB : ∀ x ∈ B, ∃ p ∈ B ∩ P, ∃ q ∈ B ∩ Q, p*q=x) :
    ∀ x : M, ∃ a ∈ A ∩ P, ∃ b ∈ A ∩ Q, ∃ c ∈ B ∩ P, ∃ d ∈ B ∩ Q,
       (a*b)*(c*d)=x := by
  intro x
  obtain ⟨u,hu,v,hv,e⟩ := outer x
  obtain ⟨a,ha,b,hb,eq⟩ := rowA u hu
  obtain ⟨c,hc,d,hd,eq'⟩ := rowB v hv
  exact ⟨a,ha,b,hb,c,hc,d,hd,by rw [eq,eq',e]⟩

end Boundary
end DirectedSeams
