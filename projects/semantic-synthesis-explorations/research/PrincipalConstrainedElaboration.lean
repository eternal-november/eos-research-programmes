import Mathlib

-- Principal constrained elaboration: shared witness contexts, exact atomic
-- specialization, and uniform certified finite covers of actual source fibres.
-- All source/target qualifications are parameters to these mathematical lemmas.
-- No native elaborator, proof search completeness, or operational semantics is asserted.

open CategoryTheory CategoryTheory.Limits

namespace PrincipalConstraint

universe u v w u' v'
variable {C : Type u} [Category.{v} C]

/-- Actual contextual image, quantified over the supplied category of substitutions. -/
def ImageAt {E R D : C} (r : E ⟶ R) (f : D ⟶ R) : Prop :=
  ∃ g : D ⟶ E, g ≫ r = f

/-- Represents the image as a subfunctor, not merely a single generator of a sieve. -/
def PrincipalImage {E I R : C} (r : E ⟶ R) (m : I ⟶ R) : Prop :=
  (∀ (D : C) (u : D ⟶ I), ImageAt r (u ≫ m)) ∧
  (∀ (D : C) (f : D ⟶ R), ImageAt r f → ∃! u : D ⟶ I, u ≫ m = f)

/-- The full Hom formulation of the split-image criterion. -/
theorem principalImage_iff_split {E I R : C} (r : E ⟶ R) (m : I ⟶ R) :
    PrincipalImage r m ↔
      Mono m ∧ ∃ q : E ⟶ I, ∃ s : I ⟶ E, q ≫ m = r ∧ s ≫ q = 𝟙 I := by
  constructor
  · intro hp
    have hm : Mono m := by
      constructor
      intro D g h he
      obtain ⟨u, _, hu⟩ := hp.2 D (g ≫ m) (hp.1 D g)
      exact (hu g rfl).trans (hu h he.symm).symm
    letI : Mono m := hm
    obtain ⟨q, hq, _⟩ := hp.2 E r ⟨𝟙 E, by simp⟩
    obtain ⟨s, hs⟩ := hp.1 I (𝟙 I)
    refine ⟨hm, q, s, hq, ?_⟩
    apply (cancel_mono m).mp
    rw [Category.assoc, hq, hs]
  · rintro ⟨hm, q, s, hq, hs⟩
    letI : Mono m := hm
    constructor
    · intro D u
      refine ⟨u ≫ s, ?_⟩
      rw [← hq, ← Category.assoc, Category.assoc u s q, hs, Category.comp_id]
    · intro D f hf
      obtain ⟨v, hv⟩ := hf
      have h1 : (v ≫ q) ≫ m = f := by rw [Category.assoc, hq, hv]
      exact ⟨v ≫ q, h1, fun u hu => (cancel_mono m).mp (hu.trans h1.symm)⟩

/-- Genuine pullbacks preserve the split image and its uniform reconstruction. -/
theorem principalImage_pullback {E I R R' : C} (r : E ⟶ R) (m : I ⟶ R)
    (a : R' ⟶ R) [HasPullback a r] [HasPullback a m]
    (h : PrincipalImage r m) :
    PrincipalImage (pullback.fst a r) (pullback.fst a m) := by
  obtain ⟨hm, q, s, hq, hs⟩ := (principalImage_iff_split r m).mp h
  letI : Mono m := hm
  have h1 : pullback.fst a r ≫ a = (pullback.snd a r ≫ q) ≫ m := by
    rw [Category.assoc, hq]
    exact pullback.condition
  have hsr : s ≫ r = m := by rw [← hq, ← Category.assoc, hs, Category.id_comp]
  have h2 : pullback.fst a m ≫ a = (pullback.snd a m ≫ s) ≫ r := by
    rw [Category.assoc, hsr]
    exact pullback.condition
  let q' : pullback a r ⟶ pullback a m :=
    pullback.lift (pullback.fst a r) (pullback.snd a r ≫ q) h1
  let s' : pullback a m ⟶ pullback a r :=
    pullback.lift (pullback.fst a m) (pullback.snd a m ≫ s) h2
  apply (principalImage_iff_split _ _).mpr
  refine ⟨inferInstance, q', s', ?_, ?_⟩
  · simp [q']
  · apply pullback.hom_ext
    · simp [q', s', Category.assoc]
    · simp [q', s', Category.assoc, hs]

/-- A noninvertible regime functor need preserve the relevant mono, not be an equivalence. -/
theorem principalImage_map {C' : Type u'} [Category.{v'} C'] (F : C ⥤ C')
    {E I R : C} (r : E ⟶ R) (m : I ⟶ R)
    [Mono (F.map m)] (h : PrincipalImage r m) :
    PrincipalImage (F.map r) (F.map m) := by
  obtain ⟨_, q, s, hq, hs⟩ := (principalImage_iff_split r m).mp h
  apply (principalImage_iff_split _ _).mpr
  exact ⟨inferInstance, F.map q, F.map s, by rw [← F.map_comp, hq],
    by rw [← F.map_comp, hs, F.map_id]⟩

/-- Whole-context alternatives have a common generator only when one dominates. -/
theorem union_image_principal_iff {K : Type w} {R : C}
    (E : K → C) (r : ∀ k, E k ⟶ R) :
    (∃ (I : C) (m : I ⟶ R), ∀ (D : C) (f : D ⟶ R),
      ImageAt m f ↔ ∃ k, ImageAt (r k) f) ↔
    (∃ k, ∀ (D : C) (f : D ⟶ R), ImageAt (r k) f ↔ ∃ j, ImageAt (r j) f) := by
  constructor
  · rintro ⟨I, m, hm⟩
    obtain ⟨k, v, hv⟩ := (hm I m).mp ⟨𝟙 I, by simp⟩
    refine ⟨k, ?_⟩
    intro D f
    constructor
    · intro hf
      exact ⟨k, hf⟩
    · intro hf
      obtain ⟨u, hu⟩ := (hm D f).mpr hf
      exact ⟨u ≫ v, by rw [Category.assoc, hv, hu]⟩
  · rintro ⟨k, hk⟩
    exact ⟨E k, r k, hk⟩

end PrincipalConstraint
namespace PrincipalConstraint
universe u v
variable {C : Type u} [Category.{v} C]

/-- Two local represented constraints assemble over their actual common substitution.
    The unique arrow stores both independently given witnesses and the same base. -/
theorem joint_witness_context {G G₁ G₂ E₁ E₂ D : C}
    (d₁ : G ⟶ G₁) (p₁ : E₁ ⟶ G₁)
    (d₂ : G ⟶ G₂) (p₂ : E₂ ⟶ G₂)
    [HasPullback d₁ p₁] [HasPullback d₂ p₂]
    [HasPullback (pullback.fst d₁ p₁) (pullback.fst d₂ p₂)]
    (σ : D ⟶ G) (w₁ : D ⟶ E₁) (w₂ : D ⟶ E₂)
    (h₁ : σ ≫ d₁ = w₁ ≫ p₁) (h₂ : σ ≫ d₂ = w₂ ≫ p₂) :
    ∃! k : D ⟶ pullback (pullback.fst d₁ p₁) (pullback.fst d₂ p₂),
      k ≫ pullback.fst _ _ ≫ pullback.fst d₁ p₁ = σ ∧
      k ≫ pullback.fst _ _ ≫ pullback.snd d₁ p₁ = w₁ ∧
      k ≫ pullback.snd _ _ ≫ pullback.snd d₂ p₂ = w₂ := by
  let l : D ⟶ pullback d₁ p₁ := pullback.lift σ w₁ h₁
  let r : D ⟶ pullback d₂ p₂ := pullback.lift σ w₂ h₂
  have hlr : l ≫ pullback.fst d₁ p₁ = r ≫ pullback.fst d₂ p₂ := by simp [l, r]
  let k := pullback.lift l r hlr
  refine ⟨k, ?_, ?_⟩
  · simp [k, l, r]
  · intro k' hk'
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [k, l, Category.assoc] using hk'.1
      · simpa [k, l, Category.assoc] using hk'.2.1
    · apply pullback.hom_ext
      · have hb : k' ≫ pullback.snd _ _ ≫ pullback.fst d₂ p₂ = σ := by
          rw [← pullback.condition]
          exact hk'.1
        simpa [k, r, Category.assoc] using hb
      · simpa [k, r, Category.assoc] using hk'.2.2

end PrincipalConstraint
namespace PrincipalNominal

universe u
variable {I A V W : Type u}

/-- Typed atoms in one sort; a many-sort disjoint encoding may be used with domains. -/
inductive RefAtom (A V : Type u) : Type u
  | literal : A → RefAtom A V
  | parameter : V → RefAtom A V

def RefAtom.eval (v : V → A) : RefAtom A V → A
  | .literal a => a
  | .parameter p => v p

def RefAtom.subst (t : V → RefAtom A W) : RefAtom A V → RefAtom A W
  | .literal a => .literal a
  | .parameter p => t p

theorem eval_subst (t : V → RefAtom A W) (v : W → A) (e : RefAtom A V) :
    RefAtom.eval v (RefAtom.subst t e) =
      RefAtom.eval (fun p => RefAtom.eval v (t p)) e := by
  cases e <;> rfl

structure Scheme (I A : Type u) where
  Param : Type u
  out : I → RefAtom A Param
  domain : Param → Set A
  occurs : ∀ p, ∃ i, out i = .parameter p
  spread : ∀ p, ∃ a ∈ domain p, ∃ b ∈ domain p, a ≠ b

def Legal (a : Scheme I A) (v : a.Param → A) : Prop :=
  ∀ p, v p ∈ a.domain p

def Instances (a : Scheme I A) : Set (I → A) :=
  {x | ∃ v, Legal a v ∧ ∀ i, RefAtom.eval v (a.out i) = x i}

def LegalSub (a b : Scheme I A) (t : a.Param → RefAtom A b.Param) : Prop :=
  (∀ i, RefAtom.subst t (a.out i) = b.out i) ∧
  ∀ v, Legal b v → ∀ p, RefAtom.eval v (t p) ∈ a.domain p

theorem legal_nonempty (a : Scheme I A) : ∃ v, Legal a v := by
  classical
  have h : ∀ p, ∃ x, x ∈ a.domain p := by
    intro p
    obtain ⟨x, hx, _, _, _⟩ := a.spread p
    exact ⟨x, hx⟩
  choose v hv using h
  exact ⟨v, hv⟩

def replace [DecidableEq V] (v : V → A) (p : V) (a : A) : V → A :=
  fun q => if q = p then a else v q

theorem replace_legal (a : Scheme I A) [DecidableEq a.Param]
    (v : a.Param → A) (hv : Legal a v) (p : a.Param) (x : A)
    (hx : x ∈ a.domain p) : Legal a (replace v p x) := by
  intro q
  by_cases h : q = p
  · subst q
    simpa [replace] using hx
  · simpa [replace, h] using hv q

/-- Normalization (independent varying parameters) makes expressions faithful on valuations. -/
theorem eval_ext (a : Scheme I A) (e f : RefAtom A a.Param)
    (h : ∀ v, Legal a v → RefAtom.eval v e = RefAtom.eval v f) : e = f := by
  classical
  obtain ⟨v, hv⟩ := legal_nonempty a
  cases e with
  | literal x =>
    cases f with
    | literal y =>
      have he : x = y := h v hv
      rw [he]
    | parameter p =>
      obtain ⟨b, hb, c, hc, hbc⟩ := a.spread p
      have h1 : x = b := by
        simpa [RefAtom.eval, replace] using h (replace v p b) (replace_legal a v hv p b hb)
      have h2 : x = c := by
        simpa [RefAtom.eval, replace] using h (replace v p c) (replace_legal a v hv p c hc)
      exact False.elim (hbc (h1.symm.trans h2))
  | parameter p =>
    cases f with
    | literal x =>
      obtain ⟨b, hb, c, hc, hbc⟩ := a.spread p
      have h1 : b = x := by
        simpa [RefAtom.eval, replace] using h (replace v p b) (replace_legal a v hv p b hb)
      have h2 : c = x := by
        simpa [RefAtom.eval, replace] using h (replace v p c) (replace_legal a v hv p c hc)
      exact False.elim (hbc (h1.trans h2.symm))
    | parameter q =>
      by_cases hpq : p = q
      · subst q
        rfl
      · obtain ⟨b, hb, c, hc, hbc⟩ := a.spread p
        have h1 : b = v q := by
          simpa [RefAtom.eval, replace, Ne.symm hpq] using
            h (replace v p b) (replace_legal a v hv p b hb)
        have h2 : c = v q := by
          simpa [RefAtom.eval, replace, Ne.symm hpq] using
            h (replace v p c) (replace_legal a v hv p c hc)
        exact False.elim (hbc (h1.trans h2.symm))

/-- Inclusion of instances is equivalent to a unique legal atomic substitution. -/
theorem specialization_iff (a b : Scheme I A) :
    (∃! t : a.Param → RefAtom A b.Param, LegalSub a b t) ↔
      Instances b ⊆ Instances a := by
  classical
  constructor
  · rintro ⟨t, ht, _⟩ x ⟨v, hv, hx⟩
    refine ⟨fun p => RefAtom.eval v (t p), ht.2 v hv, ?_⟩
    intro i
    rw [← eval_subst, ht.1 i, hx i]
  · intro inc
    choose pos hp using a.occurs
    let t : a.Param → RefAtom A b.Param := fun p => b.out (pos p)
    have lift (v : b.Param → A) (hv : Legal b v) :
        ∃ w : a.Param → A, Legal a w ∧
          ∀ i, RefAtom.eval w (a.out i) = RefAtom.eval v (b.out i) := by
      have hm : (fun i => RefAtom.eval v (b.out i)) ∈ Instances b := ⟨v, hv, fun _ => rfl⟩
      exact inc hm
    have ht : LegalSub a b t := by
      constructor
      · intro i
        apply eval_ext b
        intro v hv
        obtain ⟨w, hw, how⟩ := lift v hv
        cases hi : a.out i with
        | literal x =>
          have he := how i
          rw [hi] at he
          simpa [RefAtom.eval, RefAtom.subst] using he
        | parameter p =>
          have he := how i
          have he' := how (pos p)
          rw [hi] at he
          rw [hp p] at he'
          simpa [RefAtom.eval, RefAtom.subst, t] using he'.symm.trans he
      · intro v hv p
        obtain ⟨w, hw, how⟩ := lift v hv
        have he := how (pos p)
        rw [hp p] at he
        change w p = RefAtom.eval v (b.out (pos p)) at he
        change RefAtom.eval v (b.out (pos p)) ∈ a.domain p
        rw [← he]
        exact hw p
    refine ⟨t, ht, ?_⟩
    intro t' ht'
    funext p
    have he := ht'.1 (pos p)
    rw [hp p] at he
    exact he

/-- The equality/domain envelope, defined from the exact original assignments. -/
def EqAll (S : Set (I → A)) (i j : I) : Prop :=
  ∀ x ∈ S, x i = x j

def DomainAt (S : Set (I → A)) (i : I) : Set A :=
  {a | ∃ x ∈ S, x i = a}

def Envelope (S : Set (I → A)) : Set (I → A) :=
  {x | (∀ i, x i ∈ DomainAt S i) ∧ ∀ i j, EqAll S i j → x i = x j}

theorem subset_envelope (S : Set (I → A)) : S ⊆ Envelope S := by
  intro x hx
  exact ⟨fun i => ⟨x, hx, rfl⟩, fun i j h => h x hx⟩

theorem envelope_mono {S T : Set (I → A)} (h : S ⊆ T) :
    Envelope S ⊆ Envelope T := by
  intro x hx
  constructor
  · intro i
    obtain ⟨y, hy, he⟩ := hx.1 i
    exact ⟨y, h hy, he⟩
  · intro i j he
    exact hx.2 i j (fun y hy => he y (h hy))

/-- Every atomic scheme is closed under the equality/domain envelope. -/
theorem instances_closed (a : Scheme I A) :
    Envelope (Instances a) = Instances a := by
  classical
  apply Set.Subset.antisymm _ (subset_envelope _)
  intro x hx
  choose pos hp using a.occurs
  let v : a.Param → A := fun p => x (pos p)
  refine ⟨v, ?_, ?_⟩
  · intro p
    obtain ⟨y, ⟨w, hw, hwy⟩, hy⟩ := hx.1 (pos p)
    have he := hwy (pos p)
    rw [hp p] at he
    change w p = y (pos p) at he
    change x (pos p) ∈ a.domain p
    rw [← hy, ← he]
    exact hw p
  · intro i
    cases hi : a.out i with
    | literal c =>
      obtain ⟨y, ⟨w, hw, hwy⟩, hy⟩ := hx.1 i
      have he := hwy i
      rw [hi] at he
      change c = y i at he
      exact he.trans hy
    | parameter p =>
      have he : EqAll (Instances a) (pos p) i := by
        rintro y ⟨w, _, hwy⟩
        have h1 := hwy (pos p)
        have h2 := hwy i
        rw [hp p] at h1
        rw [hi] at h2
        exact h1.symm.trans h2
      exact hx.2 (pos p) i he

/-- Minimality among actual normalized atomic schemes. -/
theorem envelope_minimal {S : Set (I → A)} (a : Scheme I A)
    (h : S ⊆ Instances a) : Envelope S ⊆ Instances a := by
  rw [← instances_closed a]
  exact envelope_mono h

theorem nonprincipal_separator {S : Set (I → A)} (x : I → A)
    (hx : x ∈ Envelope S) (hn : x ∉ S) :
    ¬ ∃ a : Scheme I A, Instances a = S := by
  rintro ⟨a, ha⟩
  have h := envelope_minimal a (by rw [ha])
  exact hn (ha ▸ h hx)

end PrincipalNominal
namespace PrincipalNominal

universe u
variable {I A : Type u}

def forcedSetoid (S : Set (I → A)) : Setoid I where
  r := EqAll S
  iseqv := ⟨fun _ _ _ => rfl,
    fun h x hx => (h x hx).symm,
    fun h g x hx => (h x hx).trans (g x hx)⟩

abbrev Class (S : Set (I → A)) := Quotient (forcedSetoid S)

def classOf (S : Set (I → A)) (i : I) : Class S :=
  Quotient.mk (forcedSetoid S) i

theorem class_eq_iff (S : Set (I → A)) (i j : I) :
    classOf S i = classOf S j ↔ EqAll S i j := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

def ClassDomain (S : Set (I → A)) (q : Class S) : Set A :=
  {a | ∃ i, classOf S i = q ∧ a ∈ DomainAt S i}

theorem class_domain_at (S : Set (I → A)) (i : I) :
    ClassDomain S (classOf S i) = DomainAt S i := by
  ext a
  constructor
  · rintro ⟨j, hj, x, hx, hv⟩
    have h := (class_eq_iff S j i).mp hj x hx
    exact ⟨x, hx, h.symm.trans hv⟩
  · intro h
    exact ⟨i, rfl, h⟩

def Movable (S : Set (I → A)) (q : Class S) : Prop :=
  ∃ a ∈ ClassDomain S q, ∃ b ∈ ClassDomain S q, a ≠ b

abbrev CanonParam (S : Set (I → A)) := {q : Class S // Movable S q}

noncomputable def canonOut (S : Set (I → A)) (base : I → A) (i : I) :
    RefAtom A (CanonParam S) := by
  classical
  exact if h : Movable S (classOf S i) then
    .parameter ⟨classOf S i, h⟩ else .literal (base i)

/-- One genuinely independent parameter for each varying forced-equality class. -/
noncomputable def canonicalScheme (S : Set (I → A)) (base : I → A) : Scheme I A where
  Param := CanonParam S
  out := canonOut S base
  domain p := ClassDomain S p.val
  occurs p := by
    classical
    obtain ⟨i, hi⟩ := Quotient.exists_rep p.val
    change classOf S i = p.val at hi
    have hm : Movable S (classOf S i) := by rw [hi]; exact p.property
    refine ⟨i, ?_⟩
    rw [canonOut, dif_pos hm]
    exact congrArg RefAtom.parameter (Subtype.ext hi)
  spread p := p.property

/-- The envelope is itself exactly representable by the normalized canonical scheme. -/
theorem canonical_instances (S : Set (I → A)) (base : I → A) (hb : base ∈ S) :
    Instances (canonicalScheme S base) = Envelope S := by
  classical
  ext x
  constructor
  · rintro ⟨v, hv, hxe⟩
    have hval : ∀ p : CanonParam S, v p ∈ ClassDomain S p.val := hv
    have hcode : ∀ i, RefAtom.eval v (canonOut S base i) = x i := hxe
    change (∀ i, x i ∈ DomainAt S i) ∧ ∀ i j, EqAll S i j → x i = x j
    constructor
    · intro i
      have he := hcode i
      by_cases hm : Movable S (classOf S i)
      · rw [canonOut, dif_pos hm] at he
        change v ⟨classOf S i, hm⟩ = x i at he
        rw [← he, ← class_domain_at]
        exact hval ⟨classOf S i, hm⟩
      · rw [canonOut, dif_neg hm] at he
        change base i = x i at he
        exact ⟨base, hb, he⟩
    · intro i j h
      have hq := (class_eq_iff S i j).mpr h
      have he := hcode i
      have hf := hcode j
      by_cases hi : Movable S (classOf S i)
      · have hj : Movable S (classOf S j) := by rw [← hq]; exact hi
        rw [canonOut, dif_pos hi] at he
        rw [canonOut, dif_pos hj] at hf
        change v ⟨classOf S i, hi⟩ = x i at he
        change v ⟨classOf S j, hj⟩ = x j at hf
        exact he.symm.trans ((congrArg v (Subtype.ext hq)).trans hf)
      · have hj : ¬ Movable S (classOf S j) := by rw [← hq]; exact hi
        rw [canonOut, dif_neg hi] at he
        rw [canonOut, dif_neg hj] at hf
        change base i = x i at he
        change base j = x j at hf
        exact he.symm.trans ((h base hb).trans hf)
  · intro hx
    have hp : ∀ p : CanonParam S, ∃ i, classOf S i = p.val := by
      intro p
      exact Quotient.exists_rep p.val
    choose pos hpos using hp
    let v : CanonParam S → A := fun p => x (pos p)
    refine ⟨v, ?_, ?_⟩
    · intro p
      change v p ∈ ClassDomain S p.val
      exact ⟨pos p, hpos p, hx.1 (pos p)⟩
    · intro i
      change RefAtom.eval v (canonOut S base i) = x i
      by_cases hm : Movable S (classOf S i)
      · rw [canonOut, dif_pos hm]
        change x (pos ⟨classOf S i, hm⟩) = x i
        exact hx.2 _ _ ((class_eq_iff S _ _).mp (hpos ⟨classOf S i, hm⟩))
      · rw [canonOut, dif_neg hm]
        change base i = x i
        by_contra hn
        apply hm
        exact ⟨base i, ⟨i, rfl, base, hb, rfl⟩,
          x i, ⟨i, rfl, hx.1 i⟩, hn⟩

theorem representable_iff_closed (S : Set (I → A)) (hS : S.Nonempty) :
    (∃ a : Scheme I A, Instances a = S) ↔ Envelope S = S := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha, instances_closed]
  · intro h
    obtain ⟨b, hb⟩ := hS
    exact ⟨canonicalScheme S b, (canonical_instances S b hb).trans h⟩

def groundScheme (x : I → A) : Scheme I A where
  Param := PEmpty
  out i := .literal (x i)
  domain p := nomatch p
  occurs p := by cases p
  spread p := by cases p

theorem ground_instances (x : I → A) : Instances (groundScheme x) = {x} := by
  ext y
  constructor
  · rintro ⟨v, hv, hy⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    exact (hy i).symm
  · intro h
    have he : y = x := Set.mem_singleton_iff.mp h
    subst y
    let v : (groundScheme x).Param → A := fun p => PEmpty.elim p
    refine ⟨v, ?_, ?_⟩
    · intro p
      cases p
    · intro i
      rfl

/-- Principal means source-sound and every other sound scheme specializes uniquely. -/
def PrincipalFor (S : Set (I → A)) (a : Scheme I A) : Prop :=
  Instances a ⊆ S ∧
  ∀ b : Scheme I A, Instances b ⊆ S → ∃! t : a.Param → RefAtom A b.Param, LegalSub a b t

theorem principal_iff_closed (S : Set (I → A)) (hS : S.Nonempty) :
    (∃ a : Scheme I A, PrincipalFor S a) ↔ Envelope S = S := by
  constructor
  · rintro ⟨a, ha⟩
    have back : S ⊆ Instances a := by
      intro x hx
      have hground : Instances (groundScheme x) ⊆ S := by
        rw [ground_instances]
        exact Set.singleton_subset_iff.mpr hx
      have inc := (specialization_iff a (groundScheme x)).mp (ha.2 _ hground)
      apply inc
      rw [ground_instances]
      rfl
    have he : Instances a = S := Set.Subset.antisymm ha.1 back
    exact (representable_iff_closed S hS).mp ⟨a, he⟩
  · intro h
    obtain ⟨a, ha⟩ := (representable_iff_closed S hS).mpr h
    refine ⟨a, ?_⟩
    constructor
    · rw [ha]
    · intro b hb
      apply (specialization_iff a b).mpr
      rw [ha]
      exact hb

end PrincipalNominal
namespace PrincipalNominal

universe u
variable {I A : Type u}

/-- A real typed disjoint tag encoding never merges force-equality classes of distinct sorts. -/
theorem envelope_preserves_sort {Srt : Type u} (S : Set (I → A))
    (tag : A → Srt) (sort : I → Srt)
    (typed : ∀ x ∈ S, ∀ i, tag (x i) = sort i) :
    ∀ x ∈ Envelope S, ∀ i, tag (x i) = sort i := by
  intro x hx i
  obtain ⟨y, hy, h⟩ := hx.1 i
  rw [← h]
  exact typed y hy i

theorem forced_eq_same_sort {Srt : Type u} (S : Set (I → A)) (hS : S.Nonempty)
    (tag : A → Srt) (sort : I → Srt)
    (typed : ∀ x ∈ S, ∀ i, tag (x i) = sort i)
    (i j : I) (he : EqAll S i j) : sort i = sort j := by
  obtain ⟨x, hx⟩ := hS
  rw [← typed x hx i, ← typed x hx j, he x hx]

/-- A compatible local tuple extends to the envelope, using a default only in unused classes. -/
theorem local_tuple_extension (S : Set (I → A)) (base : I → A) (hb : base ∈ S)
    (J : Set I) (y : J → A)
    (hd : ∀ i : J, y i ∈ DomainAt S i.val)
    (he : ∀ i j : J, EqAll S i.val j.val → y i = y j) :
    ∃ x ∈ Envelope S, ∀ i : J, x i.val = y i := by
  classical
  have ex : ∀ q : Class S, ∃ a ∈ ClassDomain S q,
      ∀ i : J, classOf S i.val = q → y i = a := by
    intro q
    by_cases hq : ∃ i : J, classOf S i.val = q
    · obtain ⟨i, hi⟩ := hq
      refine ⟨y i, ⟨i.val, hi, hd i⟩, ?_⟩
      intro j hj
      exact he j i ((class_eq_iff S j.val i.val).mp (hj.trans hi.symm))
    · obtain ⟨i, hi⟩ := Quotient.exists_rep q
      refine ⟨base i, ⟨i, hi, base, hb, rfl⟩, ?_⟩
      intro j hj
      exact False.elim (hq ⟨j, hj⟩)
  choose g hdom hmatch using ex
  let x : I → A := fun i => g (classOf S i)
  refine ⟨x, ?_, ?_⟩
  · constructor
    · intro i
      change g (classOf S i) ∈ DomainAt S i
      rw [← class_domain_at]
      exact hdom (classOf S i)
    · intro i j hij
      exact congrArg g ((class_eq_iff S i j).mpr hij)
  · intro i
    exact (hmatch (classOf S i.val) i rfl).symm

/-- An independently rejected local factor tuple is a true principal-language obstruction. -/
theorem local_factor_obstruction (S : Set (I → A)) (base : I → A) (hb : base ∈ S)
    (J : Set I) (F : (J → A) → Prop)
    (necessary : ∀ x ∈ S, F (fun i : J => x i.val))
    (y : J → A) (hd : ∀ i : J, y i ∈ DomainAt S i.val)
    (he : ∀ i j : J, EqAll S i.val j.val → y i = y j)
    (reject : ¬ F y) :
    ¬ ∃ a : Scheme I A, PrincipalFor S a := by
  obtain ⟨x, hx, hxy⟩ := local_tuple_extension S base hb J y hd he
  have hn : x ∉ S := by
    intro h
    apply reject
    have hfun : (fun i : J => x i.val) = y := funext hxy
    exact hfun ▸ necessary x h
  intro h
  have eq := (principal_iff_closed S ⟨base, hb⟩).mp h
  exact hn (eq ▸ hx)

/-- Original scope narrowing specializes the previous canonical scheme. -/
theorem canonical_specialization {S T : Set (I → A)} (inc : T ⊆ S)
    (x : I → A) (hx : x ∈ S) (y : I → A) (hy : y ∈ T) :
    ∃! t : (canonicalScheme S x).Param → RefAtom A (canonicalScheme T y).Param,
      LegalSub (canonicalScheme S x) (canonicalScheme T y) t := by
  apply (specialization_iff _ _).mpr
  rw [canonical_instances S x hx, canonical_instances T y hy]
  exact envelope_mono inc

end PrincipalNominal
namespace PrincipalDescent

universe u v w q
variable {X : Type u} {Y : Type v} {A : Type w} {L : Type q}

/-- A template is valid only when it covers the entire true fibre. -/
def FiberValid (p : X → Y) (V : Set X) : Set Y :=
  {y | ∀ x, p x = y → x ∈ V}

theorem fiberValid_complement_image (p : X → Y) (V : Set X) :
    FiberValid p V = (p '' Vᶜ)ᶜ := by
  classical
  ext y
  constructor
  · intro h hy
    obtain ⟨x, hx, he⟩ := hy
    exact hx (h x he)
  · intro h x hx
    by_contra hn
    exact h ⟨x, hn, hx⟩

/-- Compact true source domain gives openness of uniform template validity. -/
theorem fiberValid_open [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (p : X → Y) (hp : Continuous p)
    (V : Set X) (hv : IsOpen V) :
    IsOpen (FiberValid p V) := by
  rw [fiberValid_complement_image]
  exact ((hv.isClosed_compl.isCompact.image hp).isClosed).isOpen_compl

def ValidGuard (p : X → Y) (V : A → Set X) (B : L → Set Y) :=
  {g : A × L // B g.2 ⊆ FiberValid p (V g.1)}

/-- Finite certified guard coverage on the exact true target image,
    given a lawful basis and the common-template condition on each entire fibre. -/
theorem fiber_cover_basis [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (V : A → Set X)
    (hV : ∀ a, IsOpen (V a)) (B : L → Set Y) (hB : ∀ l, IsOpen (B l))
    (basis : ∀ (U : Set Y), IsOpen U → ∀ y ∈ U, ∃ l, y ∈ B l ∧ B l ⊆ U)
    (fit : ∀ y ∈ Set.range p, ∃ a, y ∈ FiberValid p (V a)) :
    ∃ t : Finset (ValidGuard p V B), ∀ y ∈ Set.range p,
      ∃ g ∈ t, y ∈ B g.val.2 := by
  classical
  have hc : Set.range p ⊆ ⋃ g : ValidGuard p V B, B g.val.2 := by
    intro y hy
    obtain ⟨a, ha⟩ := fit y hy
    obtain ⟨l, hl, hs⟩ := basis (FiberValid p (V a)) (fiberValid_open p hp (V a) (hV a)) y ha
    exact Set.mem_iUnion.mpr ⟨⟨(a,l), hs⟩, hl⟩
  obtain ⟨t, ht⟩ := (isCompact_range hp).elim_finite_subcover
    (fun g : ValidGuard p V B => B g.val.2) (fun g => hB g.val.2) hc
  refine ⟨t, ?_⟩
  intro y hy
  have h := ht hy
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp h
  obtain ⟨hm, hh⟩ := Set.mem_iUnion.mp hg
  exact ⟨g, hm, hh⟩

/-- Closed actual target guards have a finite source proof cover out of the
    genuinely supplied local open validity certificates. -/
theorem finite_source_guard_cover [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] (p : X → Y) (hp : Continuous p) (G : Set Y)
    (hG : IsClosed G) (W : L → Set X) (hW : ∀ l, IsOpen (W l))
    (cover : p ⁻¹' G ⊆ ⋃ l, W l) :
    ∃ t : Finset L, ∀ x, p x ∈ G → ∃ l ∈ t, x ∈ W l := by
  classical
  obtain ⟨t, ht⟩ := ((hG.preimage hp).isCompact).elim_finite_subcover W hW cover
  refine ⟨t, ?_⟩
  intro x hx
  have h := ht hx
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp h
  obtain ⟨hm, hh⟩ := Set.mem_iUnion.mp hg
  exact ⟨g, hm, hh⟩

end PrincipalDescent
namespace PrincipalCover

universe u v w
variable {A : Type u}

/-- A prefix of length n. -/
abbrev Word (A : Type u) (n : Nat) := Fin n → A
abbrev Tree (A : Type u) := ∀ n : Nat, Set (Word A n)

def restrict {m n : Nat} (h : m ≤ n) (x : Word A n) : Word A m :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt h⟩

theorem restrict_id {n : Nat} (x : Word A n) : restrict (le_rfl : n ≤ n) x = x := by
  funext i
  rfl

theorem restrict_twice {i j k : Nat} (h : i ≤ j) (g : j ≤ k) (x : Word A k) :
    restrict h (restrict g x) = restrict (h.trans g) x := by
  rfl

def Closed (T : Tree A) : Prop :=
  ∀ {m n : Nat} (h : m ≤ n) (x : Word A n), x ∈ T n → restrict h x ∈ T m

def Alive (T : Tree A) {m : Nat} (x : Word A m) : Prop :=
  ∀ n (h : m ≤ n), ∃ y ∈ T n, restrict h y = x

def IsPath (T : Tree A) (x : Nat → A) : Prop :=
  ∀ n, (fun i : Fin n => x i.val) ∈ T n

/-- An infinitely extendible prefix has an infinitely extendible child. -/
theorem alive_child [Fintype A] [Nonempty A] (T : Tree A) (closed : Closed T)
    {m : Nat} (x : Word A m) (hx : Alive T x) :
    ∃ y : Word A (m+1), Alive T y ∧ restrict (Nat.le_succ m) y = x := by
  classical
  by_contra hn
  have fail : ∀ y : Word A (m+1), ∃ N : Nat, ∃ hN : m+1 ≤ N,
      restrict (Nat.le_succ m) y = x →
        ¬ (∃ z ∈ T N, restrict hN z = y) := by
    intro y
    by_cases hy : restrict (Nat.le_succ m) y = x
    · have hnot : ¬ Alive T y := fun h => hn ⟨y, h, hy⟩
      unfold Alive at hnot
      push_neg at hnot
      obtain ⟨N, hN, hbad⟩ := hnot
      refine ⟨N, hN, fun _ => ?_⟩
      rintro ⟨z, hz, hzy⟩
      exact hbad z hz hzy
    · exact ⟨m+1, le_rfl, fun h => False.elim (hy h)⟩
  choose N geN bad using fail
  let bound := Finset.univ.sup N
  have leBound (y : Word A (m+1)) : N y ≤ bound :=
    Finset.le_sup (f := N) (Finset.mem_univ y)
  have leChild : m+1 ≤ bound := by
    let y : Word A (m+1) := fun _ => Classical.choice (inferInstance : Nonempty A)
    exact (geN y).trans (leBound y)
  obtain ⟨z, hz, hzx⟩ := hx bound ((Nat.le_succ m).trans leChild)
  let y := restrict leChild z
  have hy : restrict (Nat.le_succ m) y = x := by
    rw [restrict_twice]
    exact hzx
  apply bad y hy
  refine ⟨restrict (leBound y) z, closed (leBound y) z hz, ?_⟩
  rw [restrict_twice]

noncomputable def extendChain [Fintype A] [Nonempty A]
    (T : Tree A) (closed : Closed T)
    (root : {x : Word A 0 // Alive T x}) :
    (n : Nat) → {x : Word A n // Alive T x}
  | 0 => root
  | n+1 =>
      let h := alive_child T closed
        (extendChain T closed root n).val (extendChain T closed root n).property
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem extendChain_step [Fintype A] [Nonempty A] (T : Tree A) (closed : Closed T)
    (root : {x : Word A 0 // Alive T x}) (n : Nat) :
    restrict (Nat.le_succ n) (extendChain T closed root (n+1)).val =
      (extendChain T closed root n).val := by
  change restrict (Nat.le_succ n) (Classical.choose (alive_child T closed
    (extendChain T closed root n).val (extendChain T closed root n).property)) = _
  exact (Classical.choose_spec (alive_child T closed
    (extendChain T closed root n).val (extendChain T closed root n).property)).2

theorem extendChain_coherent [Fintype A] [Nonempty A] (T : Tree A) (closed : Closed T)
    (root : {x : Word A 0 // Alive T x}) {m n : Nat} (h : m ≤ n) :
    restrict h (extendChain T closed root n).val = (extendChain T closed root m).val := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst m
    exact restrict_id _
  | succ n ih =>
    by_cases he : m = n+1
    · subst m
      exact restrict_id _
    · have hm : m ≤ n := by omega
      calc
        _ = restrict hm (restrict (Nat.le_succ n) (extendChain T closed root (n+1)).val) := by rfl
        _ = restrict hm (extendChain T closed root n).val := by rw [extendChain_step T closed root n]
        _ = _ := ih hm

/-- König's lemma on the declared finite-alphabet prefix tree. -/
theorem path_of_every_level [Fintype A] [Nonempty A] (T : Tree A) (closed : Closed T)
    (levels : ∀ n, ∃ x, x ∈ T n) : ∃ x, IsPath T x := by
  classical
  let w0 : Word A 0 := fun i => Fin.elim0 i
  have ha : Alive T w0 := by
    intro n h
    obtain ⟨y, hy⟩ := levels n
    refine ⟨y, hy, ?_⟩
    funext i
    exact Fin.elim0 i
  let root : {x : Word A 0 // Alive T x} := ⟨w0, ha⟩
  let ch := extendChain T closed root
  let x : Nat → A := fun n => (ch (n+1)).val ⟨n, Nat.lt_succ_self n⟩
  refine ⟨x, ?_⟩
  intro n
  have he : (fun i : Fin n => x i.val) = (ch n).val := by
    funext i
    have hi : i.val+1 ≤ n := by omega
    have hz := congrFun (extendChain_coherent T closed root hi)
      (⟨i.val, Nat.lt_succ_self i.val⟩ : Fin (i.val+1))
    exact hz.symm
  rw [he]
  obtain ⟨z, hz, hzw⟩ := (ch n).property n le_rfl
  rw [restrict_id] at hzw
  rwa [← hzw]

structure Prefix (A : Type u) where
  len : Nat
  word : Word A len

def Prefix.Hits {n : Nat} (p : Prefix A) (w : Word A n) : Prop :=
  ∃ h : p.len ≤ n, restrict h w = p.word

def Prefix.Cylinder (p : Prefix A) (x : Nat → A) : Prop :=
  (fun i : Fin p.len => x i.val) = p.word

def CoveredAt (T : Tree A) (cs : List (Prefix A)) (n : Nat) : Prop :=
  ∀ w ∈ T n, ∃ p ∈ cs, p.Hits w

/-- Soundness of a finite-level certificate, including dead nodes. -/
theorem level_cover_sound (T : Tree A) (cs : List (Prefix A)) (n : Nat)
    (h : CoveredAt T cs n) :
    ∀ x, IsPath T x → ∃ p ∈ cs, p.Cylinder x := by
  intro x hx
  obtain ⟨p, hp, _, he⟩ := h (fun i => x i.val) (hx n)
  exact ⟨p, hp, he⟩

/-- A finite family of source-prefix certificates covers every path iff some finite level is covered. -/
theorem finite_cover_iff [Fintype A] [Nonempty A] (T : Tree A) (closed : Closed T)
    (cs : List (Prefix A)) :
    (∀ x, IsPath T x → ∃ p ∈ cs, p.Cylinder x) ↔
      ∃ n, CoveredAt T cs n := by
  classical
  constructor
  · intro h
    by_contra hn
    let T' : Tree A := fun n => {w | w ∈ T n ∧ ¬ (∃ p ∈ cs, p.Hits w)}
    have hc : Closed T' := by
      intro m n hmn w hw
      refine ⟨closed hmn w hw.1, ?_⟩
      rintro ⟨p, hp, hpm, he⟩
      apply hw.2
      refine ⟨p, hp, hpm.trans hmn, ?_⟩
      rw [← restrict_twice hpm hmn w]
      exact he
    have levels : ∀ n, ∃ x, x ∈ T' n := by
      intro n
      have hbad : ¬ CoveredAt T cs n := fun he => hn ⟨n, he⟩
      unfold CoveredAt at hbad
      push_neg at hbad
      obtain ⟨w, hw, hh⟩ := hbad
      refine ⟨w, hw, ?_⟩
      rintro ⟨p, hp, he⟩
      exact hh p hp he
    obtain ⟨x, hx⟩ := path_of_every_level T' hc levels
    have hpath : IsPath T x := fun n => (hx n).1
    obtain ⟨p, hp, hpx⟩ := h x hpath
    apply (hx p.len).2
    exact ⟨p, hp, le_rfl, hpx⟩
  · rintro ⟨n, h⟩
    exact level_cover_sound T cs n h

/-- One target prefix is qualified uniformly over its entire actual source preimage. -/
theorem qualified_guard_of_cover {B : Type v} (T : Tree A) (f : (Nat → A) → (Nat → B))
    (guard : Prefix B) (valid : (Nat → A) → Prop) (cs : List (Prefix A)) (n : Nat)
    (cover : CoveredAt T cs n)
    (cert : ∀ p ∈ cs, ∀ x, IsPath T x → p.Cylinder x →
      valid x ∨ ¬ guard.Cylinder (f x)) :
    ∀ x, IsPath T x → guard.Cylinder (f x) → valid x := by
  intro x hx hg
  obtain ⟨p, hp, hpx⟩ := level_cover_sound T cs n cover x hx
  exact (cert p hp x hx hpx).resolve_right (fun hn => hn hg)

/-- Composition of actual target coverage with independently certified individual guards. -/
theorem finite_descent_of_covers {B : Type v} {K : Type w}
    (T : Tree A) (f : (Nat → A) → (Nat → B))
    (ks : List K) (guards : K → Prefix B) (valid : K → (Nat → A) → Prop)
    (cs : K → List (Prefix A)) (levels : K → Nat)
    (cover : ∀ k ∈ ks, CoveredAt T (cs k) (levels k))
    (cert : ∀ k ∈ ks, ∀ p ∈ cs k, ∀ x, IsPath T x → p.Cylinder x →
      valid k x ∨ ¬ (guards k).Cylinder (f x))
    (cOverall : List (Prefix A)) (n : Nat)
    (hOverall : CoveredAt T cOverall n)
    (hRoute : ∀ p ∈ cOverall, ∀ x, IsPath T x → p.Cylinder x →
      ∃ k ∈ ks, (guards k).Cylinder (f x)) :
    ∀ y, (∃ x, IsPath T x ∧ f x = y) →
      ∃ k ∈ ks, (guards k).Cylinder y ∧ ∀ x, IsPath T x → f x = y → valid k x := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨p, hp, hpx⟩ := level_cover_sound T cOverall n hOverall x hx
  obtain ⟨k, hks, hk⟩ := hRoute p hp x hx hpx
  have hky : (guards k).Cylinder y := hxy ▸ hk
  refine ⟨k, hks, hky, ?_⟩
  intro x' hx' hxy'
  exact qualified_guard_of_cover T f (guards k) (valid k) (cs k) (levels k)
    (cover k hks) (cert k hks) x' hx' (hxy' ▸ hky)

end PrincipalCover
namespace PrincipalCover

universe u
variable {A : Type u}

/-- A countable supplied certificate stream covers all paths iff a bounded portion
    of it certifies a finite level. This is the finite stopping criterion. -/
theorem enumerated_cover_iff [Fintype A] [Nonempty A] (T : Tree A) (closed : Closed T)
    (cs : Nat → Option (Prefix A)) :
    (∀ x, IsPath T x → ∃ k p, cs k = some p ∧ p.Cylinder x) ↔
    ∃ n K, ∀ w ∈ T n, ∃ k ≤ K, ∃ p, cs k = some p ∧ p.Hits w := by
  classical
  constructor
  · intro h
    have hlevel : ∃ n, ∀ w ∈ T n, ∃ k p, cs k = some p ∧ p.Hits w := by
      by_contra hn
      let T' : Tree A := fun n => {w | w ∈ T n ∧ ¬ (∃ k p, cs k = some p ∧ p.Hits w)}
      have hc : Closed T' := by
        intro m n hmn w hw
        refine ⟨closed hmn w hw.1, ?_⟩
        rintro ⟨k, p, hp, hpm, he⟩
        apply hw.2
        refine ⟨k, p, hp, hpm.trans hmn, ?_⟩
        rw [← restrict_twice hpm hmn w]
        exact he
      have levels : ∀ n, ∃ w, w ∈ T' n := by
        intro n
        have hbad : ¬ ∀ w ∈ T n, ∃ k p, cs k = some p ∧ p.Hits w :=
          fun he => hn ⟨n, he⟩
        push_neg at hbad
        obtain ⟨w, hw, hh⟩ := hbad
        refine ⟨w, hw, ?_⟩
        rintro ⟨k, p, hp, hit⟩
        exact hh k p hp hit
      obtain ⟨x, hx⟩ := path_of_every_level T' hc levels
      obtain ⟨k, p, hp, hpx⟩ := h x (fun n => (hx n).1)
      exact (hx p.len).2 ⟨k, p, hp, le_rfl, hpx⟩
    obtain ⟨n, hn⟩ := hlevel
    have hindex : ∀ w : Word A n, ∃ k, w ∈ T n →
        ∃ p, cs k = some p ∧ p.Hits w := by
      intro w
      by_cases hw : w ∈ T n
      · obtain ⟨k, p, hk, hp⟩ := hn w hw
        exact ⟨k, fun _ => ⟨p, hk, hp⟩⟩
      · exact ⟨0, fun h => False.elim (hw h)⟩
    choose k hk using hindex
    refine ⟨n, Finset.univ.sup k, ?_⟩
    intro w hw
    exact ⟨k w, Finset.le_sup (f := k) (Finset.mem_univ w), hk w hw⟩
  · rintro ⟨n, K, h⟩ x hx
    obtain ⟨k, _, p, hp, _, he⟩ := h (fun i => x i.val) (hx n)
    exact ⟨k, p, hp, he⟩

def hitsBool [DecidableEq A] {n : Nat} (p : Prefix A) (w : Word A n) : Bool :=
  if h : p.len ≤ n then decide (restrict h w = p.word) else false

theorem hitsBool_correct [DecidableEq A] {n : Nat} (p : Prefix A) (w : Word A n) :
    hitsBool p w = true ↔ p.Hits w := by
  unfold hitsBool Prefix.Hits
  by_cases h : p.len ≤ n
  · rw [dif_pos h, decide_eq_true_eq]
    constructor
    · exact fun he => ⟨h, he⟩
    · rintro ⟨_, he⟩
      exact he
  · rw [dif_neg h]
    constructor
    · simp
    · rintro ⟨hh, _⟩
      exact False.elim (h hh)

/-- A literal finite checker over a supplied complete finite word catalogue. -/
def levelBool [DecidableEq A] {n : Nat}
    (words : List (Word A n)) (nodeOK : Word A n → Bool) (cs : List (Prefix A)) : Bool :=
  words.all (fun w => !nodeOK w || cs.any (fun p => hitsBool p w))

theorem levelBool_correct [DecidableEq A] (T : Tree A) (n : Nat)
    (words : List (Word A n)) (complete : ∀ w, w ∈ words)
    (nodeOK : Word A n → Bool) (hn : ∀ w, nodeOK w = true ↔ w ∈ T n)
    (cs : List (Prefix A)) :
    levelBool words nodeOK cs = true ↔ CoveredAt T cs n := by
  simp only [levelBool, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, hitsBool_correct]
  constructor
  · intro h w hw
    exact (h w (complete w)).resolve_left (by rw [(hn w).mpr hw]; decide)
  · intro h w _
    by_cases hb : nodeOK w = true
    · exact Or.inr (h w ((hn w).mp hb))
    · exact Or.inl (by rw [Bool.eq_false_of_not_eq_true hb]; rfl)

end PrincipalCover
