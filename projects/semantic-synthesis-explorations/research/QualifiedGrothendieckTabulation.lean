import Mathlib
set_option autoImplicit false

namespace QualifiedTabulation

universe u

variable {X Y M Z : Type u}

/-- A fibre of an independently qualified subject map. -/
abbrev Fib {A B : Type u} (f : A → B) (x : B) := {a : A // f a = x}

/-- The terminal family. -/
abbrev One (Y : Type u) : Y → Type u := fun _ => PUnit

/-- Open image retains the actual transport tag, not just inhabited truth. -/
abbrev Image (l : M → X) (r : M → Y) (F : Y → Type u) (x : X) :=
  Sigma (fun m : Fib l x => F (r m.val))

/-- A family map acts on the evidence, keeping its actual tag. -/
def imageMap (l : M → X) (r : M → Y) {F G : Y → Type u}
    (f : ∀ y, F y → G y) {x : X} (a : Image l r F x) :
    Image l r G x :=
  ⟨a.1, f _ a.2⟩

/-- A terminal-preserving family functor and a natural, witness-valued
comparison into the qualified span. The semantic/authentication of the
original endpoints and records is an external qualification, not proved here. -/
structure Lift (l : M → X) (r : M → Y) (p : Z → X) where
  K : (Y → Type u) → Z → Type u
  map : ∀ {F G : Y → Type u}, (∀ y, F y → G y) → ∀ z, K F z → K G z
  map_id : ∀ (F : Y → Type u) (z : Z) (a : K F z),
    map (F := F) (G := F) (fun _ v => v) z a = a
  map_comp : ∀ (F G H : Y → Type u) (f : ∀ y, F y → G y)
    (g : ∀ y, G y → H y) (z : Z) (a : K F z),
    map (fun y v => g y (f y v)) z a = map g z (map f z a)
  one : ∀ z, K (One Y) z
  one_unique : ∀ z (a : K (One Y) z), a = one z
  alpha : ∀ (F : Y → Type u) z, K F z → Image l r F (p z)
  natural : ∀ (F G : Y → Type u) (f : ∀ y, F y → G y)
    (z : Z) (a : K F z),
    alpha G z (map f z a) = imageMap l r f (alpha F z a)

/-- Equality of tagged pairs with the same tag gives equality of values. -/
theorem sameTagInj {A : Type u} {F : A → Type u} {a : A} {v w : F a}
    (h : (⟨a, v⟩ : Sigma F) = ⟨a, w⟩) : v = w := by
  exact eq_of_heq (Sigma.mk.inj h).2

/-- Repacks a value along equality of its genuine tag. -/
theorem repack {A : Type u} {F : A → Type u}
    (w : Sigma F) (m : A) (h : w.1 = m) :
    w = ⟨m, cast (congrArg F h) w.2⟩ := by
  rcases w with ⟨a, v⟩
  cases h
  rfl

variable {l : M → X} {r : M → Y} {p : Z → X}

/-- The terminal witness forces the uniform intermediate tag. -/
def tag (T : Lift l r p) (z : Z) : Fib l (p z) :=
  (T.alpha (One Y) z (T.one z)).1

theorem tag_uniform (T : Lift l r p) (F : Y → Type u)
    (z : Z) (a : T.K F z) :
    (T.alpha F z a).1 = tag T z := by
  let f : ∀ y, F y → One Y y := fun _ _ => PUnit.unit
  have h := T.natural F (One Y) f z a
  have ht := T.one_unique z (T.map f z a)
  rw [ht] at h
  exact (congrArg (fun w : Image l r (One Y) (p z) => w.1) h).symm

/-- The transported evidence at that same actual intermediate tag. -/
def beta (T : Lift l r p) (F : Y → Type u) (z : Z) (a : T.K F z) :
    F (r (tag T z).val) :=
  cast (congrArg (fun m : Fib l (p z) => F (r m.val))
    (tag_uniform T F z a)) (T.alpha F z a).2

theorem alpha_factor (T : Lift l r p) (F : Y → Type u)
    (z : Z) (a : T.K F z) :
    T.alpha F z a = ⟨tag T z, beta T F z a⟩ := by
  exact repack (T.alpha F z a) (tag T z) (tag_uniform T F z a)

theorem beta_natural (T : Lift l r p) (F G : Y → Type u)
    (f : ∀ y, F y → G y) (z : Z) (a : T.K F z) :
    beta T G z (T.map f z a) = f _ (beta T F z a) := by
  have h := T.natural F G f z a
  rw [alpha_factor T G z (T.map f z a), alpha_factor T F z a] at h
  exact sameTagInj (A := Fib l (p z)) (F := fun m => G (r m.val))
    (a := tag T z) h

/-- Universal scope and value factorization: a single tag map is forced
by the comparison, for every input family; the value at each occurrence
is uniquely determined. Together with beta_natural this is a natural
factorization, not a per-demand selection of the tag. -/
theorem universal_factorization (T : Lift l r p) :
    ∃! s : (∀ z, Fib l (p z)),
      ∀ (F : Y → Type u) (z : Z) (a : T.K F z),
        ∃! v : F (r (s z).val), T.alpha F z a = ⟨s z, v⟩ := by
  refine ⟨tag T, ?_, ?_⟩
  · intro F z a
    refine ⟨beta T F z a, alpha_factor T F z a, ?_⟩
    intro v hv
    exact sameTagInj (A := Fib l (p z)) (F := fun m => F (r m.val))
      (a := tag T z) (hv.symm.trans (alpha_factor T F z a))
  · intro s hs
    funext z
    obtain ⟨v, hv, _⟩ := hs (One Y) z (T.one z)
    exact (congrArg (fun w : Image l r (One Y) (p z) => w.1) hv).symm


/-- Reindexing along a genuine target endpoint is a special Lift. -/
def reindexLift (k : Z → Y)
    (a : ∀ (F : Y → Type u) (z : Z), F (k z) → Image l r F (p z))
    (hn : ∀ (F G : Y → Type u) (f : ∀ y, F y → G y)
      (z : Z) (v : F (k z)),
      a G z (f (k z) v) = imageMap l r f (a F z v)) :
    Lift l r p where
  K := fun F z => F (k z)
  map := fun f z v => f (k z) v
  map_id := by intros; rfl
  map_comp := by intros; rfl
  one := fun _ => PUnit.unit
  one_unique := by intro z v; exact Subsingleton.elim _ _
  alpha := a
  natural := hn

/-- Mathematical singleton probe at a target scope. These probes are used
only for the full-family representation result, not granted to the actor. -/
abbrev pointProbe (y₀ : Y) : Y → Type u :=
  fun y => {_v : PUnit.{u+1} // y₀ = y}

/-- Full-family natural maps from reindexing recover the target as well
as the source endpoint and transport the original evidence value. -/
theorem reindexed_map_representation (k : Z → Y)
    (a : ∀ (F : Y → Type u) (z : Z), F (k z) → Image l r F (p z))
    (hn : ∀ (F G : Y → Type u) (f : ∀ y, F y → G y)
      (z : Z) (v : F (k z)),
      a G z (f (k z) v) = imageMap l r f (a F z v)) :
    ∃! s : (∀ z, Fib l (p z)),
      ∃ he : (∀ z, k z = r (s z).val),
        ∀ (F : Y → Type u) (z : Z) (v : F (k z)),
          a F z v = ⟨s z, cast (congrArg F (he z)) v⟩ := by
  let T := reindexLift k a hn
  have he : ∀ z, k z = r (tag T z).val := by
    intro z
    exact (beta T (pointProbe (k z)) z ⟨PUnit.unit,rfl⟩).property
  refine ⟨tag T, ⟨he, ?_⟩, ?_⟩
  · intro F z v
    let f : ∀ y, pointProbe (k z) y → F y :=
      fun _ w => cast (congrArg F w.property) v
    have h := beta_natural T (pointProbe (k z)) F f z ⟨PUnit.unit,rfl⟩
    have hb : beta T F z v = cast (congrArg F (he z)) v := h
    change T.alpha F z v = ⟨tag T z, cast (congrArg F (he z)) v⟩
    rw [alpha_factor T F z v, hb]
  · intro s hs
    obtain ⟨_, hh⟩ := hs
    funext z
    have hc := hh (One Y) z PUnit.unit
    exact (congrArg (fun w : Image l r (One Y) (p z) => w.1) hc).symm

/-- Map of dependent sums induced by a base and its family maps. -/
def sigmaMap {A B : Type u} {P : A → Type u} {Q : B → Type u}
    (f : A → B) (g : ∀ a, P a → Q (f a)) (w : Sigma P) : Sigma Q :=
  ⟨f w.1, g w.1 w.2⟩

theorem sigmaMap_fibres_bijective {A B : Type u}
    {P : A → Type u} {Q : B → Type u}
    (f : A → B) (g : ∀ a, P a → Q (f a))
    (hf : Function.Bijective f) (hg : Function.Bijective (sigmaMap f g))
    (a : A) : Function.Bijective (g a) := by
  constructor
  · intro v w h
    apply sameTagInj (F := P) (a := a)
    apply hg.1
    change (⟨f a, g a v⟩ : Sigma Q) = ⟨f a, g a w⟩
    rw [h]
  · intro q
    obtain ⟨⟨a', v⟩, hv⟩ := hg.2 (⟨f a, q⟩ : Sigma Q)
    have ha : a' = a := hf.1 (congrArg (fun w : Sigma Q => w.1) hv)
    subst a'
    exact ⟨v, sameTagInj hv⟩

/-- The tag map restricted to each actual retained source fibre. -/
def tagAt (T : Lift l r p) (x : X) (z : Fib p x) : Fib l x :=
  ⟨(tag T z.val).val, (tag T z.val).property.trans z.property⟩

/-- Reindex an actual source fibre along its stated source equality. -/
def rebaseImage (l : M → X) (r : M → Y) (F : Y → Type u)
    {x x' : X} (h : x = x') (a : Image l r F x) : Image l r F x' :=
  ⟨⟨a.1.val, a.1.property.trans h⟩, a.2⟩

/-- Delayed projection is defined directly from alpha, before using factorization. -/
def delayed (T : Lift l r p) (F : Y → Type u) (x : X)
    (w : Sigma (fun z : Fib p x => T.K F z.val)) : Image l r F x :=
  rebaseImage l r F w.1.property (T.alpha F w.1.val w.2)

theorem delayed_as_sigmaMap (T : Lift l r p) (F : Y → Type u) (x : X) :
    delayed T F x =
      sigmaMap (tagAt T x) (fun z a => beta T F z.val a) := by
  funext w
  rcases w with ⟨z, a⟩
  exact congrArg (rebaseImage l r F z.property) (alpha_factor T F z.val a)

/-- Exact delayed projection at terminal already forces bijective actual tags. -/
theorem exact_tags (T : Lift l r p)
    (h : ∀ x, Function.Bijective (delayed T (One Y) x))
    (x : X) : Function.Bijective (tagAt T x) := by
  constructor
  · intro z w hz
    have H : delayed T (One Y) x ⟨z, T.one z.val⟩ =
        delayed T (One Y) x ⟨w, T.one w.val⟩ := by
      rw [delayed_as_sigmaMap]
      apply Sigma.ext
      · exact hz
      · exact heq_of_eq (Subsingleton.elim _ _)
    exact congrArg (fun v : Sigma (fun z : Fib p x => T.K (One Y) z.val) => v.1)
      ((h x).1 H)
  · intro m
    obtain ⟨w, hw⟩ := (h x).2 (⟨m, PUnit.unit⟩ : Image l r (One Y) x)
    rw [delayed_as_sigmaMap] at hw
    exact ⟨w.1, congrArg (fun v : Image l r (One Y) x => v.1) hw⟩

/-- Exact delayed projection on every family determines both genuine tags
and every transported value fibre, not just existence of a witness. -/
theorem exact_delayed_factorization (T : Lift l r p)
    (h : ∀ (F : Y → Type u) (x : X), Function.Bijective (delayed T F x)) :
    (∀ x, Function.Bijective (tagAt T x)) ∧
      (∀ (F : Y → Type u) (z : Z), Function.Bijective (beta T F z)) := by
  have ht := exact_tags T (h (One Y))
  refine ⟨ht, ?_⟩
  intro F z
  have hg := h F (p z)
  rw [delayed_as_sigmaMap] at hg
  exact sigmaMap_fibres_bijective
    (P := fun z' : Fib p (p z) => T.K F z'.val)
    (Q := fun m : Fib l (p z) => F (r m.val))
    (tagAt T (p z)) (fun z' a => beta T F z'.val a)
    (ht (p z)) hg (⟨z, rfl⟩ : Fib p (p z))

/-- Exact delayed projection gives the global tag bijection over the source. -/
theorem exact_global_tag (T : Lift l r p)
    (h : ∀ x, Function.Bijective (delayed T (One Y) x)) :
    Function.Bijective (fun z => (tag T z).val) := by
  constructor
  · intro z w he
    have hp : p z = p w :=
      (tag T z).property.symm.trans ((congrArg l he).trans (tag T w).property)
    let a : Fib p (p z) := ⟨z, rfl⟩
    let b : Fib p (p z) := ⟨w, hp.symm⟩
    have hab : tagAt T (p z) a = tagAt T (p z) b := Subtype.ext he
    exact congrArg Subtype.val ((exact_tags T h (p z)).1 hab)
  · intro m
    obtain ⟨z, hz⟩ := (exact_tags T h (l m)).2 ⟨m, rfl⟩
    exact ⟨z.val, congrArg Subtype.val hz⟩

/-- Conjunction comparison copies the same actual tag. -/
def splitImage (l : M → X) (r : M → Y)
    (F G : Y → Type u) (x : X) :
    Image l r (fun y => F y × G y) x →
      Image l r F x × Image l r G x :=
  fun a => (⟨a.1, a.2.1⟩, ⟨a.1, a.2.2⟩)

/-- Full proof-family product preservation is equivalent to a subsingleton
actual transport fibre, not merely a single extensional target value. -/
theorem witnessed_meet_exact_iff (l : M → X) (r : M → Y) (x : X) :
    (∀ (F G : Y → Type u), Function.Bijective (splitImage l r F G x))
        ↔ Subsingleton (Fib l x) := by
  constructor
  · intro h
    constructor
    intro m n
    obtain ⟨w, hw⟩ := (h (One Y) (One Y)).2
      (⟨m, PUnit.unit⟩, ⟨n, PUnit.unit⟩)
    have h1 : w.1 = m := congrArg (fun v : Image l r (One Y) x ×
      Image l r (One Y) x => v.1.1) hw
    have h2 : w.1 = n := congrArg (fun v : Image l r (One Y) x ×
      Image l r (One Y) x => v.2.1) hw
    exact h1.symm.trans h2
  · intro hs F G
    constructor
    · rintro ⟨m, a, b⟩ ⟨n, c, d⟩ h
      have hm := hs.elim m n
      subst n
      have ha : a = c := sameTagInj (A := Fib l x)
        (F := fun m' => F (r m'.val)) (a := m) (congrArg Prod.fst h)
      have hb : b = d := sameTagInj (A := Fib l x)
        (F := fun m' => G (r m'.val)) (a := m) (congrArg Prod.snd h)
      cases ha
      cases hb
      rfl
    · rintro ⟨⟨m,a⟩, ⟨n,b⟩⟩
      have hm := hs.elim m n
      subst n
      exact ⟨⟨m,(a,b)⟩, rfl⟩

/-- At a genuine transport fibre, truth only forgets receipt multiplicity. -/
def Hit (l : M → X) (r : M → Y) (P : Y → Prop) (x : X) : Prop :=
  ∃ m : Fib l x, P (r m.val)

/-- Full predicates, including singleton probes. This does not assert
that all such probes are expressible or observable by an original actor. -/
theorem truth_meet_exact_iff (l : M → X) (r : M → Y) (x : X) :
    (∀ P Q : Y → Prop,
      Hit l r (fun y => P y ∧ Q y) x ↔
        Hit l r P x ∧ Hit l r Q x) ↔
      (∀ m n : Fib l x, r m.val = r n.val) := by
  constructor
  · intro h m n
    obtain ⟨w, h1, h2⟩ :=
      (h (fun y => y = r m.val) (fun y => y = r n.val)).2
      ⟨⟨m,rfl⟩,⟨n,rfl⟩⟩
    exact h1.symm.trans h2
  · intro h P Q
    constructor
    · rintro ⟨m,hp,hq⟩
      exact ⟨⟨m,hp⟩,⟨m,hq⟩⟩
    · rintro ⟨⟨m,hp⟩,⟨n,hq⟩⟩
      refine ⟨m,hp,?_⟩
      rw [h m n]
      exact hq


/-- The genuine source/target slot extension square induces a map of the
fibres at the retained key. No new value is invented by the comparison. -/
def slotMap {A B : Type u} (pa : A → X) (pb : B → Y)
    (j : A → B) (k : X → Y)
    (comm : ∀ a, pb (j a) = k (pa a)) (x : X) :
    Fib pa x → Fib pb (k x) :=
  fun a => ⟨j a.val, (comm a.val).trans (congrArg k a.property)⟩

/-- The two Beck--Chevalley comparisons on full proof families, using a
map f of actual extension fibres. They have opposite polarities. -/
def sumBC {A B : Type u} (f : A → B) (F : B → Type u) :
    (Sigma (fun a : A => F (f a))) → Sigma F :=
  fun w => ⟨f w.1, w.2⟩

def piBC {A B : Type u} (f : A → B) (F : B → Type u) :
    (∀ b : B, F b) → (∀ a : A, F (f a)) :=
  fun g a => g (f a)

/-- A genuine pullback of slot fibres is necessary and sufficient for
all-family witness-level existential base change. -/
theorem sumBC_exact_iff {A B : Type u} (f : A → B) :
    (∀ F : B → Type u, Function.Bijective (sumBC f F)) ↔
      Function.Bijective f := by
  constructor
  · intro h
    constructor
    · intro a a' ha
      have hv : sumBC f (One B) ⟨a,PUnit.unit⟩ =
          sumBC f (One B) ⟨a',PUnit.unit⟩ := by
        change (⟨f a,PUnit.unit⟩ : Sigma (One B)) = ⟨f a',PUnit.unit⟩
        rw [ha]
      exact congrArg (fun w : Sigma (fun a : A => One B (f a)) => w.1)
        ((h (One B)).1 hv)
    · intro b
      obtain ⟨w,hw⟩ := (h (One B)).2 (⟨b,PUnit.unit⟩ : Sigma (One B))
      exact ⟨w.1, congrArg (fun w : Sigma (One B) => w.1) hw⟩
  · intro hf F
    constructor
    · rintro ⟨a,v⟩ ⟨a',w⟩ hh
      have ha : a = a' := hf.1 (congrArg (fun t : Sigma F => t.1) hh)
      subst a'
      have he : v = w := sameTagInj (A := B) (F := F) (a := f a) hh
      cases he
      rfl
    · rintro ⟨b,v⟩
      obtain ⟨a,ha⟩ := hf.2 b
      subst b
      exact ⟨⟨a,v⟩,rfl⟩

/-- Helper for transporting a dependent section along the equality of
two genuine base arguments (proof irrelevance handles the equality proof). -/
theorem section_cast {A B : Type u} (f : A → B) (F : B → Type u)
    (g : ∀ a : A, F (f a)) {a a' : A}
    (ha : a = a') (hf : f a = f a') :
    cast (congrArg F hf) (g a) = g a' := by
  subst a'
  rfl

/-- Witness-relevant universal base change is also exact for every
family precisely when the actual extension-fibre map is bijective. -/
theorem piBC_exact_iff {A B : Type u} (f : A → B) :
    (∀ F : B → Type u, Function.Bijective (piBC f F)) ↔
      Function.Bijective f := by
  classical
  constructor
  · intro h
    let F : B → Type u := fun _ => ULift Bool
    constructor
    · intro a a' ha
      by_contra hn
      let g : ∀ x : A, F (f x) := fun x => ⟨decide (x = a)⟩
      obtain ⟨t,ht⟩ := (h F).2 g
      have h0 : g a = t (f a) := (congrFun ht a).symm
      have h1 : t (f a) = t (f a') := congrArg t ha
      have h2 : t (f a') = g a' := congrFun ht a'
      have he := congrArg ULift.down (h0.trans (h1.trans h2))
      simp [g, Ne.symm hn] at he
    · intro b
      by_contra hn
      let g : ∀ y : B, F y := fun _ => ⟨false⟩
      let t : ∀ y : B, F y := fun y => ⟨decide (y = b)⟩
      have hsame : piBC f F g = piBC f F t := by
        funext a
        have hne : f a ≠ b := fun he => hn ⟨a,he⟩
        simp [piBC, g, t, hne]
      have he := (h F).1 hsame
      have hc := congrArg ULift.down (congrFun he b)
      simp [g, t] at hc
  · intro hf F
    constructor
    · intro g t ht
      funext b
      obtain ⟨a,ha⟩ := hf.2 b
      subst b
      exact congrFun ht a
    · intro g
      let s : B → A := fun b => Classical.choose (hf.2 b)
      have hs : ∀ b, f (s b) = b := fun b => Classical.choose_spec (hf.2 b)
      let t : ∀ b : B, F b := fun b =>
        cast (congrArg F (hs b)) (g (s b))
      refine ⟨t, ?_⟩
      funext a
      change cast (congrArg F (hs (f a))) (g (s (f a))) = g a
      exact section_cast f F g (hf.1 (hs (f a))) (hs (f a))

/-- Truth reflection on all mathematical probes requires only surjective
extension fibres; duplicate receipt witnesses need not be equal. -/
theorem truth_BC_exact_iff {A B : Type u} (f : A → B) :
    ((∀ P : B → Prop, (∃ a : A, P (f a)) ↔ (∃ b : B, P b)) ∧
     (∀ P : B → Prop, (∀ a : A, P (f a)) ↔ (∀ b : B, P b))) ↔
      Function.Surjective f := by
  constructor
  · intro h b
    obtain ⟨a,ha⟩ := (h.1 (fun y => y = b)).2 ⟨b,rfl⟩
    exact ⟨a,ha⟩
  · intro hf
    constructor
    · intro P
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨f a,ha⟩
      · rintro ⟨b,hb⟩
        obtain ⟨a,ha⟩ := hf b
        refine ⟨a,?_⟩
        rwa [ha]
    · intro P
      constructor
      · intro h b
        obtain ⟨a,ha⟩ := hf b
        rw [← ha]
        exact h a
      · intro h a
        exact h (f a)

/-- This theorem is about actual slot fibres of a given commutative
expansion square, not a freely postulated ability to issue every target
code. Full-family isomorphisms and truth reflection are different gates. -/
theorem native_slot_BC {A B : Type u} (pa : A → X) (pb : B → Y)
    (j : A → B) (k : X → Y) (comm : ∀ a, pb (j a) = k (pa a)) (x : X) :
    (((∀ F : Fib pb (k x) → Type u,
      Function.Bijective (sumBC (slotMap pa pb j k comm x) F)) ↔
      Function.Bijective (slotMap pa pb j k comm x)) ∧
     ((∀ F : Fib pb (k x) → Type u,
      Function.Bijective (piBC (slotMap pa pb j k comm x) F)) ↔
      Function.Bijective (slotMap pa pb j k comm x)) ∧
     (((∀ P : Fib pb (k x) → Prop,
          (∃ a : Fib pa x, P (slotMap pa pb j k comm x a)) ↔
            (∃ b : Fib pb (k x), P b)) ∧
       (∀ P : Fib pb (k x) → Prop,
          (∀ a : Fib pa x, P (slotMap pa pb j k comm x a)) ↔
            (∀ b : Fib pb (k x), P b))) ↔
              Function.Surjective (slotMap pa pb j k comm x))) := by
  exact ⟨sumBC_exact_iff _, piBC_exact_iff _, truth_BC_exact_iff _⟩

end QualifiedTabulation
