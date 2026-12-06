import Mathlib

namespace Palimpsest.P13

universe u v x y z

-- Actual typed constructors; arguments may have genuinely dependent labels.
structure Signature (I : Type u) where
  Shape : I → Type v
  Arg : {i : I} → Shape i → Type v
  input : {i : I} → (s : Shape i) → Arg s → I

variable {I : Type u}

inductive Term (S : Signature.{u,v} I) (X : I → Type x) : I → Type (max u v x)
| var {i : I} (a : X i) : Term S X i
| node {i : I} (s : S.Shape i)
    (k : (a : S.Arg s) → Term S X (S.input s a)) : Term S X i

namespace Term

variable {S T U : Signature.{u,v} I}
variable {X : I → Type x} {Y : I → Type y} {Z : I → Type z}

def bind (f : (i : I) → X i → Term S Y i) : {i : I} → Term S X i → Term S Y i
| _, .var a => f _ a
| _, .node s k => .node s (fun a => bind f (k a))

theorem bind_var (f : (i : I) → X i → Term S Y i) {i : I} (a : X i) :
    bind f (.var a) = f i a := by rfl

theorem bind_node (f : (i : I) → X i → Term S Y i) {i : I}
    (s : S.Shape i) (k : (a : S.Arg s) → Term S X (S.input s a)) :
    bind f (.node s k) = .node s (fun a => bind f (k a)) := by rfl

theorem bind_identity {i : I} (t : Term S X i) :
    bind (fun _ => Term.var) t = t := by
  induction t with
  | var a => rfl
  | node s k ih =>
    rw [bind_node]
    congr
    exact funext ih

theorem bind_congr (f g : (i : I) → X i → Term S Y i)
    (h : ∀ i a, f i a = g i a) {i : I} (t : Term S X i) :
    bind f t = bind g t := by
  have hfg : f = g := funext (fun i => funext (h i))
  rw [hfg]

theorem bind_associative
    (f : (i : I) → X i → Term S Y i)
    (g : (i : I) → Y i → Term S Z i) {i : I} (t : Term S X i) :
    bind g (bind f t) = bind (fun i a => bind g (f i a)) t := by
  induction t with
  | var a => rfl
  | node s k ih =>
    rw [bind_node,bind_node,bind_node]
    congr
    exact funext ih

def map (f : (i : I) → X i → Y i) {i : I} (t : Term S X i) : Term S Y i :=
  bind (fun i a => .var (f i a)) t

theorem map_identity {i : I} (t : Term S X i) :
    map (fun _ a => a) t = t := by
  exact bind_identity t

theorem map_comp (f : (i : I) → X i → Y i) (g : (i : I) → Y i → Z i)
    {i : I} (t : Term S X i) :
    map g (map f t) = map (fun i a => g i (f i a)) t := by
  exact bind_associative _ _ t

end Term

namespace Signature

variable {S T U : Signature.{u,v} I}

-- Generic argument records keep both identity of the occurrence and its sort.
abbrev Vars {i : I} (s : S.Shape i) (j : I) :=
  {a : S.Arg s // S.input s a = j}

def gen {i : I} (s : S.Shape i) : Term S (Vars s) i :=
  .node s (fun a => .var ⟨a,rfl⟩)

def plug {i : I} (s : S.Shape i) {X : I → Type x}
    (k : (a : S.Arg s) → X (S.input s a)) (j : I) (a : Vars s j) : X j :=
  a.property ▸ k a.val

theorem plug_generic {i : I} (s : S.Shape i) (j : I) (a : Vars s j) :
    plug s (fun b => (⟨b,rfl⟩ : Vars s (S.input s b))) j a = a := by
  rcases a with ⟨a,h⟩
  cases h
  rfl

theorem plug_natural {i : I} (s : S.Shape i) {X : I → Type x} {Y : I → Type y}
    (f : (j : I) → X j → Y j) (k : (a : S.Arg s) → X (S.input s a))
    (j : I) (a : Vars s j) :
    f j (plug s k j a) = plug s (fun b => f (S.input s b) (k b)) j a := by
  rcases a with ⟨a,h⟩
  cases h
  rfl

theorem plug_congr {i : I} (s : S.Shape i) {X : I → Type x}
    (k l : (a : S.Arg s) → X (S.input s a)) (h : ∀ a, k a = l a)
    (j : I) (a : Vars s j) :
    plug s k j a = plug s l j a := by
  rw [funext h]

-- A macro is an actual typed term with exactly the generic source leaf record.
abbrev Macro (S T : Signature.{u,v} I) :=
  (i : I) → (s : S.Shape i) → Term T (Vars s) i

def expand (m : Macro S T) {X : I → Type x} : {i : I} → Term S X i → Term T X i
| _, .var a => .var a
| i, .node s k => Term.bind (plug s (fun a => expand m (k a))) (m i s)

theorem expand_var (m : Macro S T) {X : I → Type x} {i : I} (a : X i) :
    expand m (.var a) = Term.var a := by rfl

theorem expand_node (m : Macro S T) {X : I → Type x} {i : I}
    (s : S.Shape i) (k : (a : S.Arg s) → Term S X (S.input s a)) :
    expand m (.node s k) = Term.bind (plug s (fun a => expand m (k a))) (m i s) := by rfl

theorem expand_generic (m : Macro S T) {i : I} (s : S.Shape i) :
    expand m (gen s) = m i s := by
  change Term.bind (plug s (fun a => Term.var ⟨a,rfl⟩)) (m i s) = m i s
  trans Term.bind (fun _ => Term.var) (m i s)
  · apply Term.bind_congr
    intro j a
    rcases a with ⟨a,h⟩
    cases h
    rfl
  · apply Term.bind_identity

theorem expand_bind (m : Macro S T) {X : I → Type x} {Y : I → Type y}
    (f : (i : I) → X i → Term S Y i) {i : I} (t : Term S X i) :
    expand m (Term.bind f t) =
      Term.bind (fun i a => expand m (f i a)) (expand m t) := by
  induction t with
  | var a => rfl
  | node s k ih =>
    rw [Term.bind_node,expand_node,expand_node,Term.bind_associative]
    apply Term.bind_congr
    intro j a
    rcases a with ⟨a,h⟩
    cases h
    exact ih a

theorem expand_map (m : Macro S T) {X : I → Type x} {Y : I → Type y}
    (f : (i : I) → X i → Y i) {i : I} (t : Term S X i) :
    expand m (Term.map f t) = Term.map f (expand m t) := by
  exact expand_bind m (fun j a => Term.var (f j a)) t

def idMacro (S : Signature.{u,v} I) : Macro S S := fun _ s => gen s

theorem expand_identity (S : Signature.{u,v} I) {X : I → Type x}
    {i : I} (t : Term S X i) : expand (idMacro S) t = t := by
  induction t with
  | var a => rfl
  | node s k ih =>
    rw [expand_node]
    change Term.node s (fun a => expand (idMacro S) (k a)) = Term.node s k
    congr
    exact funext ih

def compose (m : Macro S T) (n : Macro T U) : Macro S U :=
  fun i s => expand n (m i s)

theorem expand_composition (m : Macro S T) (n : Macro T U)
    {X : I → Type x} {i : I} (t : Term S X i) :
    expand (compose m n) t = expand n (expand m t) := by
  induction t with
  | var a => rfl
  | node s k ih =>
    rw [expand_node,expand_node,expand_bind]
    apply Term.bind_congr
    intro j a
    rcases a with ⟨a,h⟩
    cases h
    exact ih a

theorem compose_left_identity (m : Macro S T) : compose (idMacro S) m = m := by
  funext i s
  exact expand_generic m s

theorem compose_right_identity (m : Macro S T) : compose m (idMacro T) = m := by
  funext i s
  exact expand_identity T (m i s)

theorem compose_associative {V : Signature.{u,v} I}
    (m : Macro S T) (n : Macro T U) (o : Macro U V) :
    compose (compose m n) o = compose m (compose n o) := by
  funext i s
  exact (expand_composition n o (m i s)).symm

theorem macro_eq_iff_generic (m n : Macro S T) :
    m = n ↔ ∀ i (s : S.Shape i), expand m (gen s) = expand n (gen s) := by
  constructor
  · intro h
    rw [h]
    intro i s
    rfl
  · intro h
    funext i s
    simpa only [expand_generic] using h i s

theorem inverse_on_terms_of_generic (m : Macro S T) (n : Macro T S)
    (h : ∀ i (s : S.Shape i), expand n (m i s) = gen s)
    {X : I → Type x} {i : I} (t : Term S X i) :
    expand n (expand m t) = t := by
  have hc : compose m n = idMacro S := funext (fun i => funext (h i))
  rw [← expand_composition m n, hc, expand_identity]

theorem inverse_generic_of_terms (m : Macro S T) (n : Macro T S)
    (h : ∀ (X : I → Type v) (i : I) (t : Term S X i), expand n (expand m t) = t) :
    ∀ i (s : S.Shape i), expand n (m i s) = gen s := by
  intro i s
  simpa only [expand_generic] using h (Vars s) i (gen s)

def termEquiv (m : Macro S T) (n : Macro T S)
    (h : ∀ i (s : S.Shape i), expand n (m i s) = gen s)
    (k : ∀ i (s : T.Shape i), expand m (n i s) = gen s)
    (X : I → Type x) (i : I) : Term S X i ≃ Term T X i where
  toFun := expand m
  invFun := expand n
  left_inv := inverse_on_terms_of_generic m n h
  right_inv := inverse_on_terms_of_generic n m k

-- Universal primitive generic test for natural transformations into target terms.
abbrev Layer (S : Signature.{u,v} I) (X : I → Type v) (i : I) :=
  Σ s : S.Shape i, (a : S.Arg s) → X (S.input s a)

def layerMap {X Y : I → Type v} (f : (i : I) → X i → Y i)
    {i : I} (p : Layer S X i) : Layer S Y i :=
  ⟨p.1, fun a => f _ (p.2 a)⟩

def layerGen {i : I} (s : S.Shape i) : Layer S (Vars s) i :=
  ⟨s,fun a => ⟨a,rfl⟩⟩

theorem layerGen_post {X : I → Type v} {i : I} (p : Layer S X i) :
    layerMap (plug p.1 p.2) (layerGen p.1) = p := by
  rcases p with ⟨s,k⟩
  rfl

structure NaturalRule (S T : Signature.{u,v} I) where
  apply : (X : I → Type v) → (i : I) → Layer S X i → Term T X i
  natural : ∀ (X Y : I → Type v) (f : (i : I) → X i → Y i)
      (i : I) (p : Layer S X i),
    apply Y i (layerMap f p) = Term.map f (apply X i p)

def restrictNatural (η : NaturalRule S T) : Macro S T :=
  fun i s => η.apply (Vars s) i (layerGen s)

def extendNatural (m : Macro S T) : NaturalRule S T where
  apply X i p := Term.map (plug p.1 p.2) (m i p.1)
  natural X Y f i p := by
    rcases p with ⟨s,k⟩
    rw [Term.map_comp]
    apply Term.bind_congr
    intro j a
    congr 1
    exact (plug_natural _ _ _ j a).symm

theorem extend_restrict_point (η : NaturalRule S T) (X : I → Type v)
    (i : I) (p : Layer S X i) :
    (extendNatural (restrictNatural η)).apply X i p = η.apply X i p := by
  have h := η.natural (Vars p.1) X (plug p.1 p.2) i (layerGen p.1)
  rw [layerGen_post] at h
  exact h.symm

theorem restrict_extend (m : Macro S T) :
    restrictNatural (extendNatural m) = m := by
  funext i s
  change Term.map (plug s (fun a => ⟨a,rfl⟩)) (m i s) = m i s
  have h : plug s (fun a => ⟨a,rfl⟩) = fun _ a => a :=
    funext (fun j => funext (plug_generic s j))
  rw [h,Term.map_identity]

theorem natural_ext (η θ : NaturalRule S T)
    (h : ∀ X i p, η.apply X i p = θ.apply X i p) : η = θ := by
  cases η
  cases θ
  congr
  exact funext (fun X => funext (fun i => funext (h X i)))

theorem extend_restrict (η : NaturalRule S T) :
    extendNatural (restrictNatural η) = η := by
  apply natural_ext
  exact extend_restrict_point η

def naturalMacroEquiv : NaturalRule S T ≃ Macro S T where
  toFun := restrictNatural
  invFun := extendNatural
  left_inv := extend_restrict
  right_inv := restrict_extend

-- Every substitution-preserving typed proof morphism is determined by
-- its action on the actual generic constructor record.
structure ProofMorphism (S T : Signature.{u,v} I) where
  apply : (X : I → Type v) → (i : I) → Term S X i → Term T X i
  var_law : ∀ X i (a : X i), apply X i (.var a) = .var a
  substitution : ∀ (X Y : I → Type v) (f : (i : I) → X i → Term S Y i)
      (i : I) (t : Term S X i),
    apply Y i (Term.bind f t) =
      Term.bind (fun j a => apply Y j (f j a)) (apply X i t)

def morphRestrict (m : ProofMorphism S T) : Macro S T :=
  fun i s => m.apply (Vars s) i (gen s)

def morphExtend (m : Macro S T) : ProofMorphism S T where
  apply _ _ := expand m
  var_law _ _ a := expand_var m a
  substitution _ _ f _ t := expand_bind m f t

theorem generic_substitute_node {X : I → Type x} {i : I}
    (s : S.Shape i) (k : (a : S.Arg s) → Term S X (S.input s a)) :
    Term.bind (plug s k) (gen s) = Term.node s k := by
  rfl

theorem morph_extend_restrict_point (m : ProofMorphism S T)
    {X : I → Type v} {i : I} (t : Term S X i) :
    expand (morphRestrict m) t = m.apply X i t := by
  induction t with
  | var a => exact (m.var_law X _ a).symm
  | node s k ih =>
    rw [expand_node]
    conv_rhs => rw [← generic_substitute_node s k, m.substitution]
    apply Term.bind_congr
    intro j a
    rcases a with ⟨a,h⟩
    cases h
    exact ih a

theorem morph_restrict_extend (m : Macro S T) :
    morphRestrict (morphExtend m) = m := by
  funext i s
  exact expand_generic m s

theorem proofMorphism_ext (m n : ProofMorphism S T)
    (h : ∀ X i t, m.apply X i t = n.apply X i t) : m = n := by
  cases m
  cases n
  congr
  exact funext (fun X => funext (fun i => funext (h X i)))

theorem morph_extend_restrict (m : ProofMorphism S T) :
    morphExtend (morphRestrict m) = m := by
  apply proofMorphism_ext
  exact fun _ _ t => morph_extend_restrict_point m t

def morphMacroEquiv : ProofMorphism S T ≃ Macro S T where
  toFun := morphRestrict
  invFun := morphExtend
  left_inv := morph_extend_restrict
  right_inv := morph_restrict_extend

theorem chosen_identity_grade_iff_generators {V : Signature.{u,v} I}
    (m n : Macro S T) (grade : Macro T V) :
    (∀ (X : I → Type v) (i : I) (t : Term S X i),
      expand grade (expand m t) = expand grade (expand n t)) ↔
    (∀ i (s : S.Shape i), expand grade (m i s) = expand grade (n i s)) := by
  constructor
  · intro h i s
    simpa only [expand_generic] using h (Vars s) i (gen s)
  · intro h X i t
    have hc : compose m grade = compose n grade := funext (fun i => funext (h i))
    rw [← expand_composition m grade, ← expand_composition n grade, hc]

end Signature

section AdjunctionTests

open CategoryTheory CategoryTheory.Limits

universe c d h
variable {C : Type c} [Category.{h} C]
variable {D : Type d} [Category.{h} D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

-- Generic binder tests are actual homs after pulling a represented
-- context through the left adjoint.
def genericHomIso (A : C) :
    coyoneda.obj (Opposite.op (F.obj A)) ≅ G ⋙ coyoneda.obj (Opposite.op A) :=
  NatIso.ofComponents (fun X => (adj.homEquiv A X).toIso) (by
    intro X Y f
    funext g
    exact adj.homEquiv_naturality_right g f)

theorem generic_lift_iff {A : C} {X Y : D} (f : X ⟶ Y) (b : A ⟶ G.obj Y) :
    (∃ a : A ⟶ G.obj X, a ≫ G.map f = b) ↔
    (∃ a : F.obj A ⟶ X, a ≫ f = (adj.homEquiv A Y).symm b) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨(adj.homEquiv A X).symm a,?_⟩
    apply (adj.homEquiv A Y).injective
    rw [adj.homEquiv_naturality_right,Equiv.apply_symm_apply,Equiv.apply_symm_apply,ha]
  · rintro ⟨a,ha⟩
    refine ⟨adj.homEquiv A X a,?_⟩
    rw [← adj.homEquiv_naturality_right,ha,Equiv.apply_symm_apply]

theorem generic_equality_iff {A : C} {Y : D} (a b : F.obj A ⟶ Y) :
    adj.homEquiv A Y a = adj.homEquiv A Y b ↔ a = b :=
  (adj.homEquiv A Y).injective.eq_iff

include adj in
theorem tested_finite_use_iff (A : C) :
    IsFinitelyPresentable.{h} (F.obj A) ↔
      PreservesFilteredColimits (G ⋙ coyoneda.obj (Opposite.op A)) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  constructor
  · intro h
    letI := h
    exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (genericHomIso adj A)⟩
  · intro h
    letI := h
    exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (genericHomIso adj A).symm⟩

include adj in
theorem test_projective_iff (A : C) :
    Projective (F.obj A) ↔
      ∀ (X Y : D) (f : X ⟶ Y), Epi f →
        ∀ b : A ⟶ G.obj Y, ∃ a : A ⟶ G.obj X, a ≫ G.map f = b := by
  constructor
  · intro h X Y f he b
    letI := h
    letI := he
    exact (generic_lift_iff adj f b).2 (Projective.factors _ f)
  · intro h
    constructor
    intro X Y b f he
    obtain ⟨a,ha⟩ := (generic_lift_iff adj f (adj.homEquiv A Y b)).1 (h X Y f he _)
    exact ⟨a,by simpa only [Equiv.symm_apply_apply] using ha⟩

end AdjunctionTests

section OrbitSections

-- Algebraic proof of the dependent orbit-section obstruction.
-- No executable controller or physical interpretation is involved.
structure ZAction (X : Type) where
  act : ℤ → X → X
  zero (x : X) : act 0 x = x
  add (n m : ℤ) (x : X) : act (n+m) x = act n (act m x)

namespace ZAction

variable {X Y : Type} (A : ZAction X) (B : ZAction Y)

theorem fixed_neg {d : ℤ} {x : X} (h : A.act d x = x) :
    A.act (-d) x = x := by
  calc
    A.act (-d) x = A.act (-d) (A.act d x) := congrArg (A.act (-d)) h.symm
    _ = A.act (-d+d) x := (A.add _ _ _).symm
    _ = x := by rw [neg_add_cancel,A.zero]

theorem fixed_multiple {d : ℤ} {x : X} (h : A.act d x = x) (k : ℤ) :
    A.act (d*k) x = x := by
  induction k using Int.induction_on with
  | zero => rw [mul_zero,A.zero]
  | succ n ih =>
    rw [mul_add,mul_one,A.add,h,ih]
  | pred n ih =>
    rw [mul_sub,mul_one,sub_eq_add_neg,A.add,A.fixed_neg h,ih]

theorem difference_fixed {n m : ℤ} {x : X} (h : A.act n x = A.act m x) :
    A.act (n-m) x = x := by
  calc
    A.act (n-m) x = A.act (-m) (A.act n x) := by rw [← A.add]; congr 1; ring
    _ = A.act (-m) (A.act m x) := congrArg _ h
    _ = x := by rw [← A.add,neg_add_cancel,A.zero]

theorem acts_equal_of_difference_fixed {n m : ℤ} {x : X}
    (h : A.act (n-m) x = x) : A.act n x = A.act m x := by
  calc
    A.act n x = A.act m (A.act (n-m) x) := by rw [← A.add]; congr 1; ring
    _ = A.act m x := congrArg _ h

def CongPres (k : ℤ → ℤ) : Prop := ∀ n m, (n-m) ∣ (k n-k m)

theorem congruent_powers_same {k : ℤ → ℤ} (hk : CongPres k)
    {n m : ℤ} {x : X} (h : A.act n x = A.act m x) :
    A.act (k n) x = A.act (k m) x := by
  obtain ⟨r,hr⟩ := hk n m
  apply A.acts_equal_of_difference_fixed
  rw [hr]
  exact A.fixed_multiple (A.difference_fixed h) r

abbrev Orbit := {q : X × X // ∃ n : ℤ, A.act n q.1 = q.2}

def mkOrbit (x : X) (n : ℤ) : A.Orbit :=
  ⟨(x,A.act n x),⟨n,rfl⟩⟩

def orbitMap (f : X → Y) (law : ∀ n x, f (A.act n x) = B.act n (f x)) :
    A.Orbit → B.Orbit :=
  fun p => ⟨(f p.val.1,f p.val.2),by
    obtain ⟨n,hn⟩ := p.property
    exact ⟨n,by rw [← law,hn]⟩⟩

theorem orbitMap_mk (f : X → Y) (law : ∀ n x, f (A.act n x) = B.act n (f x))
    (x : X) (n : ℤ) :
    A.orbitMap B f law (A.mkOrbit x n) = B.mkOrbit (f x) n := by
  apply Subtype.ext
  exact Prod.ext rfl (law n x)

noncomputable def eval (k : ℤ → ℤ) (p : A.Orbit) : X :=
  A.act (k (Classical.choose p.property)) p.val.1

theorem eval_with_exponent {k : ℤ → ℤ} (hk : CongPres k)
    (p : A.Orbit) (n : ℤ) (h : A.act n p.val.1 = p.val.2) :
    A.eval k p = A.act (k n) p.val.1 := by
  apply A.congruent_powers_same hk
  exact (Classical.choose_spec p.property).trans h.symm

theorem eval_mk {k : ℤ → ℤ} (hk : CongPres k) (x : X) (n : ℤ) :
    A.eval k (A.mkOrbit x n) = A.act (k n) x := by
  exact A.eval_with_exponent hk _ n rfl

theorem eval_natural {k : ℤ → ℤ} (hk : CongPres k)
    (f : X → Y) (law : ∀ n x, f (A.act n x) = B.act n (f x)) (p : A.Orbit) :
    B.eval k (A.orbitMap B f law p) = f (A.eval k p) := by
  obtain ⟨n,hn⟩ := p.property
  rw [A.eval_with_exponent hk p n hn]
  have h : B.act n (f p.val.1) = f p.val.2 := by rw [← law,hn]
  rw [B.eval_with_exponent hk _ n h]
  exact (law _ _).symm

def regular : ZAction ℤ where
  act n x := n+x
  zero := zero_add
  add := add_assoc

def moduloSetoid (d : ℤ) : Setoid ℤ where
  r n m := d ∣ n-m
  iseqv := ⟨fun n => by rw [sub_self]; exact dvd_zero d,
    fun {n m} h => by rwa [← neg_sub, dvd_neg],
    fun {n m l} h k => by
      rw [show n-l=(n-m)+(m-l) by ring]
      exact dvd_add h k⟩

def moduloAction (d : ℤ) : ZAction (Quotient (moduloSetoid d)) where
  act n := Quotient.map (fun x => n+x) (fun x y h => by
    change d ∣ (n+x)-(n+y)
    rw [show (n+x)-(n+y)=x-y by ring]
    exact h)
  zero q := by
    refine Quotient.inductionOn q ?_
    intro x
    change Quotient.mk (moduloSetoid d) (0+x) = Quotient.mk _ x
    rw [zero_add]
  add n m q := by
    refine Quotient.inductionOn q ?_
    intro x
    change Quotient.mk (moduloSetoid d) ((n+m)+x) =
      Quotient.mk _ (n+(m+x))
    rw [add_assoc]

def modProjection (d n : ℤ) : Quotient (moduloSetoid d) :=
  Quotient.mk _ n

theorem mod_eq_iff (d n m : ℤ) :
    modProjection d n = modProjection d m ↔ d ∣ n-m := by
  constructor
  · exact Quotient.exact (s := moduloSetoid d)
  · exact Quotient.sound (s := moduloSetoid d)

theorem modProjection_equivariant (d : ℤ) (n x : ℤ) :
    modProjection d (regular.act n x) =
      (moduloAction d).act n (modProjection d x) := by rfl

structure Operation where
  app : (X : Type) → (A : ZAction X) → A.Orbit → X
  natural : ∀ (X Y : Type) (A : ZAction X) (B : ZAction Y)
    (f : X → Y) (law : ∀ n x, f (A.act n x) = B.act n (f x)) (p : A.Orbit),
      app Y B (A.orbitMap B f law p) = f (app X A p)

def genericValue (op : Operation) (n : ℤ) : ℤ :=
  op.app ℤ regular (regular.mkOrbit 0 n)

theorem value_from_regular (op : Operation) (A : ZAction X) (x : X) (n : ℤ) :
    op.app X A (A.mkOrbit x n) = A.act (genericValue op n) x := by
  let f : ℤ → X := fun k => A.act k x
  have law : ∀ m y, f (regular.act m y) = A.act m (f y) := fun m y => A.add m y x
  have h := op.natural ℤ X regular A f law (regular.mkOrbit 0 n)
  rw [regular.orbitMap_mk A f law,show f 0=x from A.zero x] at h
  exact h

theorem genericValue_congPres (op : Operation) : CongPres (genericValue op) := by
  intro n m
  let d := n-m
  let f := modProjection d
  have law := modProjection_equivariant d
  have h1 := op.natural ℤ (Quotient (moduloSetoid d)) regular
    (moduloAction d) f law (regular.mkOrbit 0 n)
  have h2 := op.natural ℤ (Quotient (moduloSetoid d)) regular
    (moduloAction d) f law (regular.mkOrbit 0 m)
  have he : regular.orbitMap (moduloAction d) f law (regular.mkOrbit 0 n) =
      regular.orbitMap (moduloAction d) f law (regular.mkOrbit 0 m) := by
    apply Subtype.ext
    change (f 0,f (n+0)) = (f 0,f (m+0))
    apply Prod.ext
    · rfl
    · change f (n+0) = f (m+0)
      rw [add_zero,add_zero]
      exact (mod_eq_iff d n m).2 (dvd_refl _)
  rw [he,h2] at h1
  exact (mod_eq_iff d _ _).1 h1.symm

noncomputable def fromCongPres (k : ℤ → ℤ) (hk : CongPres k) : Operation where
  app _ A p := A.eval k p
  natural _ _ A B f law p := A.eval_natural B hk f law p

theorem fromCongPres_generic (k : ℤ → ℤ) (hk : CongPres k) :
    genericValue (fromCongPres k hk) = k := by
  funext n
  change regular.eval k (regular.mkOrbit 0 n) = _
  rw [regular.eval_mk hk]
  exact add_zero _

theorem operation_from_generic_point (op : Operation) (A : ZAction X) (p : A.Orbit) :
    (fromCongPres (genericValue op) (genericValue_congPres op)).app X A p = op.app X A p := by
  obtain ⟨n,hn⟩ := p.property
  have hp : p = A.mkOrbit p.val.1 n := by
    apply Subtype.ext
    exact Prod.ext rfl hn.symm
  conv_rhs => rw [hp,value_from_regular]
  exact A.eval_with_exponent (genericValue_congPres op) p n hn

theorem operation_ext (o p : Operation)
    (h : ∀ X A x, o.app X A x = p.app X A x) : o = p := by
  cases o
  cases p
  congr
  exact funext (fun X => funext (fun A => funext (h X A)))

theorem operation_from_generic (op : Operation) :
    fromCongPres (genericValue op) (genericValue_congPres op) = op := by
  apply operation_ext
  exact fun _ A p => operation_from_generic_point op A p

noncomputable def orbitSectionsEquiv : Operation ≃ {k : ℤ → ℤ // CongPres k} where
  toFun op := ⟨genericValue op,genericValue_congPres op⟩
  invFun k := fromCongPres k.val k.property
  left_inv := operation_from_generic
  right_inv k := Subtype.ext (fromCongPres_generic k.val k.property)

-- An explicit locally finite series of integer polynomials yields one
-- congruence-preserving operation for each infinite binary sequence.
def basis (e : ℕ ≃ ℤ) : ℕ → ℤ → ℤ
| 0, _ => 1
| n+1, x => basis e n x * (x - e n)

def partialSum (e : ℕ ≃ ℤ) (b : ℕ → Bool) : ℕ → ℤ → ℤ
| 0, _ => 0
| n+1, x => partialSum e b n x + if b n then basis e n x else 0

theorem basis_vanishes (e : ℕ ≃ ℤ) (n k : ℕ) (h : k < n) :
    basis e n (e k) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change basis e n (e k) * (e k-e n) = 0
    by_cases hkn : k < n
    · rw [ih hkn,zero_mul]
    · have he : k=n := by omega
      rw [he,sub_self,mul_zero]

theorem basis_nonzero (e : ℕ ≃ ℤ) (n k : ℕ) (h : n ≤ k) :
    basis e n (e k) ≠ 0 := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    change basis e n (e k) * (e k-e n) ≠ 0
    apply mul_ne_zero (ih (by omega))
    exact sub_ne_zero.mpr (fun hkn => by have := e.injective hkn; omega)

theorem basis_congPres (e : ℕ ≃ ℤ) (n : ℕ) : CongPres (basis e n) := by
  intro x y
  induction n with
  | zero => exact dvd_zero _
  | succ n ih =>
    change (x-y) ∣ (basis e n x * (x-e n) - basis e n y * (y-e n))
    rw [show basis e n x * (x-e n) - basis e n y * (y-e n) =
        (basis e n x-basis e n y)*(x-e n) + basis e n y*(x-y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)

theorem partialSum_congPres (e : ℕ ≃ ℤ) (b : ℕ → Bool) (n : ℕ) :
    CongPres (partialSum e b n) := by
  intro x y
  induction n with
  | zero => exact dvd_zero _
  | succ n ih =>
    change (x-y) ∣
      (partialSum e b n x + (if b n then basis e n x else 0) -
       (partialSum e b n y + (if b n then basis e n y else 0)))
    by_cases h : b n
    · simp only [h,if_true]
      rw [show partialSum e b n x + basis e n x -
          (partialSum e b n y + basis e n y) =
          (partialSum e b n x - partialSum e b n y)+(basis e n x-basis e n y) by ring]
      exact dvd_add ih (basis_congPres e n x y)
    · simpa [h] using ih

theorem partialSum_stable (e : ℕ ≃ ℤ) (b : ℕ → Bool) (k n : ℕ)
    (h : k+1 ≤ n) :
    partialSum e b n (e k) = partialSum e b (k+1) (e k) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    change partialSum e b n (e k) +
      (if b n then basis e n (e k) else 0) = partialSum e b (k+1) (e k)
    rw [basis_vanishes e n k (by omega)]
    simp [ih]

def series (e : ℕ ≃ ℤ) (b : ℕ → Bool) (x : ℤ) : ℤ :=
  partialSum e b (e.symm x+1) x

theorem series_coincides_prefix (e : ℕ ≃ ℤ) (b : ℕ → Bool) (x : ℤ) (n : ℕ)
    (h : e.symm x+1 ≤ n) : series e b x = partialSum e b n x := by
  rw [← e.apply_symm_apply x]
  simp only [series,Equiv.symm_apply_apply]
  exact (partialSum_stable e b (e.symm x) n h).symm

theorem series_congPres (e : ℕ ≃ ℤ) (b : ℕ → Bool) : CongPres (series e b) := by
  intro x y
  let n := max (e.symm x+1) (e.symm y+1)
  rw [series_coincides_prefix e b x n (le_max_left _ _),
      series_coincides_prefix e b y n (le_max_right _ _)]
  exact partialSum_congPres e b n x y

theorem partialSum_agree (e : ℕ ≃ ℤ) (b c : ℕ → Bool) (n : ℕ)
    (h : ∀ k<n, b k=c k) (x : ℤ) :
    partialSum e b n x = partialSum e c n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum e b n x + (if b n then basis e n x else 0) =
      partialSum e c n x + (if c n then basis e n x else 0)
    rw [ih (fun k hk => h k (by omega)),h n (by omega)]

theorem series_injective (e : ℕ ≃ ℤ) : Function.Injective (series e) := by
  intro b c h
  by_contra hbc
  have ex : ∃ n, b n ≠ c n := by
    by_contra hn
    apply hbc
    funext n
    by_contra h0
    exact hn ⟨n,h0⟩
  let n := Nat.find ex
  have neq : b n ≠ c n := Nat.find_spec ex
  have first : ∀ k<n, b k=c k := by
    intro k hk
    by_contra h0
    exact Nat.find_min ex hk h0
  have eq : series e b (e n) = series e c (e n) := congrFun h (e n)
  simp only [series,Equiv.symm_apply_apply] at eq
  change partialSum e b n (e n) + (if b n then basis e n (e n) else 0) =
    partialSum e c n (e n) + (if c n then basis e n (e n) else 0) at eq
  rw [partialSum_agree e b c n first (e n)] at eq
  have hnz := basis_nonzero e n n (le_refl _)
  cases hb : b n <;> cases hc : c n
  · exact neq (hb.trans hc.symm)
  · simp only [hb,hc,Bool.false_eq_true,if_false,if_true,add_zero] at eq
    omega
  · simp only [hb,hc,Bool.false_eq_true,if_false,if_true,add_zero] at eq
    omega
  · exact neq (hb.trans hc.symm)

noncomputable def binaryOrbitInjection (e : ℕ ≃ ℤ) : (ℕ → Bool) → Operation :=
  fun b => fromCongPres (series e b) (series_congPres e b)

theorem binaryOrbitInjection_injective (e : ℕ ≃ ℤ) :
    Function.Injective (binaryOrbitInjection e) := by
  intro b c h
  apply series_injective e
  have eq := congrArg genericValue h
  simpa only [binaryOrbitInjection,fromCongPres_generic] using eq

theorem no_countable_enumeration_of_orbit_operations (e : ℕ ≃ ℤ) :
    ¬ ∃ f : ℕ → Operation, Function.Surjective f := by
  rintro ⟨f,hf⟩
  classical
  let g : ℕ → (ℕ → Bool) :=
    fun n => if h : ∃ b, binaryOrbitInjection e b = f n then Classical.choose h else fun _ => false
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨n,hn⟩ := hf (binaryOrbitInjection e b)
    refine ⟨n,?_⟩
    have he : ∃ c, binaryOrbitInjection e c = f n := ⟨b,hn.symm⟩
    unfold g
    rw [dif_pos he]
    apply binaryOrbitInjection_injective e
    exact (Classical.choose_spec he).trans hn
  obtain ⟨n,hn⟩ := hg (fun n => !(g n n))
  have h := congrFun hn n
  cases hval : g n n <;> simp [hval] at h

end ZAction

end OrbitSections

end Palimpsest.P13
