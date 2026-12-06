import Mathlib

/- Abstract finite coherence constraints:
   generator/path equations and change of actual representative. -/
namespace PalimpsestCoherence

universe u v w

structure Gpd where
  Obj : Type u
  Arr : Obj → Obj → Type u
  id : (x : Obj) → Arr x x
  comp : {x y z : Obj} → Arr y z → Arr x y → Arr x z
  inv : {x y : Obj} → Arr x y → Arr y x
  assoc : ∀ {a b c d} (h : Arr c d) (g : Arr b c) (f : Arr a b),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {a b} (f : Arr a b), comp (id b) f = f
  comp_id : ∀ {a b} (f : Arr a b), comp f (id a) = f
  inv_comp : ∀ {a b} (f : Arr a b), comp (inv f) f = id a
  comp_inv : ∀ {a b} (f : Arr a b), comp f (inv f) = id b

theorem Gpd.left_cancel (G : Gpd.{u}) {a b c : G.Obj} (g : G.Arr b c)
    {f h : G.Arr a b} (eq : G.comp g f = G.comp g h) : f = h := by
  have x := congrArg (G.comp (G.inv g)) eq
  simpa only [← G.assoc,G.inv_comp,G.id_comp] using x

theorem Gpd.right_cancel (G : Gpd.{u}) {a b c : G.Obj} (f : G.Arr a b)
    {g h : G.Arr b c} (eq : G.comp g f = G.comp h f) : g = h := by
  have x := congrArg (fun k => G.comp k (G.inv f)) eq
  simpa only [G.assoc,G.comp_inv,G.comp_id] using x

inductive Path {V : Type v} (E : V → V → Type w) : V → V → Type (max v w) where
  | nil (v : V) : Path E v v
  | snoc {a b c : V} (p : Path E a b) (e : E b c) : Path E a c

def append {V : Type v} {E : V → V → Type w} {a b c : V}
    (p : Path E a b) : Path E b c → Path E a c
  | .nil _ => p
  | .snoc q e => .snoc (append p q) e

def evaluate {V : Type v} {E : V → V → Type w} (G : Gpd.{u})
    (obj : V → G.Obj) (edge : ∀ {a b}, E a b → G.Arr (obj a) (obj b)) :
    ∀ {a b}, Path E a b → G.Arr (obj a) (obj b)
  | _,_,.nil x => G.id (obj x)
  | _,_,.snoc p e => G.comp (edge e) (evaluate G obj edge p)

theorem evaluate_append {V : Type v} {E : V → V → Type w} (G : Gpd.{u})
    (obj : V → G.Obj) (edge : ∀ {a b}, E a b → G.Arr (obj a) (obj b))
    {a b c : V} (p : Path E a b) (q : Path E b c) :
    evaluate G obj edge (append p q) =
      G.comp (evaluate G obj edge q) (evaluate G obj edge p) := by
  induction q with
  | nil => simp [append,evaluate,G.id_comp]
  | snoc q e ih => simp [append,evaluate,ih,G.assoc]

/-- The actual relation presentation, closed under symmetry,
    composition with paths on both sides, and transitivity. -/
inductive GeneratedEq {V : Type v} {E : V → V → Type w}
    (R : ∀ {a b : V}, Path E a b → Path E a b → Prop) :
    ∀ {a b : V}, Path E a b → Path E a b → Prop where
  | given {a b} {p q : Path E a b} : R p q → GeneratedEq R p q
  | refl {a b} (p : Path E a b) : GeneratedEq R p p
  | symm {a b} {p q : Path E a b} : GeneratedEq R p q → GeneratedEq R q p
  | trans {a b} {p q r : Path E a b} :
      GeneratedEq R p q → GeneratedEq R q r → GeneratedEq R p r
  | before {a b c} {p q : Path E b c} (r : Path E a b) :
      GeneratedEq R p q → GeneratedEq R (append r p) (append r q)
  | after {a b c} {p q : Path E a b} (r : Path E b c) :
      GeneratedEq R p q → GeneratedEq R (append p r) (append q r)

theorem generated_relations_suffice {V : Type v} {E : V → V → Type w}
    (R : ∀ {a b : V}, Path E a b → Path E a b → Prop)
    (G : Gpd.{u}) (obj : V → G.Obj)
    (edge : ∀ {a b}, E a b → G.Arr (obj a) (obj b))
    (h : ∀ {a b} {p q : Path E a b}, R p q →
      evaluate G obj edge p = evaluate G obj edge q)
    {a b : V} {p q : Path E a b} (g : GeneratedEq R p q) :
    evaluate G obj edge p = evaluate G obj edge q := by
  induction g with
  | given x => exact h x
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | before _ _ ih => rw [evaluate_append,evaluate_append,ih]
  | after _ _ ih => rw [evaluate_append,evaluate_append,ih]

theorem generator_test_exact {V : Type v} {E : V → V → Type w}
    (R : ∀ {a b : V}, Path E a b → Path E a b → Prop)
    (G : Gpd.{u}) (obj : V → G.Obj)
    (edge : ∀ {a b}, E a b → G.Arr (obj a) (obj b)) :
    (∀ {a b} {p q : Path E a b}, R p q →
      evaluate G obj edge p = evaluate G obj edge q) ↔
    (∀ {a b} {p q : Path E a b}, GeneratedEq R p q →
      evaluate G obj edge p = evaluate G obj edge q) := by
  constructor
  · exact fun h {_ _ _ _} e => generated_relations_suffice R G obj edge h e
  · exact fun h {_ _ _ _} e => h (.given e)

def gauge {V : Type v} {E : V → V → Type w} (G : Gpd.{u}) (x y : V → G.Obj)
    (s : ∀ a, G.Arr (x a) (y a))
    (edge : ∀ {a b}, E a b → G.Arr (x a) (x b))
    {a b : V} (e : E a b) : G.Arr (y a) (y b) :=
  G.comp (s b) (G.comp (edge e) (G.inv (s a)))

theorem gauge_path {V : Type v} {E : V → V → Type w} (G : Gpd.{u}) (x y : V → G.Obj)
    (s : ∀ a, G.Arr (x a) (y a))
    (edge : ∀ {a b}, E a b → G.Arr (x a) (x b))
    {a b : V} (p : Path E a b) :
    evaluate G y (gauge G x y s edge) p =
      G.comp (s b) (G.comp (evaluate G x edge p) (G.inv (s a))) := by
  induction p with
  | nil => simp [evaluate,G.id_comp,G.comp_inv]
  | snoc p e ih =>
    simp only [evaluate,ih,gauge,G.assoc]
    rw [←G.assoc (G.inv (s _)) (s _) _,G.inv_comp,G.id_comp]

theorem gauge_preserves_and_reflects {V : Type v} {E : V → V → Type w}
    (G : Gpd.{u}) (x y : V → G.Obj) (s : ∀ a, G.Arr (x a) (y a))
    (edge : ∀ {a b}, E a b → G.Arr (x a) (x b))
    {a b : V} (p q : Path E a b) :
    evaluate G y (gauge G x y s edge) p = evaluate G y (gauge G x y s edge) q ↔
      evaluate G x edge p = evaluate G x edge q := by
  rw [gauge_path,gauge_path]
  constructor
  · intro h
    exact G.right_cancel _ (G.left_cancel _ h)
  · intro h
    rw [h]


def Solved {V : Type v} {E : V → V → Type w} (G : Gpd.{u})
    (allowed : V → Set G.Obj)
    (R : ∀ {a b : V}, Path E a b → Path E a b → Prop) : Prop :=
  ∃ obj : V → G.Obj,
    (∀ v, obj v ∈ allowed v) ∧
    ∃ edge : ∀ {a b}, E a b → G.Arr (obj a) (obj b),
      ∀ {a b} {p q : Path E a b}, R p q →
        evaluate G obj edge p = evaluate G obj edge q

/-- Complete representatives suffice even when arbitrary raw objects have
    infinitely many names. No quotient of arrow identities is used. -/
theorem representative_cover_exact {V : Type v} {E : V → V → Type w}
    (G : Gpd.{u}) (allowed reps : V → Set G.Obj)
    (R : ∀ {a b : V}, Path E a b → Path E a b → Prop)
    (sub : ∀ v, reps v ⊆ allowed v)
    (cov : ∀ v x, x ∈ allowed v → ∃ y ∈ reps v, Nonempty (G.Arr x y)) :
    Solved G allowed R ↔ Solved G reps R := by
  constructor
  · rintro ⟨x,hx,edges,law⟩
    classical
    have each (v : V) : ∃ y ∈ reps v, Nonempty (G.Arr (x v) y) :=
      cov v (x v) (hx v)
    choose y hy w using each
    let s (v : V) : G.Arr (x v) (y v) := Classical.choice (w v)
    refine ⟨y,hy,gauge G x y s edges,?_⟩
    intro a b p q e
    exact (gauge_preserves_and_reflects G x y s edges p q).mpr (law e)
  · rintro ⟨x,hx,edges,law⟩
    exact ⟨x,fun v => sub v (hx v),edges,law⟩


theorem modification_paths {V : Type v} {E : V → V → Type w}
    (G : Gpd.{u}) (x y : V → G.Obj)
    (sx : ∀ a, G.Arr (x a) (y a))
    (ex : ∀ {a b}, E a b → G.Arr (x a) (x b))
    (ey : ∀ {a b}, E a b → G.Arr (y a) (y b))
    (h : ∀ {a b} (e : E a b),
      G.comp (sx b) (ex e) = G.comp (ey e) (sx a))
    {a b : V} (p : Path E a b) :
    G.comp (sx b) (evaluate G x ex p) = G.comp (evaluate G y ey p) (sx a) := by
  induction p with
  | nil => simp [evaluate,G.id_comp,G.comp_id]
  | snoc p e ih =>
    simp only [evaluate]
    rw [←G.assoc,h,G.assoc,ih,←G.assoc]

theorem modification_test_exact {V : Type v} {E : V → V → Type w}
    (G : Gpd.{u}) (x y : V → G.Obj)
    (sx : ∀ a, G.Arr (x a) (y a))
    (ex : ∀ {a b}, E a b → G.Arr (x a) (x b))
    (ey : ∀ {a b}, E a b → G.Arr (y a) (y b)) :
    (∀ {a b} (e : E a b), G.comp (sx b) (ex e) = G.comp (ey e) (sx a)) ↔
    (∀ {a b} (p : Path E a b),
      G.comp (sx b) (evaluate G x ex p) = G.comp (evaluate G y ey p) (sx a)) := by
  constructor
  · exact fun h {_ _} p => modification_paths G x y sx ex ey h p
  · intro h a b e
    simpa [evaluate,G.comp_id] using h (.snoc (.nil a) e)

end PalimpsestCoherence

namespace ParallelCoherence

inductive Candidate where
  | left | right | probe (n : ℕ)

variable (P : ℕ → Prop) [DecidablePred P]

def f : Candidate → Bool
  | .left => false | .right => true | .probe _ => false

def g : Candidate → Bool
  | .left => true | .right => false | .probe n => if P n then false else true

def fSection : Bool → Candidate := fun b => if b then .right else .left

def gSection : Bool → Candidate := fun b => if b then .left else .right

theorem f_split : Function.RightInverse fSection f := by
  intro x
  cases x <;> rfl

theorem g_split : Function.RightInverse gSection (g P) := by
  intro x
  cases x <;> rfl

theorem equalizer_exact :
    (∃ a : Candidate, f a = g P a) ↔ ∃ n, P n := by
  constructor
  · rintro ⟨a,e⟩
    cases a with
    | left => contradiction
    | right => contradiction
    | probe n =>
      by_cases h : P n
      · exact ⟨n,h⟩
      · simp [f,g,h] at e
  · rintro ⟨n,h⟩
    exact ⟨.probe n,by simp [f,g,h]⟩

theorem parallel_coherent_exact :
    (∃ (a : Candidate) (b : Bool), f a = b ∧ g P a = b) ↔ ∃ n, P n := by
  rw [←equalizer_exact P]
  constructor
  · rintro ⟨a,_,h,k⟩
    exact ⟨a,h.trans k.symm⟩
  · rintro ⟨a,e⟩
    exact ⟨a,f a,rfl,e.symm⟩

def family : ℕ → Bool := fun n => if P n then true else false

theorem family_equality_exact :
    family P = (fun _ => false) ↔ ∀ n, ¬ P n := by
  constructor
  · intro h n hp
    have e := congrFun h n
    simp [family,hp] at e
  · intro h
    funext n
    simp [family,h n]

end ParallelCoherence

/- Finite coherence at each original input can be unique while
    uniform coverage has a universal-existential obstruction. -/
namespace WholeQualification

open ParallelCoherence

variable (A : ℕ → ℕ → Prop) [∀ n, DecidablePred (A n)]

def Row := {p : ℕ × Candidate // f p.2 = g (A p.1) p.2}

def subject (p : Row A) : ℕ := p.val.1

theorem coverage_exact : Function.Surjective (subject A) ↔ ∀ n, ∃ m, A n m := by
  constructor
  · intro h n
    obtain ⟨p,e⟩ := h n
    have h' := (equalizer_exact (A p.val.1)).mp ⟨p.val.2,p.property⟩
    change p.val.1 = n at e
    rw [e] at h'
    exact h'
  · intro h n
    obtain ⟨m,hm⟩ := h n
    exact ⟨⟨(n,.probe m),by simp [f,g,hm]⟩,rfl⟩

theorem row_identity_exact (h : ∀ n m k, A n m → A n k → m = k) :
    Function.Injective (subject A) := by
  rintro ⟨⟨n,x⟩,hx⟩ ⟨⟨k,y⟩,hy⟩ e
  change n = k at e
  subst k
  apply Subtype.ext
  cases x with
  | left => contradiction
  | right => contradiction
  | probe m =>
    cases y with
    | left => contradiction
    | right => contradiction
    | probe l =>
      have hm : A n m := by
        by_contra no
        simp [f,g,no] at hx
      have hl : A n l := by
        by_contra no
        simp [f,g,no] at hy
      change (n, Candidate.probe m) = (n, Candidate.probe l)
      rw [h n m l hm hl]

theorem whole_bijective_iff_total (h : ∀ n m k, A n m → A n k → m = k) :
    Function.Bijective (subject A) ↔ ∀ n, ∃ m, A n m := by
  exact ⟨fun e => (coverage_exact A).mp e.2,
    fun e => ⟨row_identity_exact A h,(coverage_exact A).mpr e⟩⟩

end WholeQualification
