import Mathlib

namespace Prism.Transport

universe u v w z
-- The independently supplied actual context-indexed operations.
structure System (C : Type u) where
  Val : C → Type v
  add : {c : C} → Val c → Val c → Val c
  mul : {c : C} → Val c → Val c → Val c
  Conv : C → C → Type w
  run : {c d : C} → Conv c d → Val c → Val d
  run_add : ∀ {c d} (e : Conv c d) (x y : Val c),
    run e (add x y) = add (run e x) (run e y)
  mul_add : ∀ {c} (x y z : Val c), mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ {c} (x y z : Val c), mul (add x y) z = add (mul x z) (mul y z)

namespace System

variable {C : Type u} (S : System.{u,v,w} C) {Q : Type z}
variable (base : (c : C) → (S.Val c → Q) → Prop)

-- Actual continuation tests: pull back the original queries through the genuine
-- conversion maps and fixed-factor sequential contexts.
inductive Generated : (c : C) → (S.Val c → Q) → Prop
| start {c f} (h : base c f) : Generated c f
| convert {c d f} (e : S.Conv c d) (h : Generated d f) :
    Generated c (fun x => f (S.run e x))
| left {c f} (a : S.Val c) (h : Generated c f) :
    Generated c (fun x => f (S.mul a x))
| right {c f} (a : S.Val c) (h : Generated c f) :
    Generated c (fun x => f (S.mul x a))

def ObsEq (c : C) (x y : S.Val c) : Prop :=
  ∀ f, S.Generated base c f → f x = f y

theorem obs_refl {c : C} (x : S.Val c) : S.ObsEq base c x x :=
  fun _ _ => rfl

theorem obs_symm {c : C} {x y : S.Val c} (h : S.ObsEq base c x y) :
    S.ObsEq base c y x := fun f hf => (h f hf).symm

theorem obs_trans {c : C} {x y z : S.Val c}
    (h : S.ObsEq base c x y) (k : S.ObsEq base c y z) :
    S.ObsEq base c x z := fun f hf => (h f hf).trans (k f hf)

theorem obs_base {c : C} {x y : S.Val c} (h : S.ObsEq base c x y)
    {f : S.Val c → Q} (hf : base c f) : f x = f y :=
  h f (.start hf)

theorem obs_conversion {c d : C} (e : S.Conv c d) {x y : S.Val c}
    (h : S.ObsEq base c x y) :
    S.ObsEq base d (S.run e x) (S.run e y) := by
  intro f hf
  exact h _ (.convert e hf)

theorem obs_left {c : C} (a : S.Val c) {x y : S.Val c}
    (h : S.ObsEq base c x y) :
    S.ObsEq base c (S.mul a x) (S.mul a y) := by
  intro f hf
  exact h _ (.left a hf)

theorem obs_right {c : C} (a : S.Val c) {x y : S.Val c}
    (h : S.ObsEq base c x y) :
    S.ObsEq base c (S.mul x a) (S.mul y a) := by
  intro f hf
  exact h _ (.right a hf)

theorem obs_multiplication {c : C} {x x' y y' : S.Val c}
    (hx : S.ObsEq base c x x') (hy : S.ObsEq base c y y') :
    S.ObsEq base c (S.mul x y) (S.mul x' y') :=
  S.obs_trans base (S.obs_right base y hx) (S.obs_left base x' hy)

theorem generated_hom (op : Q → Q → Q)
    (hbase : ∀ c f, base c f → ∀ x y, f (S.add x y) = op (f x) (f y))
    {c : C} {f : S.Val c → Q} (hf : S.Generated base c f) :
    ∀ x y, f (S.add x y) = op (f x) (f y) := by
  induction hf with
  | start h => exact hbase _ _ h
  | convert e h ih =>
    intro x y
    simp only [S.run_add,ih]
  | left a h ih =>
    intro x y
    simp only [S.mul_add,ih]
  | right a h ih =>
    intro x y
    simp only [S.add_mul,ih]

theorem obs_addition (op : Q → Q → Q)
    (hbase : ∀ c f, base c f → ∀ x y, f (S.add x y) = op (f x) (f y))
    {c : C} {x x' y y' : S.Val c}
    (hx : S.ObsEq base c x x') (hy : S.ObsEq base c y y') :
    S.ObsEq base c (S.add x y) (S.add x' y') := by
  intro f hf
  rw [S.generated_hom base op hbase hf, S.generated_hom base op hbase hf, hx f hf,hy f hf]

-- Universal property: any other congruent grade preserving the actual
-- original tests is finer than this generated observable grade.
theorem finest_required_distinctions
    (R : (c : C) → S.Val c → S.Val c → Prop)
    (hbase : ∀ c f, base c f → ∀ x y, R c x y → f x=f y)
    (hconv : ∀ c d (e : S.Conv c d) x y, R c x y → R d (S.run e x) (S.run e y))
    (hleft : ∀ c (a x y : S.Val c), R c x y → R c (S.mul a x) (S.mul a y))
    (hright : ∀ c (a x y : S.Val c), R c x y → R c (S.mul x a) (S.mul y a))
    {c : C} {x y : S.Val c} (h : R c x y) : S.ObsEq base c x y := by
  intro f hf
  revert x y
  induction hf with
  | start hf => exact fun h => hbase _ _ hf _ _ h
  | convert e hf ih =>
    intro x y h
    exact ih (hconv _ _ e _ _ h)
  | left a hf ih =>
    intro x y h
    exact ih (hleft _ a _ _ h)
  | right a hf ih =>
    intro x y h
    exact ih (hright _ a _ _ h)

section Ordered
variable [Preorder Q]

def ObsLe (c : C) (x y : S.Val c) : Prop :=
  ∀ f, S.Generated base c f → f x ≤ f y

theorem obsLe_refl {c : C} (x : S.Val c) : S.ObsLe base c x x :=
  fun _ _ => le_rfl

theorem obsLe_trans {c : C} {x y z : S.Val c}
    (h : S.ObsLe base c x y) (k : S.ObsLe base c y z) :
    S.ObsLe base c x z := fun f hf => (h f hf).trans (k f hf)

theorem obsLe_conversion {c d : C} (e : S.Conv c d) {x y : S.Val c}
    (h : S.ObsLe base c x y) : S.ObsLe base d (S.run e x) (S.run e y) :=
  fun _ hf => h _ (.convert e hf)

theorem obsLe_multiplication {c : C} {x x' y y' : S.Val c}
    (hx : S.ObsLe base c x x') (hy : S.ObsLe base c y y') :
    S.ObsLe base c (S.mul x y) (S.mul x' y') := by
  intro f hf
  exact (hx _ (.right y hf)).trans (hy _ (.left x' hf))

theorem obsLe_add (op : Q → Q → Q)
    (hbase : ∀ c f, base c f → ∀ x y, f (S.add x y) = op (f x) (f y))
    (mono : ∀ a b c d, a ≤ b → c ≤ d → op a c ≤ op b d)
    {c : C} {x x' y y' : S.Val c}
    (hx : S.ObsLe base c x x') (hy : S.ObsLe base c y y') :
    S.ObsLe base c (S.add x y) (S.add x' y') := by
  intro f hf
  rw [S.generated_hom base op hbase hf,S.generated_hom base op hbase hf]
  exact mono _ _ _ _ (hx f hf) (hy f hf)

theorem coarsest_lawful_order (R : (c : C) → S.Val c → S.Val c → Prop)
    (hbase : ∀ c f, base c f → ∀ x y, R c x y → f x≤f y)
    (hconv : ∀ c d (e : S.Conv c d) x y, R c x y → R d (S.run e x) (S.run e y))
    (hleft : ∀ c (a x y : S.Val c), R c x y → R c (S.mul a x) (S.mul a y))
    (hright : ∀ c (a x y : S.Val c), R c x y → R c (S.mul x a) (S.mul y a))
    {c : C} {x y : S.Val c} (h : R c x y) : S.ObsLe base c x y := by
  intro f hf
  revert x y
  induction hf with
  | start hf => exact fun h => hbase _ _ hf _ _ h
  | convert e hf ih =>
    intro x y h
    exact ih (hconv _ _ e _ _ h)
  | left a hf ih =>
    intro x y h
    exact ih (hleft _ a _ _ h)
  | right a hf ih =>
    intro x y h
    exact ih (hright _ a _ _ h)

end Ordered

end System

section TropicalTests

variable {A : Type u} {I : Type v} [Fintype I] [Nonempty I]
variable {B : Type w} [LinearOrder B]
variable (p : I → A → B) (h : A → B)

-- Finite supported min comparison, with actual attaining witnesses.
-- On nonempty finite sets this is exactly comparison of their minimum values.
def MinLe (f : A → B) (X Y : Set A) :=
  ∀ b ∈ Y, ∃ a ∈ X, f a ≤ f b

def MinEq (f : A → B) (X Y : Set A) :=
  MinLe f X Y ∧ MinLe f Y X

theorem minLe_refl (f : A → B) (X : Set A) : MinLe f X X :=
  fun b hb => ⟨b,hb,le_rfl⟩

theorem minLe_trans (f : A → B) {X Y Z : Set A}
    (hxy : MinLe f X Y) (hyz : MinLe f Y Z) : MinLe f X Z := by
  intro z hz
  obtain ⟨y,hy,h1⟩ := hyz z hz
  obtain ⟨x,hx,h2⟩ := hxy y hy
  exact ⟨x,hx,h2.trans h1⟩

theorem minEq_union_of_le (f : A → B) {X Y : Set A}
    (hle : MinLe f X Y) : MinEq f X (X ∪ Y) := by
  constructor
  · intro b hb
    rcases hb with hb | hb
    · exact ⟨b,hb,le_rfl⟩
    · exact hle b hb
  · intro b hb
    exact ⟨b,Or.inl hb,le_rfl⟩

theorem minLe_of_minEq_union (f : A → B) {X Y : Set A}
    (he : MinEq f X (X ∪ Y)) : MinLe f X Y :=
  fun b hb => he.1 b (Or.inr hb)

-- Exact finite witness test for preservation of a new minimum-support probe.
theorem all_min_order_iff_sublevel :
    (∀ (X Y : Set A), X.Finite → Y.Finite → X.Nonempty → Y.Nonempty →
      (∀ i, MinLe (p i) X Y) → MinLe h X Y) ↔
    (∀ b : A, ∃ i : I, ∀ a, p i a ≤ p i b → h a ≤ h b) := by
  classical
  constructor
  · intro preserve b
    by_contra bad
    push_neg at bad
    choose a hpa hba using bad
    let X : Set A := Set.range a
    let Y : Set A := {b}
    have hx : X.Nonempty := ⟨a (Classical.choice inferInstance),⟨_,rfl⟩⟩
    have hy : Y.Nonempty := ⟨b,rfl⟩
    have hp : ∀ i, MinLe (p i) X Y := by
      intro i c hc
      have hc' : c=b := hc
      subst c
      exact ⟨a i,⟨i,rfl⟩,hpa i⟩
    obtain ⟨x,⟨i,rfl⟩,hle⟩ :=
      preserve X Y (Set.finite_range a) (Set.finite_singleton b) hx hy hp b rfl
    exact (not_le_of_gt (hba i)) hle
  · intro loc X Y hxf hyf hx hy hp b hb
    obtain ⟨i,hi⟩ := loc b
    obtain ⟨a,ha,hpa⟩ := hp i b hb
    exact ⟨a,ha,hi a hpa⟩

omit [Fintype I] [Nonempty I] in
theorem all_min_equalities_iff_order :
    (∀ (X Y : Set A), X.Finite → Y.Finite → X.Nonempty → Y.Nonempty →
      (∀ i, MinEq (p i) X Y) → MinEq h X Y) ↔
    (∀ (X Y : Set A), X.Finite → Y.Finite → X.Nonempty → Y.Nonempty →
      (∀ i, MinLe (p i) X Y) → MinLe h X Y) := by
  constructor
  · intro eq X Y hX hY hx hy hp
    exact minLe_of_minEq_union _ (eq X (X∪Y) hX (hX.union hY) hx
      (hx.mono Set.subset_union_left) (fun i => minEq_union_of_le _ (hp i)))
  · intro le X Y hX hY hx hy hp
    exact ⟨le X Y hX hY hx hy (fun i => (hp i).1),
      le Y X hY hX hy hx (fun i => (hp i).2)⟩

theorem all_min_equalities_iff_sublevel :
    (∀ (X Y : Set A), X.Finite → Y.Finite → X.Nonempty → Y.Nonempty →
      (∀ i, MinEq (p i) X Y) → MinEq h X Y) ↔
    (∀ b : A, ∃ i : I, ∀ a, p i a ≤ p i b → h a ≤ h b) :=
  (all_min_equalities_iff_order p h).trans (all_min_order_iff_sublevel p h)

end TropicalTests

section ProbabilityFaces

open scoped BigOperators
variable {A : Type u} [Fintype A] [DecidableEq A]

-- Actual finite probability law; no choice of representative is suppressed.
structure Prob (A : Type u) [Fintype A] where
  w : A → ℝ
  nonneg : ∀ a, 0 ≤ w a
  normalized : ∑ a, w a = 1

namespace Prob

variable (p q : Prob A)

omit [DecidableEq A] in
theorem weight_le_one (a : A) : p.w a ≤ 1 := by
  rw [← p.normalized]
  exact Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ a)

def dirac (a : A) : Prob A where
  w x := if x=a then 1 else 0
  nonneg x := by split <;> norm_num
  normalized := by simp

def mix (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Prob A where
  w a := t*p.w a + (1-t)*q.w a
  nonneg a := add_nonneg (mul_nonneg ht (p.nonneg a))
    (mul_nonneg (sub_nonneg.mpr ht') (q.nonneg a))
  normalized := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.normalized,q.normalized]
    ring

omit [DecidableEq A] in
theorem prob_ext (p q : Prob A) (h : ∀ a, p.w a = q.w a) : p=q := by
  cases p
  cases q
  congr
  exact funext h

noncomputable def residual (p : Prob A) (a : A) (t : ℝ)
    (hbound : t≤p.w a) (hlt : t<1) : Prob A where
  w x := (p.w x-t*(dirac a).w x)/(1-t)
  nonneg x := by
    apply div_nonneg _ (by linarith)
    by_cases hxa : x=a
    · subst x
      simp [dirac]
      exact hbound
    · simp [dirac,hxa,p.nonneg x]
  normalized := by
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,p.normalized,(dirac a).normalized]
    rw [mul_one,div_self]
    linarith

theorem extract_point (p : Prob A) (a : A) (t : ℝ) (ht : 0≤t)
    (hbound : t≤p.w a) (hlt : t<1) :
    mix (dirac a) (p.residual a t hbound hlt) t ht (le_of_lt hlt) = p := by
  apply prob_ext
  intro x
  change t*(dirac a).w x + (1-t)*((p.w x-t*(dirac a).w x)/(1-t)) = _
  rw [mul_div_cancel₀]
  · ring
  · linarith

def Hits (p : Prob A) (H : Set A) : Prop := ∃ a ∈ H, 0 < p.w a

theorem dirac_hits (a : A) (H : Set A) : (dirac a : Prob A).Hits H ↔ a ∈ H := by
  constructor
  · rintro ⟨x,hx,hpos⟩
    by_cases hxa : x=a
    · rwa [hxa] at hx
    · simp [dirac,hxa] at hpos
  · intro h
    exact ⟨a,h,by simp [dirac]⟩

omit [DecidableEq A] in
theorem mix_has_no_hit (H : Set A) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    ¬ (p.mix q t (le_of_lt ht) (le_of_lt ht')).Hits H ↔
      ¬ p.Hits H ∧ ¬ q.Hits H := by
  constructor
  · intro no
    constructor
    · rintro ⟨a,ha,hpos⟩
      apply no
      refine ⟨a,ha,?_⟩
      exact add_pos_of_pos_of_nonneg (mul_pos ht hpos)
        (mul_nonneg (by linarith) (q.nonneg a))
    · rintro ⟨a,ha,hpos⟩
      apply no
      refine ⟨a,ha,?_⟩
      exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt ht) (p.nonneg a))
        (mul_pos (by linarith) hpos)
  · rintro ⟨h1,h2⟩ ⟨a,ha,hpos⟩
    have hp : p.w a=0 := le_antisymm (le_of_not_gt (fun h => h1 ⟨a,ha,h⟩)) (p.nonneg a)
    have hq : q.w a=0 := le_antisymm (le_of_not_gt (fun h => h2 ⟨a,ha,h⟩)) (q.nonneg a)
    simp [mix,hp,hq] at hpos

variable {V : Type v} [AddCommGroup V] [Module ℝ V] (u : A → V)

def moment (p : Prob A) : V :=
  ∑ a, p.w a • u a

theorem moment_dirac (a : A) : moment u (dirac a : Prob A) = u a := by
  simp [moment,dirac,ite_smul]

omit [DecidableEq A] in
theorem moment_mix (p q : Prob A) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    moment u (p.mix q t ht ht') = t • moment u p + (1-t) • moment u q := by
  simp only [moment,mix,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

def NoHit (u : A → V) (H : Set A) : Set V :=
  {v | ∃ p : Prob A, ¬ p.Hits H ∧ moment u p=v}

def HitDetermined (u : A → V) (H : Set A) : Prop :=
  ∀ p q : Prob A, moment u p=moment u q → (p.Hits H ↔ q.Hits H)

-- Exact face condition, phrased on actual convex combinations of moment
-- points. The ambient convex hull is the set of all these actual moment points.
def FaceTest (u : A → V) (H : Set A) : Prop :=
  ∀ p q : Prob A, ∀ t : ℝ, ∀ ht : 0<t, ∀ ht' : t<1,
    moment u (p.mix q t (le_of_lt ht) (le_of_lt ht')) ∈ NoHit u H →
      moment u p ∈ NoHit u H ∧ moment u q ∈ NoHit u H

def ExcludesHitPoints (u : A → V) (H : Set A) : Prop :=
  ∀ a ∈ H, u a ∉ NoHit u H

theorem hit_determined_iff_face (H : Set A) :
    HitDetermined u H ↔ FaceTest u H ∧ ExcludesHitPoints u H := by
  constructor
  · intro hd
    constructor
    · intro p q t ht ht' h
      obtain ⟨r,hr,heq⟩ := h
      have no : ¬ (p.mix q t (le_of_lt ht) (le_of_lt ht')).Hits H :=
        fun h => hr ((hd _ _ heq.symm).1 h)
      obtain ⟨hp,hq⟩ := (p.mix_has_no_hit q H t ht ht').1 no
      exact ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
    · intro a ha h
      obtain ⟨p,hp,heq⟩ := h
      have hdir : (dirac a : Prob A).Hits H := (dirac_hits a H).2 ha
      apply hp
      apply (hd _ _ ?_).1 hdir
      rw [moment_dirac,heq]
  · rintro ⟨face,excl⟩
    have no_cross : ∀ p q : Prob A, moment u p=moment u q →
        p.Hits H → q.Hits H := by
      intro p q heq hp
      by_contra hq
      obtain ⟨a,ha,hpos⟩ := hp
      let t := p.w a / 2
      have ht : 0<t := by dsimp [t]; linarith
      have ht' : t<1 := by have := p.weight_le_one a; dsimp [t]; linarith
      have hb : t≤p.w a := by dsimp [t]; linarith
      let r := p.residual a t hb ht'
      have hdec := p.extract_point a t (le_of_lt ht) hb ht'
      have hmix : moment u ((dirac a).mix r t (le_of_lt ht) (le_of_lt ht')) ∈ NoHit u H := by
        change moment u ((dirac a).mix (p.residual a t hb ht') t
          (le_of_lt ht) (le_of_lt ht')) ∈ _
        rw [hdec]
        exact ⟨q,hq,heq.symm⟩
      have hbad := (face (dirac a) r t ht ht' hmix).1
      rw [moment_dirac] at hbad
      exact excl a ha hbad
    intro p q h
    exact ⟨no_cross p q h,no_cross q p h.symm⟩

-- Any genuine positive mixture of the same two laws has the same support
-- hits. The weights can nonetheless change an expected query.
omit [DecidableEq A] in
theorem mix_hits_same (p q : Prob A) (H : Set A)
    (s t : ℝ) (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1) :
    (p.mix q s (le_of_lt hs) (le_of_lt hs')).Hits H ↔
      (p.mix q t (le_of_lt ht) (le_of_lt ht')).Hits H := by
  have h := (p.mix_has_no_hit q H s hs hs').trans
    (p.mix_has_no_hit q H t ht ht').symm
  tauto

theorem same_support_different_expected_score (w : A → ℝ) (a b : A)
    (hne : w a ≠ w b) :
    ∃ p q : Prob A, (∀ H : Set A, p.Hits H ↔ q.Hits H) ∧ moment w p ≠ moment w q := by
  let p := (dirac a : Prob A).mix (dirac b) (1/3) (by norm_num) (by norm_num)
  let q := (dirac a : Prob A).mix (dirac b) (2/3) (by norm_num) (by norm_num)
  refine ⟨p,q,?_,?_⟩
  · intro H
    exact mix_hits_same (dirac a) (dirac b) H (1/3) (2/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro heq
    dsimp [p,q] at heq
    simp only [moment_mix,moment_dirac,smul_eq_mul] at heq
    apply hne
    linarith

-- Exact universal reuse of one expected score for a second expected score.
theorem score_monotone_iff_affine (u w : A → ℝ) (a b : A)
    (strict : u a<u b) (lo : ∀ x, u a≤u x) (hi : ∀ x, u x≤u b) :
    (∀ p q : Prob A, moment u p ≤ moment u q → moment w p ≤ moment w q) ↔
      (∃ slope intercept : ℝ, 0≤slope ∧ ∀ x, w x=slope*u x+intercept) := by
  constructor
  · intro preserve
    let m := (w b-w a)/(u b-u a)
    have hwb : w a≤w b := by
      have h := preserve (dirac a) (dirac b) (by simpa only [moment_dirac] using le_of_lt strict)
      simpa only [moment_dirac] using h
    have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hwb) (by linarith)
    refine ⟨m,w a-m*u a,hm,?_⟩
    intro x
    let t := (u b-u x)/(u b-u a)
    have hden : 0<u b-u a := by linarith
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr (hi x)) (le_of_lt hden)
    have ht' : t≤1 := by
      apply (div_le_iff₀ hden).2
      nlinarith [lo x]
    let q := (dirac a : Prob A).mix (dirac b) t ht ht'
    have he : moment u (dirac x : Prob A) = moment u q := by
      dsimp [q]
      rw [moment_dirac,moment_mix,moment_dirac,moment_dirac]
      simp only [smul_eq_mul]
      dsimp [t]
      field_simp
      ring
    have hw : moment w (dirac x : Prob A) = moment w q :=
      le_antisymm (preserve _ _ (le_of_eq he)) (preserve _ _ (le_of_eq he.symm))
    dsimp [q] at hw
    rw [moment_dirac,moment_mix,moment_dirac,moment_dirac] at hw
    simp only [smul_eq_mul] at hw
    rw [hw]
    dsimp [m,t]
    field_simp
    ring
  · rintro ⟨m,c,hm,h⟩ p q hpq
    have form (p : Prob A) : moment w p = m*moment u p+c := by
      simp only [moment,smul_eq_mul,h,mul_add,Finset.sum_add_distrib]
      have h1 : (∑ a, p.w a*(m*u a))=m*(∑ a,p.w a*u a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      rw [h1,← Finset.sum_mul,p.normalized,one_mul]
    rw [form,form]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hpq hm) c

end Prob

end ProbabilityFaces

section PathTransport

variable {C : Type u} (X : C → Type v) (Y : C → Type w)

structure SplitGraph where
  Ed : C → C → Type z
  lift : (c : C) → Y c → X c
  read : (c : C) → X c → Y c
  run : {c d : C} → Ed c d → X c → X d
  split : ∀ c y, read c (lift c y)=y

namespace SplitGraph

variable {X Y} (G : SplitGraph.{u,v,w,z} X Y)

def edgeShadow {c d : C} (e : G.Ed c d) (y : Y c) : Y d :=
  G.read d (G.run e (G.lift c y))

inductive Path : C → C → Type (max u z)
| nil (c : C) : Path c c
| snoc {a b c} (p : Path a b) (e : G.Ed b c) : Path a c

def runPath : {a b : C} → G.Path a b → X a → X b
| _,_,.nil _,x => x
| _,_,.snoc p e,x => G.run e (runPath p x)

def shadowPath : {a b : C} → G.Path a b → Y a → Y b
| _,_,.nil _,y => y
| _,_,.snoc p e,y => G.edgeShadow e (shadowPath p y)

def Reach (c : C) (x : X c) : Prop :=
  ∃ a, ∃ (p : G.Path a c) (y : Y a), x=G.runPath p (G.lift a y)

theorem reachable_lift (c : C) (y : Y c) : G.Reach c (G.lift c y) :=
  ⟨c,.nil c,y,by simp [runPath]⟩

theorem reachable_step {a b : C} (e : G.Ed a b) (x : X a)
    (h : G.Reach a x) : G.Reach b (G.run e x) := by
  obtain ⟨c,p,y,rfl⟩ := h
  exact ⟨c,.snoc p e,y,by simp [runPath]⟩

theorem all_paths_exact_iff_reachable :
    (∀ a b (p : G.Path a b) y,
      G.read b (G.runPath p (G.lift a y)) = G.shadowPath p y) ↔
    (∀ a b (e : G.Ed a b) x, G.Reach a x →
      G.read b (G.run e x) = G.edgeShadow e (G.read a x)) := by
  constructor
  · intro h a b e x hx
    obtain ⟨c,p,y,rfl⟩ := hx
    have hs := h c b (.snoc p e) y
    simp only [runPath,shadowPath] at hs
    rw [← h c a p y] at hs
    exact hs
  · intro h a b p y
    induction p with
    | nil => simpa [runPath,shadowPath] using G.split a y
    | snoc p e ih =>
      simp only [runPath,shadowPath]
      rw [h _ _ e _ ⟨a,p,y,rfl⟩,ih]

section Lax

variable [∀ c, Preorder (X c)] [∀ c, Preorder (Y c)]

theorem shadow_path_lower
    (hl : ∀ c, Monotone (G.lift c))
    (hr : ∀ c, Monotone (G.read c))
    (he : ∀ a b (e : G.Ed a b), Monotone (G.run e))
    (optimistic : ∀ c x, G.lift c (G.read c x) ≤ x)
    {a b : C} (p : G.Path a b) (y : Y a) :
    G.shadowPath p y ≤ G.read b (G.runPath p (G.lift a y)) := by
  induction p with
  | nil => simp [shadowPath,runPath,G.split]
  | snoc p e ih =>
    simp only [shadowPath,runPath,edgeShadow]
    exact hr _ (he _ _ e ((hl _ ih).trans (optimistic _ _)))

end Lax

end SplitGraph

section LinearDefect

variable {X0 : Type u} {Z0 : Type v} {W0 : Type w}
variable [AddCommGroup X0] [Module ℝ X0]
variable [AddCommGroup Z0] [Module ℝ Z0]
variable [AddCommGroup W0] [Module ℝ W0]

-- Exact observable leakage for a split linear readout (including Markov
-- disintegration lift). No equality of full hidden distributions is assumed.
theorem projected_leak_iff (R : X0 →ₗ[ℝ] Z0) (I : Z0 →ₗ[ℝ] X0)
    (K : X0 →ₗ[ℝ] W0) (x : X0) :
    K x = K (I (R x)) ↔ K (x-I (R x))=0 := by
  rw [map_sub,sub_eq_zero]

theorem projected_leak_decomposition (R : X0 →ₗ[ℝ] Z0) (I : Z0 →ₗ[ℝ] X0)
    (K : X0 →ₗ[ℝ] W0) (x : X0) :
    K x = K (I (R x)) + K (x-I (R x)) := by
  rw [map_sub]
  abel

end LinearDefect

end PathTransport

section LawScores

open scoped BigOperators
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

-- Actual independent finite weighted families, not nondeterministic
-- choice of a common implementation.
theorem mass_product (p : A → ℝ) (q : B → ℝ) :
    (∑ i, ∑ j, p i*q j) = (∑ i,p i)*(∑ j,q j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

theorem expected_additive_product (p : A → ℝ) (q : B → ℝ)
    (a : A → ℝ) (b : B → ℝ) :
    (∑ i, ∑ j, (p i*q j)*(a i+b j)) =
      (∑ i, p i*a i)*(∑ j,q j)+(∑ i,p i)*(∑ j,q j*b j) := by
  calc
    _ = ∑ i, ∑ j, (p i*a i*q j + p i*(q j*b j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_mul,Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem expectation_probability_product (p : A → ℝ) (q : B → ℝ)
    (a : A → ℝ) (b : B → ℝ) (hp : ∑ i,p i=1) (hq : ∑ j,q j=1) :
    (∑ i, ∑ j, (p i*q j)*(a i+b j)) =
      (∑ i, p i*a i)+(∑ j,q j*b j) := by
  rw [expected_additive_product,hp,hq,mul_one,one_mul]

theorem conditional_covariance_identity (w : A → ℝ) (f g : A → ℝ)
    (hw : ∑ i,w i=1) :
    (∑ i,w i*(f i-(∑ j,w j*f j))*(g i-(∑ j,w j*g j))) =
      (∑ i,w i*f i*g i)-(∑ i,w i*f i)*(∑ i,w i*g i) := by
  let m := ∑ i,w i*f i
  let n := ∑ i,w i*g i
  change (∑ i,w i*(f i-m)*(g i-n)) = (∑ i,w i*f i*g i)-m*n
  calc
    _ = ∑ i,(w i*f i*g i-w i*f i*n-m*(w i*g i)+m*n*w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,hw,mul_one]
      change (∑ i,w i*f i*g i)-m*n-m*n+m*n = _
      ring

end LawScores

section LinearGrades

variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable (T : Set (V →ₗ[ℝ] ℝ))

def obsKernel : Submodule ℝ V where
  carrier := {x | ∀ f∈T, f x=0}
  zero_mem' := by intro f hf; exact map_zero f
  add_mem' := by
    intro x y hx hy f hf
    rw [map_add,hx f hf,hy f hf,add_zero]
  smul_mem' := by
    intro a x hx f hf
    rw [map_smul,hx f hf,smul_zero]

theorem linear_equal_iff_kernel (x y : V) :
    (∀ f∈T, f x=f y) ↔ x-y ∈ obsKernel T := by
  constructor
  · intro h f hf
    rw [map_sub,h f hf,sub_self]
  · intro h f hf
    have h0 := h f hf
    rwa [map_sub,sub_eq_zero] at h0

theorem equal_on_span (x y : V) (h : ∀ f∈T, f x=f y)
    (f : V →ₗ[ℝ] ℝ) (hf : f∈Submodule.span ℝ T) : f x=f y := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => rfl
  | add f g hf hg ihf ihg =>
    rw [LinearMap.add_apply,LinearMap.add_apply,ihf,ihg]
  | smul a f hf ih =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,ih]

theorem obsKernel_span : obsKernel (Submodule.span ℝ T : Set (V →ₗ[ℝ] ℝ)) = obsKernel T := by
  ext x
  constructor
  · intro h f hf
    exact h f (Submodule.subset_span hf)
  · intro h f hf
    have he : ∀ f∈T, f x=f 0 := by
      intro f hf
      rw [map_zero]
      exact h f hf
    rw [← map_zero f]
    exact equal_on_span T x 0 he f hf

variable {W : Type v} [AddCommGroup W] [Module ℝ W]

theorem summary_preserves_iff_kernel (read : V →ₗ[ℝ] W) :
    (∀ x y, read x=read y → ∀ f∈T, f x=f y) ↔ read.ker ≤ obsKernel T := by
  constructor
  · intro h x hx f hf
    apply (h x 0 ?_ f hf).trans (map_zero f)
    rw [map_zero]
    exact LinearMap.mem_ker.mp hx
  · intro h x y he
    apply (linear_equal_iff_kernel T x y).2
    apply h
    rw [LinearMap.mem_ker,map_sub,he,sub_self]

theorem canonical_factor (read : V →ₗ[ℝ] W)
    (h : ∀ x y, read x=read y → ∀ f∈T, f x=f y) :
    ∃ k : (V ⧸ read.ker) →ₗ[ℝ] (V ⧸ obsKernel T),
      k.comp read.ker.mkQ = (obsKernel T).mkQ ∧ Function.Surjective k := by
  have hker := (summary_preserves_iff_kernel T read).1 h
  let k : (V ⧸ read.ker) →ₗ[ℝ] (V ⧸ obsKernel T) :=
    Submodule.mapQ read.ker (obsKernel T) LinearMap.id (by
      intro x hx
      exact hker hx)
  refine ⟨k,?_,?_⟩
  · ext x
    rfl
  · intro y
    obtain ⟨x,rfl⟩ := (obsKernel T).mkQ_surjective y
    exact ⟨read.ker.mkQ x,rfl⟩

theorem factor_unique (read : V →ₗ[ℝ] W)
    (k l : (V ⧸ read.ker) →ₗ[ℝ] (V ⧸ obsKernel T))
    (hk : k.comp read.ker.mkQ=(obsKernel T).mkQ)
    (hl : l.comp read.ker.mkQ=(obsKernel T).mkQ) : k=l := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := read.ker.mkQ_surjective y
  exact (LinearMap.congr_fun hk x).trans (LinearMap.congr_fun hl x).symm

end LinearGrades

section Couplings

open scoped BigOperators
variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

-- Nonthin comparison cells: an actual joint law, not just its existence.
structure Coupling (p : Prob A) (q : Prob B) where
  w : A → B → ℝ
  nonneg : ∀ i j, 0≤w i j
  left : ∀ i, ∑ j,w i j=p.w i
  right : ∀ j, ∑ i,w i j=q.w j

namespace Coupling

variable {p : Prob A} {q : Prob B} {r : Prob C} {s : Prob D}

theorem coupling_ext (a b : Coupling p q) (h : ∀ i j, a.w i j=b.w i j) : a=b := by
  cases a
  cases b
  congr
  exact funext (fun i => funext (h i))

noncomputable def compose (a : Coupling p q) (b : Coupling q r)
    (hq : ∀ j, 0<q.w j) : Coupling p r where
  w i k := ∑ j, a.w i j*b.w j k/q.w j
  nonneg i k := Finset.sum_nonneg (fun j _ =>
    div_nonneg (mul_nonneg (a.nonneg i j) (b.nonneg j k)) (le_of_lt (hq j)))
  left i := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j,(a.w i j*(∑ k,b.w j k))/q.w j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_div,← Finset.mul_sum]
      _ = _ := by
        simp only [b.left]
        calc
          _ = ∑ j,a.w i j := by
            apply Finset.sum_congr rfl
            intro j hj
            exact mul_div_cancel_right₀ _ (ne_of_gt (hq j))
          _ = _ := a.left i
  right k := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j,((∑ i,a.w i j)*b.w j k)/q.w j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_div,← Finset.sum_mul]
      _ = _ := by
        simp only [a.right]
        calc
          _ = ∑ j,b.w j k := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [mul_comm]
            exact mul_div_cancel_right₀ _ (ne_of_gt (hq j))
          _ = _ := b.right k

theorem compose_assoc (a : Coupling p q) (b : Coupling q r) (c : Coupling r s)
    (hq : ∀ j,0<q.w j) (hr : ∀ k,0<r.w k) :
    compose (compose a b hq) c hr = compose a (compose b c hr) hq := by
  apply coupling_ext
  intro i l
  change (∑ k,(∑ j,a.w i j*b.w j k/q.w j)*c.w k l/r.w k) =
    ∑ j,a.w i j*(∑ k,b.w j k*c.w k l/r.w k)/q.w j
  calc
    _ = ∑ k,∑ j, (a.w i j*b.w j k/q.w j)*c.w k l/r.w k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul,Finset.sum_div]
    _ = ∑ j,∑ k, (a.w i j*b.w j k/q.w j)*c.w k l/r.w k :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      ring

def IsMartingale (a : Coupling p q) (x : A → ℝ) (y : B → ℝ) : Prop :=
  ∀ i, ∑ j,a.w i j*y j=p.w i*x i

theorem compose_martingale (a : Coupling p q) (b : Coupling q r)
    (hq : ∀ j,0<q.w j) (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (ha : a.IsMartingale x y) (hb : b.IsMartingale y z) :
    (compose a b hq).IsMartingale x z := by
  intro i
  change (∑ k,(∑ j,a.w i j*b.w j k/q.w j)*z k) = _
  calc
    _ = ∑ k,∑ j,(a.w i j*b.w j k/q.w j)*z k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
    _ = ∑ j,∑ k,(a.w i j*b.w j k/q.w j)*z k := Finset.sum_comm
    _ = ∑ j,(a.w i j*(∑ k,b.w j k*z k))/q.w j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      unfold IsMartingale at hb
      simp only [hb]
      calc
        _ = ∑ j,a.w i j*y j := by
          apply Finset.sum_congr rfl
          intro j hj
          field_simp [ne_of_gt (hq j)]
        _ = _ := ha i

theorem affine_preserves_martingale (a : Coupling p q)
    (x : A → ℝ) (y : B → ℝ) (m c : ℝ)
    (h : a.IsMartingale x y) :
    a.IsMartingale (fun i=>m*x i+c) (fun j=>m*y j+c) := by
  intro i
  calc
    _ = ∑ j,(m*(a.w i j*y j)+a.w i j*c) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = m*(∑ j,a.w i j*y j)+(∑ j,a.w i j)*c := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    _ = _ := by rw [h i,a.left i]; ring

end Coupling

end Couplings

end Prism.Transport
