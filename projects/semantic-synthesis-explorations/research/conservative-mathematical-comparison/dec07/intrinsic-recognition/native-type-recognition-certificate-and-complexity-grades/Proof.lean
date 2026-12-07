import Mathlib

namespace NativeTypeCost
universe u v
variable {W : Type u}

def Rel (W : Type u) := W → W → Prop
def Included (A B : Rel W) : Prop := ∀ x y, A x y → B x y
def RepGraph (r : W → W) : Rel W := fun x y => r x = y
def Common (C : Rel W) : Rel W := fun x y => ∃ z, C x z ∧ C y z

theorem included_refl (A : Rel W) : Included A A := fun _ _ h => h

theorem included_trans {A B C : Rel W} (h : Included A B)
    (k : Included B C) : Included A C := fun x y hx => k x y (h x y hx)

theorem common_mono {A B : Rel W} (h : Included A B) :
    Included (Common A) (Common B) := by
  rintro x y ⟨z,hx,hy⟩
  exact ⟨z,h x z hx,h y z hy⟩

theorem common_symmetric (C : Rel W) : Symmetric (Common C) := by
  rintro x y ⟨z,hx,hy⟩
  exact ⟨z,hy,hx⟩

theorem representative_reflexive {C : Rel W} {r : W → W}
    (hr : Included (RepGraph r) C) : Reflexive (Common C) := by
  intro x
  exact ⟨r x,hr x (r x) rfl,hr x (r x) rfl⟩

theorem representative_contains {E C : Rel W} {r : W → W}
    (hs : ∀ x y, E x y → r x = r y)
    (hr : Included (RepGraph r) C) : Included E (Common C) := by
  intro x y h
  exact ⟨r x,hr x (r x) rfl,hr y (r x) (hs x y h).symm⟩

theorem common_below_equivalence {E C : Rel W} (he : Equivalence E)
    (h : Included C E) : Included (Common C) E := by
  rintro x y ⟨z,hx,hy⟩
  exact he.trans (h x z hx) (he.symm (h y z hy))

theorem representative_map_idempotent {E : Rel W} {r : W → W}
    (h : ∀ x, E x (r x)) (hs : ∀ x y, E x y → r x = r y) :
    ∀ x, r (r x) = r x := fun x => (hs x (r x) (h x)).symm

-- A representative graph followed by its equivalence-generated closure.
-- This theorem uses the generated equivalence itself, not an assumed
-- native choice of class representatives.
theorem native_criterion {E C : Rel W} {r : W → W}
    (N : Rel W → Prop) (he : Equivalence E)
    (hrep : ∀ x, E x (r x))
    (hs : ∀ x y, E x y → r x = r y)
    (hc : N C) (hr : Included (RepGraph r) C)
    (least : ∀ D, N D → Included (RepGraph r) D → Included C D)
    (closed : N C → N (Common C)) :
    N E ↔ Included C E := by
  constructor
  · intro h
    exact least E h (fun x y hy => by
      change r x = y at hy
      rw [← hy]
      exact hrep x)
  · intro h
    have eq : Common C = E := by
      funext x y
      exact propext ⟨common_below_equivalence he h x y,
        representative_contains hs hr x y⟩
    rw [← eq]
    exact closed hc

inductive EqClosure (C : Rel W) : Rel W
  | basic {x y} : C x y → EqClosure C x y
  | refl (x) : EqClosure C x x
  | symm {x y} : EqClosure C x y → EqClosure C y x
  | trans {x y z} : EqClosure C x y → EqClosure C y z → EqClosure C x z

theorem eqClosure_equivalence (C : Rel W) : Equivalence (EqClosure C) :=
  ⟨EqClosure.refl,EqClosure.symm,EqClosure.trans⟩

theorem eqClosure_least {C E : Rel W} (he : Equivalence E)
    (h : Included C E) : Included (EqClosure C) E := by
  intro x y hxy
  induction hxy with
  | basic hxy => exact h _ _ hxy
  | refl x => exact he.refl x
  | symm _ ih => exact he.symm ih
  | trans _ _ ih₁ ih₂ => exact he.trans ih₁ ih₂

theorem eqClosure_mono {A B : Rel W} (h : Included A B) :
    Included (EqClosure A) (EqClosure B) :=
  eqClosure_least (eqClosure_equivalence B) (fun _ _ hx => EqClosure.basic (h _ _ hx))

theorem eqClosure_of_equivalence {E : Rel W} (he : Equivalence E) :
    EqClosure E = E := by
  funext x y
  exact propext ⟨eqClosure_least he (included_refl E) x y,EqClosure.basic⟩

theorem forced_seed_containment {E C : Rel W} {r : W → W}
    (hs : ∀ x y, E x y → r x = r y)
    (hr : Included (RepGraph r) C) : Included E (EqClosure (Common C)) :=
  fun x y h => EqClosure.basic (representative_contains hs hr x y h)

theorem forced_native_minimum {E C : Rel W} {r : W → W}
    (N : Rel W → Prop) (hrep : ∀ x, E x (r x))
    (hs : ∀ x y, E x y → r x = r y)
    (hr : Included (RepGraph r) C)
    (least : ∀ D, N D → Included (RepGraph r) D → Included C D)
    (hc : N (EqClosure (Common C))) :
    N (EqClosure (Common C)) ∧ Equivalence (EqClosure (Common C)) ∧
      Included E (EqClosure (Common C)) ∧
      (∀ D, N D → Equivalence D → Included E D →
        Included (EqClosure (Common C)) D) := by
  refine ⟨hc,eqClosure_equivalence _,forced_seed_containment hs hr,?_⟩
  intro D hn hd h
  apply eqClosure_least hd
  apply common_below_equivalence hd
  apply least D hn
  intro x y hy
  change r x = y at hy
  rw [← hy]
  exact h x (r x) (hrep x)

theorem minimal_forbidden_iff {E K : Rel W} (N : Rel W → Prop)
    (hK : N K) (hk : Equivalence K) (h : Included E K)
    (minimal : ∀ D, N D → Equivalence D → Included E D → Included K D)
    (F : Rel W) :
    (∃ D, N D ∧ Equivalence D ∧ Included E D ∧
      (∀ x y,F x y → ¬ D x y)) ↔ (∀ x y,F x y → ¬ K x y) := by
  constructor
  · rintro ⟨D, hn,hd,he,hf⟩ x y hxy hkxy
    exact hf x y hxy (minimal D hn hd he x y hkxy)
  · intro hf
    exact ⟨K,hK,hk,h,hf⟩

theorem forced_mark_incompatibility {K D F : Rel W}
    (h : Included K D) {a b : W} (hf : F a b) (hk : K a b)
    (avoid : ∀ x y, F x y → ¬ D x y) : False :=
  avoid a b hf (h a b hk)

-- Exact finite path composition is represented by the following powers.
def Pow (R : Rel W) : Nat → Rel W
  | 0 => fun x y => x = y
  | n+1 => fun x y => ∃ z, Pow R n x z ∧ R z y

theorem power_zero (R : Rel W) (x y : W) : Pow R 0 x y ↔ x = y := Iff.rfl

theorem power_succ (R : Rel W) (n : Nat) (x y : W) :
    Pow R (n+1) x y ↔ ∃ z, Pow R n x z ∧ R z y := Iff.rfl

theorem power_le_closure (R : Rel W) (n : Nat) :
    Included (Pow R n) (EqClosure R) := by
  induction n with
  | zero =>
    intro x y h
    change x = y at h
    subst y
    exact EqClosure.refl x
  | succ n ih =>
    rintro x y ⟨z,hx,hy⟩
    exact EqClosure.trans (ih x z hx) (EqClosure.basic hy)

theorem power_pad {R : Rel W} (hr : Reflexive R) (n : Nat) :
    Included (Pow R n) (Pow R (n+1)) := by
  intro x y h
  exact ⟨y,h,hr y⟩

theorem power_mono {R S : Rel W} (h : Included R S) (n : Nat) :
    Included (Pow R n) (Pow S n) := by
  induction n with
  | zero => exact included_refl _
  | succ n ih =>
    rintro x y ⟨z,hx,hy⟩
    exact ⟨z,ih x z hx,h z y hy⟩

theorem power_one (R : Rel W) : Pow R 1 = R := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,hx,hy⟩
    change x = z at hx
    simpa only [hx] using hy
  · intro h
    exact ⟨x,rfl,h⟩

theorem closure_composition_minimum {R E : Rel W} (he : Equivalence E)
    (h : Included R E) (n : Nat) : Included (Pow R n) E :=
  included_trans (power_le_closure R n) (eqClosure_least he h)

theorem power_add {R : Rel W} (m n : Nat) (x z : W) :
    Pow R (m+n) x z ↔ ∃ y, Pow R m x y ∧ Pow R n y z := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro h
      exact ⟨z,h,rfl⟩
    · rintro ⟨y,h,hy⟩
      change y = z at hy
      subst y
      exact h
  | succ n ih =>
    constructor
    · rintro ⟨w,hx,hw⟩
      obtain ⟨y,hy,h⟩ := (ih w).1 hx
      exact ⟨y,hy,⟨w,h,hw⟩⟩
    · rintro ⟨y,hy,w,hw,hz⟩
      exact ⟨w,(ih w).2 ⟨y,hy,hw⟩,hz⟩

theorem power_symmetry {R : Rel W} (h : Symmetric R) (n : Nat) :
    Symmetric (Pow R n) := by
  induction n with
  | zero =>
    intro x y hx
    exact Eq.symm hx
  | succ n ih =>
    rintro x y ⟨z,hxz,hzy⟩
    have hh : Pow R 1 y z := by rw [power_one]; exact h hzy
    have hz : Pow R n z x := ih hxz
    have ht : Pow R (1+n) y x := (power_add 1 n y x).2 ⟨z,hh,hz⟩
    simpa only [Nat.add_comm 1 n] using ht

theorem finite_path_characterization {R : Rel W} (h : Symmetric R) :
    ∀ x y, EqClosure R x y ↔ ∃ n, Pow R n x y := by
  intro x y
  constructor
  · intro hxy
    induction hxy with
    | basic hxy =>
      exact ⟨1,by rw [power_one]; exact hxy⟩
    | refl x => exact ⟨0,rfl⟩
    | symm _ ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n,power_symmetry h n hn⟩
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨m,hm⟩ := ih₁
      obtain ⟨n,hn⟩ := ih₂
      exact ⟨m+n,(power_add m n _ _).2 ⟨_,hm,hn⟩⟩
  · rintro ⟨n,hn⟩
    exact power_le_closure R n x y hn

-- Actual table of projections and semiprojections
variable {A : Type v}

def Rows (m : Nat) (A : Type v) : Set ((Fin m → A) → A) :=
  {f | ∃ i, f = fun x => x i}

def ComposeRows {k m : Nat} (p : (Fin k → A) → A)
    (r : Fin k → ((Fin m → A) → A)) : (Fin m → A) → A :=
  fun x => p (fun j => r j x)

theorem preserve_projection_rows {k m : Nat} (p : (Fin k → A) → A)
    (h : ∀ (idx : Fin k → Fin m), ∃ i : Fin m, ∀ x : Fin m → A, p (fun j => x (idx j)) = x i)
    (r : Fin k → ((Fin m → A) → A))
    (hr : ∀ j, r j ∈ Rows m A) : ComposeRows p r ∈ Rows m A := by
  classical
  choose idx hidx using hr
  obtain ⟨i,hi⟩ := h idx
  refine ⟨i,?_⟩
  funext x
  show p (fun j => r j x) = x i
  simpa only [hidx] using hi x

theorem semiprojection_repeated_rows {m : Nat} (hm : 0 < m)
    (p : (Fin (m+1) → A) → A)
    (h : ∀ v, (∃ i j, i ≠ j ∧ v i = v j) → p v = v ⟨0,by omega⟩)
    (r : Fin (m+1) → ((Fin m → A) → A))
    (hr : ∀ j, r j ∈ Rows m A) : ComposeRows p r ∈ Rows m A := by
  apply preserve_projection_rows p _ r hr
  intro idx
  classical
  have hn : ¬ Function.Injective idx := by
    intro hinj
    have hh := Fintype.card_le_of_injective idx hinj
    simp at hh
  have hrepeat : ∃ i j, i ≠ j ∧ idx i = idx j := by
    by_contra hnone
    apply hn
    intro i j he
    by_contra hne
    exact hnone ⟨i,j,hne,he⟩
  obtain ⟨i,j,hij,he⟩ := hrepeat
  exact ⟨idx 0,fun x => h _ ⟨i,j,hij,by rw [he]⟩⟩

theorem projection_preserves_equivalence {k : Nat} (E : Rel A)
    (i : Fin k) (x y : Fin k → A) (h : ∀ j, E (x j) (y j)) :
    E (x i) (y i) := h i

theorem projection_index_retained {k m : Nat}
    (p : (Fin k → A) → A) (a b : A) (hne : a ≠ b)
    (idx : Fin k → Fin m) (i : Fin m)
    (h : ∀ x : Fin m → A, p (fun j => x (idx j)) = x i) :
    ∃ j, idx j = i := by
  classical
  by_contra hn
  let x : Fin m → A := fun _ => a
  let y : Fin m → A := fun j => if j = i then b else a
  have hh : (fun j => x (idx j)) = (fun j => y (idx j)) := by
    funext j
    have hne' : idx j ≠ i := fun he => hn ⟨j,he⟩
    simp [x,y,hne']
  apply hne
  calc
    a = p (fun j => x (idx j)) := (h x).symm
    _ = p (fun j => y (idx j)) := congrArg p hh
    _ = b := by simpa [y] using h y

theorem low_arity_projection_law {k m : Nat}
    (p : (Fin k → A) → A) (a b : A) (hne : a ≠ b)
    (idx : Fin k → Fin m)
    (h : ∃ i : Fin m, ∀ x : Fin m → A, p (fun j => x (idx j)) = x i)
    (surj : Function.Surjective (fun x : Fin m → A => fun j => x (idx j))) :
    ∃ j : Fin k, ∀ x, p x = x j := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := projection_index_retained p a b hne idx i hi
  refine ⟨j,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := surj x
  rw [hi]
  change y i = y (idx j)
  rw [hj]

theorem semiprojection_strict_violation {k : Nat} (E : Rel A)
    (p : (Fin k → A) → A) (x y : Fin k → A)
    (h : ∀ i, E (x i) (y i)) (a b : A)
    (hx : p x = a) (hy : p y = b) (hn : ¬ E a b) :
    ∃ x y : Fin k → A, (∀ i, E (x i) (y i)) ∧ ¬ E (p x) (p y) := by
  exact ⟨x,y,h,by rwa [hx,hy]⟩

-- Literal coordinate grades and marked hitting sets
def Agree {I : Type*} (S : Set I) (x y : I → Bool) : Prop :=
  ∀ i ∈ S, x i = y i

def Diff {I : Type*} (x y : I → Bool) : Set I := {i | x i ≠ y i}

theorem agree_equivalence {I : Type*} (S : Set I) : Equivalence (Agree S) := by
  constructor
  · intro x i hi; rfl
  · intro x y h i hi; exact (h i hi).symm
  · intro x y z h k i hi; exact (h i hi).trans (k i hi)

theorem agree_diff {I : Type*} (S : Set I) (x y : I → Bool) :
    Agree S x y ↔ Disjoint S (Diff x y) := by
  constructor
  · intro h
    rw [Set.disjoint_left]
    exact fun i hi hj => hj (h i hi)
  · intro h i hi
    by_contra hj
    exact Set.disjoint_left.mp h hi hj

theorem disagree_hit {I : Type*} (S : Set I) (x y : I → Bool) :
    ¬ Agree S x y ↔ ∃ i ∈ S, i ∈ Diff x y := by
  classical
  unfold Agree Diff
  simp only [Set.mem_setOf_eq,not_forall]
  exact exists_congr (fun i => exists_prop)

def Dropped {I : Type*} (L : Rel (I → Bool)) : Set I :=
  {i | ∃ x y, L x y ∧ x i ≠ y i}

theorem marks_positive_iff {I : Type*} (L : Rel (I → Bool)) (S : Set I) :
    Included L (Agree S) ↔ S ⊆ (Dropped L)ᶜ := by
  constructor
  · intro h i hi
    rintro ⟨x,y,hl,hd⟩
    exact hd (h x y hl i hi)
  · intro h x y hl i hi
    by_contra hd
    exact h hi ⟨x,y,hl,hd⟩

theorem finest_retained {I : Type*} (L : Rel (I → Bool)) :
    Included L (Agree (Dropped L)ᶜ) :=
  (marks_positive_iff L _).2 (Set.Subset.refl _)

theorem finest_retained_minimum {I : Type*} (L : Rel (I → Bool))
    (S : Set I) (h : Included L (Agree S)) :
    Included (Agree (Dropped L)ᶜ) (Agree S) :=
  fun x y he i hi => he i ((marks_positive_iff L S).1 h hi)

theorem marked_coordinates_feasible {I : Type*} (L N : Rel (I → Bool)) :
    (∃ S : Set I, Included L (Agree S) ∧ (∀ x y,N x y → ¬ Agree S x y)) ↔
    (∀ x y,N x y → ∃ i ∈ (Dropped L)ᶜ, i ∈ Diff x y) := by
  constructor
  · rintro ⟨S,h,hn⟩ x y hxy
    have hh := (disagree_hit S x y).1 (hn x y hxy)
    obtain ⟨i,hi,hd⟩ := hh
    exact ⟨i,(marks_positive_iff L S).1 h hi,hd⟩
  · intro h
    exact ⟨(Dropped L)ᶜ,finest_retained L,
      fun x y hxy => (disagree_hit _ _ _).2 (h x y hxy)⟩

theorem cardinal_budget_iff {I : Type*} [Fintype I] (L N : Rel (I → Bool))
    (k : Nat) :
    (∃ S : Finset I, S.card ≤ k ∧ Included L (Agree (S : Set I)) ∧
      ∀ x y, N x y → ¬ Agree (S : Set I) x y) ↔
    (∃ S : Finset I, S.card ≤ k ∧ (S : Set I) ⊆ (Dropped L)ᶜ ∧
      ∀ x y, N x y → ∃ i ∈ (S : Set I), i ∈ Diff x y) := by
  constructor
  · rintro ⟨S,hcard,hp,hn⟩
    exact ⟨S,hcard,(marks_positive_iff L _).1 hp,
      fun x y h => (disagree_hit _ _ _).1 (hn x y h)⟩
  · rintro ⟨S,hcard,hp,hn⟩
    exact ⟨S,hcard,(marks_positive_iff L _).2 hp,
      fun x y h => (disagree_hit _ _ _).2 (hn x y h)⟩

-- Coordinatewise discriminator yields isolated flips on full bit products.
def Disc (x y z : Bool) : Bool := if x = y then z else x
def PointDisc {I : Type*} (x y z : I → Bool) : I → Bool :=
  fun i => Disc (x i) (y i) (z i)

theorem disc_same (x z : Bool) : Disc x x z = z := by simp [Disc]
theorem disc_diff {x y z : Bool} (h : x ≠ y) : Disc x y z = x := by simp [Disc,h]

theorem isolated_discriminator_flip {I : Type*} [DecidableEq I]
    (E : Rel (I → Bool)) (he : Equivalence E)
    (hd : ∀ a a' b b' c c', E a a' → E b b' → E c c' →
      E (PointDisc a b c) (PointDisc a' b' c'))
    {x y : I → Bool} (hxy : E x y) {i : I} (hi : x i ≠ y i)
    (z : I → Bool) (hz : z i = x i) :
    E z (Function.update z i (y i)) := by
  -- Use a common second argument y except for i to isolate the chosen coordinate.
  let b : I → Bool := fun j => if j = i then x j else y j
  let c : I → Bool := fun j => if j = i then z j else x j
  have h₂ := hd x y b b c c hxy (he.refl b) (he.refl c)
  have hleft : PointDisc x b c = x := by
    funext j
    by_cases hj : j = i
    · subst j; simp [PointDisc,Disc,b,c,hz]
    · simp [PointDisc,Disc,b,c,hj]
  have hright : PointDisc y b c = Function.update x i (y i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [PointDisc,Disc,b,c,hi.symm]
    · simp [PointDisc,Disc,b,c,hj,Function.update_of_ne]
  rw [hleft,hright] at h₂
  let a := Function.update x i (y i)
  let k : I → Bool := fun j => if j = i then x j else a j
  have h₃ := hd x a k k z z h₂ (he.refl k) (he.refl z)
  have h3L : PointDisc x k z = z := by
    funext j
    by_cases hj : j = i
    · subst j; simp [PointDisc,Disc,k]
    · simp [PointDisc,Disc,k,a,hj,Function.update_of_ne]
  have h3R : PointDisc a k z = Function.update z i (y i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [PointDisc,Disc,k,a,hi.symm]
    · simp [PointDisc,Disc,k,hj,Function.update_of_ne]
  rwa [h3L,h3R] at h₃

theorem bool_other_unique (a b c : Bool) (h : a ≠ b) (k : a ≠ c) :
    b = c := by cases a <;> cases b <;> cases c <;> simp_all

theorem dropped_flip {I : Type*} [DecidableEq I]
    (E : Rel (I → Bool)) (he : Equivalence E)
    (hd : ∀ a a' b b' c c', E a a' → E b b' → E c c' →
      E (PointDisc a b c) (PointDisc a' b' c'))
    {i : I} (hi : i ∈ Dropped E) (z : I → Bool) (b : Bool) :
    E z (Function.update z i b) := by
  obtain ⟨x,y,hxy,hne⟩ := hi
  by_cases hz : z i = b
  · have eq : Function.update z i b = z := by
      rw [← hz]
      exact Function.update_eq_self i _
    rw [eq]
    exact he.refl z
  · by_cases hzx : z i = x i
    · have hby : b = y i := by
        exact bool_other_unique (z i) b (y i) hz (by rwa [hzx])
      rw [hby]
      exact isolated_discriminator_flip E he hd hxy hne z hzx
    · have hzy : z i = y i := by
        exact bool_other_unique (x i) (z i) (y i) (Ne.symm hzx) hne
      have hbx : b = x i := by
        exact bool_other_unique (z i) b (x i) hz hzx
      rw [hbx]
      exact isolated_discriminator_flip E he hd (he.symm hxy) hne.symm z hzy

theorem mix_native_equivalence {I : Type*} [DecidableEq I]
    (E : Rel (I → Bool)) (he : Equivalence E)
    (hd : ∀ a a' b b' c c', E a a' → E b b' → E c c' →
      E (PointDisc a b c) (PointDisc a' b' c'))
    (x y : I → Bool) (h : Agree (Dropped E)ᶜ x y)
    (S : Finset I) : E x (fun i => if i ∈ S then y i else x i) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using he.refl x
  | @insert i S hi ih =>
    let z : I → Bool := fun j => if j ∈ S then y j else x j
    have hz : z i = x i := by simp [z,hi]
    have eq : (fun j => if j ∈ insert i S then y j else x j) =
        Function.update z i (y i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj,z,Function.update_of_ne]
    rw [eq]
    apply he.trans ih
    by_cases hmem : i ∈ Dropped E
    · exact dropped_flip E he hd hmem z (y i)
    · have hxy : x i = y i := h i hmem
      rw [← hxy,← hz,Function.update_eq_self]
      exact he.refl z

theorem full_native_coordinate_classification {I : Type*} [Fintype I] [DecidableEq I]
    (E : Rel (I → Bool)) (he : Equivalence E)
    (hd : ∀ a a' b b' c c', E a a' → E b b' → E c c' →
      E (PointDisc a b c) (PointDisc a' b' c')) : E = Agree (Dropped E)ᶜ := by
  funext x y
  apply propext
  refine ⟨finest_retained E x y,?_⟩
  intro h
  simpa using mix_native_equivalence E he hd x y h Finset.univ

-- Hidden old-coordinate versus literal coordinate decoder.
variable {U V T : Type*}
def FlagRecord (phi : U → V → Prop) (u : U) (v : V) (s b : Bool) : Prop :=
  b = false ∨ s = false ∨ phi u v

theorem flag_base_projection [Nonempty V] (phi : U → V → Prop) (u : U) (s : Bool) :
    ∃ v b, FlagRecord phi u v s b := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨v,false,Or.inl rfl⟩

theorem flag_other_projection [Nonempty U] [Nonempty V]
    (phi : U → V → Prop) (b : Bool) : ∃ u v s, FlagRecord phi u v s b := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨u,v,false,Or.inr (Or.inl rfl)⟩

theorem flag_true_pair (phi : U → V → Prop) (u : U) :
    (∃ v, FlagRecord phi u v true true) ↔ ∃ v, phi u v := by
  simp [FlagRecord]

theorem hidden_fibre_exact_iff [Nonempty V] (phi : U → V → Prop) :
    (∀ u s b, ∃ v, FlagRecord phi u v s b) ↔ ∀ u, ∃ v, phi u v := by
  constructor
  · intro h u
    exact (flag_true_pair phi u).1 (h u true true)
  · intro h u s b
    obtain ⟨v,hv⟩ := h u
    exact ⟨v,Or.inr (Or.inr hv)⟩

theorem literal_cover_exact_iff (phi : U → Prop) :
    (∀ u s b, FlagRecord (fun u (_ : Unit) => phi u) u () s b) ↔
    ∀ u, phi u := by
  constructor
  · intro h u
    simpa [FlagRecord] using h u true true
  · intro h u s b
    exact Or.inr (Or.inr (h u))

theorem shared_bit_hidden_iff [Nonempty V] [Nonempty T] (phi : U → V → Prop) :
    (∀ u s b (_ : T), ∃ v, FlagRecord phi u v s b) ↔ ∀ u, ∃ v, phi u v := by
  constructor
  · intro h u
    obtain ⟨t⟩ := ‹Nonempty T›
    exact (flag_true_pair phi u).1 (h u true true t)
  · intro h u s b t
    exact (hidden_fibre_exact_iff phi).2 h u s b

end NativeTypeCost
